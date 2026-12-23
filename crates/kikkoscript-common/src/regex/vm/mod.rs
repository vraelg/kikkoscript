//! Flat arena bytecode IR and non-recursive explicit heap-stack VM for
//! KikkoScript's Raku S05 regex and composable grammar engine.
//!
//! Completely independent of the legacy recursive-CPS `matcher/` module so
//! `matcher/` can serve as a live differential oracle during cutover.

pub(super) mod atoms;
pub(super) mod compile;
pub(super) mod exec;
pub(super) mod ir;
pub(super) mod ltm;

use alloc::{
    boxed::Box,
    collections::BTreeMap,
    format,
    string::{String, ToString},
    sync::Arc,
    vec::Vec,
};

pub(super) use compile::{
    compile_compiled_grammar_bounded, compile_grammar_map_bounded, compile_single_program_bounded,
};
#[cfg(test)]
pub(super) use compile::{compile_grammar_map, compile_single_program};
pub(super) use exec::VmScratch;
pub(super) use ir::BytecodeModule;

use atoms::next_unit_end_budgeted;
use exec::Vm;
use ir::MatchSignal;
use crate::regex::types::{
    runtime_err_to_parse_error, FlatScanResult, GrammarOptions, HighlightSpan, ParseError,
    ParseErrorKind, PartialScanResult, RegexMatch, RegexRuntimeError, RuleId, SliceContext,
    SpanNode, TraceEvent, TraceEventKind, DEFAULT_MAX_RULE_DEPTH,
};

/// Zero-copy standalone match spans returned by [`BytecodeModule::match_standalone_spans_at`].
pub(super) struct StandaloneSpanMatch<'m> {
    pub(super) raw_end: usize,
    pub(super) m_start: usize,
    pub(super) m_end: usize,
    pub(super) pos_slots: Vec<Option<(usize, usize)>>,
    pub(super) cap_trail: Vec<(&'m str, usize, usize)>,
}

/// Clamps an outer `step_budget` to `options.max_steps` for a single VM run
/// and reconciles the consumed steps back into the outer budget afterward.
#[derive(Clone, Copy)]
struct BudgetClamp { initial_outer: usize, effective: usize }

impl BudgetClamp {
    #[inline]
    fn new(step_budget: usize, max_steps: usize) -> Self {
        BudgetClamp { initial_outer: step_budget, effective: step_budget.min(max_steps) }
    }

    #[inline]
    fn commit(self, remaining: usize, step_budget: &mut usize) {
        *step_budget = self.initial_outer.saturating_sub(self.effective.saturating_sub(remaining));
    }
}

#[inline]
fn clamp_scan_bounds(input: &str, start_offset: usize, end_offset: usize) -> (usize, usize) {
    let limit = end_offset.min(input.len());
    let mut pos = start_offset.min(limit);
    while pos < limit && !input.is_char_boundary(pos) { pos += 1; }
    (pos, limit)
}

#[inline]
fn missing_rule_id(rid: RuleId) -> RegexRuntimeError {
    RegexRuntimeError::MissingRule(format!("RuleId({})", rid.0))
}

/// Pre-charges and materializes `vm.s.cap_trail` into `(captures, captures_all)`.
#[allow(clippy::type_complexity)]
fn materialize_captures(
    module: &BytecodeModule, vm: &mut Vm<'_>,
) -> Result<(BTreeMap<String, (usize, usize)>, BTreeMap<String, Vec<(usize, usize)>>), RegexRuntimeError> {
    let mut pre_est = 0usize;
    for &(k_id, _, _) in &vm.s.cap_trail {
        pre_est = pre_est.saturating_add(module.str_at(k_id).len().saturating_mul(2)).saturating_add(96);
    }
    if pre_est > 0 { vm.charge_alloc(pre_est)?; }
    let mut captures = BTreeMap::new();
    let mut captures_all: BTreeMap<String, Vec<(usize, usize)>> = BTreeMap::new();
    for (k_id, s, e) in vm.s.cap_trail.drain(..) {
        let k = module.str_at(k_id).to_string();
        captures_all.entry(k.clone()).or_default().push((s, e));
        captures.insert(k, (s, e));
    }
    Ok((captures, captures_all))
}

/// Appends or coalesces an unmatched skipped byte range while pre-charging `vm`.
#[inline]
fn push_skipped_range(vm: &mut Vm<'_>, skipped: &mut Vec<(usize, usize)>, start: usize, end: usize) -> Result<(), RegexRuntimeError> {
    if let Some(last) = skipped.last_mut() {
        if last.1 == start { last.1 = end; return Ok(()); }
    }
    vm.charge_alloc(core::mem::size_of::<(usize, usize)>())?;
    skipped.push((start, end));
    Ok(())
}

fn extract_standalone_spans<'m>(
    module: &'m BytecodeModule, vm: &mut Vm<'_>, start: usize, end: usize,
) -> Result<StandaloneSpanMatch<'m>, RegexRuntimeError> {
    let (m_start, m_end) = vm.effective_match_bounds(start, end);
    let pos_slots = vm.materialize_top_pos_slots()?;
    let cap_trail = vm.s.cap_trail.drain(..).map(|(k_id, s, e)| (module.str_at(k_id), s, e)).collect();
    Ok(StandaloneSpanMatch { raw_end: end, m_start, m_end, pos_slots, cap_trail })
}

/// Converts a raw standalone match into a [`RegexMatch`] while enforcing `max_alloc_bytes`.
fn materialize_standalone_match(input: &str, m: StandaloneSpanMatch<'_>, max_alloc_bytes: usize) -> Result<RegexMatch, RegexRuntimeError> {
    let mut total_bytes = m.m_end.saturating_sub(m.m_start);
    for &(k, s, e) in &m.cap_trail { total_bytes = total_bytes.saturating_add(k.len() + (e - s) + 48); }
    for opt in &m.pos_slots {
        total_bytes = total_bytes.saturating_add(opt.map_or(0, |(s, e)| e.saturating_sub(s)) + 24);
    }
    if total_bytes > max_alloc_bytes { return Err(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes)); }
    Ok(RegexMatch {
        text: input[m.m_start..m.m_end].to_string(),
        start: m.m_start,
        end: m.m_end,
        captures: m.cap_trail.into_iter().map(|(k, s, e)| (k.to_string(), input[s..e].to_string())).collect(),
        pos: m.pos_slots.into_iter().map(|o| o.map(|(s, e)| input[s..e].to_string())).collect(),
    })
}

/// Reusable flat-span highlight VM session used by [`IncrementalHighlighter`](super::IncrementalHighlighter)
/// to lex a single document line across mode transitions without reallocating VM stacks.
pub(super) struct LineHighlightVm<'a> { vm: Vm<'a> }

impl<'a> LineHighlightVm<'a> {
    pub(super) fn new_with_scratch(
        module: &'a BytecodeModule, line: &'a str, initial_rule: RuleId,
        slice_ctx: SliceContext, options: GrammarOptions, step_budget: usize, scratch: VmScratch,
    ) -> Self {
        let mut vm = Vm::with_scratch(
            module, line, initial_rule, step_budget, options.max_depth.max(1),
            options.max_alloc_bytes, false, true, false, scratch,
        );
        vm.max_lookbehind_bytes = options.max_lookbehind_bytes;
        vm.slice_ctx = slice_ctx;
        LineHighlightVm { vm }
    }

    #[inline] pub(super) fn into_scratch(self) -> VmScratch { self.vm.into_scratch() }
    #[inline] pub(super) fn mark_span_len(&self) -> usize { self.vm.s.span_trail.len() }
    #[inline] pub(super) fn truncate_spans(&mut self, len: usize) { self.vm.s.span_trail.truncate(len); }
    #[inline] pub(super) fn spans_since(&self, mark_len: usize) -> &[HighlightSpan] { &self.vm.s.span_trail[mark_len..] }
    #[inline] pub(super) fn charge_alloc(&mut self, bytes: usize) -> Result<(), RegexRuntimeError> { self.vm.charge_alloc(bytes) }
    #[inline] pub(super) fn remaining_budget(&self) -> usize { self.vm.step_budget }

    pub(super) fn match_active_rule_at(
        &mut self, rule_id: RuleId, params: Option<&Arc<[String]>>, pos: usize,
    ) -> Result<Option<(usize, usize, usize)>, RegexRuntimeError> {
        let entry_pc = self.vm.module.get_rule(rule_id).ok_or_else(|| missing_rule_id(rule_id))?.entry_pc;
        self.vm.reset_attempt(rule_id, false);
        self.vm.s.param_stack.clear();
        if let Some(p) = params { self.vm.push_param(Some(Arc::clone(p)))?; }
        match self.vm.run_sub_region::<false, true, false>(entry_pc, pos, None)? {
            MatchSignal::Matched(end) if end > pos => {
                let (m_start, m_end) = self.vm.effective_match_bounds(pos, end);
                Ok(Some((end, m_start, m_end)))
            }
            _ => Ok(None),
        }
    }
}

impl BytecodeModule {
    #[allow(clippy::too_many_arguments)]
    fn make_vm<'a>(
        &'a self, input: &'a str, start_rule: RuleId, step_budget: usize, slice_ctx: SliceContext,
        options: GrammarOptions, trace: bool, flat: bool, diag: bool,
    ) -> Vm<'a> {
        let mut vm = Vm::new(
            self, input, start_rule, step_budget, options.max_depth.max(1),
            options.max_alloc_bytes, trace, flat, diag,
        );
        vm.max_lookbehind_bytes = options.max_lookbehind_bytes;
        vm.slice_ctx = slice_ctx;
        vm
    }

    /// Parses `input` starting at byte 0 with `start_rule` on the explicit-stack VM,
    /// returning a zero-copy [`SpanNode`] tree (or detailed [`ParseError`]) plus optional trace log.
    pub(super) fn parse_spans_traced<const TRACE: bool>(
        &self, start_rule: &str, input: &str, options: GrammarOptions, step_budget: &mut usize,
    ) -> (Result<SpanNode, Box<ParseError>>, Vec<TraceEvent>) {
        if input.len() > options.max_bytes {
            return (Err(Box::new(ParseError {
                kind: ParseErrorKind::InputTooLarge, offset: 0, line: 1, col: 1,
                rule: start_rule.to_string(), expected: Vec::new(), found: format!("{} bytes", input.len()),
                committed: false,
                message: format!("Input length ({} bytes) exceeds grammar max_bytes limit ({} bytes)", input.len(), options.max_bytes),
            })), Vec::new());
        }
        let Some(root_id) = self.rule_id(start_rule) else {
            let err = RegexRuntimeError::MissingRule(start_rule.to_string());
            return (Err(Box::new(runtime_err_to_parse_error(&err, start_rule, input, 0))), Vec::new());
        };
        let root_rule = self.rule(root_id);
        let clamp = BudgetClamp::new(*step_budget, options.max_steps);
        let mut vm = self.make_vm(input, root_id, clamp.effective, SliceContext::full_document(), options, TRACE, false, true);

        if TRACE {
            if let Err(rt_err) = vm.push_trace(TraceEvent {
                kind: TraceEventKind::Enter, rule: start_rule.to_string(), depth: 0, offset: 0, end: 0,
                detail: self.str_at(root_rule.source_id).to_string(), captures: BTreeMap::new(),
            }) {
                return (Err(Box::new(runtime_err_to_parse_error(&rt_err, start_rule, input, 0))), vm.trace);
            }
        }
        let res = vm.run_sub_region::<TRACE, false, true>(root_rule.entry_pc, 0, None);
        clamp.commit(vm.step_budget, step_budget);

        match res {
            Ok(MatchSignal::Matched(end)) => {
                let (m_start, m_end) = vm.effective_match_bounds(0, end);
                let (captures, captures_all) = match materialize_captures(self, &mut vm) {
                    Ok(c) => c,
                    Err(rt_err) => return (Err(Box::new(runtime_err_to_parse_error(&rt_err, start_rule, input, m_end))), vm.trace),
                };
                if TRACE {
                    if let Err(rt_err) = vm.push_trace_from_map(
                        TraceEventKind::Match, start_rule, 0, m_start, m_end, (m_start, m_end), &captures,
                    ) {
                        return (Err(Box::new(runtime_err_to_parse_error(&rt_err, start_rule, input, m_end))), vm.trace);
                    }
                }
                (Ok(SpanNode {
                    rule: start_rule.to_string(), alias: None, start: m_start, end: m_end,
                    captures, captures_all, children: vm.s.child_trail,
                }), vm.trace)
            }
            Ok(_) => {
                let err = vm.build_parse_error(start_rule);
                if TRACE {
                    if let Err(rt_err) = vm.push_trace(TraceEvent {
                        kind: TraceEventKind::Fail, rule: start_rule.to_string(), depth: 0, offset: 0,
                        end: err.offset, detail: err.message.clone(), captures: BTreeMap::new(),
                    }) {
                        return (Err(Box::new(runtime_err_to_parse_error(&rt_err, start_rule, input, vm.furthest_pos))), vm.trace);
                    }
                }
                (Err(Box::new(err)), vm.trace)
            }
            Err(rt_err) => (Err(Box::new(runtime_err_to_parse_error(&rt_err, start_rule, input, vm.furthest_pos))), vm.trace),
        }
    }

    /// Matches a single rule in flat-span highlight mode (`TRACE = false, FLAT = true, DIAG = false`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn match_rule_highlights_at(
        &self, rule_id: RuleId, params: &[String], input: &str, start_offset: usize,
        slice_ctx: SliceContext, options: GrammarOptions, step_budget: &mut usize, out_spans: &mut Vec<HighlightSpan>,
    ) -> Result<Option<usize>, RegexRuntimeError> {
        if input.len() > options.max_bytes { return Err(RegexRuntimeError::InputTooLarge(options.max_bytes)); }
        if start_offset > input.len() || !input.is_char_boundary(start_offset) { return Ok(None); }
        let root_rule = self.get_rule(rule_id).ok_or_else(|| missing_rule_id(rule_id))?;

        let clamp = BudgetClamp::new(*step_budget, options.max_steps);
        let mut vm = self.make_vm(input, rule_id, clamp.effective, slice_ctx, options, false, true, false);
        if !params.is_empty() { vm.push_param(Some(Arc::from(params.to_vec().into_boxed_slice())))?; }

        let res = vm.run_sub_region::<false, true, false>(root_rule.entry_pc, start_offset, None);
        clamp.commit(vm.step_budget, step_budget);

        match res? {
            MatchSignal::Matched(end) => {
                let (m_start, m_end) = vm.effective_match_bounds(start_offset, end);
                if m_end > m_start { vm.charge_alloc(core::mem::size_of::<HighlightSpan>())?; }
                out_spans.extend(vm.s.span_trail);
                if m_end > m_start { out_spans.push(HighlightSpan { rule_id, depth: 0, start: m_start, end: m_end }); }
                Ok(Some(end))
            }
            _ => Ok(None),
        }
    }

    /// Resynchronizing flat-span highlight scanner over `input[start_offset..end_offset]`
    /// executing on the non-recursive VM (`TRACE = false, FLAT = true, DIAG = false`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn scan_highlights_with_params(
        &self, token_rule: RuleId, params: &[String], input: &str, start_offset: usize, end_offset: usize,
        slice_ctx: SliceContext, options: GrammarOptions, step_budget: &mut usize,
    ) -> Result<FlatScanResult, RegexRuntimeError> {
        self.scan_highlights_mapped(token_rule, params, None, input, start_offset, end_offset, slice_ctx, options, step_budget)
    }

    /// Resynchronizing flat-span highlight scanner with optional dense-to-caller
    /// [`RuleId`] remapping for uncompiled `scan_grammar_highlights_prechecked`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn scan_highlights_mapped(
        &self, token_rule: RuleId, params: &[String], id_remap: Option<&[Option<RuleId>]>,
        input: &str, start_offset: usize, end_offset: usize, slice_ctx: SliceContext,
        options: GrammarOptions, step_budget: &mut usize,
    ) -> Result<FlatScanResult, RegexRuntimeError> {
        if input.len() > options.max_bytes { return Err(RegexRuntimeError::InputTooLarge(options.max_bytes)); }
        let root_rule = self.get_rule(token_rule).ok_or_else(|| missing_rule_id(token_rule))?;
        let clamp = BudgetClamp::new(*step_budget, options.max_steps);
        let (mut pos, limit) = clamp_scan_bounds(input, start_offset, end_offset);
        let (mut skipped, mut truncated_by) = (Vec::new(), None);

        let mut vm = self.make_vm(input, token_rule, clamp.effective, slice_ctx, options, false, true, false);
        vm.highlight_id_map = id_remap;
        if !params.is_empty() {
            if let Err(err) = vm.push_param(Some(Arc::from(params.to_vec().into_boxed_slice()))) {
                return Ok(FlatScanResult { spans: Vec::new(), skipped, end_offset: pos, truncated_by: Some(err) });
            }
        }
        while pos < limit {
            let mark_len = vm.s.span_trail.len();
            vm.reset_attempt(token_rule, false);
            match vm.run_sub_region::<false, true, false>(root_rule.entry_pc, pos, None) {
                Ok(MatchSignal::Matched(end)) if end > pos => {
                    let (m_start, m_end) = vm.effective_match_bounds(pos, end);
                    if let Err(err) = vm.push_highlight_span(token_rule, 0, m_start, m_end) {
                        truncated_by = Some(err);
                        break;
                    }
                    pos = end;
                }
                Ok(_) => {
                    vm.s.span_trail.truncate(mark_len);
                    let next_pos = (pos + input[pos..].chars().next().map_or(1, char::len_utf8)).min(limit);
                    if let Err(err) = push_skipped_range(&mut vm, &mut skipped, pos, next_pos) {
                        truncated_by = Some(err);
                        break;
                    }
                    pos = next_pos;
                }
                Err(err) => {
                    vm.s.span_trail.truncate(mark_len);
                    truncated_by = Some(err);
                    break;
                }
            }
        }
        clamp.commit(vm.step_budget, step_budget);
        Ok(FlatScanResult { spans: vm.s.span_trail, skipped, end_offset: pos, truncated_by })
    }

    /// Creates a reusable flat-span VM session for line-by-line incremental highlighting.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn line_highlighter_vm<'a>(
        &'a self, line: &'a str, initial_rule: RuleId, slice_ctx: SliceContext,
        options: GrammarOptions, step_budget: usize, scratch: VmScratch,
    ) -> LineHighlightVm<'a> {
        LineHighlightVm::new_with_scratch(self, line, initial_rule, slice_ctx, options, step_budget, scratch)
    }

    /// Matches a rule anchored at `start_offset` returning a [`SpanNode`].
    #[allow(clippy::too_many_arguments)]
    pub(super) fn match_rule_at(
        &self, start_rule: &str, input: &str, start_offset: usize,
        slice_ctx: SliceContext, options: GrammarOptions, step_budget: &mut usize,
    ) -> Result<Option<SpanNode>, RegexRuntimeError> {
        if input.len() > options.max_bytes { return Err(RegexRuntimeError::InputTooLarge(options.max_bytes)); }
        if start_offset > input.len() || !input.is_char_boundary(start_offset) { return Ok(None); }
        let root_id = self.rule_id(start_rule).ok_or_else(|| RegexRuntimeError::MissingRule(start_rule.to_string()))?;
        let root_rule = self.rule(root_id);

        let clamp = BudgetClamp::new(*step_budget, options.max_steps);
        let mut vm = self.make_vm(input, root_id, clamp.effective, slice_ctx, options, false, false, false);
        let res = vm.run_sub_region::<false, false, false>(root_rule.entry_pc, start_offset, None);
        clamp.commit(vm.step_budget, step_budget);

        match res? {
            MatchSignal::Matched(end) => {
                let (m_start, m_end) = vm.effective_match_bounds(start_offset, end);
                let (captures, captures_all) = materialize_captures(self, &mut vm)?;
                Ok(Some(SpanNode {
                    rule: start_rule.to_string(), alias: None, start: m_start, end: m_end,
                    captures, captures_all, children: vm.s.child_trail,
                }))
            }
            _ => Ok(None),
        }
    }

    /// Resynchronizing `SpanNode` scanner over `input[start_offset..end_offset]` reusing one VM.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn scan_spans(
        &self, token_rule: &str, input: &str, start_offset: usize, end_offset: usize,
        slice_ctx: SliceContext, options: GrammarOptions, step_budget: &mut usize,
    ) -> Result<PartialScanResult, RegexRuntimeError> {
        if input.len() > options.max_bytes { return Err(RegexRuntimeError::InputTooLarge(options.max_bytes)); }
        let root_id = self.rule_id(token_rule).ok_or_else(|| RegexRuntimeError::MissingRule(token_rule.to_string()))?;
        let root_rule = self.rule(root_id);
        let clamp = BudgetClamp::new(*step_budget, options.max_steps);
        let (mut pos, limit) = clamp_scan_bounds(input, start_offset, end_offset);
        let (mut nodes, mut skipped, mut truncated_by) = (Vec::new(), Vec::new(), None);
        let mut vm = self.make_vm(input, root_id, clamp.effective, slice_ctx, options, false, false, false);

        while pos < limit {
            vm.reset_attempt(root_id, true);
            match vm.run_sub_region::<false, false, false>(root_rule.entry_pc, pos, None) {
                Ok(MatchSignal::Matched(end)) if end > pos => {
                    let (m_start, m_end) = vm.effective_match_bounds(pos, end);
                    let (captures, captures_all) = match materialize_captures(self, &mut vm) {
                        Ok(c) => c,
                        Err(err) => { truncated_by = Some(err); break; }
                    };
                    let node_est = core::mem::size_of::<SpanNode>().saturating_add(token_rule.len()).saturating_add(128);
                    if let Err(err) = vm.charge_alloc(node_est) { truncated_by = Some(err); break; }
                    nodes.push(SpanNode {
                        rule: token_rule.to_string(), alias: None, start: m_start, end: m_end,
                        captures, captures_all, children: core::mem::take(&mut vm.s.child_trail),
                    });
                    pos = end;
                }
                Ok(_) => {
                    let next_pos = (pos + input[pos..].chars().next().map_or(1, char::len_utf8)).min(limit);
                    if let Err(err) = push_skipped_range(&mut vm, &mut skipped, pos, next_pos) {
                        truncated_by = Some(err);
                        break;
                    }
                    pos = next_pos;
                }
                Err(err) => { truncated_by = Some(err); break; }
            }
        }
        clamp.commit(vm.step_budget, step_budget);
        Ok(PartialScanResult { nodes, skipped, end_offset: pos, truncated_by })
    }

    /// Standalone anchored match helper returning raw spans without allocating strings.
    pub(super) fn match_standalone_spans_at<'m>(
        &'m self, input: &str, offset: usize, step_budget: &mut usize, max_alloc_bytes: usize,
    ) -> Result<Option<StandaloneSpanMatch<'m>>, RegexRuntimeError> {
        if offset > input.len() || !input.is_char_boundary(offset) { return Ok(None); }
        let root_id = RuleId(0);
        let mut vm = Vm::new(self, input, root_id, *step_budget, DEFAULT_MAX_RULE_DEPTH, max_alloc_bytes, false, false, false);
        let res = vm.run_sub_region::<false, false, false>(self.rule(root_id).entry_pc, offset, None);
        *step_budget = vm.step_budget;
        match res? {
            MatchSignal::Matched(end) => Ok(Some(extract_standalone_spans(self, &mut vm, offset, end)?)),
            _ => Ok(None),
        }
    }

    /// Standalone anchored match helper returning a materialized [`RegexMatch`].
    pub(super) fn match_standalone_at(
        &self, input: &str, offset: usize, step_budget: &mut usize, max_alloc_bytes: usize,
    ) -> Result<Option<RegexMatch>, RegexRuntimeError> {
        match self.match_standalone_spans_at(input, offset, step_budget, max_alloc_bytes)? {
            Some(m) => Ok(Some(materialize_standalone_match(input, m, max_alloc_bytes)?)),
            None => Ok(None),
        }
    }

    /// Standalone forward search helper reusing one VM across candidate offsets.
    pub(super) fn find_standalone_from(
        &self, input: &str, start_offset: usize, step_budget: &mut usize, max_alloc_bytes: usize,
    ) -> Result<Option<RegexMatch>, RegexRuntimeError> {
        if start_offset > input.len() || !input.is_char_boundary(start_offset) { return Ok(None); }
        let root_id = RuleId(0);
        let root_rule = self.rule(root_id);
        let mut vm = Vm::new(self, input, root_id, *step_budget, DEFAULT_MAX_RULE_DEPTH, max_alloc_bytes, false, false, false);
        let mut pos = start_offset;
        loop {
            vm.reset_attempt(root_id, true);
            vm.alloc_used = vm.s.retained_capacity_bytes().min(vm.alloc_budget);
            match vm.run_sub_region::<false, false, false>(root_rule.entry_pc, pos, None) {
                Ok(MatchSignal::Matched(end)) => {
                    *step_budget = vm.step_budget;
                    let raw = extract_standalone_spans(self, &mut vm, pos, end)?;
                    return Ok(Some(materialize_standalone_match(input, raw, max_alloc_bytes)?));
                }
                Ok(_) => {}
                Err(err) => { *step_budget = vm.step_budget; return Err(err); }
            }
            if pos >= input.len() { *step_budget = vm.step_budget; return Ok(None); }
            match next_unit_end_budgeted(input, pos, input.len(), root_rule.flags.ascii, &mut vm.step_budget) {
                Ok(Some(n)) => pos = n,
                Ok(None) => { *step_budget = vm.step_budget; return Ok(None); }
                Err(err) => { *step_budget = vm.step_budget; return Err(err); }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use alloc::{collections::BTreeMap, format, string::{String, ToString}, sync::Arc, vec::Vec};

    use super::{
        compile_grammar_map, compile_single_program, exec::FRAME_SIZE,
        ir::{builtin_ascii_mask, CompiledCharSet, CompiledCompositeClass, Op},
        ltm::PROBE_FRAME_SIZE, BytecodeModule,
    };
    use crate::regex::{
        ast::{BuiltinClass, CharAtom, CharSet, CompositeCharClass},
        legacy_oracle, CompiledGrammar, GrammarOptions, HighlightSpan, IncrementalHighlighter,
        ParseErrorKind, RegexFlags, RegexProgram, RegexRuntimeError, SliceContext,
    };

    fn make_grammar(defs: &[(&str, &str, RegexFlags)]) -> BTreeMap<String, Arc<RegexProgram>> {
        defs.iter().map(|&(name, pat, flags)| {
            let p = RegexProgram::compile(pat, flags).unwrap_or_else(|e| panic!("failed to compile `{name}` ({pat}): {e}"));
            (name.to_string(), Arc::new(p))
        }).collect()
    }

    fn assert_send_sync<T: Send + Sync>() {}

    #[test]
    fn vm_layout_and_send_sync_invariants() {
        assert_send_sync::<BytecodeModule>();
        assert_send_sync::<CompiledGrammar>();
        assert_send_sync::<IncrementalHighlighter>();
        assert!(core::mem::size_of::<Op>() <= 16, "Op grew beyond 16 bytes: {}", core::mem::size_of::<Op>());
        const _: () = assert!(FRAME_SIZE <= 64);
        const _: () = assert!(PROBE_FRAME_SIZE <= 64);
        assert!(core::mem::size_of::<HighlightSpan>() <= 24, "HighlightSpan grew beyond 24 bytes: {}", core::mem::size_of::<HighlightSpan>());
    }

    #[test]
    fn ascii_bitmask_tables_match_reference_loops_bit_for_bit() {
        let builtins = [
            BuiltinClass::Digit, BuiltinClass::Word, BuiltinClass::Space, BuiltinClass::HSpace,
            BuiltinClass::VSpace, BuiltinClass::Alpha, BuiltinClass::Alnum, BuiltinClass::Upper,
            BuiltinClass::Lower, BuiltinClass::XDigit, BuiltinClass::Blank, BuiltinClass::Cntrl,
            BuiltinClass::Punct, BuiltinClass::Print, BuiltinClass::Graph, BuiltinClass::Ws,
            BuiltinClass::Ident,
        ];
        for cls in builtins {
            for icase in [false, true] {
                for ascii in [false, true] {
                    let mut ref_mask = 0u128;
                    for b in 0u8..128 {
                        if cls.matches_char(b as char, icase, ascii) { ref_mask |= 1u128 << b; }
                    }
                    assert_eq!(builtin_ascii_mask(cls, icase), ref_mask, "mismatch for {:?} ({icase}, {ascii})", cls);
                }
            }
        }
        let sets = [
            CharSet { negated: false, chars: alloc::vec!['a', 'Z', ';', '\u{037E}', '\u{212A}', '\u{017F}', '\u{00DF}'], ranges: alloc::vec![('0', '9'), ('m', 'p')] },
            CharSet { negated: true, chars: alloc::vec!['"', '\\', '\n', 'K', '\u{1FEF}'], ranges: alloc::vec![('a', 'f'), ('A', '\u{00C9}')] },
            CharSet { negated: false, chars: alloc::vec!['\u{212A}'], ranges: alloc::vec![('\u{007E}', '\u{0380}')] },
            CharSet { negated: true, chars: alloc::vec![], ranges: alloc::vec![('\0', '\u{007F}')] },
        ];
        let ref_masks_4 = |f_ascii: &dyn Fn(char, bool) -> bool, f_uni: &dyn Fn(&str, bool) -> bool| {
            let (mut ca, mut ia, mut cu, mut iu) = (0u128, 0u128, 0u128, 0u128);
            for b in 0u8..128 {
                let ch = b as char;
                if f_ascii(ch, false) { ca |= 1u128 << b; }
                if f_ascii(ch, true) { ia |= 1u128 << b; }
                let mut buf = [0u8; 4];
                let s = ch.encode_utf8(&mut buf);
                if f_uni(s, false) { cu |= 1u128 << b; }
                if f_uni(s, true) { iu |= 1u128 << b; }
            }
            (ca, ia, cu, iu)
        };
        for cs in &sets {
            let c = CompiledCharSet::from_char_set(cs.clone());
            let expected = ref_masks_4(&|ch, ic| cs.matches(ch, ic, true), &|s, ic| cs.matches_grapheme(s, ic));
            assert_eq!((c.masks.cs_ascii, c.masks.ci_ascii, c.masks.cs_uni, c.masks.ci_uni), expected);
        }
        let composites = [
            CompositeCharClass { negated: false, terms: alloc::vec![(true, CharAtom::Builtin(BuiltinClass::Alnum)), (false, CharAtom::Builtin(BuiltinClass::Digit)), (true, CharAtom::Set(sets[0].clone()))] },
            CompositeCharClass { negated: true, terms: alloc::vec![(true, CharAtom::Builtin(BuiltinClass::Upper)), (false, CharAtom::Set(sets[1].clone()))] },
            CompositeCharClass { negated: false, terms: alloc::vec![(true, CharAtom::Set(sets[2].clone())), (false, CharAtom::Builtin(BuiltinClass::Punct))] },
        ];
        for cc in &composites {
            let c = CompiledCompositeClass::from_composite(cc.clone());
            let expected = ref_masks_4(&|ch, ic| cc.matches(ch, ic, true), &|s, ic| cc.matches_grapheme(s, ic));
            assert_eq!((c.masks.cs_ascii, c.masks.ci_ascii, c.masks.cs_uni, c.masks.ci_uni), expected);
        }
    }

    #[test]
    fn high_water_mark_alloc_budget_handles_5000_lines_and_bounded_compile() {
        let tok = RegexFlags { ratchet: true, ..RegexFlags::default() };
        let g = make_grammar(&[
            ("kw", r#"'let' | 'fn' | 'return' | 'if' | 'else'"#, tok),
            ("ident", r#"<alpha> [ <alnum> | '_' ]*"#, tok),
            ("num", r#"\d+"#, tok),
            ("ws", r#"\s+"#, tok),
            ("punct", r#"<[=;,(){}+-]>"#, tok),
            ("tok", r#"<kw> | <ident> | <num> | <ws> | <punct>"#, tok),
        ]);
        let mut tiny_cb = 500_000usize;
        assert!(matches!(
            CompiledGrammar::compile_budgeted_bounded(g.clone(), &mut tiny_cb, 128),
            Err(RegexRuntimeError::OutputLimitExceeded(128))
        ));
        let mut ok_cb = 500_000usize;
        let cg = Arc::new(CompiledGrammar::compile_budgeted_bounded(g, &mut ok_cb, 256 * 1024).expect("compile within 256 KiB"));
        let (mut tb1, mut tb2) = (100_000usize, 100_000usize);
        let (r1, tr1) = cg.parse_spans_traced("tok", "let", GrammarOptions::default(), &mut tb1, true);
        let (r2, tr2) = cg.parse_spans_traced("tok", "let", GrammarOptions::default(), &mut tb2, false);
        assert!(r1.is_ok() && !tr1.is_empty());
        assert!(r2.is_ok() && tr2.is_empty());

        let tok_id = cg.rule_id("tok").unwrap();
        let line = "let value_42 = fn(alpha, beta) + 12345; return else if;";
        let opts = GrammarOptions { max_steps: 2_000_000, max_alloc_bytes: 32 * 1024, ..GrammarOptions::default() };
        let mut hl = IncrementalHighlighter::new(Arc::clone(&cg), tok_id, opts);
        let mut budget = 50_000_000usize;
        let vp = hl.highlight_viewport(5_000, 4_950, 5_000, |_| line, &mut budget).expect("5000-line viewport highlight");
        assert!(!vp.truncated && vp.lines.len() == 50);
        assert!(vp.lines.iter().all(|l| l.truncated_by.is_none() && !l.spans.is_empty()));

        let big_doc = format!("{}\n", line).repeat(500);
        let mut scan_b = 50_000_000usize;
        let scan = cg.scan_highlights(
            tok_id, &big_doc, 0, big_doc.len(), SliceContext::full_document(),
            GrammarOptions { max_steps: 50_000_000, max_alloc_bytes: 4 * 1024 * 1024, ..GrammarOptions::default() },
            &mut scan_b,
        ).expect("500-line scan_highlights");
        assert!(scan.truncated_by.is_none() && scan.end_offset == big_doc.len());
    }

    #[test]
    fn vm_eliminates_cps_depth_cliff_on_deep_compound_quantifiers_and_10kb_strings() {
        let mut escaped = String::with_capacity(10_400);
        escaped.push('"');
        for i in 0..5_000 { escaped.push_str(if i % 5 == 0 { "\\\"" } else { "a" }); }
        escaped.push('"');

        let str_cg = CompiledGrammar::compile(make_grammar(&[("str", r#"'"' [ '\\' . | <-["\\]> ]* '"'"#, RegexFlags::default())])).unwrap();
        let opts = GrammarOptions { max_steps: 2_000_000, max_alloc_bytes: 8 * 1024 * 1024, ..GrammarOptions::default() };
        let mut budget = 2_000_000usize;
        let node = str_cg.parse_spans("str", &escaped, opts, &mut budget).expect("10 KB escaped string");
        assert_eq!((node.start, node.end), (0, escaped.len()));

        let str_id = str_cg.rule_id("str").unwrap();
        let mut hl = IncrementalHighlighter::new(Arc::new(str_cg), str_id, opts);
        let mut hl_b = 2_000_000usize;
        let vp = hl.highlight_viewport(1, 0, 1, |_| escaped.as_str(), &mut hl_b).expect("10 KB highlight");
        assert!(!vp.truncated && vp.lines.len() == 1 && vp.lines[0].skipped.is_empty());
        assert_eq!(vp.lines[0].spans.last().map(|s| (s.start, s.end)), Some((0, escaped.len())));

        let input_220 = format!("{}b", "a".repeat(220));
        let cg_bt = CompiledGrammar::compile(make_grammar(&[
            ("greedy", r#"['ab' | 'a']+ 'b'"#, RegexFlags::default()),
            ("lazy", r#"['ab' | 'a']+? 'b'"#, RegexFlags::default()),
        ])).unwrap();
        for rule in ["greedy", "lazy"] {
            let mut b = 500_000usize;
            let n = cg_bt.parse_spans(rule, &input_220, opts, &mut b).unwrap();
            assert_eq!((n.start, n.end), (0, input_220.len()));
        }

        let sep_input = format!("{};", (0..200).map(|_| "a").collect::<Vec<_>>().join(","));
        let cg_sep = CompiledGrammar::compile(make_grammar(&[("list", r#"['ab' | 'a']+ % ',' ';'"#, RegexFlags::default())])).unwrap();
        let mut b_sep = 500_000usize;
        assert_eq!(cg_sep.parse_spans("list", &sep_input, opts, &mut b_sep).map(|n| (n.start, n.end)), Ok((0, sep_input.len())));

        let nested_in = format!("{}end", "aaaaaa,".repeat(50));
        let cg_nest = CompiledGrammar::compile(make_grammar(&[("top", r#"[ [ 'aa' | 'a' ]+ ',' ]+ 'end'"#, RegexFlags::default())])).unwrap();
        let mut b_nest = 500_000usize;
        assert_eq!(cg_nest.parse_spans("top", &nested_in, opts, &mut b_nest).map(|n| (n.start, n.end)), Ok((0, nested_in.len())));
    }

    #[test]
    fn vm_enforces_max_depth_on_recursive_rule_calls() {
        let cg = CompiledGrammar::compile(make_grammar(&[("expr", r#"'(' <expr> ')' | 'x'"#, RegexFlags::default())])).unwrap();
        let opts = GrammarOptions { max_depth: 16, ..GrammarOptions::default() };
        let ok_in = format!("{}x{}", "(".repeat(10), ")".repeat(10));
        let mut b1 = 100_000usize;
        assert_eq!(cg.parse_spans("expr", &ok_in, opts, &mut b1).map(|n| (n.start, n.end)), Ok((0, ok_in.len())));
        let deep_in = format!("{}x{}", "(".repeat(20), ")".repeat(20));
        let mut b2 = 100_000usize;
        assert_eq!(cg.parse_spans("expr", &deep_in, opts, &mut b2).unwrap_err().kind, ParseErrorKind::MaxDepth);
    }

    #[test]
    fn vm_differential_parity_against_legacy_matcher_including_traces_and_helpers() {
        let tok = RegexFlags { ratchet: true, ..RegexFlags::default() };
        let rule = RegexFlags { ratchet: true, sigspace: true, ..RegexFlags::default() };
        let icase = RegexFlags { ignore_case: true, ..RegexFlags::default() };
        let mut g = make_grammar(&[
            ("ws", r#"[ \s | '#' \N* \n? ]*"#, tok),
            ("top", r#"<stmt>+ % ';' <.ws> $"#, RegexFlags::default()),
            ("stmt", r#"<*>"#, RegexFlags::default()),
            ("stmt:sym<let>", r#"'let' :: $<name>=<ident> '=' <expr>"#, rule),
            ("stmt:sym<block>", r#"'{' ~ '}' <expr>"#, rule),
            ("stmt:sym<tag>", r#"<tagged('div')> | <tagged('span')>"#, RegexFlags::default()),
            ("ident", r#"<alpha> [ <alnum> | '_' ]*"#, tok),
            ("expr", r#"<kw_check> | <conj_id> | <pair_br> | <digit>+"#, RegexFlags::default()),
            ("kw_check", r#"<?before 'fn'> 'fn' 'x'?"#, RegexFlags::default()),
            ("conj_id", r#"[ <alpha>+ & [ <!before 'end'> <alnum>+ ] ] && [ <alpha> <alnum>* ]"#, RegexFlags::default()),
            ("pair_br", r#"'[' (\w+) ':' <?after ':'> $0 ']'"#, icase),
        ]);
        g.insert("tagged".into(), Arc::new(RegexProgram::compile_with_params(r#"'<' <( $tag )> '>' <tag_body($tag)>"#, RegexFlags::default(), &["tag"]).unwrap()));
        g.insert("tag_body".into(), Arc::new(RegexProgram::compile_with_params(r#"<?eq($tag, 'div')> [ <!before '</' $tag '>'> . ]* '</' $tag '>'"#, RegexFlags::default(), &["tag"]).unwrap()));

        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let mut cb = 500_000usize;
        let map_bc = compile_grammar_map(&g, &mut cb).unwrap();
        let strip_trace = |ev: &[crate::regex::TraceEvent]| -> Vec<_> {
            ev.iter().map(|e| (e.kind, e.rule.clone(), e.depth, e.offset, e.end, e.detail.clone())).collect()
        };

        for input in [
            "let x = 42", "let foo = fnx ; { abc } ; <div>hello</div>", "let p = [Ab:ab]",
            "let bad = end", "{ 123", "let = 1", "<div>oops</span >", "let y = # comment\n 99 ; { fn }",
        ] {
            let opts = GrammarOptions::default();
            let (mut bl, mut bc, mut bt) = (500_000usize, 500_000usize, 500_000usize);
            let (leg_res, leg_tr) = legacy_oracle::parse_grammar_spans(&g, "top", input, opts, &mut bl, true);
            let vm_cg = cg.parse_spans("top", input, opts, &mut bc);
            let (vm_tr, vm_trace) = map_bc.parse_spans_traced::<true>("top", input, opts, &mut bt);
            assert_eq!(leg_res, vm_cg.map_err(|b| *b), "CompiledGrammar mismatch on `{input}`");
            assert_eq!(leg_res, vm_tr.map_err(|b| *b), "Traced VM mismatch on `{input}`");
            assert_eq!(strip_trace(&leg_tr), strip_trace(&vm_trace), "Trace mismatch on `{input}`");

            let (mut b1, mut b2, mut b3, mut b4) = (200_000usize, 200_000usize, 200_000usize, 200_000usize);
            assert_eq!(
                legacy_oracle::match_grammar_rule_at(&g, "stmt", input, 0, SliceContext::full_document(), opts, &mut b1, false).unwrap(),
                map_bc.match_rule_at("stmt", input, 0, SliceContext::full_document(), opts, &mut b2).unwrap(),
            );
            assert_eq!(
                legacy_oracle::scan_grammar_spans(&g, "stmt", input, 0, input.len(), SliceContext::full_document(), opts, &mut b3).unwrap(),
                map_bc.scan_spans("stmt", input, 0, input.len(), SliceContext::full_document(), opts, &mut b4).unwrap(),
            );
        }

        for (pat, flags, input) in [
            (r#"(\w+) '=' $0"#, RegexFlags::default(), "ab=ab"),
            (r#"(\w+) '=' $0"#, icase, "xx Ab=aB yy"),
            (r#"'(' ~ ')' [ <alnum>+ | ' ' ]*"#, RegexFlags::default(), "pre (hello world) post"),
            (r#"['ab' | 'a']+ 'b'"#, RegexFlags::default(), "aaab"),
            (r#"['a' | 'aa'] & ['a'+]"#, RegexFlags::default(), "aaa"),
        ] {
            let prog = RegexProgram::compile(pat, flags).unwrap();
            let mut cb = 100_000usize;
            let bc = compile_single_program(&prog, "<regex>", &mut cb).unwrap();
            let (mut b1, mut b2, mut b3, mut b4) = (100_000usize, 100_000usize, 100_000usize, 100_000usize);
            assert_eq!(
                legacy_oracle::match_at_bounded(&prog, input, 0, &mut b1, 2 * 1024 * 1024).unwrap(),
                bc.match_standalone_at(input, 0, &mut b2, 2 * 1024 * 1024).unwrap(),
            );
            assert_eq!(
                legacy_oracle::find_first_bounded(&prog, input, &mut b3, 2 * 1024 * 1024).unwrap(),
                bc.find_standalone_from(input, 0, &mut b4, 2 * 1024 * 1024).unwrap(),
            );
        }
    }

    #[test]
    fn vm_respects_tight_step_and_alloc_budgets() {
        let cg = CompiledGrammar::compile(make_grammar(&[("top", r#"[ 'a' | 'aa' ]+ 'b'"#, RegexFlags::default())])).unwrap();
        let input = "a".repeat(32);
        let mut step_b = 500usize;
        assert_eq!(cg.parse_spans("top", &input, GrammarOptions::default(), &mut step_b).unwrap_err().kind, ParseErrorKind::StepBudget);
        assert_eq!(step_b, 0);

        let mut alloc_b = 500_000usize;
        let opts_small = GrammarOptions { max_alloc_bytes: 256, ..GrammarOptions::default() };
        assert_eq!(cg.parse_spans("top", &input, opts_small, &mut alloc_b).unwrap_err().kind, ParseErrorKind::OutputLimit);

        let cg2 = CompiledGrammar::compile(make_grammar(&[("tok", r#"\w+"#, RegexFlags { ratchet: true, ..RegexFlags::default() })])).unwrap();
        let line = "alpha beta gamma delta epsilon zeta";
        let mut scan_b = 100_000usize;
        let scan = cg2.scan_highlights(
            cg2.rule_id("tok").unwrap(), line, 0, line.len(), SliceContext::full_document(),
            GrammarOptions { max_alloc_bytes: 64, ..GrammarOptions::default() }, &mut scan_b,
        ).unwrap();
        assert!(matches!(scan.truncated_by, Some(RegexRuntimeError::OutputLimitExceeded(64))));
    }

    #[test]
    fn vm_shared_arc_proto_rules_keep_distinct_sym_dispatch_tables() {
        let proto = Arc::new(RegexProgram::compile("<*>", RegexFlags::default()).unwrap());
        let mut g = make_grammar(&[
            ("a:sym<one>", "'one'", RegexFlags::default()),
            ("b:sym<two>", "'two'", RegexFlags::default()),
            ("top", "<a> '-' <b>", RegexFlags::default()),
        ]);
        g.insert("a".into(), Arc::clone(&proto));
        g.insert("b".into(), proto);
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let (mut b1, mut b2) = (100_000usize, 100_000usize);
        let (leg, _) = legacy_oracle::parse_grammar_spans(&g, "top", "one-two", GrammarOptions::default(), &mut b1, false);
        let vm = cg.parse_spans("top", "one-two", GrammarOptions::default(), &mut b2);
        assert_eq!(leg, vm.map_err(|b| *b));
    }

    #[test]
    fn wave11b_r1_l1_return_pc_check_u32_idx_and_upfront_missing_rule_first_set_disable() {
        use super::exec::check_u32_idx;

        // 1. check_u32_idx must reject u32::MAX (prevents DIAG_NONE collision and len+1 wrap).
        assert_eq!(check_u32_idx(0), Ok(0));
        assert_eq!(check_u32_idx((u32::MAX - 1) as usize), Ok(u32::MAX - 1));
        assert_eq!(
            check_u32_idx(u32::MAX as usize),
            Err(RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize))
        );

        // 2. Grammar referencing a missing rule disables use_first_sets upfront and skips
        //    proto_dispatch / AltTable::dispatch allocation while preserving return_pc == Op::Return.
        let g = make_grammar(&[
            ("tok", "<*>", RegexFlags::default()),
            ("tok:sym<a>", "'alpha'", RegexFlags::default()),
            ("tok:sym<b>", "'beta'", RegexFlags::default()),
            ("top", "<tok> | <does_not_exist>", RegexFlags::default()),
        ]);
        let cg = CompiledGrammar::compile(g).unwrap();
        assert!(!cg.bytecode.use_first_sets);
        assert_eq!(cg.bytecode.ops[cg.bytecode.return_pc as usize], Op::Return);
        assert!(cg.bytecode.rules.iter().all(|r| r.proto_dispatch.is_none()));
        assert!(cg.bytecode.alt_tables.iter().all(|t| t.dispatch.is_none()));

        // 3. Empty grammar still emits a valid return_pc pointing to Op::Return.
        let empty_cg = CompiledGrammar::compile(BTreeMap::new()).unwrap();
        assert_eq!(empty_cg.bytecode.ops[empty_cg.bytecode.return_pc as usize], Op::Return);
        assert!(empty_cg.compiled_bytes() > 0);
    }
}
