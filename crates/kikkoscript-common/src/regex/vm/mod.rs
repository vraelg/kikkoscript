//! Flat arena bytecode IR, non-recursive explicit heap-stack LPeg-style VM,
//! and equivalence-class compressed Hybrid LTM-DFA engine for KikkoScript's
//! Raku S05 regex and composable grammar subsystem.

pub(super) mod atoms;
pub(super) mod compile;
pub(super) mod exec;
pub(super) mod ir;
pub(super) mod ltm;
pub(super) mod ltm_dfa;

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
    compile_single_program_bounded_with_size,
};
#[cfg(test)]
pub(super) use compile::{compile_grammar_map, compile_single_program};
pub(super) use exec::VmScratch;
pub(super) use ir::BytecodeModule;

use atoms::{next_unit_end_budgeted, tick_budget, tick_budget_n};
use exec::{is_rule_transparent, Vm, VmLimits, VmMode};
use ir::{is_implicit_builtin_cap, MatchSignal};
use ltm_dfa::DirectProtoExec;
use crate::regex::{
    compiled::FirstSet,
    types::{
        runtime_err_to_parse_error, DfaTelemetry, FlatCst, FlatScanResult, GrammarOptions,
        HighlightSpan, ParseError, ParseErrorKind, PartialScanResult, RegexMatch,
        RegexRuntimeError, RuleId, SliceContext, SpanNode, TraceEvent, TraceEventKind,
    },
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

/// Advances past one unmatched UTF-8 scalar and records the skipped range.
#[inline(always)]
fn advance_skipped(
    vm: &mut Vm<'_>, input: &str, skipped: &mut Vec<(usize, usize)>, pos: usize, limit: usize,
) -> Result<usize, RegexRuntimeError> {
    let next_pos = (pos + input[pos..].chars().next().map_or(1, char::len_utf8)).min(limit);
    push_skipped_range(vm, skipped, pos, next_pos)?;
    Ok(next_pos)
}

/// Core flat-span highlight scan loop specialized over `FAST_DIRECT`: when `true`,
/// direct-proto pure terminals bypass `highlight_id_map` and pre-charge both spans in one check.
#[inline(always)]
fn run_scan_highlights_loop<const FAST_DIRECT: bool>(
    vm: &mut Vm<'_>, token_rule: RuleId, direct_proto_dfa: Option<u32>, mut pos: usize, limit: usize,
) -> (usize, Vec<(usize, usize)>, Option<RegexRuntimeError>) {
    let (module, input) = (vm.module, vm.input);
    let root_entry_pc = module.rule(token_rule).entry_pc;
    let (mut skipped, mut truncated_by) = (Vec::new(), None);
    if FAST_DIRECT {
        let est_spans = ((limit - pos) / 4)
            .min(vm.alloc_budget / core::mem::size_of::<HighlightSpan>())
            .min(2048);
        if est_spans > 0 { vm.s.span_trail.reserve(est_spans); }
    }
    while pos < limit {
        let mark_len = vm.s.span_trail.len();
        let step: Result<usize, RegexRuntimeError> = (|| {
            if let Some(dfa_id) = direct_proto_dfa {
                match vm.run_direct_proto_dfa(dfa_id, pos)? {
                    DirectProtoExec::PureTerminal { cand_rid, end } if end > pos => {
                        if FAST_DIRECT {
                            const TWO_SPANS: usize = 2 * core::mem::size_of::<HighlightSpan>();
                            if vm.s.span_trail.len() >= (u32::MAX as usize - 1) {
                                return Err(RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize));
                            }
                            vm.charge_alloc(TWO_SPANS)?;
                            vm.s.span_trail.push(HighlightSpan { rule_id: cand_rid, depth: 1, start: pos, end });
                            vm.s.span_trail.push(HighlightSpan { rule_id: token_rule, depth: 0, start: pos, end });
                        } else {
                            vm.push_highlight_span(cand_rid, 1, pos, end)?;
                            vm.push_highlight_span(token_rule, 0, pos, end)?;
                        }
                        return Ok(end);
                    }
                    DirectProtoExec::PureTerminal { .. } | DirectProtoExec::NoMatch => {
                        return advance_skipped(vm, input, &mut skipped, pos, limit);
                    }
                    DirectProtoExec::SingleTail { cand_rid } => {
                        let cand_entry = module.rule(cand_rid).entry_pc;
                        vm.reset_attempt_single_tail(cand_rid);
                        return match vm.run_sub_region::<false, true, false>(cand_entry, pos, None)? {
                            MatchSignal::Matched(end) if end > pos => {
                                let (c_start, c_end) = vm.effective_match_bounds(pos, end);
                                vm.push_highlight_span(cand_rid, 1, c_start, c_end)?;
                                vm.push_highlight_span(token_rule, 0, pos, end)?;
                                Ok(end)
                            }
                            _ => { vm.s.span_trail.truncate(mark_len); advance_skipped(vm, input, &mut skipped, pos, limit) }
                        };
                    }
                    DirectProtoExec::FallbackToVm => {}
                }
            }
            vm.reset_attempt(token_rule, false);
            match vm.run_sub_region::<false, true, false>(root_entry_pc, pos, None)? {
                MatchSignal::Matched(end) if end > pos => {
                    let (m_start, m_end) = vm.effective_match_bounds(pos, end);
                    vm.push_highlight_span(token_rule, 0, m_start, m_end)?;
                    Ok(end)
                }
                _ => { vm.s.span_trail.truncate(mark_len); advance_skipped(vm, input, &mut skipped, pos, limit) }
            }
        })();
        match step {
            Ok(next_pos) => {
                pos = next_pos;
                if !FAST_DIRECT {
                    let span_bytes = vm.s.span_trail.len().saturating_mul(core::mem::size_of::<HighlightSpan>());
                    let skip_bytes = skipped.len().saturating_mul(core::mem::size_of::<(usize, usize)>());
                    let scratch_other = vm
                        .s
                        .retained_capacity_bytes()
                        .saturating_sub(vm.s.span_trail.capacity().saturating_mul(core::mem::size_of::<HighlightSpan>()));
                    vm.alloc_used = span_bytes
                        .saturating_add(skip_bytes)
                        .saturating_add(scratch_other)
                        .min(vm.alloc_budget);
                }
            }
            Err(err) => { vm.s.span_trail.truncate(mark_len); truncated_by = Some(err); break; }
        }
    }
    (pos, skipped, truncated_by)
}

fn extract_standalone_spans<'m>(
    module: &'m BytecodeModule, vm: &mut Vm<'_>, start: usize, end: usize,
) -> Result<StandaloneSpanMatch<'m>, RegexRuntimeError> {
    let (m_start, m_end) = vm.effective_match_bounds(start, end);
    let pos_slots = vm.materialize_top_pos_slots()?;
    let cap_trail = vm
        .s
        .cap_trail
        .drain(..)
        .filter(|&(k_id, _, _)| !is_implicit_builtin_cap(k_id))
        .map(|(k_id, s, e)| (module.str_at(k_id), s, e))
        .collect();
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
            module, line, initial_rule, VmLimits::from_options(step_budget, options), VmMode::FLAT, scratch,
        );
        vm.max_lookbehind_bytes = options.max_lookbehind_bytes;
        vm.slice_ctx = slice_ctx;
        LineHighlightVm { vm }
    }

    #[inline] pub(super) fn into_scratch(self) -> VmScratch { self.vm.into_scratch() }
    #[inline] pub(super) fn mark_span_len(&self) -> usize { self.vm.s.span_trail.len() }
    #[inline] pub(super) fn truncate_spans_and_refund(&mut self, mark_len: usize) {
        let old_len = self.vm.s.span_trail.len();
        if old_len > mark_len {
            let dropped_bytes = (old_len - mark_len)
                .saturating_mul(core::mem::size_of::<HighlightSpan>());
            self.vm.s.span_trail.truncate(mark_len);
            self.vm.alloc_used = self.vm.alloc_used.saturating_sub(dropped_bytes);
        }
    }
    #[inline] pub(super) fn spans_since(&self, mark_len: usize) -> &[HighlightSpan] { &self.vm.s.span_trail[mark_len..] }
    #[inline] pub(super) fn set_transparent_mask(&mut self, mask: Option<&'a [u64]>) {
        self.vm.transparent_mask = mask;
    }
    #[inline] pub(super) fn set_record_spans(&mut self, record: bool) {
        self.vm.record_spans = record;
    }
    #[inline] pub(super) fn push_outer_span(&mut self, rule_id: RuleId, start: usize, end: usize) -> Result<(), RegexRuntimeError> {
        self.vm.push_highlight_span(rule_id, 0, start, end)
    }
    #[inline] pub(super) fn retain_clipped_and_visible_since(
        &mut self,
        mark_len: usize,
        clip_start: usize,
        clip_end: usize,
        raw_transparent: Option<&[u64]>,
    ) {
        let mut write = mark_len;
        let len = self.vm.s.span_trail.len();
        for read in mark_len..len {
            let mut sp = self.vm.s.span_trail[read];
            if is_rule_transparent(raw_transparent, sp.rule_id) {
                continue;
            }
            if sp.end <= clip_start || sp.start >= clip_end {
                continue;
            }
            if sp.start < clip_start {
                sp.start = clip_start;
            }
            if sp.end > clip_end {
                sp.end = clip_end;
            }
            if sp.end <= sp.start {
                continue;
            }
            self.vm.s.span_trail[write] = sp;
            write += 1;
        }
        let dropped = len.saturating_sub(write);
        if dropped > 0 {
            let dropped_bytes = dropped.saturating_mul(core::mem::size_of::<HighlightSpan>());
            self.vm.alloc_used = self.vm.alloc_used.saturating_sub(dropped_bytes);
        }
        self.vm.s.span_trail.truncate(write);
    }
    /// Extracts emitted spans for the completed line.
    ///
    /// For normal short lines (`<= 64` spans), clones into a tight `Vec` so
    /// `VmScratch.span_trail` retains its warm backing buffer across lines
    /// without repeated growth reallocations. For large lines (`> 64` spans),
    /// transfers `span_trail` ownership directly to avoid a transient 2x peak.
    #[inline] pub(super) fn take_spans(&mut self) -> Vec<HighlightSpan> {
        const SHORT_LINE_SPAN_LIMIT: usize = 64;
        if self.vm.s.span_trail.len() <= SHORT_LINE_SPAN_LIMIT {
            let out = self.vm.s.span_trail.to_vec();
            self.vm.s.span_trail.clear();
            out
        } else {
            core::mem::take(&mut self.vm.s.span_trail)
        }
    }
    #[inline] pub(super) fn charge_alloc(&mut self, bytes: usize) -> Result<(), RegexRuntimeError> { self.vm.charge_alloc(bytes) }
    #[inline] pub(super) fn should_reconcile_alloc(&self) -> bool {
        self.vm.alloc_used >= (self.vm.alloc_budget >> 3)
            || self.vm.s.span_trail.capacity()
                > (16 * 1024) / core::mem::size_of::<HighlightSpan>()
    }
    #[inline] pub(super) fn reconcile_live_alloc(&mut self, extra_retained_bytes: usize) {
        let span_cap_bytes = self
            .vm
            .s
            .span_trail
            .capacity()
            .saturating_mul(core::mem::size_of::<HighlightSpan>());
        if span_cap_bytes > 16 * 1024
            && self.vm.s.span_trail.capacity() > self.vm.s.span_trail.len().saturating_mul(4)
        {
            self.vm
                .s
                .span_trail
                .shrink_to(self.vm.s.span_trail.len().saturating_mul(2).max(64));
        }
        self.vm.alloc_used = self
            .vm
            .s
            .retained_capacity_bytes()
            .saturating_add(extra_retained_bytes)
            .min(self.vm.alloc_budget);
    }
    #[inline] pub(super) fn remaining_budget(&self) -> usize { self.vm.step_budget }

    pub(super) fn match_active_rule_at(
        &mut self, rule_id: RuleId, params: Option<&Arc<[String]>>, pos: usize,
    ) -> Result<Option<(usize, usize, usize)>, RegexRuntimeError> {
        let rule = self.vm.module.get_rule(rule_id).ok_or_else(|| missing_rule_id(rule_id))?;
        let entry_pc = rule.entry_pc;
        if params.is_none() && self.vm.module.dfa_enabled && rule.is_direct_proto_rule {
            if let Some(dfa_id) = rule.proto_dfa_id {
                match self.vm.run_direct_proto_dfa(dfa_id, pos)? {
                    DirectProtoExec::PureTerminal { cand_rid, end } if end > pos => {
                        self.vm.push_highlight_span(cand_rid, 1, pos, end)?;
                        return Ok(Some((end, pos, end)));
                    }
                    DirectProtoExec::PureTerminal { .. } | DirectProtoExec::NoMatch => {
                        return Ok(None);
                    }
                    DirectProtoExec::SingleTail { cand_rid } => {
                        let cand_entry = self.vm.module.rule(cand_rid).entry_pc;
                        self.vm.reset_attempt_single_tail(cand_rid);
                        return match self.vm.run_sub_region::<false, true, false>(cand_entry, pos, None)? {
                            MatchSignal::Matched(end) if end > pos => {
                                let (c_start, c_end) = self.vm.effective_match_bounds(pos, end);
                                self.vm.push_highlight_span(cand_rid, 1, c_start, c_end)?;
                                Ok(Some((end, pos, end)))
                            }
                            _ => Ok(None),
                        };
                    }
                    DirectProtoExec::FallbackToVm => {}
                }
            }
        }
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
    fn make_vm<'a>(
        &'a self, input: &'a str, start_rule: RuleId, step_budget: usize, slice_ctx: SliceContext,
        options: GrammarOptions, mode: VmMode,
    ) -> Vm<'a> {
        let mut vm = Vm::new(self, input, start_rule, VmLimits::from_options(step_budget, options), mode);
        vm.max_lookbehind_bytes = options.max_lookbehind_bytes;
        vm.slice_ctx = slice_ctx;
        vm
    }

    /// Parses `input` starting at byte 0 with `start_rule` on the explicit-stack VM,
    /// returning a compact arena-allocated [`FlatCst`] (or detailed [`ParseError`]).
    pub(super) fn parse_flat_cst(
        &self,
        start_rule: &str,
        input: &str,
        options: GrammarOptions,
        step_budget: &mut usize,
    ) -> Result<Result<FlatCst, ParseError>, RegexRuntimeError> {
        if input.len() > options.max_bytes {
            return Err(RegexRuntimeError::InputTooLarge(options.max_bytes));
        }
        if input.len() > u32::MAX as usize {
            return Err(RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize));
        }
        let root_id = self
            .rule_id(start_rule)
            .ok_or_else(|| RegexRuntimeError::MissingRule(start_rule.to_string()))?;
        let root_rule = self.rule(root_id);
        let clamp = BudgetClamp::new(*step_budget, options.max_steps);
        let mut vm = self.make_vm(
            input,
            root_id,
            clamp.effective,
            SliceContext::full_document(),
            options,
            VmMode::parse(false),
        );
        let res = vm.run_sub_region::<false, false, true>(root_rule.entry_pc, 0, None);
        clamp.commit(vm.step_budget, step_budget);

        match res? {
            MatchSignal::Matched(end) => {
                let (m_start, m_end) = vm.effective_match_bounds(0, end);
                let flat = vm.finalize_flat_cst(root_id, m_start, m_end);
                clamp.commit(vm.step_budget, step_budget);
                Ok(Ok(flat?))
            }
            _ => Ok(Err(vm.build_parse_error(start_rule))),
        }
    }

    /// Parses `input` starting at byte 0 with `start_rule` while recording opt-in
    /// runtime [`DfaTelemetry`] counters and bounded fallback samples.
    pub(super) fn parse_spans_with_telemetry(
        &self,
        start_rule: &str,
        input: &str,
        options: GrammarOptions,
        step_budget: &mut usize,
    ) -> Result<(Result<SpanNode, ParseError>, DfaTelemetry), RegexRuntimeError> {
        if input.len() > options.max_bytes {
            return Err(RegexRuntimeError::InputTooLarge(options.max_bytes));
        }
        if input.len() > u32::MAX as usize {
            return Err(RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize));
        }
        let root_id = self
            .rule_id(start_rule)
            .ok_or_else(|| RegexRuntimeError::MissingRule(start_rule.to_string()))?;
        let root_rule = self.rule(root_id);
        let clamp = BudgetClamp::new(*step_budget, options.max_steps);
        let mut vm = self.make_vm(
            input,
            root_id,
            clamp.effective,
            SliceContext::full_document(),
            options,
            VmMode::parse(false),
        );
        vm.telemetry = Some(Box::new(DfaTelemetry::default()));
        let res = vm.run_sub_region::<false, false, true>(root_rule.entry_pc, 0, None);
        clamp.commit(vm.step_budget, step_budget);
        let telemetry = *vm.telemetry.take().unwrap_or_default();

        match res? {
            MatchSignal::Matched(end) => {
                let (m_start, m_end) = vm.effective_match_bounds(0, end);
                let flat = vm.finalize_flat_cst(root_id, m_start, m_end);
                clamp.commit(vm.step_budget, step_budget);
                let flat = flat?;
                let rem = vm.alloc_budget.saturating_sub(vm.alloc_used);
                let span_node = flat.to_span_node(self, rem).map_err(|err| match err {
                    RegexRuntimeError::OutputLimitExceeded(_) => {
                        RegexRuntimeError::OutputLimitExceeded(options.max_alloc_bytes)
                    }
                    other => other,
                })?;
                Ok((Ok(span_node), telemetry))
            }
            _ => Ok((Err(vm.build_parse_error(start_rule)), telemetry)),
        }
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
        if input.len() > u32::MAX as usize {
            let err = RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize);
            return (Err(Box::new(runtime_err_to_parse_error(&err, start_rule, input, 0))), Vec::new());
        }
        let Some(root_id) = self.rule_id(start_rule) else {
            let err = RegexRuntimeError::MissingRule(start_rule.to_string());
            return (Err(Box::new(runtime_err_to_parse_error(&err, start_rule, input, 0))), Vec::new());
        };
        let root_rule = self.rule(root_id);
        let clamp = BudgetClamp::new(*step_budget, options.max_steps);
        let mut vm = self.make_vm(input, root_id, clamp.effective, SliceContext::full_document(), options, VmMode::parse(TRACE));

        if TRACE {
            if let Err(rt_err) = vm.push_trace(TraceEvent {
                kind: TraceEventKind::Enter, rule: start_rule.to_string(), depth: 0, offset: 0, end: 0,
                detail: self.str_at(root_rule.source_id).to_string(), captures: BTreeMap::new(),
                steps_used: 0, alloc_bytes: 0,
            }) {
                return (Err(Box::new(runtime_err_to_parse_error(&rt_err, start_rule, input, 0))), vm.trace);
            }
        }
        let res = vm.run_sub_region::<TRACE, false, true>(root_rule.entry_pc, 0, None);
        clamp.commit(vm.step_budget, step_budget);

        match res {
            Ok(MatchSignal::Matched(end)) => {
                let (m_start, m_end) = vm.effective_match_bounds(0, end);
                if TRACE {
                    if let Err(rt_err) = vm.push_trace_from_cap_slice(
                        TraceEventKind::Match, start_rule, 0, m_start, m_end, 0,
                    ) {
                        return (Err(Box::new(runtime_err_to_parse_error(&rt_err, start_rule, input, m_end))), vm.trace);
                    }
                }
                let flat = match vm.finalize_flat_cst(root_id, m_start, m_end) {
                    Ok(f) => {
                        clamp.commit(vm.step_budget, step_budget);
                        f
                    }
                    Err(rt_err) => {
                        clamp.commit(vm.step_budget, step_budget);
                        return (Err(Box::new(runtime_err_to_parse_error(&rt_err, start_rule, input, m_end))), vm.trace);
                    }
                };
                let rem = vm.alloc_budget.saturating_sub(vm.alloc_used);
                match flat.to_span_node(self, rem) {
                    Ok(span_node) => (Ok(span_node), vm.trace),
                    Err(rt_err) => {
                        let mapped = match rt_err {
                            RegexRuntimeError::OutputLimitExceeded(_) => {
                                RegexRuntimeError::OutputLimitExceeded(options.max_alloc_bytes)
                            }
                            other => other,
                        };
                        (Err(Box::new(runtime_err_to_parse_error(&mapped, start_rule, input, m_end))), vm.trace)
                    }
                }
            }
            Ok(_) => {
                let err = vm.build_parse_error(start_rule);
                if TRACE {
                    if let Err(rt_err) = vm.push_trace(TraceEvent {
                        kind: TraceEventKind::Fail, rule: start_rule.to_string(), depth: 0, offset: 0,
                        end: err.offset, detail: err.message.clone(), captures: BTreeMap::new(),
                        steps_used: 0, alloc_bytes: 0,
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
        let mut vm = self.make_vm(input, rule_id, clamp.effective, slice_ctx, options, VmMode::FLAT);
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

    /// Resynchronizing flat-span highlight scanner with optional dense-to-caller
    /// [`RuleId`] remapping for uncompiled `scan_grammar_highlights_prechecked`
    /// and optional transparent-rule bitset filtering.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn scan_highlights_mapped(
        &self, token_rule: RuleId, params: &[String], id_remap: Option<&[Option<RuleId>]>,
        transparent_mask: Option<&[u64]>,
        input: &str, start_offset: usize, end_offset: usize, slice_ctx: SliceContext,
        options: GrammarOptions, step_budget: &mut usize,
    ) -> Result<FlatScanResult, RegexRuntimeError> {
        if input.len() > options.max_bytes { return Err(RegexRuntimeError::InputTooLarge(options.max_bytes)); }
        let root_rule = self.get_rule(token_rule).ok_or_else(|| missing_rule_id(token_rule))?;
        let clamp = BudgetClamp::new(*step_budget, options.max_steps);
        let (pos, limit) = clamp_scan_bounds(input, start_offset, end_offset);

        let mut vm = self.make_vm(input, token_rule, clamp.effective, slice_ctx, options, VmMode::FLAT);
        vm.highlight_id_map = id_remap;
        vm.transparent_mask = transparent_mask;
        if !params.is_empty() {
            if let Err(err) = vm.push_param(Some(Arc::from(params.to_vec().into_boxed_slice()))) {
                return Ok(FlatScanResult { spans: Vec::new(), skipped: Vec::new(), end_offset: pos, truncated_by: Some(err) });
            }
        }
        let direct_proto_dfa = (self.dfa_enabled && params.is_empty() && root_rule.is_direct_proto_rule)
            .then_some(root_rule.proto_dfa_id)
            .flatten();

        let (end_offset, skipped, truncated_by) = match direct_proto_dfa {
            Some(dfa_id)
                if id_remap.is_none()
                    && transparent_mask.is_none()
                    && (self.ltm_dfas[dfa_id as usize].max_call_depth as usize) <= options.max_depth.max(1) =>
            {
                run_scan_highlights_loop::<true>(&mut vm, token_rule, Some(dfa_id), pos, limit)
            }
            other => run_scan_highlights_loop::<false>(&mut vm, token_rule, other, pos, limit),
        };
        clamp.commit(vm.step_budget, step_budget);
        Ok(FlatScanResult { spans: vm.s.span_trail, skipped, end_offset, truncated_by })
    }

    /// Creates a reusable flat-span VM session for line-by-line incremental highlighting.
    pub(super) fn line_highlighter_vm<'a>(
        &'a self, line: &'a str, initial_rule: RuleId, slice_ctx: SliceContext,
        options: GrammarOptions, step_budget: usize, scratch: VmScratch,
    ) -> LineHighlightVm<'a> {
        LineHighlightVm::new_with_scratch(self, line, initial_rule, slice_ctx, options, step_budget, scratch)
    }

    /// Matches a rule anchored at `start_offset` returning a [`SpanNode`].
    pub(super) fn match_rule_at(
        &self, start_rule: &str, input: &str, start_offset: usize,
        slice_ctx: SliceContext, options: GrammarOptions, step_budget: &mut usize,
    ) -> Result<Option<SpanNode>, RegexRuntimeError> {
        if input.len() > options.max_bytes { return Err(RegexRuntimeError::InputTooLarge(options.max_bytes)); }
        if input.len() > u32::MAX as usize { return Err(RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize)); }
        if start_offset > input.len() || !input.is_char_boundary(start_offset) { return Ok(None); }
        let root_id = self.rule_id(start_rule).ok_or_else(|| RegexRuntimeError::MissingRule(start_rule.to_string()))?;
        let root_rule = self.rule(root_id);

        let clamp = BudgetClamp::new(*step_budget, options.max_steps);
        let mut vm = self.make_vm(input, root_id, clamp.effective, slice_ctx, options, VmMode::PLAIN);
        let res = vm.run_sub_region::<false, false, false>(root_rule.entry_pc, start_offset, None);
        clamp.commit(vm.step_budget, step_budget);

        match res? {
            MatchSignal::Matched(end) => {
                let (m_start, m_end) = vm.effective_match_bounds(start_offset, end);
                let flat = vm.finalize_flat_cst(root_id, m_start, m_end);
                clamp.commit(vm.step_budget, step_budget);
                let flat = flat?;
                let rem = vm.alloc_budget.saturating_sub(vm.alloc_used);
                let node = flat.to_span_node(self, rem).map_err(|err| match err {
                    RegexRuntimeError::OutputLimitExceeded(_) => {
                        RegexRuntimeError::OutputLimitExceeded(options.max_alloc_bytes)
                    }
                    other => other,
                })?;
                Ok(Some(node))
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
        if input.len() > u32::MAX as usize { return Err(RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize)); }
        let root_id = self.rule_id(token_rule).ok_or_else(|| RegexRuntimeError::MissingRule(token_rule.to_string()))?;
        let root_rule = self.rule(root_id);
        let clamp = BudgetClamp::new(*step_budget, options.max_steps);
        let (mut pos, limit) = clamp_scan_bounds(input, start_offset, end_offset);
        let (mut nodes, mut skipped, mut truncated_by) = (Vec::new(), Vec::new(), None);
        let mut vm = self.make_vm(input, root_id, clamp.effective, slice_ctx, options, VmMode::PLAIN);

        while pos < limit {
            vm.reset_attempt(root_id, true);
            match vm.run_sub_region::<false, false, false>(root_rule.entry_pc, pos, None) {
                Ok(MatchSignal::Matched(end)) if end > pos => {
                    let (m_start, m_end) = vm.effective_match_bounds(pos, end);
                    let flat = match vm.finalize_flat_cst(root_id, m_start, m_end) {
                        Ok(f) => f,
                        Err(err) => { truncated_by = Some(err); break; }
                    };
                    let rem = vm.alloc_budget.saturating_sub(vm.alloc_used);
                    let (node, retained_bytes) = match flat.to_span_node_with_cost(self, rem) {
                        Ok(pair) => pair,
                        Err(RegexRuntimeError::OutputLimitExceeded(_)) => {
                            truncated_by = Some(RegexRuntimeError::OutputLimitExceeded(options.max_alloc_bytes));
                            break;
                        }
                        Err(err) => { truncated_by = Some(err); break; }
                    };
                    if let Err(err) = vm.charge_alloc(retained_bytes) { truncated_by = Some(err); break; }
                    nodes.push(node);
                    pos = end;
                }
                Ok(_) => match advance_skipped(&mut vm, input, &mut skipped, pos, limit) {
                    Ok(next_pos) => pos = next_pos,
                    Err(err) => { truncated_by = Some(err); break; }
                },
                Err(err) => { truncated_by = Some(err); break; }
            }
        }
        clamp.commit(vm.step_budget, step_budget);
        Ok(PartialScanResult { nodes, skipped, end_offset: pos, truncated_by })
    }

    /// Standalone anchored match helper returning raw spans without allocating strings,
    /// reusing a caller-supplied [`VmScratch`] across repeated calls.
    pub(super) fn match_standalone_spans_at_with_scratch<'m>(
        &'m self, input: &str, offset: usize, step_budget: &mut usize, max_alloc_bytes: usize,
        scratch: &mut VmScratch,
    ) -> Result<Option<StandaloneSpanMatch<'m>>, RegexRuntimeError> {
        if offset > input.len() || !input.is_char_boundary(offset) { return Ok(None); }
        let root_id = RuleId(0);
        let mut vm = Vm::with_scratch(
            self, input, root_id, VmLimits::standalone(*step_budget, max_alloc_bytes), VmMode::PLAIN,
            core::mem::take(scratch),
        );
        vm.alloc_used = vm.s.retained_capacity_bytes().min(vm.alloc_budget);
        let res = vm.run_sub_region::<false, false, false>(self.rule(root_id).entry_pc, offset, None);
        *step_budget = vm.step_budget;
        let out = match res {
            Ok(MatchSignal::Matched(end)) => extract_standalone_spans(self, &mut vm, offset, end).map(Some),
            Ok(_) => Ok(None),
            Err(err) => Err(err),
        };
        *scratch = vm.into_scratch();
        out
    }

    /// Standalone anchored match helper returning raw spans without allocating strings.
    pub(super) fn match_standalone_spans_at<'m>(
        &'m self, input: &str, offset: usize, step_budget: &mut usize, max_alloc_bytes: usize,
    ) -> Result<Option<StandaloneSpanMatch<'m>>, RegexRuntimeError> {
        if offset > input.len() || !input.is_char_boundary(offset) { return Ok(None); }
        let root_id = RuleId(0);
        let mut vm = Vm::new(self, input, root_id, VmLimits::standalone(*step_budget, max_alloc_bytes), VmMode::PLAIN);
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

    /// Standalone forward search helper reusing one VM across candidate offsets,
    /// optionally skipping provably non-matching positions via `first_set`.
    pub(super) fn find_standalone_from(
        &self, input: &str, start_offset: usize, first_set: Option<FirstSet>,
        step_budget: &mut usize, max_alloc_bytes: usize,
    ) -> Result<Option<RegexMatch>, RegexRuntimeError> {
        if start_offset > input.len() || !input.is_char_boundary(start_offset) { return Ok(None); }
        let root_id = RuleId(0);
        let root_rule = self.rule(root_id);
        let mut pos = start_offset;
        if let Some(fs) = first_set {
            match advance_to_first_set_candidate(input, pos, fs, root_rule.flags.ascii, step_budget)? {
                Some(next_pos) => pos = next_pos,
                None => return Ok(None),
            }
        }
        let mut vm = Vm::new(self, input, root_id, VmLimits::standalone(*step_budget, max_alloc_bytes), VmMode::PLAIN);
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
            if let Some(fs) = first_set {
                match advance_to_first_set_candidate(input, pos, fs, root_rule.flags.ascii, &mut vm.step_budget) {
                    Ok(Some(next_pos)) => pos = next_pos,
                    Ok(None) => { *step_budget = vm.step_budget; return Ok(None); }
                    Err(err) => { *step_budget = vm.step_budget; return Err(err); }
                }
            }
        }
    }
}

/// Advances `pos` to the next unit boundary in `input` where `fs` could possibly match,
/// returning `Ok(None)` when no remaining offset can match. Preserves UTF-8 scalar boundaries
/// under `:a` and UAX #29 extended grapheme cluster boundaries in Unicode mode, and charges
/// `step_budget` every 64 skipped bytes.
pub(super) fn advance_to_first_set_candidate(
    input: &str,
    mut pos: usize,
    fs: FirstSet,
    ascii: bool,
    step_budget: &mut usize,
) -> Result<Option<usize>, RegexRuntimeError> {
    if fs.nullable {
        return Ok(Some(pos));
    }
    let bytes = input.as_bytes();
    let len = bytes.len();
    if pos >= len {
        if *step_budget == 0 {
            return Err(RegexRuntimeError::StepBudgetExceeded);
        }
        return Ok(None);
    }
    let mask = fs.ascii_mask;
    let non_ascii = fs.matches_non_ascii;
    let mut skipped_bytes = 0usize;
    while pos < len {
        let b = bytes[pos];
        if b < 0x80 {
            if ((mask >> b) & 1) != 0 {
                if skipped_bytes > 0 {
                    tick_budget(step_budget)?;
                }
                return Ok(Some(pos));
            }
            let next_b = bytes.get(pos + 1).copied();
            let is_cluster_lead =
                next_b.is_some_and(|nb| nb >= 0x80 || (b == b'\r' && nb == b'\n'));
            if is_cluster_lead {
                if non_ascii {
                    if skipped_bytes > 0 {
                        tick_budget(step_budget)?;
                    }
                    return Ok(Some(pos));
                }
                if !ascii {
                    let Some(next) = next_unit_end_budgeted(input, pos, len, false, step_budget)? else {
                        return Ok(None);
                    };
                    skipped_bytes = skipped_bytes.saturating_add(next - pos);
                    pos = next;
                    if skipped_bytes >= 64 {
                        tick_budget_n(step_budget, skipped_bytes / 64)?;
                        skipped_bytes %= 64;
                    }
                    continue;
                }
            }
            pos += 1;
            skipped_bytes += 1;
            if skipped_bytes >= 64 {
                tick_budget_n(step_budget, skipped_bytes / 64)?;
                skipped_bytes %= 64;
            }
        } else {
            if non_ascii {
                if skipped_bytes > 0 {
                    tick_budget(step_budget)?;
                }
                return Ok(Some(pos));
            }
            let Some(next) = next_unit_end_budgeted(input, pos, len, ascii, step_budget)? else {
                return Ok(None);
            };
            skipped_bytes = skipped_bytes.saturating_add(next - pos);
            pos = next;
            if skipped_bytes >= 64 {
                tick_budget_n(step_budget, skipped_bytes / 64)?;
                skipped_bytes %= 64;
            }
        }
    }
    if skipped_bytes > 0 {
        tick_budget(step_budget)?;
    }
    Ok(None)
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
        parse_grammar_spans, scan_grammar_highlights_prechecked, CompiledGrammar,
        DfaFallbackReason, GrammarOptions, HighlightSpan, IncrementalHighlighter, ParseErrorKind,
        RegexFlags, RegexProgram, RegexRuntimeError, RuleId, SliceContext,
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
    fn vm_differential_parity_dfa_vs_nodfa_and_uncompiled_including_traces_and_helpers() {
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
        let cg_nd = cg.without_ltm_dfa();
        let mut cb = 500_000usize;
        let map_bc = compile_grammar_map(&g, &mut cb).unwrap();

        for (input, expect_ok) in [
            ("let x = 42", true),
            ("let foo = fnx ; { abc } ; <div>hello</div>", false),
            ("let foo = fnx;{ abc };<div>hello</div>", true),
            ("let p = [Ab:ab]", true),
            ("let bad = end", false),
            ("{ 123", false),
            ("let = 1", false),
            ("<div>oops</span >", false),
            ("let y = # comment\n 99 ; { fn }", false),
            ("let y = # comment\n 99;{ fn }", true),
        ] {
            let opts = GrammarOptions::default();
            let (mut bu, mut bc, mut bnd, mut bct, mut bndt, mut bt) =
                (500_000usize, 500_000usize, 500_000usize, 500_000usize, 500_000usize, 500_000usize);
            let (unc_res, unc_tr) = parse_grammar_spans(&g, "top", input, opts, &mut bu, true);
            let vm_cg = cg.parse_spans("top", input, opts, &mut bc).map_err(|b| *b);
            let vm_nd = cg_nd.parse_spans("top", input, opts, &mut bnd).map_err(|b| *b);
            let (vm_cgt, vm_cg_tr) = cg.parse_spans_traced("top", input, opts, &mut bct, true);
            let (vm_ndt, vm_nd_tr) = cg_nd.parse_spans_traced("top", input, opts, &mut bndt, true);
            let (vm_tr, vm_trace) = map_bc.parse_spans_traced::<true>("top", input, opts, &mut bt);
            assert_eq!(vm_cg.is_ok(), expect_ok, "unexpected match outcome on `{input}`: {vm_cg:?}");
            assert_eq!(unc_res, vm_cg, "CompiledGrammar(DFA) vs uncompiled mismatch on `{input}`");
            assert_eq!(vm_cg, vm_nd, "CompiledGrammar(DFA) vs no-DFA mismatch on `{input}`");
            assert_eq!(vm_cg, vm_cgt.map_err(|b| *b), "CompiledGrammar traced mismatch on `{input}`");
            assert_eq!(vm_cg, vm_ndt.map_err(|b| *b), "CompiledGrammar(no-DFA) traced mismatch on `{input}`");
            assert_eq!(unc_res, vm_tr.map_err(|b| *b), "map_bc traced mismatch on `{input}`");
            let strip_metrics = |tr: &[crate::regex::TraceEvent]| -> Vec<crate::regex::TraceEvent> {
                tr.iter()
                    .map(|ev| {
                        let mut e = ev.clone();
                        e.steps_used = 0;
                        e.alloc_bytes = 0;
                        e
                    })
                    .collect()
            };
            assert_eq!(unc_tr, vm_trace, "uncompiled vs map_bc trace mismatch on `{input}`");
            assert_eq!(
                strip_metrics(&vm_cg_tr),
                strip_metrics(&vm_nd_tr),
                "DFA vs no-DFA trace semantic mismatch on `{input}`"
            );
            assert_eq!(
                strip_metrics(&vm_cg_tr),
                strip_metrics(&unc_tr),
                "compiled vs uncompiled trace semantic mismatch on `{input}`"
            );

            let (mut b1, mut b2, mut b3, mut b4) = (200_000usize, 200_000usize, 200_000usize, 200_000usize);
            assert_eq!(
                crate::regex::match_grammar_rule_at(&g, "stmt", input, 0, SliceContext::full_document(), opts, &mut b1, false).unwrap(),
                map_bc.match_rule_at("stmt", input, 0, SliceContext::full_document(), opts, &mut b2).unwrap(),
            );
            assert_eq!(
                crate::regex::scan_grammar_spans(&g, "stmt", input, 0, input.len(), SliceContext::full_document(), opts, &mut b3).unwrap(),
                map_bc.scan_spans("stmt", input, 0, input.len(), SliceContext::full_document(), opts, &mut b4).unwrap(),
            );
        }

        for (pat, flags, input, expect_at0, expect_first) in [
            (r#"(\w+) '=' $0"#, RegexFlags::default(), "ab=ab", Some((0, 5)), Some((0, 5))),
            (r#"(\w+) '=' $0"#, icase, "xx Ab=aB yy", None, Some((3, 8))),
            (r#"'(' ~ ')' [ <alnum>+ | ' ' ]*"#, RegexFlags::default(), "pre (hello world) post", None, Some((4, 17))),
            (r#"['ab' | 'a']+ 'b'"#, RegexFlags::default(), "aaab", Some((0, 4)), Some((0, 4))),
            (r#"['a' | 'aa'] & ['a'+]"#, RegexFlags::default(), "aaa", Some((0, 2)), Some((0, 2))),
        ] {
            let prog = RegexProgram::compile(pat, flags).unwrap();
            let mut cb = 100_000usize;
            let bc = compile_single_program(&prog, "<regex>", &mut cb).unwrap();
            let (mut b1, mut b2, mut b3, mut b4) = (100_000usize, 100_000usize, 100_000usize, 100_000usize);
            let m_at = prog.match_at_bounded(input, 0, &mut b1, 2 * 1024 * 1024).unwrap();
            let bc_at = bc.match_standalone_at(input, 0, &mut b2, 2 * 1024 * 1024).unwrap();
            assert_eq!(m_at, bc_at);
            assert_eq!(m_at.map(|m| (m.start, m.end)), expect_at0, "match_at mismatch on `{pat}`");
            let m_ff = prog.find_first_bounded(input, &mut b3, 2 * 1024 * 1024).unwrap();
            let bc_ff = bc.find_standalone_from(input, 0, None, &mut b4, 2 * 1024 * 1024).unwrap();
            assert_eq!(m_ff, bc_ff);
            assert_eq!(m_ff.map(|m| (m.start, m.end)), expect_first, "find_first mismatch on `{pat}`");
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
        let cg_nd = cg.without_ltm_dfa();
        let (mut b1, mut b2, mut b3) = (100_000usize, 100_000usize, 100_000usize);
        let (unc, _) = parse_grammar_spans(&g, "top", "one-two", GrammarOptions::default(), &mut b1, false);
        let vm = cg.parse_spans("top", "one-two", GrammarOptions::default(), &mut b2).map_err(|b| *b);
        let vm_nd = cg_nd.parse_spans("top", "one-two", GrammarOptions::default(), &mut b3).map_err(|b| *b);
        assert_eq!(unc, vm);
        assert_eq!(vm, vm_nd);
        let node = vm.expect("shared Arc proto rules must parse `one-two`");
        assert_eq!((node.start, node.end), (0, 7));
        assert_eq!(node.children.len(), 2);
        assert_eq!(node.children[0].children[0].rule, "a:sym<one>");
        assert_eq!(node.children[1].children[0].rule, "b:sym<two>");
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

    #[test]
    fn ltm_dfa_bench_highlight_compiles_all_17_variants_with_16_pure_terminals() {
        use super::ltm_dfa::{MAX_DFA_BYTES, MAX_DFA_STATES};
        use crate::regex::TransitionTarget;

        let toka = RegexFlags { ratchet: true, ascii: true, ..RegexFlags::default() };
        let mut g = make_grammar(&[
            ("esc", r#"'\\' ."#, toka),
            ("ident-inner", r#"<alpha + [_]> <alnum + [_]>*"#, toka),
            ("interp", r#"'${' <ident-inner> '}'"#, toka),
            ("tok", r#"<*>"#, toka),
            ("tok:sym<lcomm>", r#"'//' \N*"#, toka),
            ("tok:sym<bopen>", r#"'/*'"#, toka),
            ("tok:sym<str>", r#"'"' [ <esc> | <interp> | <-["\\\n]> ]*? '"'"#, toka),
            ("tok:sym<hex>", r#"'0x' <xdigit>+"#, toka),
            ("tok:sym<num>", r#"<digit>+ [ '.' <digit>+ ]?"#, toka),
            ("tok:sym<ident>", r#"<alpha + [_]> <alnum + [_]>*"#, toka),
            ("tok:sym<op>", r#"'->' | '==' | '!=' | '<=' | '>=' | <[=+*/<>-]>"#, toka),
            ("tok:sym<punct>", r#"<[(){}\[\],;:]>"#, toka),
            ("tok:sym<ws>", r#"<space>+"#, toka),
            ("bclose", r#"'*/'"#, toka),
            ("bbody", r#"[ <!before '*/'> \N ]+"#, toka),
            ("in-comment", r#"<bclose> | <bbody>"#, toka),
        ]);
        for kw in ["fn", "let", "if", "else", "match", "return", "true", "false"] {
            g.insert(
                format!("tok:sym<{kw}>"),
                Arc::new(RegexProgram::compile_with_sym("<sym> >>", toka, Some(kw)).unwrap()),
            );
        }

        let cg = Arc::new(CompiledGrammar::compile(g.clone()).unwrap());
        let cg_nd = Arc::new(cg.without_ltm_dfa());
        let tok_id = cg.rule_id("tok").unwrap();
        let tok_meta = cg.bytecode.rule(tok_id);
        let dfa_id = tok_meta.proto_dfa_id.expect("Bench-Highlight tok must compile into an LTM-DFA");
        assert!(tok_meta.is_direct_proto_rule);
        let dfa = &cg.bytecode.ltm_dfas[dfa_id as usize];
        assert_eq!(dfa.num_branches, 17);
        assert!(dfa.all_ascii_mode);
        assert!(dfa.state_accepts.len() <= MAX_DFA_STATES);
        assert!(dfa.heap_bytes() <= MAX_DFA_BYTES);
        assert!(dfa.num_classes <= 64, "expected compressed byte classes, got {}", dfa.num_classes);
        let pure_count = dfa.branch_meta.iter().filter(|m| m.is_pure_flat()).count();
        assert_eq!(pure_count, 16, "expected 16 pure-terminal candidates in Bench-Highlight");
        let fallible_count = dfa.branch_meta.iter().filter(|m| !m.is_infallible()).count();
        assert_eq!(fallible_count, 1, "only tok:sym<str> should have a procedural tail");
        assert_eq!(
            cg.bytecode.ltm_dfas.len(),
            3,
            "expected 3 LTM-DFAs in Bench-Highlight (tok proto, op alt, str body alt)"
        );
        let esc_id = cg.rule_id("esc").unwrap();
        let str_body_dfa = cg
            .bytecode
            .ltm_dfas
            .iter()
            .find(|d| d.branch_meta.iter().any(|m| m.single_rule_span() == Some(esc_id)))
            .expect("str body AltLongest DFA must mark <esc> as SingleRuleSpan");
        assert_ne!(str_body_dfa.pure_single_byte_mask & (1u128 << b'a'), 0);
        assert_eq!(str_body_dfa.pure_single_byte_mask & (1u128 << b'"'), 0);
        assert_eq!(str_body_dfa.pure_single_byte_mask & (1u128 << b'\\'), 0);
        assert_eq!(str_body_dfa.pure_single_byte_mask & (1u128 << b'$'), 0);

        let mut rule_ids = BTreeMap::new();
        for i in 0..cg.rule_count() {
            let rid = RuleId(i as u32);
            rule_ids.insert(cg.rule_name(rid).unwrap().to_string(), rid);
        }
        let sample = "fn step_0(x) -> let msg = \"val=${x}\\n ${ab} ${a!} ${ab!} ${}\" + 0x10 + 123.45 + 123. + 0x + fn_id // café 日本語\nreturn true != false == <= >= /* ok */ \"unterminated";
        let opts = GrammarOptions::default();
        let (mut b_dfa, mut b_nd, mut b_unc) = (5_000_000usize, 5_000_000usize, 5_000_000usize);
        let r_dfa = cg.scan_highlights(tok_id, sample, 0, sample.len(), SliceContext::full_document(), opts, &mut b_dfa).unwrap();
        let r_nd = cg_nd.scan_highlights(tok_id, sample, 0, sample.len(), SliceContext::full_document(), opts, &mut b_nd).unwrap();
        let r_unc = scan_grammar_highlights_prechecked(&g, &rule_ids, "tok", sample, 0, sample.len(), SliceContext::full_document(), opts, &mut b_unc).unwrap();
        assert_eq!(r_dfa, r_nd, "DFA vs no-DFA scan_highlights mismatch on Bench-Highlight");
        assert_eq!(r_dfa, r_unc, "DFA vs uncompiled scan_highlights mismatch on Bench-Highlight");
        assert!(!r_dfa.spans.is_empty());
        let steps_dfa = 5_000_000 - b_dfa;
        let steps_nd = 5_000_000 - b_nd;
        assert!(steps_dfa < steps_nd, "expected LTM-DFA steps ({steps_dfa}) < bytecode LTM prober steps ({steps_nd})");

        let in_comment_id = cg.rule_id("in-comment").unwrap();
        let bopen_id = cg.rule_id("tok:sym<bopen>").unwrap();
        let bclose_id = cg.rule_id("bclose").unwrap();
        let lines = [
            "fn step_0(x) -> let msg = \"val=${x}\\n\" + 0xBEEF /* open",
            "  still in block comment */ return 42.5 // trailing",
        ];
        let mut hl_dfa = IncrementalHighlighter::new(Arc::clone(&cg), tok_id, opts)
            .with_transition(bopen_id, TransitionTarget::Push { target_rule: in_comment_id, params: Vec::new() })
            .with_transition(bclose_id, TransitionTarget::Pop);
        let mut hl_nd = IncrementalHighlighter::new(Arc::clone(&cg_nd), tok_id, opts)
            .with_transition(bopen_id, TransitionTarget::Push { target_rule: in_comment_id, params: Vec::new() })
            .with_transition(bclose_id, TransitionTarget::Pop);
        let (mut bh1, mut bh2) = (2_000_000usize, 2_000_000usize);
        let vp1 = hl_dfa.highlight_viewport(lines.len(), 0, lines.len(), |i| lines[i], &mut bh1).unwrap();
        let vp2 = hl_nd.highlight_viewport(lines.len(), 0, lines.len(), |i| lines[i], &mut bh2).unwrap();
        assert_eq!(vp1.lines, vp2.lines, "IncrementalHighlighter DFA vs no-DFA mismatch");
    }

    #[test]
    fn ltm_dfa_s05_tie_breaking_anchors_slice_context_and_fixed_quant_lit_prefix() {
        let toka = RegexFlags { ratchet: true, ascii: true, ..RegexFlags::default() };
        let g = make_grammar(&[
            // Fixed-count literal quant `'a' ** 3` keeps still_lit=true (lit_prefix=3),
            // beating variable-count `'a' ** 1..3` (lit_prefix=0) on "aaa".
            ("quant_tie", r#"<*>"#, toka),
            ("quant_tie:sym<var>", r#"'a' ** 1..3"#, toka),
            ("quant_tie:sym<fix>", r#"'a' ** 3"#, toka),
            // Trailing anchors + nested `|` + Goal procedural barrier + non-ratchet backtracking.
            ("anc", r#"<*>"#, toka),
            ("anc:sym<kw>", r#"'if' >>"#, toka),
            ("anc:sym<eol>", r#"'end' $$"#, toka),
            ("anc:sym<eos>", r#"'eof' $"#, toka),
            ("anc:sym<wb>", r#"'x' \b"#, toka),
            ("anc:sym<nwb>", r#"'x' \B"#, toka),
            ("anc:sym<op>", r#"'->' | '==' | <[=-]>"#, toka),
            ("anc:sym<goal>", r#"'(' ~ ')' <alnum>+"#, toka),
            ("anc:sym<id>", r#"<alpha>+"#, toka),
            // Non-ratchet alternation with pure-terminal branches must still backtrack into branch 1.
            ("bt", r#"[ 'ab' | 'a' ] 'b'"#, RegexFlags { ascii: true, ..RegexFlags::default() }),
        ]);
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        assert!(cg.bytecode.rule(cg.rule_id("quant_tie").unwrap()).proto_dfa_id.is_some());
        assert!(cg.bytecode.rule(cg.rule_id("anc").unwrap()).proto_dfa_id.is_some());
        assert!(cg.bytecode.alt_tables.iter().any(|t| t.dfa_id.is_some()));

        let opts = GrammarOptions::default();
        for (rule, hay) in [
            ("quant_tie", "aaa"),
            ("quant_tie", "aa"),
            ("anc", "if"),
            ("anc", "ifx"),
            ("anc", "end\n"),
            ("anc", "endx"),
            ("anc", "eof"),
            ("anc", "x "),
            ("anc", "xy"),
            ("anc", "->"),
            ("anc", "(abc)"),
            ("anc", "(abc"),
            ("bt", "ab"),
        ] {
            let (mut b1, mut b2, mut b3) = (200_000usize, 200_000usize, 200_000usize);
            let r1 = cg.parse_spans(rule, hay, opts, &mut b1).map_err(|e| *e);
            let r2 = cg_nd.parse_spans(rule, hay, opts, &mut b2).map_err(|e| *e);
            let (r3, _) = parse_grammar_spans(&g, rule, hay, opts, &mut b3, false);
            assert_eq!(r1, r2, "DFA vs no-DFA mismatch on `{rule}` / `{hay}`");
            assert_eq!(r1, r3, "DFA vs uncompiled mismatch on `{rule}` / `{hay}`");
        }
        // Verify fixed-count literal quant won over variable-count on "aaa".
        let mut bq = 50_000usize;
        let qn = cg.parse_spans("quant_tie", "aaa", opts, &mut bq).unwrap();
        assert_eq!(qn.children[0].rule, "quant_tie:sym<fix>");

        // Verify partial-window SliceContext parity for `>>`, `$$`, `$`, `\b`, `\B`.
        let anc_id = cg.rule_id("anc").unwrap();
        for sctx in [
            SliceContext::subslice(5, false, false, Some('a'), Some('z')),
            SliceContext::subslice(5, false, false, Some(' '), Some('\n')),
            SliceContext::subslice(5, false, true, Some(' '), None),
        ] {
            for slice in ["if", "end", "eof", "x"] {
                let (mut b1, mut b2) = (100_000usize, 100_000usize);
                let s1 = cg.scan_highlights(anc_id, slice, 0, slice.len(), sctx, opts, &mut b1).unwrap();
                let s2 = cg_nd.scan_highlights(anc_id, slice, 0, slice.len(), sctx, opts, &mut b2).unwrap();
                assert_eq!(s1, s2, "SliceContext mismatch on `{slice}` with {sctx:?}");
            }
        }
    }

    #[test]
    fn ltm_dfa_unicode_17_fallback_parity_nfc_casefolding_and_crlf() {
        let uni = RegexFlags { ratchet: true, ascii: false, ..RegexFlags::default() };
        let uni_ic = RegexFlags { ignore_case: true, ..uni };
        let g = make_grammar(&[
            ("tok", r#"<*>"#, uni),
            ("tok:sym<kw>", r#"'fn' >>"#, uni),
            ("tok:sym<ss>", r#"'ss'"#, uni_ic),
            ("tok:sym<ffi>", r#"'ffi'"#, uni_ic),
            ("tok:sym<k>", r#"'K'"#, uni),
            ("tok:sym<semi>", r#"';'"#, uni),
            ("tok:sym<neg>", r#"<-['a']>+"#, uni),
            ("tok:sym<a_lit>", r#"'a'"#, uni),
            ("tok:sym<dot>", r#"."#, uni),
        ]);
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        let tok_id = cg.rule_id("tok").unwrap();
        let dfa_id = cg.bytecode.rule(tok_id).proto_dfa_id.expect("Unicode ASCII-fast-path proto DFA");
        assert!(!cg.bytecode.ltm_dfas[dfa_id as usize].all_ascii_mode);

        let mut rule_ids = BTreeMap::new();
        for i in 0..cg.rule_count() {
            let rid = RuleId(i as u32);
            rule_ids.insert(cg.rule_name(rid).unwrap().to_string(), rid);
        }
        let opts = GrammarOptions::default();
        for hay in [
            "a\u{0301} fn fn\u{00E9} \u{00DF} \u{FB03} \u{212A} \u{037E} a\r\nb",
            "\r\n",
            "e\u{0301}a",
            "fn",
        ] {
            let (mut b1, mut b2, mut b3) = (200_000usize, 200_000usize, 200_000usize);
            let r1 = cg.scan_highlights(tok_id, hay, 0, hay.len(), SliceContext::full_document(), opts, &mut b1).unwrap();
            let r2 = cg_nd.scan_highlights(tok_id, hay, 0, hay.len(), SliceContext::full_document(), opts, &mut b2).unwrap();
            let r3 = scan_grammar_highlights_prechecked(&g, &rule_ids, "tok", hay, 0, hay.len(), SliceContext::full_document(), opts, &mut b3).unwrap();
            assert_eq!(r1, r2, "Unicode DFA vs no-DFA mismatch on `{hay:?}`");
            assert_eq!(r1, r3, "Unicode DFA vs uncompiled mismatch on `{hay:?}`");

            // Also test non-ASCII SliceContext neighbor boundary.
            let sctx = SliceContext::subslice(2, false, false, Some('\u{00E9}'), Some('\u{00E9}'));
            let (mut s1b, mut s2b) = (200_000usize, 200_000usize);
            let s1 = cg.scan_highlights(tok_id, hay, 0, hay.len(), sctx, opts, &mut s1b).unwrap();
            let s2 = cg_nd.scan_highlights(tok_id, hay, 0, hay.len(), sctx, opts, &mut s2b).unwrap();
            assert_eq!(s1, s2, "Unicode SliceContext DFA vs no-DFA mismatch on `{hay:?}`");
        }
    }

    #[test]
    fn ltm_dfa_state_and_byte_caps_fail_closed_cleanly() {
        // Classic 2^13 = 8,192-state NFA-to-DFA blowup exceeds MAX_DFA_STATES = 2,048.
        // Must fail closed cleanly (dfa_id == None) without failing compile or OOMing.
        let greedy_a = RegexFlags { ascii: true, ..RegexFlags::default() };
        let g = make_grammar(&[
            ("top", r#"<[01]>* '1' <[01]> ** 12 | 'x'"#, greedy_a),
        ]);
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        assert!(cg.bytecode.alt_tables.iter().all(|t| t.dfa_id.is_none()), "blowup NFA must fail closed to bytecode VM");
        assert!(cg.bytecode.ltm_dfas.is_empty());

        let opts = GrammarOptions::default();
        for (hay, expect_ok) in [("00001000000000000", true), ("0000000000000", false), ("x", true)] {
            let (mut b1, mut b2, mut b3) = (200_000usize, 200_000usize, 200_000usize);
            let r1 = cg.parse_spans("top", hay, opts, &mut b1).map_err(|e| *e);
            let r2 = cg_nd.parse_spans("top", hay, opts, &mut b2).map_err(|e| *e);
            let (r3, _) = parse_grammar_spans(&g, "top", hay, opts, &mut b3, false);
            assert_eq!(r1.is_ok(), expect_ok);
            assert_eq!(r1, r2);
            assert_eq!(r1, r3);
        }

        // Tight compile alloc_budget: bytecode fits, DFA skips cleanly instead of OOMing.
        let toka = RegexFlags { ratchet: true, ascii: true, ..RegexFlags::default() };
        let g2 = make_grammar(&[
            ("tok", "<*>", toka),
            ("tok:sym<alpha>", "'alpha' >>", toka),
            ("tok:sym<beta>", "'beta' >>", toka),
            ("tok:sym<gamma>", "'gamma' >>", toka),
            ("tok:sym<id>", "<alpha>+", toka),
        ]);
        let full = CompiledGrammar::compile(g2.clone()).unwrap();
        assert!(!full.bytecode.ltm_dfas.is_empty());
        let dfa_bytes = full.bytecode.ltm_dfas.iter().map(|d| d.heap_bytes()).sum::<usize>();
        let tight_cap = full.compiled_bytes().saturating_sub(dfa_bytes / 2);
        let mut cb = 500_000usize;
        if let Ok(bounded) = CompiledGrammar::compile_budgeted_bounded(g2, &mut cb, tight_cap) {
            assert!(bounded.compiled_bytes() <= tight_cap + core::mem::size_of::<CompiledGrammar>());
            let mut bp = 100_000usize;
            assert!(bounded.parse_spans("tok", "alpha", opts, &mut bp).is_ok());
        }
    }

    #[test]
    fn ltm_dfa_trace_mode_bypasses_dfa_with_identical_trace_events() {
        let toka = RegexFlags { ratchet: true, ascii: true, ..RegexFlags::default() };
        let g = make_grammar(&[
            ("tok", "<*>", toka),
            ("tok:sym<fn>", "'fn' >>", toka),
            ("tok:sym<op>", "'->' | '==' | <[=-]>", toka),
            ("tok:sym<id>", "<alpha>+", toka),
            ("top", "<tok> [ ' ' <tok> ]*", toka),
        ]);
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        assert!(cg.bytecode.rule(cg.rule_id("tok").unwrap()).proto_dfa_id.is_some());
        assert!(cg.bytecode.alt_tables.iter().any(|t| t.dfa_id.is_some()));

        let opts = GrammarOptions::default();
        for hay in ["fn -> foo", "fn == =", "fn ???"] {
            let (mut b1, mut b2, mut b3) = (200_000usize, 200_000usize, 200_000usize);
            let (r1, tr1) = cg.parse_spans_traced("top", hay, opts, &mut b1, true);
            let (r2, tr2) = cg_nd.parse_spans_traced("top", hay, opts, &mut b2, true);
            let (r3, tr3) = parse_grammar_spans(&g, "top", hay, opts, &mut b3, true);
            let r1 = r1.map_err(|e| *e);
            assert_eq!(r1, r2.map_err(|e| *e));
            assert_eq!(r1, r3);
            assert_eq!(tr1, tr2, "TRACE mode must bypass LTM-DFA with bit-for-bit identical TraceEvents");
            assert_eq!(tr1, tr3, "TRACE mode must match uncompiled VM TraceEvents");
        }
    }

    #[test]
    fn ltm_dfa_phase2b_security_budgets_halt_cleanly_on_adversarial_shapes() {
        let toka = RegexFlags { ratchet: true, ascii: true, ..RegexFlags::default() };
        let opts = GrammarOptions::default();

        // 1. High-branch AltLongest (140 branches): exercises [MEM-1], [MEM-2], [MEM-3].
        let mut alt_parts = Vec::with_capacity(140);
        for i in 0..140u32 {
            alt_parts.push(alloc::format!("'k{i:03}' <digit>+"));
        }
        let high_branch_pat = alt_parts.join(" | ");
        let g_alt = make_grammar(&[("top", &high_branch_pat, toka)]);
        let full_alt = CompiledGrammar::compile(g_alt.clone()).unwrap();
        assert!(full_alt.bytecode.alt_tables.iter().any(|t| t.dfa_id.is_some()));
        let alt_nd = full_alt.without_ltm_dfa();
        for hay in ["k00042", "k13999", "zzz"] {
            let (mut b1, mut b2) = (200_000, 200_000);
            assert_eq!(
                full_alt.parse_spans("top", hay, opts, &mut b1).map_err(|e| *e),
                alt_nd.parse_spans("top", hay, opts, &mut b2).map_err(|e| *e),
            );
        }
        for cap in [128usize, 2_048, 16_384, full_alt.compiled_bytes() / 2] {
            let mut sb = 500_000usize;
            match CompiledGrammar::compile_budgeted_bounded(g_alt.clone(), &mut sb, cap) {
                Ok(cg) => {
                    assert!(cg.compiled_bytes() <= cap + core::mem::size_of::<CompiledGrammar>());
                    let mut bp = 100_000usize;
                    assert!(cg.parse_spans("top", "k0771", opts, &mut bp).is_ok());
                }
                Err(RegexRuntimeError::OutputLimitExceeded(limit)) => assert_eq!(limit, cap),
                Err(other) => panic!("unexpected error under tight alloc cap {cap}: {other:?}"),
            }
        }
        let mut tight_steps = 40usize;
        assert!(matches!(
            CompiledGrammar::compile_budgeted_bounded(g_alt, &mut tight_steps, 4 * 1024 * 1024),
            Err(RegexRuntimeError::StepBudgetExceeded)
        ));

        // 2. Long Seq (260 items) inside AltLongest: exercises [DOS-3] O(L) backward TailInfo pass.
        let mut seq_parts = Vec::with_capacity(260);
        for i in 0..260u32 {
            seq_parts.push(if i % 2 == 0 { "'a'" } else { "'b'" });
        }
        let long_seq_pat = alloc::format!("{} | 'z'", seq_parts.join(" "));
        let g_seq = make_grammar(&[("top", &long_seq_pat, toka)]);
        let full_seq = CompiledGrammar::compile(g_seq.clone()).unwrap();
        let seq_nd = full_seq.without_ltm_dfa();
        let ab_hay: String = (0..130).map(|_| "ab").collect();
        for hay in [ab_hay.as_str(), "z", "abx"] {
            let (mut b1, mut b2) = (200_000, 200_000);
            assert_eq!(
                full_seq.parse_spans("top", hay, opts, &mut b1).map_err(|e| *e),
                seq_nd.parse_spans("top", hay, opts, &mut b2).map_err(|e| *e),
            );
        }
        let mut seq_steps = 30usize;
        assert!(matches!(
            CompiledGrammar::compile_budgeted_bounded(g_seq.clone(), &mut seq_steps, 4 * 1024 * 1024),
            Err(RegexRuntimeError::StepBudgetExceeded)
        ));
        let mut seq_sb = 500_000usize;
        let seq_cap = full_seq.compiled_bytes() / 3;
        match CompiledGrammar::compile_budgeted_bounded(g_seq, &mut seq_sb, seq_cap) {
            Ok(cg) => assert!(cg.compiled_bytes() <= seq_cap + core::mem::size_of::<CompiledGrammar>()),
            Err(RegexRuntimeError::OutputLimitExceeded(limit)) => assert_eq!(limit, seq_cap),
            Err(other) => panic!("unexpected error on long Seq alloc cap: {other:?}"),
        }

        // 3. High-class DFA (94 distinct printable ASCII single-byte branches + Unicode fallback):
        // exercises [DOS-1] build_byte_classes metering and [DOS-2] subset_construct metering.
        let mut cls_branches = Vec::with_capacity(94);
        for b in 33u8..=126u8 {
            let ch = b as char;
            if ch == '\'' || ch == '\\' {
                cls_branches.push(alloc::format!("'\\{ch}' <alnum>*"));
            } else {
                cls_branches.push(alloc::format!("'{ch}' <alnum>*"));
            }
        }
        let uni_tok = RegexFlags { ratchet: true, ascii: false, ..RegexFlags::default() };
        let high_cls_pat = cls_branches.join(" | ");
        let g_cls = make_grammar(&[("top", &high_cls_pat, uni_tok)]);
        let full_cls = CompiledGrammar::compile(g_cls.clone()).unwrap();
        let dfa_id = full_cls.bytecode.alt_tables.iter().find_map(|t| t.dfa_id).expect("high-class DFA");
        assert!(full_cls.bytecode.ltm_dfas[dfa_id as usize].num_classes >= 90);
        let cls_nd = full_cls.without_ltm_dfa();
        for hay in ["~abc", "@123", "'x", "\\y"] {
            let (mut b1, mut b2) = (200_000, 200_000);
            assert_eq!(
                full_cls.parse_spans("top", hay, opts, &mut b1).map_err(|e| *e),
                cls_nd.parse_spans("top", hay, opts, &mut b2).map_err(|e| *e),
            );
        }
        let mut cls_steps = 80usize;
        assert!(matches!(
            CompiledGrammar::compile_budgeted_bounded(g_cls.clone(), &mut cls_steps, 4 * 1024 * 1024),
            Err(RegexRuntimeError::StepBudgetExceeded)
        ));
        let mut cls_sb = 500_000usize;
        let cls_cap = full_cls.compiled_bytes() / 2;
        match CompiledGrammar::compile_budgeted_bounded(g_cls, &mut cls_sb, cls_cap) {
            Ok(cg) => assert!(cg.compiled_bytes() <= cls_cap + core::mem::size_of::<CompiledGrammar>()),
            Err(RegexRuntimeError::OutputLimitExceeded(limit)) => assert_eq!(limit, cls_cap),
            Err(other) => panic!("unexpected error on high-class alloc cap: {other:?}"),
        }

        // 4. [MEM-4] Runtime DfaScratch::prepare budget check on multi-branch fallible AltLongest.
        let greedy_a = RegexFlags { ascii: true, ..RegexFlags::default() };
        let g_multi = make_grammar(&[
            ("top", r#"[ 'ab' 'c' | 'a' 'b' 'd' | 'ab' 'e' ]"#, greedy_a),
        ]);
        let cg_multi = CompiledGrammar::compile(g_multi).unwrap();
        assert!(cg_multi.bytecode.alt_tables.iter().any(|t| t.dfa_id.is_some()));
        let tight_opts = GrammarOptions { max_alloc_bytes: 32, ..GrammarOptions::default() };
        let mut rb = 50_000usize;
        let res = cg_multi.parse_spans("top", "abd", tight_opts, &mut rb);
        assert!(match res {
            Ok(_) => true,
            Err(e) => e.kind == crate::regex::types::ParseErrorKind::OutputLimit,
        });
    }

    #[test]
    fn ltm_dfa_phase2b_lazy_prefix_ratchet_loop_and_single_rule_span_parity() {
        let toka = RegexFlags { ratchet: true, ascii: true, ..RegexFlags::default() };
        let greedya = RegexFlags { ascii: true, ..RegexFlags::default() };
        let g = make_grammar(&[
            // String with lazy DFA-backed AltLongest body, escape subrule, and fallible interp subrule.
            ("esc", r#"'\\' ."#, toka),
            ("interp", r#"'${' <alnum>+ '}'"#, toka),
            ("str", r#"'"' [ <esc> | <interp> | <-["\\\n]> ]*? '"'"#, toka),
            ("tok", r#"<*>"#, toka),
            ("tok:sym<str>", r#"<str>"#, toka),
            ("tok:sym<ws>", r#"[ \s | '#' \N* \n? ]+"#, toka),
            ("tok:sym<id>", r#"<alpha>+"#, toka),
            ("tok:sym<other>", r#"."#, toka),
            // Standalone ratchet DFA loop (Nix-Tokens::ws shape) + bounded ratchet + non-pure single-rule-span ratchet.
            ("ws", r#"[ \s | '#' \N* \n? ]*"#, toka),
            ("bounded_r", r#"[ 'aa' | 'b' ]**2..4:"#, toka),
            ("sub_a", r#"'a'+"#, toka),
            ("ratchet_sub", r#"[ <sub_a> | 'b' ]*"#, toka),
            // Lazy DFA prefix inside ConjExact and SubVmBarrier (Op::Return can reject and backtrack).
            ("conj_lazy", r#"[ [ 'a' | 'b' ]*? 'a' ] & 'aa'"#, greedya),
            ("conj_lazy2", r#"[ [ 'a' | 'b' ]*? 'a' ] & 'aba'"#, greedya),
            ("la_lazy", r#"<?before [ 'a' | 'b' ]*? 'a' 'b'> <alpha>+"#, greedya),
            // Multi-candidate fallible proto dispatch vs infallible single-tail proto dispatch.
            ("pfall", r#"<*>"#, toka),
            ("pfall:sym<long>", r#"'foo' [ 'bar' | 'baz' ]*? 'z'"#, toka),
            ("pfall:sym<short>", r#"'foo'"#, toka),
        ]);
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        let opts = GrammarOptions::default();

        // Confirm DFAs compiled and BranchMeta flags were set on the expected sites.
        let ratchet_sub_tbl = cg.bytecode.alt_tables.iter().find(|t| {
            t.dfa_id.is_some_and(|id| {
                cg.bytecode.ltm_dfas[id as usize]
                    .branch_meta
                    .iter()
                    .any(|m| m.single_rule_span() == cg.rule_id("sub_a"))
            })
        });
        assert!(ratchet_sub_tbl.is_some(), "expected BRANCH_SINGLE_RULE_SPAN for <sub_a>");

        let mut rule_ids = BTreeMap::new();
        for i in 0..cg.rule_count() {
            let rid = RuleId(i as u32);
            rule_ids.insert(cg.rule_name(rid).unwrap().to_string(), rid);
        }

        // 1. CST parse_spans parity across all rules and edge cases.
        let parse_cases: &[(&str, &str)] = &[
            ("str", "\"hello\\nworld\""),
            ("str", "\"a${x1}b\\\"c\""),
            ("str", "\"${ab?}\""),
            ("str", "\"unterminated\\n\\t"),
            ("ws", "   # first comment\n\t# second at eof"),
            ("ws", ""),
            ("ws", "abc"),
            ("bounded_r", "aab"),
            ("bounded_r", "aa"),
            ("bounded_r", "aabaabaa"),
            ("ratchet_sub", "aaabaa"),
            ("ratchet_sub", "bbb"),
            ("conj_lazy", "aa"),
            ("conj_lazy", "ab"),
            ("conj_lazy2", "aba"),
            ("la_lazy", "aab"),
            ("la_lazy", "aaa"),
            ("pfall", "foobarz"),
            ("pfall", "foobarx"),
            ("pfall", "foo"),
        ];
        for &(rule, hay) in parse_cases {
            let (mut b1, mut b2, mut b3) = (200_000, 200_000, 200_000);
            let r1 = cg.parse_spans(rule, hay, opts, &mut b1).map_err(|e| *e);
            let r2 = cg_nd.parse_spans(rule, hay, opts, &mut b2).map_err(|e| *e);
            let (r3, _) = parse_grammar_spans(&g, rule, hay, opts, &mut b3, false);
            assert_eq!(r1, r2, "CST DFA vs no-DFA mismatch on `{rule}` / `{hay}`");
            assert_eq!(r1, r3, "CST DFA vs uncompiled mismatch on `{rule}` / `{hay}`");
        }

        // 2. FLAT scan_highlights parity across strings, unterminated escapes, comments, and proto dispatch.
        let scan_cases: &[(&str, &str)] = &[
            ("tok", "\"ok\\n${v1}\" \"${ab?}\" \"bad\\n\\t\nfoo # cmt\nbar"),
            ("ws", "  # c1\n  # c2"),
            ("ratchet_sub", "aaabaa b"),
            ("pfall", "foobarz foobarx foo"),
        ];
        for &(rule, hay) in scan_cases {
            let rid = cg.rule_id(rule).unwrap();
            let (mut b1, mut b2, mut b3) = (300_000, 300_000, 300_000);
            let s1 = cg.scan_highlights(rid, hay, 0, hay.len(), SliceContext::full_document(), opts, &mut b1).unwrap();
            let s2 = cg_nd.scan_highlights(rid, hay, 0, hay.len(), SliceContext::full_document(), opts, &mut b2).unwrap();
            let s3 = scan_grammar_highlights_prechecked(&g, &rule_ids, rule, hay, 0, hay.len(), SliceContext::full_document(), opts, &mut b3).unwrap();
            assert_eq!(s1, s2, "FLAT DFA vs no-DFA mismatch on `{rule}` / `{hay}`");
            assert_eq!(s1, s3, "FLAT DFA vs uncompiled mismatch on `{rule}` / `{hay}`");
        }
    }

    #[test]
    fn wave12c_barrier_compositional_unicode_crlf_ws_ident_sep_dfa_and_cache() {
        use super::ltm_dfa::{run_ltm_dfa_winner, DfaInput, DfaWinner};

        let uni = RegexFlags { ratchet: true, ascii: false, ..RegexFlags::default() };
        let rule_u = RegexFlags { ratchet: true, sigspace: true, ascii: false, ..RegexFlags::default() };
        let rule_a = RegexFlags { ratchet: true, sigspace: true, ascii: true, ..RegexFlags::default() };
        let toka = RegexFlags { ratchet: true, ascii: true, ..RegexFlags::default() };

        // Mixed proto grammar containing cuts, goals, lazy quantifiers, disjoint `||`,
        // lookaheads, recursive subrule, custom `<ws>`, non-tail `<ident>`, `%`/`%%`,
        // non-combining Unicode literals, bounded Unicode class, and `\r\n` vs `\r`.
        let g = make_grammar(&[
            ("ws", r#"\s+"#, toka),
            ("leaf", r#"<alpha>+"#, toka),
            ("rec", r#"'(' <rec> ')' | '0'"#, toka),
            ("stmt", r#"<*>"#, uni),
            ("stmt:sym<let>", r#"'let' :: <leaf> '=' '1'"#, rule_a),
            ("stmt:sym<fn>", r#"'fn' ::: <leaf> '(' ')'"#, rule_a),
            ("stmt:sym<blk>", r#"'{' ~ '}' <leaf>"#, rule_u),
            ("stmt:sym<lazy>", r#"'/*' .*? '*/'"#, uni),
            ("stmt:sym<ord>", r#"'#' [ 'a' || 'b' ]"#, toka),
            ("stmt:sym<la>", r#"'@' <?before <leaf>> <leaf>"#, toka),
            ("stmt:sym<rec>", r#"<rec>"#, toka),
            ("stmt:sym<call>", r#"<ident> '(' ')'"#, toka),
            ("stmt:sym<csv>", r#"<digit>+ % ',' ';'"#, toka),
            ("stmt:sym<csv2>", r#"<digit>+ %% ':' ';'"#, toka),
            ("stmt:sym<cafe>", r#"'café'"#, uni),
            ("stmt:sym<arrow>", r#"'→'"#, uni),
            ("stmt:sym<jp>", r#"'日本語'"#, uni),
            ("stmt:sym<latin>", r#"<[\x[00C0]..\x[00FF]]>+"#, uni),
            ("stmt:sym<crlf>", r#"'\r\n'"#, uni),
            ("stmt:sym<cr>", r#"'\r'"#, uni),
            // Second site reusing `<leaf>` and `<ws>` to exercise `DfaCompileCache`.
            ("alt2", r#"'let' <ws> <leaf> | 'var' <ws> <leaf> | <ident> ':'"#, toka),
        ]);
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        let stmt_id = cg.rule_id("stmt").unwrap();
        let dfa_id = cg.bytecode.rule(stmt_id).proto_dfa_id.expect("barrier-compositional Unicode proto DFA must compile");
        let dfa = &cg.bytecode.ltm_dfas[dfa_id as usize];
        assert!(!dfa.all_ascii_mode);
        assert!(!dfa.has_unicode_icase);

        // Verify DFA stays on fast path (no VM fallback) for declarative, barrier,
        // non-combining Unicode, CRLF, standalone CR, non-tail ident, and `%`/`%%` inputs.
        for fast_input in [
            "let x = 1",
            "fn f()",
            "{ ok }",
            "/* body */",
            "#a",
            "foo()",
            "1,2,3;",
            "4:5:;",
            "café",
            "→",
            "日本語",
            "über",
            "\r\n",
            "\rx",
        ] {
            let mut b = 10_000usize;
            let inp = DfaInput {
                input: fast_input,
                match_end: fast_input.len(),
                slice_ctx: SliceContext::full_document(),
                rule_depth: 0,
                max_depth: 64,
                sub_vm_depth: 0,
            };
            let w = run_ltm_dfa_winner(dfa, inp, 0, &mut b).unwrap();
            assert!(
                matches!(w, DfaWinner::Winner { .. }),
                "expected DFA Winner without VM fallback on `{fast_input:?}`, got `{w:?}`"
            );
        }

        // Verify per-branch frontier fallback and combining-mark / singleton fallback trigger cleanly.
        for fb_input in ["@foo", "(0)", "e\u{0301}", "café\u{0301}", "ê\u{0301}", "\u{212A}"] {
            let mut b = 10_000usize;
            let inp = DfaInput {
                input: fb_input,
                match_end: fb_input.len(),
                slice_ctx: SliceContext::full_document(),
                rule_depth: 0,
                max_depth: 64,
                sub_vm_depth: 0,
            };
            let w = run_ltm_dfa_winner(dfa, inp, 0, &mut b).unwrap();
            assert!(
                matches!(w, DfaWinner::FallbackToVm(_)),
                "expected FallbackToVm on `{fb_input:?}`, got `{w:?}`"
            );
        }

        // Verify 3-way parity (DFA vs no-DFA vs uncompiled) across every branch and edge case.
        let opts = GrammarOptions::default();
        for (rule, hay) in [
            ("stmt", "let x = 1"),
            ("stmt", "let = 1"),
            ("stmt", "fn f()"),
            ("stmt", "{ ok }"),
            ("stmt", "{ unclosed"),
            ("stmt", "/* hello */"),
            ("stmt", "#a"),
            ("stmt", "#b"),
            ("stmt", "@foo"),
            ("stmt", "@123"),
            ("stmt", "((0))"),
            ("stmt", "foo()"),
            ("stmt", "1,2,3;"),
            ("stmt", "1,2,;"),
            ("stmt", "4:5:;"),
            ("stmt", "café"),
            ("stmt", "cafe\u{0301}"),
            ("stmt", "café\u{0301}"),
            ("stmt", "→"),
            ("stmt", "日本語"),
            ("stmt", "über"),
            ("stmt", "\r\n"),
            ("stmt", "\r"),
            ("stmt", "\rx"),
            ("alt2", "let alpha"),
            ("alt2", "var beta"),
            ("alt2", "gamma:"),
        ] {
            let (mut b1, mut b2, mut b3) = (200_000, 200_000, 200_000);
            let r1 = cg.parse_spans(rule, hay, opts, &mut b1).map_err(|e| *e);
            let r2 = cg_nd.parse_spans(rule, hay, opts, &mut b2).map_err(|e| *e);
            let (r3, _) = parse_grammar_spans(&g, rule, hay, opts, &mut b3, false);
            assert_eq!(r1, r2, "DFA vs no-DFA mismatch on `{rule}` / `{hay:?}`");
            assert_eq!(r1, r3, "DFA vs uncompiled mismatch on `{rule}` / `{hay:?}`");
        }
    }

    #[test]
    fn wave12c_alt_ordered_dispatch64_pruning_and_cut_safety() {
        let greedy = RegexFlags::default();
        let toka = RegexFlags { ratchet: true, ascii: true, ..RegexFlags::default() };
        let g = make_grammar(&[
            ("ord_clean", r#"'alpha' || 'beta' || 'gamma' || 'delta'"#, toka),
            ("ord_bt", r#"[ 'ab' || 'a' || 'cd' || 'c' ] 'x'"#, greedy),
            ("ord_cut", r#"'a' :: '1' || 'a' '2' || 'b' '3'"#, greedy),
            ("ltm_ord", r#"[ 'x' || 'y' ] '1' | [ 'z' || 'w' ] '2'"#, greedy),
        ]);
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();

        // Cut-free `AltOrdered` tables must populate `Dispatch64`, while `ord_cut` retains `has_cut`.
        let dispatch_count = cg.bytecode.alt_tables.iter().filter(|t| t.dispatch.is_some()).count();
        assert!(dispatch_count >= 3, "expected Dispatch64 on cut-free AltOrdered tables, got {dispatch_count}");
        assert!(cg.bytecode.alt_tables.iter().any(|t| t.has_cut), "expected cut table for ord_cut");

        let opts = GrammarOptions::default();
        for (rule, hay, expect_ok) in [
            ("ord_clean", "alpha", true),
            ("ord_clean", "gamma", true),
            ("ord_clean", "zzz", false),
            ("ord_bt", "abx", true),
            ("ord_bt", "ax", true),
            ("ord_bt", "cx", true),
            ("ord_bt", "zx", false),
            ("ord_cut", "a1", true),
            ("ord_cut", "a2", false),
            ("ord_cut", "b3", true),
            ("ltm_ord", "x1", true),
            ("ltm_ord", "y1", true),
            ("ltm_ord", "z2", true),
            ("ltm_ord", "w2", true),
            ("ltm_ord", "q9", false),
        ] {
            let (mut b1, mut b2, mut b3) = (200_000, 200_000, 200_000);
            let r1 = cg.parse_spans(rule, hay, opts, &mut b1).map_err(|e| *e);
            let r2 = cg_nd.parse_spans(rule, hay, opts, &mut b2).map_err(|e| *e);
            let (r3, _) = parse_grammar_spans(&g, rule, hay, opts, &mut b3, false);
            assert_eq!(r1.is_ok(), expect_ok, "unexpected ok on `{rule}` / `{hay:?}`");
            assert_eq!(r1, r2, "DFA vs no-DFA mismatch on `{rule}` / `{hay:?}`");
            assert_eq!(r1, r3, "DFA vs uncompiled mismatch on `{rule}` / `{hay:?}`");
        }
    }

    #[test]
    fn wave12c_standalone_eager_bytecode_and_first_set_prefilter() {
        let d = RegexFlags::default();
        let a = RegexFlags { ascii: true, ..d };
        let ic = RegexFlags { ignore_case: true, ..d };

        // Subrule-free standalone program eagerly caches bytecode and FirstSet.
        let p_lit = RegexProgram::compile("'needle'", a).unwrap();
        assert!(p_lit.standalone_bc.is_some());
        assert!(p_lit.standalone_first.is_some());
        // Grammar rules with subrules, `<*>`, or params skip standalone caching.
        let p_sub = RegexProgram::compile("<foo> 'x'", d).unwrap();
        assert!(p_sub.standalone_bc.is_none());
        let p_proto = RegexProgram::compile("<*>", d).unwrap();
        assert!(p_proto.standalone_bc.is_none());
        let p_param = RegexProgram::compile_with_params("$delim", d, &["delim"]).unwrap();
        assert!(p_param.standalone_bc.is_none());

        // Debug format preserves the exact 6-field representation (no internal cache fields).
        let dbg_str = format!("{p_lit:?}");
        assert!(!dbg_str.contains("standalone_bc") && !dbg_str.contains("standalone_first"));
        assert_eq!(p_lit, RegexProgram::compile("'needle'", a).unwrap());

        // Prefilter speed and step budget efficiency on a 64 KiB haystack.
        let mut hay = "x".repeat(65_536);
        hay.push_str("needle");
        let mut budget = 10_000usize;
        let m = p_lit.find_first(&hay, &mut budget).unwrap().expect("must find needle");
        assert_eq!((m.start, m.end, m.text.as_str()), (65_536, 65_542, "needle"));
        assert!(budget > 5_000, "prefilter should spend ~1024 steps on 64 KiB, remaining={budget}");

        // Exact parity across Unicode NFC, CRLF, combining marks, canonical singletons, and `:i`.
        for (pat, flags, text) in [
            ("'é'", d, "abcde\u{0301}f"),
            ("'é'", d, "abcdéf"),
            ("'K'", d, "xyz\u{212A}w"),
            ("'\u{212A}'", d, "xyzKw"),
            ("'ß'", ic, "abcssdef"),
            ("'ss'", ic, "abcßdef"),
            ("'fi'", ic, "abcﬁdef"),
            ("<-[\r]>", d, "\r\n"),
            ("'\r\n'", d, "a\r\nb"),
            ("'\n'", d, "a\r\nb\nc"),
            ("'a'?", d, "bbb"),
            ("<digit>+", a, "foo 123 bar 456 baz"),
        ] {
            let rx = RegexProgram::compile(pat, flags).unwrap();
            let mut cb = 100_000usize;
            let raw_bc = compile_single_program(&rx, "<regex>", &mut cb).unwrap();
            let (mut b1, mut b2) = (200_000, 200_000);
            let got = rx.find_first_bounded(text, &mut b1, 2 * 1024 * 1024).unwrap();
            let expected = raw_bc.find_standalone_from(text, 0, None, &mut b2, 2 * 1024 * 1024).unwrap();
            assert_eq!(got, expected, "prefilter mismatch on `{pat}` / `{text:?}`");
        }
    }

    #[test]
    fn wave12c_ltm_dfa_greedy_quant_cut_barrier_parity() {
        type RulePair<'a> = (&'a str, &'a str);
        type CutCase<'a> = (&'a str, &'a [RulePair<'a>], &'a str, &'a str, usize);
        let d = RegexFlags::default();
        let opts = GrammarOptions::default();
        let cases: &[CutCase<'_>] = &[
            (
                "inlined greedy quant + AltLongest :::",
                &[
                    ("sub", r#""a"? [ "abc" | "" ::: "z" ]"#,),
                    ("top", r#"[ <sub> | "a" ] | "ab""#,),
                ],
                "top",
                "abc",
                2,
            ),
            (
                "inlined greedy quant + AltLongest equal-key procedural + :::",
                &[
                    ("sub", r#""a"? [ "abc" | "b" ["x"*?] "d" | "b" ::: "z" ]"#,),
                    ("top", r#"[ <sub> | "a" ] | "ab""#,),
                ],
                "top",
                "abc",
                2,
            ),
            (
                "inlined greedy quant + AltLongest cut_rule ahead of cut_alt",
                &[
                    ("sub", r#""a"? [ "abc" | "b" ["x"*?] "d" | "b" ::: "w" | "" :: "z" ]"#,),
                    ("top", r#"[ <sub> | "a" ] | "ab""#,),
                ],
                "top",
                "abc",
                2,
            ),
            (
                "inlined greedy quant + AltLongest scoped :: allows backtrack",
                &[
                    ("sub", r#""a"? [ "abc" | "" :: "z" ]"#,),
                    ("top", r#"[ <sub> | "a" ] | "ab""#,),
                ],
                "top",
                "abc",
                3,
            ),
            (
                "inlined greedy quant + direct :: in tail cuts greedy quant",
                &[
                    ("sub", r#""a"? "ab"? :: "z""#,),
                    ("top", r#"[ <sub> | "a" ] | "ab""#,),
                ],
                "top",
                "ab",
                2,
            ),
            (
                "inlined greedy quant + disjoint AltOrdered ::: cuts greedy quant",
                &[
                    ("sub", r#""a"? [ "abc" || "b" ::: "z" ]"#,),
                    ("top", r#"[ <sub> | "a" ] | "ab""#,),
                ],
                "top",
                "abc",
                2,
            ),
            (
                "proto candidate greedy quant + AltLongest ::: cuts greedy quant",
                &[
                    ("tok", r#"<*>"#,),
                    ("tok:sym<p>", r#""a"? [ "abc" | "" ::: "z" ]"#,),
                    ("tok:sym<q>", r#""ab""#,),
                    ("top", r#"[ <tok> | "a" ] | "ab""#,),
                ],
                "top",
                "abc",
                2,
            ),
            (
                "proto candidate greedy quant + direct :: in tail cuts greedy quant",
                &[
                    ("tok", r#"<*>"#,),
                    ("tok:sym<p>", r#""a"? "ab"? :: "z""#,),
                    ("tok:sym<q>", r#""ab""#,),
                    ("top", r#"[ <tok> | "a" ] | "ab""#,),
                ],
                "top",
                "ab",
                2,
            ),
        ];
        for &(label, rules, start, hay, want_len) in cases {
            let spec: Vec<(&str, &str, RegexFlags)> = rules.iter().map(|&(n, p)| (n, p, d)).collect();
            let g = make_grammar(&spec);
            let cg = CompiledGrammar::compile(g.clone()).unwrap();
            let cg_nd = cg.without_ltm_dfa();
            let (mut b1, mut b2, mut b3) = (200_000, 200_000, 200_000);
            let r1 = cg.parse_spans(start, hay, opts, &mut b1).map_err(|e| *e);
            let r2 = cg_nd.parse_spans(start, hay, opts, &mut b2).map_err(|e| *e);
            let (r3, _) = parse_grammar_spans(&g, start, hay, opts, &mut b3, false);
            assert_eq!(r1, r2, "{label}: DFA vs no-DFA mismatch");
            assert_eq!(r1, r3, "{label}: DFA vs uncompiled mismatch");
            let span = r1.unwrap_or_else(|e| panic!("{label}: expected match, got {e:?}"));
            assert_eq!(span.end - span.start, want_len, "{label}: wrong match len");
        }
    }

    #[test]
    fn wave12c_phase1a_p0_ltm_dfa_differential_parity_regressions() {
        use super::ltm_dfa::{run_ltm_dfa_winner, DfaInput, DfaWinner, DFA_FALLBACK};

        let d = RegexFlags::default();
        let a = RegexFlags { ascii: true, ..d };
        let tok = RegexFlags { ratchet: true, ..d };
        let toka = RegexFlags { ratchet: true, ascii: true, ..d };
        let rule = RegexFlags { ratchet: true, sigspace: true, ..d };
        let opts = GrammarOptions::default();

        let assert_3way = |label: &str, defs: &[(&str, &str, RegexFlags)], start: &str, hays: &[(&str, Option<usize>)]| -> CompiledGrammar {
            let g = make_grammar(defs);
            let cg = CompiledGrammar::compile(g.clone()).unwrap();
            let cg_nd = cg.without_ltm_dfa();
            for &(hay, expect_len) in hays {
                let (mut b1, mut b2, mut b3) = (200_000, 200_000, 200_000);
                let r1 = cg.parse_spans(start, hay, opts, &mut b1).map_err(|e| *e);
                let r2 = cg_nd.parse_spans(start, hay, opts, &mut b2).map_err(|e| *e);
                let (r3, _) = parse_grammar_spans(&g, start, hay, opts, &mut b3, false);
                assert_eq!(r1, r2, "{label}: DFA vs no-DFA mismatch on `{hay:?}`");
                assert_eq!(r1, r3, "{label}: DFA vs uncompiled mismatch on `{hay:?}`");
                assert_eq!(
                    r1.as_ref().ok().map(|s| s.end - s.start),
                    expect_len,
                    "{label}: unexpected match length on `{hay:?}`: {r1:?}"
                );
            }
            cg
        };

        // P0.1: `word_neighbor_after` inside `:a` lookbehinds must inspect full input after `cur`,
        // not truncate at `match_end`.
        for (label, pat) in [
            ("lookbehind_rwb", r#"'foo' <?after [ 'foo' >> | 'xx' ]>"#),
            ("lookbehind_ws", r#"'foo' <?after [ 'foo' <ws> | 'xx' ]>"#),
        ] {
            let cg = assert_3way(
                label,
                &[("top", pat, toka)],
                "top",
                &[("foobar", None), ("foo bar", Some(3)), ("foo", Some(3))],
            );
            let dfa_id = cg.bytecode.alt_tables.iter().find_map(|t| t.dfa_id).expect("inner alt must compile to DFA");
            assert!(cg.bytecode.ltm_dfas[dfa_id as usize].all_ascii_mode);
        }

        // P0.2: Mixed `:a` and Unicode word guards must preserve per-accept ASCII semantics.
        for (label, pat, flags, xe_expect, xsp_expect, expect_fast_dfa) in [
            ("mixed_rwb_rule_sp", r#"[ :a 'x' >> ] | 'é'"#, rule, None, None, false),
            ("mixed_ws_rule_sp", r#"[ :a 'x' <ws> ] | 'é'"#, rule, None, Some(2), false),
            ("mixed_rwb_rule_tight", r#"[ :a 'x' >> ]|'é'"#, rule, Some(1), None, false),
            ("mixed_ws_rule_tight", r#"[ :a 'x' <ws> ]|'é'"#, rule, Some(1), Some(2), false),
            ("mixed_rwb_tok", r#"[ :a 'x' >> ] | 'é'"#, tok, Some(1), Some(1), true),
            ("mixed_ws_tok", r#"[ :a 'x' <ws> ] | 'é'"#, tok, Some(1), Some(2), true),
            ("mixed_rwb_regex", r#"[ :a 'x' >> ] | 'é'"#, d, Some(1), Some(1), true),
            ("mixed_ws_regex", r#"[ :a 'x' <ws> ] | 'é'"#, d, Some(1), Some(2), true),
        ] {
            let cg = assert_3way(
                label,
                &[("top", pat, flags)],
                "top",
                &[("xé", xe_expect), ("xa", None), ("x ", xsp_expect), ("é", Some(2))],
            );
            if expect_fast_dfa {
                let dfa_id = cg.bytecode.alt_tables.iter().find_map(|t| t.dfa_id).expect("mixed alt must compile to DFA");
                let dfa = &cg.bytecode.ltm_dfas[dfa_id as usize];
                assert!(!dfa.all_ascii_mode);
                let mut b = 10_000usize;
                let w = run_ltm_dfa_winner(
                    dfa,
                    DfaInput { input: "xé", match_end: "xé".len(), slice_ctx: SliceContext::full_document(), rule_depth: 0, max_depth: 64, sub_vm_depth: 0 },
                    0,
                    &mut b,
                ).unwrap();
                assert_eq!(w, DfaWinner::Winner { branch: 0, end: 1, unique: true }, "{label}: expected fast DFA win on xé");
            }
        }
        // Inverse check: Unicode `>>` paired with `:a` sibling must reject `"xé"`.
        assert_3way(
            "mixed_uni_rwb_rejects_xe",
            &[("top", r#"[ 'x' >> ] | [ :a 'z' ]"#, tok)],
            "top",
            &[("xé", None), ("x ", Some(1)), ("z", Some(1))],
        );

        // P0.3: `infer_prev_word_class` on `<punct>` (`_` is also a word char) and `%%` trailing-sep.
        for (label, flags) in [("punct_ws_tok", tok), ("punct_ws_regex", d)] {
            assert_3way(
                label,
                &[("top", r#"[ :a <punct> <ws> 'a' ] | [ :a '_' ]"#, flags)],
                "top",
                &[("_a", Some(1)), ("_ a", Some(3)), ("-a", Some(2)), ("- a", Some(3))],
            );
        }
        assert_3way(
            "punct_ws_rule",
            &[("top", r#"[ :a <punct> <ws> 'a' ] | [ :a '_']"#, rule)],
            "top",
            &[("_a", Some(1)), ("_ a", Some(3)), ("-a", Some(2)), ("- a", Some(3))],
        );
        assert_3way(
            "punct_sigspace_rule",
            &[("top", r#"[ :a <punct> 'a' ] | [ :a '_']"#, rule)],
            "top",
            &[("_a", Some(1)), ("_ a", Some(3)), ("-a", Some(2))],
        );
        for (label, flags) in [("sep_trail_ws_rule", rule), ("sep_trail_ws_tok", tok), ("sep_trail_ws_regex", d)] {
            assert_3way(
                label,
                &[("top", r#"[ 'a'+ %% ',' <ws> 'b' ] | 'a'"#, flags)],
                "top",
                &[("a,b", Some(3)), ("a, b", Some(4)), ("ab", Some(1)), ("a b", Some(3))],
            );
        }

        // P0.4: Wrapped greedy quantifiers / choices before `::` / `:::` inside `build_seq`.
        for (label, sub_pat, sub_flags, top_flags, expect_len) in [
            ("wrapped_poscap_greedy", r#"("a"?) [ "abc" | "" ::: "" ]"#, d, d, Some(2)),
            ("wrapped_poscap_tok", r#"("a"?) [ "abc" | "" ::: "" ]"#, tok, rule, Some(2)),
            ("wrapped_withflags_greedy_in_tok", r#"[ :!r ("a"?) ] [ "abc" | "" ::: "" ]"#, tok, rule, Some(2)),
            ("wrapped_namedcap_greedy", r#"$<p>=["a"?] [ "abc" | "" ::: "" ]"#, d, d, Some(2)),
            ("wrapped_alt_longest_before_cut", r#"[ "a" | "" ] [ "abc" | "" ::: "" ]"#, d, d, Some(2)),
            ("wrapped_alt_ordered_before_cut", r#"[ "a" || "" ] [ "abc" | "" ::: "" ]"#, d, d, Some(2)),
        ] {
            assert_3way(
                label,
                &[("sub", sub_pat, sub_flags), ("top", r#"[ <sub> | "a" ] | "ab""#, top_flags)],
                "top",
                &[("abc", expect_len)],
            );
        }

        // P0.5: `union_single_unit_specs` must reject unioning branches with conflicting CR/CRLF handling.
        assert_3way(
            "union_cr_logical_newline_ascii_flags",
            &[("top", r#"[ '\r' | \n ]+ '\n' | '\r'"#, a)],
            "top",
            &[("\r\n", Some(2)), ("\r\n\n", Some(3)), ("\r", Some(1)), ("\n\n", Some(2))],
        );
        assert_3way(
            "union_cr_logical_newline_inline_ascii",
            &[("top", r#"[ :a [ '\r' | \n ]+ '\n' ] | [ :a '\r' ]"#, d)],
            "top",
            &[("\r\n", Some(2)), ("\r\n\n", Some(3)), ("\r", Some(1))],
        );

        // P0.6: `build_sep_quant` with ineligible item after multi-frontier prefix fails closed cleanly.
        assert_3way(
            "sep_quant_ineligible_after_alt",
            &[("top", r#"[ 'a' | 'aa' ] [ <alpha>+ %% [ 'x' <ws> ] ] | 'z'"#, d)],
            "top",
            &[("aabx c", Some(6)), ("abx c", Some(5)), ("z", Some(1))],
        );

        // P2.12: Exhaustive check of branchless reciprocal row -> state_id division across all valid strides.
        for row_stride in 2usize..=257 {
            let rcp = 65536u32.div_ceil(row_stride as u32) as u16;
            let mut state_id = 0usize;
            while state_id * row_stride + 1 < DFA_FALLBACK as usize {
                let row = state_id * row_stride + 1;
                let got = (((row - 1) as u32 * rcp as u32) >> 16) as usize;
                assert_eq!(got, state_id, "reciprocal mismatch for row_stride={row_stride}, state_id={state_id}");
                state_id += 1;
            }
        }
    }

    #[test]
    fn wave12c_phase1a_p1_compile_unicode_cache_and_vm_rule3_budgets() {
        let uni = RegexFlags { ratchet: true, ascii: false, ..RegexFlags::default() };

        // P1.9: Large Unicode charset + composite class + shared cache subrules honor step & alloc budgets.
        let mut ranges_str = String::from("<[");
        for i in 0..80u32 {
            let cp = 0x0100 + i * 3;
            ranges_str.push_str(&format!("\\x[{cp:04X}]"));
        }
        ranges_str.push_str("]>");
        let comp_str = format!("<[\\x[00C0]..\\x[02FF]] - {} + [\\x[0370]..\\x[03FF]]>", &ranges_str[1..ranges_str.len() - 1]);
        let g = make_grammar(&[
            ("shared_leaf", r#"<alpha>+ <digit>*"#, uni),
            ("site1", &format!("'a' <shared_leaf> | {ranges_str}+ | {comp_str}+"), uni),
            ("site2", &format!("'b' <shared_leaf> | {ranges_str}+ | 'z'"), uni),
        ]);
        let mut full_steps = 500_000usize;
        let full = CompiledGrammar::compile_budgeted_bounded(g.clone(), &mut full_steps, 4 * 1024 * 1024)
            .expect("full compile must succeed");
        let full_nd = full.without_ltm_dfa();
        let opts = GrammarOptions::default();
        for (rule, hay) in [("site1", "afoo12"), ("site1", "\u{0100}\u{0103}"), ("site1", "\u{0370}"), ("site2", "bbar99")] {
            let (mut b1, mut b2) = (100_000, 100_000);
            assert_eq!(
                full.parse_spans(rule, hay, opts, &mut b1).map_err(|e| *e),
                full_nd.parse_spans(rule, hay, opts, &mut b2).map_err(|e| *e),
            );
        }
        // Tight step budget must halt cleanly with StepBudgetExceeded.
        let mut tiny_steps = 25usize;
        assert!(matches!(
            CompiledGrammar::compile_budgeted_bounded(g.clone(), &mut tiny_steps, 4 * 1024 * 1024),
            Err(RegexRuntimeError::StepBudgetExceeded)
        ));
        // Tight alloc caps must never exceed cap and never panic.
        for cap in [256usize, 2_048, full.compiled_bytes() / 2] {
            let mut sb = 500_000usize;
            match CompiledGrammar::compile_budgeted_bounded(g.clone(), &mut sb, cap) {
                Ok(cg) => assert!(cg.compiled_bytes() <= cap + core::mem::size_of::<CompiledGrammar>()),
                Err(RegexRuntimeError::OutputLimitExceeded(limit)) => assert_eq!(limit, cap),
                Err(other) => panic!("unexpected compile error under cap {cap}: {other:?}"),
            }
        }

        // P1.10a: Lookbehind named backref pre-charges `lb_caps` + BTreeSet cost before inserting.
        let lb_g = make_grammar(&[(
            "top",
            r#"$<a>='x' $<b>='y' $<c>='z' $<d>='w' $<e>='u' $<f>='v' <?after $<a> $<b> $<c> $<d> $<e> $<f>>"#,
            RegexFlags::default(),
        )]);
        let lb_cg = CompiledGrammar::compile(lb_g).unwrap();
        let mut lb_steps = 100_000usize;
        let lb_ok = lb_cg.parse_spans("top", "xyzwuv", opts, &mut lb_steps);
        assert!(lb_ok.is_ok());
        let mut lb_steps_tight = 100_000usize;
        let lb_err = lb_cg
            .parse_spans("top", "xyzwuv", GrammarOptions { max_alloc_bytes: 128, ..opts }, &mut lb_steps_tight)
            .expect_err("tight alloc budget must trigger OutputLimit before BTreeSet/lb_caps growth");
        assert_eq!(lb_err.kind, ParseErrorKind::OutputLimit);

        // P1.10b: `match_standalone_spans_at_with_scratch` accounts for retained scratch capacity
        // against remaining output budget in `find_all_bounded` / `replace_all_bounded`.
        let rx_bt = RegexProgram::compile(r#"[ 'ab' | 'a' ]+ 'b'"#, RegexFlags::default()).unwrap();
        let hay_many = "aaab ".repeat(8);
        let mut fb1 = 200_000usize;
        let all_ok = rx_bt.find_all_bounded(&hay_many, &mut fb1, 64 * 1024).unwrap();
        assert_eq!(all_ok.len(), 8);
        let mut fb2 = 200_000usize;
        assert!(matches!(
            rx_bt.find_all_bounded(&hay_many, &mut fb2, 256),
            Err(RegexRuntimeError::OutputLimitExceeded(_))
        ));
    }

    #[test]
    fn wave12c_r1_b_h2_ws_nested_seq_outer_stop_first_and_a_l1_forbid_lf_acc_buf() {
        let toka = RegexFlags { ratchet: true, ascii: true, ..RegexFlags::default() };
        let rulea = RegexFlags { ratchet: true, sigspace: true, ascii: true, ..RegexFlags::default() };
        let uni = RegexFlags { ratchet: true, ascii: false, ..RegexFlags::default() };
        let opts = GrammarOptions::default();

        let assert_dfa_parity = |g: &BTreeMap<String, Arc<RegexProgram>>, start: &str, hays: &[(&str, Option<usize>)]| {
            let cg = CompiledGrammar::compile(g.clone()).unwrap();
            let cg_nd = cg.without_ltm_dfa();
            for &(hay, expect_len) in hays {
                let (mut b1, mut b2, mut b3) = (200_000, 200_000, 200_000);
                let r1 = cg.parse_spans(start, hay, opts, &mut b1).map_err(|e| *e);
                let r2 = cg_nd.parse_spans(start, hay, opts, &mut b2).map_err(|e| *e);
                let (r3, _) = parse_grammar_spans(g, start, hay, opts, &mut b3, false);
                assert_eq!(r1, r2, "DFA vs no-DFA mismatch on `{start}` / `{hay:?}`");
                assert_eq!(r1, r3, "DFA vs uncompiled mismatch on `{start}` / `{hay:?}`");
                assert_eq!(
                    r1.as_ref().ok().map(|s| s.end - s.start),
                    expect_len,
                    "unexpected match length on `{start}` / `{hay:?}`: {r1:?}"
                );
            }
        };

        // B-H2: Custom `<ws>` with nullable trailing quantifier before overlapping caller
        // continuation must never allow NFA backtracking across `' '*` in `LtmDfa`.
        let g_ws_tok = make_grammar(&[
            ("ws", "' '* '\\t'*", toka),
            ("top", "'a' <ws> ' ' | 'z'", toka),
        ]);
        assert_dfa_parity(
            &g_ws_tok,
            "top",
            &[("a  ", None), ("a ", None), ("a\t ", Some(3)), ("a \t ", Some(4)), ("z", Some(1))],
        );

        let g_ws_rule = make_grammar(&[
            ("ws", "' '* '\\t'*", toka),
            ("top", "'a' ' ' | 'z'", rulea),
        ]);
        assert_dfa_parity(
            &g_ws_rule,
            "top",
            &[("a  ", None), ("a ", None), ("a\t ", Some(3)), ("a \t ", Some(4)), ("z", Some(1))],
        );

        // Nested `Seq` without `<ws>` and nested `<ident>` before nullable overlapping suffix.
        let g_nested_seq = make_grammar(&[
            ("top", "[ ' '* '\\t'* ] ' ' | 'z'", toka),
        ]);
        assert_dfa_parity(
            &g_nested_seq,
            "top",
            &[("  ", None), (" ", None), ("\t ", Some(2)), (" \t ", Some(3)), ("z", Some(1))],
        );

        let g_nested_ident = make_grammar(&[
            ("top", "[ <ident> [ 'b' ':' ]? ] '.' | 'z'", toka),
        ]);
        assert_dfa_parity(
            &g_nested_ident,
            "top",
            &[("ab:.", None), ("ab.", Some(3)), ("a.", Some(2)), ("z", Some(1))],
        );

        // Positive case: disjoint caller continuation `'x'` still compiles to a fast LTM-DFA.
        let g_ws_ok = make_grammar(&[
            ("ws", "' '* '\\t'*", toka),
            ("top", "'a' <ws> 'x' | 'z'", toka),
        ]);
        assert_dfa_parity(
            &g_ws_ok,
            "top",
            &[("a  \tx", Some(5)), ("a  x", Some(4)), ("ax", Some(2)), ("z", Some(1))],
        );
        let cg_ws_ok = CompiledGrammar::compile(g_ws_ok).unwrap();
        assert!(!cg_ws_ok.bytecode.ltm_dfas.is_empty(), "disjoint custom `<ws>` site must still compile to LTM-DFA");

        // A-L1: Unicode NFA with `forbid_lf` reaching the same accept node both with and without
        // `NFA_FORBID_LF_BIT` pre-charges `2 * accept_nodes` for `acc_buf` and preserves parity.
        let g_forbid_lf = make_grammar(&[
            ("top", "[ '\\r' | 'a' ] '\\r'? | '\\r\\n' | 'b'", uni),
        ]);
        assert_dfa_parity(
            &g_forbid_lf,
            "top",
            &[("\r\n", Some(2)), ("\r", Some(1)), ("\r\r", Some(2)), ("a\r", Some(2)), ("a\r\n", Some(1)), ("b", Some(1))],
        );
        for cap in [512usize, 1_536, 4_096] {
            let mut sb = 500_000usize;
            match CompiledGrammar::compile_budgeted_bounded(g_forbid_lf.clone(), &mut sb, cap) {
                Ok(cg) => assert!(cg.compiled_bytes() <= cap + core::mem::size_of::<CompiledGrammar>()),
                Err(RegexRuntimeError::OutputLimitExceeded(limit)) => assert_eq!(limit, cap),
                Err(other) => panic!("unexpected compile error under cap {cap}: {other:?}"),
            }
        }
    }

    #[test]
    fn wave12c_r2_audit_budgeted_ast_predicates_and_ws_cache() {
        use super::compile_single_program_bounded;
        use crate::regex::ast::BuiltinClass;
        use alloc::collections::BTreeMap;

        let toka = RegexFlags { ratchet: true, ascii: true, ..RegexFlags::default() };
        let non_ratchet_a = RegexFlags { ratchet: false, ascii: true, ..RegexFlags::default() };
        let opts = GrammarOptions::default();

        let assert_3way_spans = |label: &str,
                                 g: &BTreeMap<String, Arc<RegexProgram>>,
                                 start: &str,
                                 hays: &[(&str, Option<usize>)]| {
            let cg = CompiledGrammar::compile(g.clone()).unwrap();
            let cg_nd = cg.without_ltm_dfa();
            for &(hay, expect_len) in hays {
                let (mut b1, mut b2, mut b3) = (300_000, 300_000, 300_000);
                let r1 = cg.parse_spans(start, hay, opts, &mut b1).map_err(|e| *e);
                let r2 = cg_nd.parse_spans(start, hay, opts, &mut b2).map_err(|e| *e);
                let (r3, _) = parse_grammar_spans(g, start, hay, opts, &mut b3, false);
                assert_eq!(r1, r2, "{label}: DFA vs no-DFA mismatch on `{start}` / `{hay:?}`");
                assert_eq!(r1, r3, "{label}: DFA vs uncompiled mismatch on `{start}` / `{hay:?}`");
                assert_eq!(
                    r1.as_ref().ok().map(|s| s.end - s.start),
                    expect_len,
                    "{label}: unexpected match length on `{start}` / `{hay:?}`: {r1:?}"
                );
            }
        };

        // Precomputed RegexProgram metadata invariants (ignored by Debug/PartialEq/Hash).
        let p_br = RegexProgram::compile("<ident> '=' $<ident>", toka).unwrap();
        assert_eq!(p_br.builtin_br_mask, 1u32 << (BuiltinClass::Ident as u32));
        assert!(!p_br.has_subrules);
        assert!(!p_br.has_proto_dispatch);
        assert!(!p_br.contains_proto_dispatch());
        let p_sub = RegexProgram::compile("<foo> 'x'", toka).unwrap();
        assert_eq!(p_sub.builtin_br_mask, 0);
        assert!(p_sub.has_subrules);
        assert!(!p_sub.has_proto_dispatch);
        let p_proto = RegexProgram::compile("<*>", toka).unwrap();
        assert_eq!(p_proto.builtin_br_mask, 0);
        assert!(!p_proto.has_subrules);
        assert!(p_proto.has_proto_dispatch);
        assert!(p_proto.contains_proto_dispatch());
        let dbg_br = format!("{p_br:?}");
        assert!(
            !dbg_br.contains("builtin_br_mask")
                && !dbg_br.contains("has_subrules")
                && !dbg_br.contains("has_proto_dispatch"),
            "precomputed metadata fields must remain hidden from Debug: {dbg_br}"
        );

        // 1. R2-H1: Large rule with many sequential AltLongest sites x many branches
        //    plus trailing `<ident> $<ident>` compiles in O(N) budgeted steps and preserves
        //    exact named-backref capture parity.
        let mut h1_pat = String::new();
        let mut h1_prefix_input = String::new();
        for site in 0..32usize {
            h1_pat.push_str("[ ");
            for br in 0..16usize {
                if br > 0 {
                    h1_pat.push_str(" | ");
                }
                let ch = (b'a' + (br as u8)) as char;
                h1_pat.push_str(&format!("'{ch}{site}'"));
            }
            h1_pat.push_str(" ] ");
            h1_prefix_input.push_str(&format!("a{site}"));
        }
        h1_pat.push_str("<ident> '=' $<ident>");
        let g_h1 = make_grammar(&[("top", &h1_pat, toka)]);
        let mut h1_steps = 80_000usize;
        let cg_h1 = CompiledGrammar::compile_budgeted(g_h1.clone(), &mut h1_steps)
            .expect("R2-H1 sequential AltLongest + trailing builtin backref must compile under tight budget");
        let h1_used = 80_000 - h1_steps;
        assert!(
            h1_used < 60_000,
            "R2-H1 compile should avoid quadratic root re-traversal (used={h1_used})"
        );
        assert!(!cg_h1.bytecode.ltm_dfas.is_empty());
        let ok_in = format!("{h1_prefix_input}foo=foo");
        let bad_in = format!("{h1_prefix_input}foo=bar");
        assert_3way_spans(
            "r2_h1_seq_alts",
            &g_h1,
            "top",
            &[(&ok_in, Some(ok_in.len())), (&bad_in, None)],
        );
        let mut h1_tiny = 30usize;
        assert!(matches!(
            CompiledGrammar::compile_budgeted(g_h1.clone(), &mut h1_tiny),
            Err(RegexRuntimeError::StepBudgetExceeded)
        ));
        // Also verify mid-DFA tight step budget triggers StepBudgetExceeded cleanly.
        let mut h1_mid = h1_used / 2;
        assert!(matches!(
            CompiledGrammar::compile_budgeted(g_h1, &mut h1_mid),
            Err(RegexRuntimeError::StepBudgetExceeded)
        ));

        // Parity check: `<ident>` inside an AltLongest branch referenced by trailing `$<ident>`
        // must still set `bflags.has_named_cap` via budgeted `node_has_captured_builtin`.
        let g_h1_cap = make_grammar(&[("top", "[ <ident> | '0' ] '=' $<ident>", toka)]);
        assert_3way_spans(
            "r2_h1_branch_captured_builtin",
            &g_h1_cap,
            "top",
            &[("abc=abc", Some(7)), ("abc=xyz", None), ("0=0", None)],
        );

        // 2. R2-H2 + R2-L1: Large custom `token ws` ending in `<!before 'z'>` referenced
        //    from many AltLongest branches is checked once and cached on DfaCompileCache,
        //    plus overridden builtin inside `ws` is treated as non-deterministic-atomic.
        let mut big_ws = String::new();
        for _ in 0..220usize {
            big_ws.push_str("' '? ");
        }
        big_ws.push_str("<!before 'z'>");
        let mut ws_alt = String::new();
        for i in 0..48usize {
            if i > 0 {
                ws_alt.push_str(" | ");
            }
            ws_alt.push_str(&format!("'k{i}:' <ws> 'x'"));
        }
        let g_ws_big = make_grammar(&[("ws", &big_ws, toka), ("top", &ws_alt, toka)]);
        let mut ws_steps = 80_000usize;
        CompiledGrammar::compile_budgeted(g_ws_big.clone(), &mut ws_steps)
            .expect("R2-H2 cached custom ws must compile cleanly under tight budget");
        let ws_used = 80_000 - ws_steps;
        assert!(
            ws_used < 60_000,
            "R2-H2 custom ws check should be cached once per grammar (used={ws_used})"
        );
        assert_3way_spans(
            "r2_h2_big_ws",
            &g_ws_big,
            "top",
            &[("k0:  x", Some(6)), ("k47: x", Some(6)), ("k0: z", None)],
        );
        let mut ws_tiny = 30usize;
        assert!(matches!(
            CompiledGrammar::compile_budgeted(g_ws_big.clone(), &mut ws_tiny),
            Err(RegexRuntimeError::StepBudgetExceeded)
        ));
        let mut ws_mid = ws_used / 2;
        assert!(matches!(
            CompiledGrammar::compile_budgeted(g_ws_big, &mut ws_mid),
            Err(RegexRuntimeError::StepBudgetExceeded)
        ));

        // Overridden builtin (`space`) referenced inside custom `ws` must not be inlined
        // as a deterministic atomic builtin.
        let g_ws_override_la = make_grammar(&[
            ("space", "' ' <!before 'z'>", toka),
            ("ws", "<space>+", toka),
            ("top", "'a' <ws> 'z' | 'a' ' '", toka),
        ]);
        assert_3way_spans(
            "r2_l1_ws_override_lookahead",
            &g_ws_override_la,
            "top",
            &[("a z", Some(2)), ("a  z", Some(2)), ("a ", Some(2))],
        );
        // Backtracking custom `space` called from `ws`: `<ws>` commits atomically to `space`'s
        // first match (`" x"`), so `"a x"` must fail while `"a xx"` succeeds. Before checking
        // `!name_to_id.contains_key(...)` in `is_deterministic_atomic_ws`, inlining `ws` into the
        // LTM-DFA would have erroneously matched `"a x"`.
        let g_ws_override_bt = make_grammar(&[
            ("space", "' ' 'x'?", non_ratchet_a),
            ("ws", "<space>", non_ratchet_a),
            ("top", "'a' <ws> 'x' | 'b'", toka),
        ]);
        assert_3way_spans(
            "r2_l1_ws_override_backtrack",
            &g_ws_override_bt,
            "top",
            &[("a x", None), ("a xx", Some(4)), ("b", Some(1))],
        );

        // 3. R2-H2: Large `token big` referenced as `<?big>` / `<!big>` from many
        //    AltLongest branches checks precomputed `has_subrules` / `has_proto_dispatch` in O(1).
        let mut big_rule = String::new();
        for i in 0..240usize {
            let ch = (b'a' + ((i % 26) as u8)) as char;
            big_rule.push_str(&format!("'{ch}' "));
        }
        let mut big_alt = String::new();
        for i in 0..48usize {
            if i > 0 {
                big_alt.push_str(" | ");
            }
            if i % 2 == 0 {
                big_alt.push_str(&format!("'p{i}:' <?big> 'a'"));
            } else {
                big_alt.push_str(&format!("'p{i}:' <!big> 'q'"));
            }
        }
        let g_big = make_grammar(&[("big", &big_rule, toka), ("top", &big_alt, toka)]);
        let mut big_steps = 80_000usize;
        CompiledGrammar::compile_budgeted(g_big.clone(), &mut big_steps)
            .expect("R2-H2 zero-width subrule check must run in O(1) via precomputed flags");
        let big_used = 80_000 - big_steps;
        assert!(
            big_used < 60_000,
            "R2-H2 zero-width subrule compilation should stay within linear budget (used={big_used})"
        );
        let big_hay = (0..240usize)
            .map(|i| (b'a' + ((i % 26) as u8)) as char)
            .collect::<String>();
        let hit_pos = format!("p0:{big_hay}");
        assert_3way_spans(
            "r2_h2_big_zero_width_subrule",
            &g_big,
            "top",
            &[(&hit_pos, Some(4)), ("p0:a", None), ("p1:q", Some(4))],
        );
        let mut big_tiny = 30usize;
        assert!(matches!(
            CompiledGrammar::compile_budgeted(g_big.clone(), &mut big_tiny),
            Err(RegexRuntimeError::StepBudgetExceeded)
        ));
        let mut big_mid = big_used / 2;
        assert!(matches!(
            CompiledGrammar::compile_budgeted(g_big, &mut big_mid),
            Err(RegexRuntimeError::StepBudgetExceeded)
        ));

        // 4. R2-L1: Deep nested Lookahead / Lookbehind / Seq predicates under tight step_budget
        //    (both in LTM-DFA compilation and bytecode Compiler::compile_node with backrefs).
        let build_nested_la = |depth: usize, width: usize| -> String {
            let mut s = String::new();
            for _ in 0..depth {
                s.push_str("<?before ");
                for _ in 0..width {
                    s.push_str("'x'? ");
                }
            }
            s.push_str("'a'");
            for _ in 0..depth {
                s.push_str(" >");
            }
            s
        };
        let build_nested_lb = |depth: usize, width: usize| -> String {
            let mut s = String::new();
            for _ in 0..depth {
                s.push_str("<?after ");
                for _ in 0..width {
                    s.push_str("'x'? ");
                }
            }
            s.push_str("'a'");
            for _ in 0..depth {
                s.push_str(" >");
            }
            s
        };
        let nested_la = build_nested_la(14, 16);
        let nested_lb = build_nested_lb(14, 16);
        let l1_pat = format!(
            "($<t>='a') [ {nested_la} 'a' | {nested_lb} 'b' | 'z' ] $<t> $0"
        );
        let g_l1 = make_grammar(&[("top", &l1_pat, toka)]);
        let mut l1_steps = 80_000usize;
        CompiledGrammar::compile_budgeted(g_l1.clone(), &mut l1_steps)
            .expect("R2-L1 nested Lookahead/Lookbehind/Seq must compile under tight budget");
        let l1_used = 80_000 - l1_steps;
        assert_3way_spans(
            "r2_l1_nested_lookarounds",
            &g_l1,
            "top",
            &[("aaaa", Some(4)), ("abaa", Some(4)), ("azaa", Some(4)), ("acaa", None)],
        );
        let mut l1_tiny = 15usize;
        assert!(matches!(
            CompiledGrammar::compile_budgeted(g_l1.clone(), &mut l1_tiny),
            Err(RegexRuntimeError::StepBudgetExceeded)
        ));
        let mut l1_mid = l1_used / 2;
        assert!(matches!(
            CompiledGrammar::compile_budgeted(g_l1, &mut l1_mid),
            Err(RegexRuntimeError::StepBudgetExceeded)
        ));

        // Direct standalone Compiler::compile_node test with deep Lookahead/Lookbehind + backrefs
        // verifying budgeted `node_has_named_backref_budgeted` and `max_backref_index_budgeted`.
        let standalone_rx = RegexProgram::compile(&l1_pat, toka).unwrap();
        let mut sc_ok = 50_000usize;
        assert!(compile_single_program_bounded(&standalone_rx, "top", &mut sc_ok, None).is_ok());
        let sc_used = 50_000 - sc_ok;
        let mut sc_tiny = 5usize;
        assert!(matches!(
            compile_single_program_bounded(&standalone_rx, "top", &mut sc_tiny, None),
            Err(RegexRuntimeError::StepBudgetExceeded)
        ));
        let mut sc_mid = (sc_used / 2).max(1);
        assert!(matches!(
            compile_single_program_bounded(&standalone_rx, "top", &mut sc_mid, None),
            Err(RegexRuntimeError::StepBudgetExceeded)
        ));

        // Direct `compile_dfa_site` verification of per-grammar `ws_is_deterministic_atomic`
        // caching and fail-closed `StepBudgetExceeded` inside DFA AST-predicate helpers.
        {
            use super::ltm_dfa::{compile_dfa_site, DfaCompileCache, DfaSiteKind};
            use crate::regex::ast::RxNode;

            // (a) `ws_is_deterministic_atomic` cache: second site spends strictly fewer steps
            //     than the first site that inspects the 220-item `ws` rule, and a tiny step
            //     budget halts inside `is_deterministic_atomic_ws` with `StepBudgetExceeded`.
            let g_ws_cache = make_grammar(&[
                ("ws", &big_ws, toka),
                ("s1", "'a' <ws> 'x' | 'b' 'y'", toka),
                ("s2", "'c' <ws> 'x' | 'd' 'y'", toka),
            ]);
            let cg_ws = CompiledGrammar::compile(g_ws_cache).unwrap();
            let s1_rid = cg_ws.name_to_id["s1"];
            let s2_rid = cg_ws.name_to_id["s2"];
            let RxNode::AltLongest(ref s1_bs) = cg_ws.rules[s1_rid.0 as usize].program.root else {
                panic!("expected AltLongest for s1");
            };
            let RxNode::AltLongest(ref s2_bs) = cg_ws.rules[s2_rid.0 as usize].program.root else {
                panic!("expected AltLongest for s2");
            };
            let mut cache = DfaCompileCache::new(cg_ws.rules.len(), &cg_ws.name_to_id, None);
            let mut b_first = 10_000usize;
            let _ = compile_dfa_site(
                &cg_ws.rules,
                &cg_ws.name_to_id,
                DfaSiteKind::Alt { owner_rid: s1_rid, active_flags: toka, branches: s1_bs },
                0,
                None,
                &mut b_first,
                1,
                &mut cache,
            )
            .unwrap();
            let first_used = 10_000 - b_first;
            let mut b_second = 10_000usize;
            let _ = compile_dfa_site(
                &cg_ws.rules,
                &cg_ws.name_to_id,
                DfaSiteKind::Alt { owner_rid: s2_rid, active_flags: toka, branches: s2_bs },
                0,
                None,
                &mut b_second,
                1,
                &mut cache,
            )
            .unwrap();
            let second_used = 10_000 - b_second;
            assert!(
                first_used > second_used + 200,
                "ws_is_deterministic_atomic cache must avoid re-walking ws (first={first_used}, second={second_used})"
            );
            let mut fresh_cache = DfaCompileCache::new(cg_ws.rules.len(), &cg_ws.name_to_id, None);
            let mut b_tiny_ws = 40usize;
            assert!(matches!(
                compile_dfa_site(
                    &cg_ws.rules,
                    &cg_ws.name_to_id,
                    DfaSiteKind::Alt { owner_rid: s1_rid, active_flags: toka, branches: s1_bs },
                    0,
                    None,
                    &mut b_tiny_ws,
                    1,
                    &mut fresh_cache,
                ),
                Err(RegexRuntimeError::StepBudgetExceeded)
            ));

            // (b) `node_has_captured_builtin` budgets a large branch when `builtin_br_mask != 0`.
            let mut big_branch = String::new();
            for _ in 0..120usize {
                big_branch.push_str("'a' ");
            }
            let g_cap_dfa = make_grammar(&[(
                "top",
                &format!("[ {big_branch} | 'b' ] <ident> $<ident>"),
                toka,
            )]);
            let cg_cap = CompiledGrammar::compile(g_cap_dfa).unwrap();
            let top_rid = cg_cap.name_to_id["top"];
            let RxNode::Seq(ref items) = cg_cap.rules[top_rid.0 as usize].program.root else {
                panic!("expected Seq for top");
            };
            let RxNode::AltLongest(ref cap_bs) = items[0] else {
                panic!("expected AltLongest as first item");
            };
            let mut cap_cache = DfaCompileCache::new(cg_cap.rules.len(), &cg_cap.name_to_id, None);
            let mut b_tiny_cap = 30usize;
            assert!(matches!(
                compile_dfa_site(
                    &cg_cap.rules,
                    &cg_cap.name_to_id,
                    DfaSiteKind::Alt { owner_rid: top_rid, active_flags: toka, branches: cap_bs },
                    0,
                    None,
                    &mut b_tiny_cap,
                    1,
                    &mut cap_cache,
                ),
                Err(RegexRuntimeError::StepBudgetExceeded)
            ));

            // (c) Nested Lookahead/Lookbehind/Seq DFA predicates halt cleanly under tiny budget.
            let g_la_dfa = make_grammar(&[(
                "top",
                &format!("{nested_la} 'a' | {nested_lb} 'b'"),
                toka,
            )]);
            let cg_la = CompiledGrammar::compile(g_la_dfa).unwrap();
            let la_rid = cg_la.name_to_id["top"];
            let RxNode::AltLongest(ref la_bs) = cg_la.rules[la_rid.0 as usize].program.root else {
                panic!("expected AltLongest for la_dfa");
            };
            let mut la_cache = DfaCompileCache::new(cg_la.rules.len(), &cg_la.name_to_id, None);
            let mut b_tiny_la = 40usize;
            assert!(matches!(
                compile_dfa_site(
                    &cg_la.rules,
                    &cg_la.name_to_id,
                    DfaSiteKind::Alt { owner_rid: la_rid, active_flags: toka, branches: la_bs },
                    0,
                    None,
                    &mut b_tiny_la,
                    1,
                    &mut la_cache,
                ),
                Err(RegexRuntimeError::StepBudgetExceeded)
            ));
        }
    }

    #[test]
    fn wave12c_r3_audit_guarded_fallback_max_depth_and_sub_vm_parity() {
        use super::{
            exec::MAX_SUB_VM_DEPTH,
            ltm_dfa::{compile_dfa_site, run_ltm_dfa_winner, DfaCompileCache, DfaInput, DfaSiteKind, DfaWinner},
        };
        use crate::regex::{
            ast::{BuiltinClass, RxNode},
            types::ParseErrorKind,
        };

        let toka = RegexFlags { ratchet: true, ascii: true, ..RegexFlags::default() };
        let rulea = RegexFlags { ratchet: true, sigspace: true, ascii: true, ..RegexFlags::default() };
        let uni = RegexFlags { ratchet: true, ascii: false, ..RegexFlags::default() };

        let assert_3way_max_depth = |label: &str,
                                     defs: &[(&str, &str, RegexFlags)],
                                     start: &str,
                                     hay: &str,
                                     opts: GrammarOptions|
         -> CompiledGrammar {
            let g = make_grammar(defs);
            let cg = CompiledGrammar::compile(g.clone()).unwrap();
            let cg_nd = cg.without_ltm_dfa();
            let (mut b1, mut b2, mut b3) = (opts.max_steps, opts.max_steps, opts.max_steps);
            let r1 = cg.parse_spans(start, hay, opts, &mut b1).map_err(|e| *e);
            let r2 = cg_nd.parse_spans(start, hay, opts, &mut b2).map_err(|e| *e);
            let (r3, _) = parse_grammar_spans(&g, start, hay, opts, &mut b3, false);
            assert_eq!(r1, r2, "{label}: DFA vs no-DFA mismatch on `{hay:?}`");
            assert_eq!(r1, r3, "{label}: DFA vs uncompiled mismatch on `{hay:?}`");
            assert_eq!(
                r1.as_ref().unwrap_err().kind,
                ParseErrorKind::MaxDepth,
                "{label}: expected MaxDepth on `{hay:?}`, got `{r1:?}`"
            );
            let (mut m1, mut m2) = (opts.max_steps, opts.max_steps);
            let ma1 = cg.bytecode.match_rule_at(start, hay, 0, SliceContext::full_document(), opts, &mut m1);
            let ma2 = cg_nd.bytecode.match_rule_at(start, hay, 0, SliceContext::full_document(), opts, &mut m2);
            assert_eq!(ma1, ma2, "{label}: match_rule_at DFA vs no-DFA mismatch on `{hay:?}`");
            cg
        };

        let assert_3way_len = |label: &str,
                               defs: &[(&str, &str, RegexFlags)],
                               start: &str,
                               hay: &str,
                               opts: GrammarOptions,
                               expected_len: Option<usize>|
         -> CompiledGrammar {
            let g = make_grammar(defs);
            let cg = CompiledGrammar::compile(g.clone()).unwrap();
            let cg_nd = cg.without_ltm_dfa();
            let (mut b1, mut b2, mut b3) = (opts.max_steps, opts.max_steps, opts.max_steps);
            let r1 = cg.parse_spans(start, hay, opts, &mut b1).map_err(|e| *e);
            let r2 = cg_nd.parse_spans(start, hay, opts, &mut b2).map_err(|e| *e);
            let (r3, _) = parse_grammar_spans(&g, start, hay, opts, &mut b3, false);
            assert_eq!(r1, r2, "{label}: DFA vs no-DFA mismatch on `{hay:?}`");
            assert_eq!(r1, r3, "{label}: DFA vs uncompiled mismatch on `{hay:?}`");
            assert_eq!(
                r1.as_ref().ok().map(|s| s.end - s.start),
                expected_len,
                "{label}: unexpected span length on `{hay:?}`: `{r1:?}`"
            );
            cg
        };

        // 1. Default max_depth = 128: overridden `token digit { '0' <digit>? }` inside `<?r>`
        //    and `<?before <digit>>` on `"a" + "0".repeat(200)` returns MaxDepth across all 3 engines.
        let opts_128 = GrammarOptions { max_depth: 128, ..GrammarOptions::default() };
        let zeros_200 = format!("a{}", "0".repeat(200));
        let cg_digit_sub = assert_3way_max_depth(
            "r3_overridden_digit_in_zw_subrule",
            &[
                ("digit", "'0' <digit>?", toka),
                ("r", "<digit>", toka),
                ("top", "'a' <?r> 'x' | 'a'", toka),
            ],
            "top",
            &zeros_200,
            opts_128,
        );
        assert_eq!(
            cg_digit_sub.rules[cg_digit_sub.name_to_id["r"].0 as usize].program.builtin_call_mask,
            1u32 << (BuiltinClass::Digit as u32)
        );
        assert!(!cg_digit_sub.bytecode.ltm_dfas.is_empty());
        assert_3way_len(
            "r3_overridden_digit_in_zw_subrule_short",
            &[
                ("digit", "'0' <digit>?", toka),
                ("r", "<digit>", toka),
                ("top", "'a' <?r> 'x' | 'a'", toka),
            ],
            "top",
            "ay",
            opts_128,
            Some(1),
        );
        let cg_digit_la = assert_3way_max_depth(
            "r3_overridden_digit_in_lookahead",
            &[
                ("digit", "'0' <digit>?", toka),
                ("top", "'a' <?before <digit>> 'x' | 'a'", toka),
            ],
            "top",
            &zeros_200,
            opts_128,
        );
        assert!(!cg_digit_la.bytecode.ltm_dfas.is_empty());

        // 2. Default max_depth = 128: custom `token ws { ' ' <ws>? }` inside `<?before <ws>>`,
        //    implicit sigspace `<?r>`, and sigspace `Goal` inside `<?r>`.
        let spaces_200 = format!("a{}", " ".repeat(200));
        let cg_ws_la = assert_3way_max_depth(
            "r3_custom_ws_in_lookahead",
            &[
                ("ws", "' ' <ws>?", toka),
                ("top", "'a' <?before <ws>> 'x' | 'a'", toka),
            ],
            "top",
            &spaces_200,
            opts_128,
        );
        assert!(!cg_ws_la.bytecode.ltm_dfas.is_empty());
        let sigspace_hay = format!("a0{}0", " ".repeat(200));
        assert_3way_max_depth(
            "r3_custom_ws_sigspace_in_zw_subrule",
            &[
                ("ws", "' ' <ws>?", toka),
                ("r", "'0' '0'", rulea),
                ("top", "'a' <?r> 'x' | 'a'", toka),
            ],
            "top",
            &sigspace_hay,
            opts_128,
        );
        let goal_sigspace_hay = format!("a({}0)", " ".repeat(200));
        assert_3way_max_depth(
            "r3_custom_ws_goal_sigspace_in_zw_subrule",
            &[
                ("ws", "' ' <ws>?", toka),
                ("r", "'(' ~ ')' '0'", rulea),
                ("top", "'a' <?r> 'x' | 'a'", toka),
            ],
            "top",
            &goal_sigspace_hay,
            opts_128,
        );

        // 3. `max_depth = 1`: `token top { 'a' <?after 'a'> 'x' | 'a' }` on `"ay"`.
        let opts_1 = GrammarOptions { max_depth: 1, ..GrammarOptions::default() };
        let opts_2 = GrammarOptions { max_depth: 2, ..GrammarOptions::default() };
        let cg_lb = assert_3way_max_depth(
            "r3_lookbehind_max_depth_1",
            &[("top", "'a' <?after 'a'> 'x' | 'a'", toka)],
            "top",
            "ay",
            opts_1,
        );
        let lb_dfa = cg_lb.bytecode.ltm_dfas.first().expect("lookbehind site must compile to DFA");
        assert!(lb_dfa.max_call_depth >= 2);
        assert!(lb_dfa.uses_sub_vm);
        assert!(cg_lb.rules[cg_lb.name_to_id["top"].0 as usize].program.has_lookbehind);
        assert_3way_len(
            "r3_lookbehind_max_depth_2_ay",
            &[("top", "'a' <?after 'a'> 'x' | 'a'", toka)],
            "top",
            "ay",
            opts_2,
            Some(1),
        );
        assert_3way_len(
            "r3_lookbehind_max_depth_2_ax",
            &[("top", "'a' <?after 'a'> 'x' | 'a'", toka)],
            "top",
            "ax",
            opts_2,
            Some(2),
        );

        // 4. `max_depth = 1`: zero-width `<?r>`, recursive `<top>`, custom `<ws>` guarded
        //    fallback, `AltOrdered` guarded fallback, quant/sep_quant, anchor+subrule tail,
        //    and deep subrule chain past `MAX_INLINE_DEPTH`.
        let cg_zwr = assert_3way_max_depth(
            "r3_zw_subrule_max_depth_1",
            &[
                ("r", "'0'", toka),
                ("top", "'a' <?r> 'x' | 'a'", toka),
                ("entry", "<top>", toka),
            ],
            "entry",
            "ay",
            opts_1,
        );
        let zwr_dfa = cg_zwr.bytecode.ltm_dfas.first().expect("zw subrule site must compile to DFA");
        assert!(zwr_dfa.max_call_depth >= 1);
        assert!(zwr_dfa.uses_sub_vm);

        let cg_rec = assert_3way_max_depth(
            "r3_recursive_top_max_depth_1_entry",
            &[("top", "'a' <top> | 'a'", toka), ("entry", "<top>", toka)],
            "entry",
            "ay",
            opts_1,
        );
        assert!(cg_rec.bytecode.ltm_dfas.first().expect("rec DFA").max_call_depth >= 1);
        assert_3way_max_depth(
            "r3_recursive_top_max_depth_1_direct",
            &[("top", "'a' <top> | 'a'", toka)],
            "top",
            "aay",
            opts_1,
        );
        // Deep chain exceeding MAX_INLINE_DEPTH where `r5` still calls `r6` under DIAG=true
        // (`parse_spans`) and matches `match_rule_at` parity between DFA and no-DFA.
        {
            let defs_r6 = [
                ("r6", "'0'", toka),
                ("r5", "<r6>", toka),
                ("r4", "<r5>", toka),
                ("r3", "<r4>", toka),
                ("r2", "<r3>", toka),
                ("r1", "<r2>", toka),
                ("top", "'a' <r1> | 'a'", toka),
            ];
            let opts_5 = GrammarOptions { max_depth: 5, ..GrammarOptions::default() };
            let g6 = make_grammar(&defs_r6);
            let cg6 = CompiledGrammar::compile(g6.clone()).unwrap();
            let cg6_nd = cg6.without_ltm_dfa();
            let (mut b1, mut b2, mut b3) = (opts_5.max_steps, opts_5.max_steps, opts_5.max_steps);
            let r1 = cg6.parse_spans("top", "ay", opts_5, &mut b1).map_err(|e| *e);
            let r2 = cg6_nd.parse_spans("top", "ay", opts_5, &mut b2).map_err(|e| *e);
            let (r3, _) = parse_grammar_spans(&g6, "top", "ay", opts_5, &mut b3, false);
            assert_eq!(r1, r2);
            assert_eq!(r1, r3);
            assert_eq!(r1.unwrap_err().kind, ParseErrorKind::MaxDepth);
            let (mut m1, mut m2) = (opts_5.max_steps, opts_5.max_steps);
            assert_eq!(
                cg6.bytecode.match_rule_at("top", "ay", 0, SliceContext::full_document(), opts_5, &mut m1),
                cg6_nd.bytecode.match_rule_at("top", "ay", 0, SliceContext::full_document(), opts_5, &mut m2),
            );
        }

        let cg_ws_fb = assert_3way_max_depth(
            "r3_custom_ws_guarded_fallback_max_depth_1",
            &[
                ("ws", "' '+ | ' '", RegexFlags { ascii: true, ..RegexFlags::default() }),
                ("top", "'a' <ws> 'x' | 'a'", toka),
                ("entry", "<top>", toka),
            ],
            "entry",
            "ay",
            opts_1,
        );
        let ws_fb_dfa = cg_ws_fb.bytecode.ltm_dfas.first().expect("custom ws site must compile to DFA");
        assert!(ws_fb_dfa.max_call_depth >= 1);
        assert!(ws_fb_dfa.uses_sub_vm);
        assert_3way_max_depth(
            "r3_custom_ws_with_lookbehind_max_depth_2",
            &[
                ("ws", "<?after 'a'> ' '", toka),
                ("top", "'a' <ws> 'x' | 'a'", toka),
            ],
            "top",
            "ay",
            opts_2,
        );

        let cg_ord = assert_3way_max_depth(
            "r3_alt_ordered_guarded_fallback_max_depth_1",
            &[
                ("sub", "'x'", toka),
                ("top", "'a' [ <sub> || <sub> ] | 'a'", toka),
                ("entry", "<top>", toka),
            ],
            "entry",
            "ay",
            opts_1,
        );
        assert!(cg_ord.bytecode.ltm_dfas.first().expect("AltOrdered DFA").max_call_depth >= 1);

        assert_3way_max_depth(
            "r3_quant_guarded_fallback_max_depth_1",
            &[
                ("sub", "'x'", toka),
                ("top", "'a' <sub>+ | 'a'", toka),
                ("entry", "<top>", toka),
            ],
            "entry",
            "ay",
            opts_1,
        );
        assert_3way_max_depth(
            "r3_sep_quant_guarded_fallback_max_depth_1",
            &[
                ("sub", "'x'", toka),
                ("top", "'a' <sub>+ % ',' | 'a'", toka),
                ("entry", "<top>", toka),
            ],
            "entry",
            "ay",
            opts_1,
        );
        assert_3way_max_depth(
            "r3_anchor_subrule_tail_max_depth_1",
            &[
                ("sub", "'x'", toka),
                ("top", r"'a' \b <sub> | 'a'", toka),
                ("entry", "<top>", toka),
            ],
            "entry",
            "a.",
            opts_1,
        );

        let deep_chain_defs = [
            ("leaf", "'x'", toka),
            ("r4", "'e' <leaf>", toka),
            ("r3", "'d' <r4>", toka),
            ("r2", "'c' <r3>", toka),
            ("r1", "'b' <r2>", toka),
            ("top", "'a' <r1> | 'a'", toka),
        ];
        assert_3way_max_depth(
            "r3_deep_chain_max_depth_4",
            &deep_chain_defs,
            "top",
            "abcdey",
            GrammarOptions { max_depth: 4, ..GrammarOptions::default() },
        );
        assert_3way_len(
            "r3_deep_chain_max_depth_5",
            &deep_chain_defs,
            "top",
            "abcdey",
            GrammarOptions { max_depth: 5, ..GrammarOptions::default() },
            Some(1),
        );

        // 5. Deep `sub_vm_depth` lookaround nesting hitting `MAX_SUB_VM_DEPTH` under huge `max_depth`.
        let opts_huge = GrammarOptions {
            max_depth: 100_000,
            max_steps: 2_000_000,
            max_alloc_bytes: 32 * 1024 * 1024,
            ..GrammarOptions::default()
        };
        let sub_vm_defs = [
            ("leaf", "'a' <?before 'x'> 'x' | 'a'", toka),
            ("dive", "'b' <?before <dive>> 'q' | 'b' | <leaf>", toka),
        ];
        let hay_128 = format!("{}ay", "b".repeat(MAX_SUB_VM_DEPTH));
        let hay_127 = format!("{}ay", "b".repeat(MAX_SUB_VM_DEPTH - 1));
        let cg_sub_vm = assert_3way_max_depth("r3_sub_vm_depth_128", &sub_vm_defs, "dive", &hay_128, opts_huge);
        assert_3way_len("r3_sub_vm_depth_127", &sub_vm_defs, "dive", &hay_127, opts_huge, Some(1));
        let leaf_dfa = cg_sub_vm
            .bytecode
            .ltm_dfas
            .iter()
            .find(|d| d.uses_sub_vm && d.max_call_depth == 0)
            .expect("leaf lookahead site must compile to DFA with uses_sub_vm=true and max_call_depth=0");
        let mut b_ok = 10_000usize;
        assert!(matches!(
            run_ltm_dfa_winner(
                leaf_dfa,
                DfaInput {
                    input: "ay",
                    match_end: 2,
                    slice_ctx: SliceContext::full_document(),
                    rule_depth: 0,
                    max_depth: 100_000,
                    sub_vm_depth: MAX_SUB_VM_DEPTH - 1,
                },
                0,
                &mut b_ok,
            )
            .unwrap(),
            DfaWinner::Winner { branch: 1, end: 1, .. }
        ));
        let mut b_cap = 10_000usize;
        assert_eq!(
            run_ltm_dfa_winner(
                leaf_dfa,
                DfaInput {
                    input: "ay",
                    match_end: 2,
                    slice_ctx: SliceContext::full_document(),
                    rule_depth: 0,
                    max_depth: 100_000,
                    sub_vm_depth: MAX_SUB_VM_DEPTH,
                },
                0,
                &mut b_cap,
            )
            .unwrap(),
            DfaWinner::FallbackToVm(DfaFallbackReason::SubVmDepthLimit)
        );

        // Nested lookahead inside lookahead at `sub_vm_depth = MAX_SUB_VM_DEPTH - 1`.
        let nested_sub_vm_defs = [
            ("leaf", "'a' <?before [ '0' | <?before '0'> '1' ]> 'x' | 'a'", toka),
            ("dive", "'b' <?before <dive>> 'q' | 'b' | <leaf>", toka),
        ];
        assert_3way_max_depth(
            "r3_nested_lookahead_sub_vm_depth_127",
            &nested_sub_vm_defs,
            "dive",
            &hay_127,
            opts_huge,
        );

        // 6. Step-metered Unicode literal scans in `emit_literal_frontier` and `classify_sep_item`.
        let long_uni = "é".repeat(400);
        let g_uni_lit = make_grammar(&[
            ("top", &format!("'{long_uni}' | 'b'"), uni),
            ("sep", &format!("'a'+ % '{long_uni}' | 'b'"), uni),
        ]);
        let cg_uni = CompiledGrammar::compile(g_uni_lit).unwrap();
        for rule_name in ["top", "sep"] {
            let rid = cg_uni.name_to_id[rule_name];
            let RxNode::AltLongest(ref bs) = cg_uni.rules[rid.0 as usize].program.root else {
                panic!("expected AltLongest for {rule_name}");
            };
            let mut cache = DfaCompileCache::new(cg_uni.rules.len(), &cg_uni.name_to_id, None);
            let mut tiny = 5usize;
            assert!(
                matches!(
                    compile_dfa_site(
                        &cg_uni.rules,
                        &cg_uni.name_to_id,
                        DfaSiteKind::Alt { owner_rid: rid, active_flags: uni, branches: bs },
                        0,
                        None,
                        &mut tiny,
                        1,
                        &mut cache,
                    ),
                    Err(RegexRuntimeError::StepBudgetExceeded)
                ),
                "long Unicode literal scan in `{rule_name}` must charge step_budget"
            );
        }
    }

    #[test]
    fn wave12c_r4_audit_mixed_ascii_unicode_barrier_at_zero_and_ws_depth_parity() {
        use crate::regex::types::ParseErrorKind;

        let toka = RegexFlags { ratchet: true, ascii: true, ..RegexFlags::default() };
        let uni = RegexFlags { ratchet: true, ascii: false, ..RegexFlags::default() };
        let uni_nr = RegexFlags { ratchet: false, ascii: false, ..RegexFlags::default() };
        let opts_def = GrammarOptions::default();

        let assert_3way_len = |label: &str,
                               defs: &[(&str, &str, RegexFlags)],
                               start: &str,
                               hay: &str,
                               opts: GrammarOptions,
                               expected_len: Option<usize>|
         -> CompiledGrammar {
            let g = make_grammar(defs);
            let cg = CompiledGrammar::compile(g.clone()).unwrap();
            let cg_nd = cg.without_ltm_dfa();
            let (mut b1, mut b2, mut b3) = (opts.max_steps, opts.max_steps, opts.max_steps);
            let r1 = cg.parse_spans(start, hay, opts, &mut b1).map_err(|e| *e);
            let r2 = cg_nd.parse_spans(start, hay, opts, &mut b2).map_err(|e| *e);
            let (r3, _) = parse_grammar_spans(&g, start, hay, opts, &mut b3, false);
            assert_eq!(r1, r2, "{label}: DFA vs no-DFA mismatch on `{hay:?}`");
            assert_eq!(r1, r3, "{label}: DFA vs uncompiled mismatch on `{hay:?}`");
            assert_eq!(
                r1.as_ref().ok().map(|s| s.end - s.start),
                expected_len,
                "{label}: unexpected span length on `{hay:?}`: `{r1:?}`"
            );
            let (mut m1, mut m2) = (opts.max_steps, opts.max_steps);
            assert_eq!(
                cg.bytecode.match_rule_at(start, hay, 0, SliceContext::full_document(), opts, &mut m1),
                cg_nd.bytecode.match_rule_at(start, hay, 0, SliceContext::full_document(), opts, &mut m2),
                "{label}: match_rule_at DFA vs no-DFA mismatch on `{hay:?}`"
            );
            cg
        };

        let assert_3way_max_depth = |label: &str,
                                     defs: &[(&str, &str, RegexFlags)],
                                     start: &str,
                                     hay: &str,
                                     opts: GrammarOptions|
         -> CompiledGrammar {
            let g = make_grammar(defs);
            let cg = CompiledGrammar::compile(g.clone()).unwrap();
            let cg_nd = cg.without_ltm_dfa();
            let (mut b1, mut b2, mut b3) = (opts.max_steps, opts.max_steps, opts.max_steps);
            let r1 = cg.parse_spans(start, hay, opts, &mut b1).map_err(|e| *e);
            let r2 = cg_nd.parse_spans(start, hay, opts, &mut b2).map_err(|e| *e);
            let (r3, _) = parse_grammar_spans(&g, start, hay, opts, &mut b3, false);
            assert_eq!(r1, r2, "{label}: DFA vs no-DFA mismatch on `{hay:?}`");
            assert_eq!(r1, r3, "{label}: DFA vs uncompiled mismatch on `{hay:?}`");
            assert_eq!(
                r1.as_ref().unwrap_err().kind,
                ParseErrorKind::MaxDepth,
                "{label}: expected MaxDepth on `{hay:?}`, got `{r1:?}`"
            );
            let (mut m1, mut m2) = (opts.max_steps, opts.max_steps);
            assert_eq!(
                cg.bytecode.match_rule_at(start, hay, 0, SliceContext::full_document(), opts, &mut m1),
                cg_nd.bytecode.match_rule_at(start, hay, 0, SliceContext::full_document(), opts, &mut m2),
                "{label}: match_rule_at DFA vs no-DFA mismatch on `{hay:?}`"
            );
            cg
        };

        // 1. [A-R4-H1 / B-H2] Mixed :a / Unicode NFD guarded fallbacks across custom ws,
        //    WithFlags, default <ws>, AltOrdered, quant/sep_quant, and MAX_INLINE_DEPTH 4-wrapper chains.
        let nfd_ab = "ae\u{0301}b";
        let nfd_a = "ae\u{0301}";

        // 1a. Custom non-deterministic Unicode ws inside :a caller (and :a ws with inner [:!a 'é']).
        let cg_ws_uni = assert_3way_len(
            "r4_mixed_custom_ws_uni_nfd",
            &[
                ("ws", "'é'+ | 'é'", uni_nr),
                ("top", "'a' <ws> 'b' | 'a'", toka),
            ],
            "top",
            nfd_ab,
            opts_def,
            Some(nfd_ab.len()),
        );
        assert!(
            !cg_ws_uni.bytecode.ltm_dfas.first().expect("custom ws DFA").all_ascii_mode,
            "custom Unicode ws guarded fallback must clear all_ascii_mode"
        );
        let cg_ws_wf = assert_3way_len(
            "r4_mixed_custom_ws_withflags_nfd",
            &[
                ("ws", "[:!a 'é']+ | [:!a 'é']", RegexFlags { ascii: true, ..RegexFlags::default() }),
                ("top", "'a' <ws> 'b' | 'a'", toka),
            ],
            "top",
            nfd_ab,
            opts_def,
            Some(nfd_ab.len()),
        );
        assert!(
            !cg_ws_wf.bytecode.ltm_dfas.first().expect("custom ws WithFlags DFA").all_ascii_mode,
            "custom :a ws containing [:!a ...] must clear all_ascii_mode"
        );

        // 1b. WithFlags [:!a 'é'] behind lookahead, default <ws>, quant, and sep_quant.
        let cg_la_wf = assert_3way_len(
            "r4_mixed_lookahead_withflags_nfd",
            &[("top", "'a' <?before 'e'> [:!a 'é'] 'b' | 'a'", toka)],
            "top",
            nfd_ab,
            opts_def,
            Some(nfd_ab.len()),
        );
        assert!(
            !cg_la_wf.bytecode.ltm_dfas.first().expect("lookahead WithFlags DFA").all_ascii_mode,
            "tail-guarded fallback with [:!a ...] must clear all_ascii_mode"
        );
        let cg_def_ws_wf = assert_3way_len(
            "r4_mixed_default_ws_withflags_nfd",
            &[
                ("p", "':'", toka),
                ("top", "<p> <ws> [:!a 'é'] 'b' | ':'", toka),
            ],
            "top",
            ":e\u{0301}b",
            opts_def,
            Some(":e\u{0301}b".len()),
        );
        assert!(
            !cg_def_ws_wf.bytecode.ltm_dfas.first().expect("default ws WithFlags DFA").all_ascii_mode,
            "default <ws> guarded fallback with [:!a ...] tail must clear all_ascii_mode"
        );
        let cg_quant_wf = assert_3way_len(
            "r4_mixed_quant_withflags_nfd",
            &[("top", "'a' [ [:!a 'é'] 'b' ]+ | 'a'", toka)],
            "top",
            nfd_ab,
            opts_def,
            Some(nfd_ab.len()),
        );
        assert!(
            !cg_quant_wf.bytecode.ltm_dfas.first().expect("quant WithFlags DFA").all_ascii_mode,
            "quant guarded fallback with [:!a ...] must clear all_ascii_mode"
        );
        let cg_sep_wf = assert_3way_len(
            "r4_mixed_sep_quant_withflags_nfd",
            &[("top", "'a' [ [:!a 'é'] 'b' ]+ % ',' | 'a'", toka)],
            "top",
            nfd_ab,
            opts_def,
            Some(nfd_ab.len()),
        );
        assert!(
            !cg_sep_wf.bytecode.ltm_dfas.first().expect("sep quant WithFlags DFA").all_ascii_mode,
            "sep_quant guarded fallback with [:!a ...] must clear all_ascii_mode"
        );

        // 1c. AltOrdered guarded fallback with [:!a 'é'].
        let cg_ord_wf = assert_3way_len(
            "r4_mixed_alt_ordered_withflags_nfd",
            &[("top", "'a' [ [:!a 'é'] 'b' || [:!a 'é'] ] | 'a'", toka)],
            "top",
            nfd_a,
            opts_def,
            Some(nfd_a.len()),
        );
        assert!(
            !cg_ord_wf.bytecode.ltm_dfas.first().expect("AltOrdered WithFlags DFA").all_ascii_mode,
            "AltOrdered guarded fallback with [:!a ...] must clear all_ascii_mode"
        );
        assert_3way_len(
            "r4_mixed_alt_ordered_withflags_nfd_ab",
            &[("top", "'a' [ [:!a 'é'] 'b' || [:!a 'é'] ] | 'a'", toka)],
            "top",
            nfd_ab,
            opts_def,
            Some(nfd_ab.len()),
        );

        // 1d. MAX_INLINE_DEPTH 4-wrapper chain in :a ending in Unicode leaf (and :a leaf with [:!a 'é']).
        let defs_4wrap_uni = [
            ("leaf", "'é' 'b'", uni),
            ("w4", "<leaf>", toka),
            ("w3", "<w4>", toka),
            ("w2", "<w3>", toka),
            ("w1", "<w2>", toka),
            ("top", "'a' <w1> | 'a'", toka),
        ];
        let cg_4wrap = assert_3way_len(
            "r4_mixed_4wrap_uni_nfd",
            &defs_4wrap_uni,
            "top",
            nfd_ab,
            opts_def,
            Some(nfd_ab.len()),
        );
        assert!(
            !cg_4wrap.bytecode.ltm_dfas.first().expect("4-wrapper chain DFA").all_ascii_mode,
            "depth-capped Unicode subrule guarded fallback must clear all_ascii_mode"
        );
        let defs_4wrap_wf = [
            ("leaf", "[:!a 'é']", toka),
            ("w4", "<leaf>", toka),
            ("w3", "<w4>", toka),
            ("w2", "<w3>", toka),
            ("w1", "<w2>", toka),
            ("top", "'a' <w1> | 'a'", toka),
        ];
        let cg_4wrap_wf = assert_3way_len(
            "r4_mixed_4wrap_withflags_nfd",
            &defs_4wrap_wf,
            "top",
            nfd_a,
            opts_def,
            Some(nfd_a.len()),
        );
        assert!(
            !cg_4wrap_wf.bytecode.ltm_dfas.first().expect("4-wrapper WithFlags DFA").all_ascii_mode,
            "depth-capped :a leaf with [:!a ...] must clear all_ascii_mode"
        );

        // 2. [B-H1 / A-R4-H2] barrier_at_zero counterexamples.
        let opts_1 = GrammarOptions { max_depth: 1, ..GrammarOptions::default() };
        let opts_2 = GrammarOptions { max_depth: 2, ..GrammarOptions::default() };

        // 2a. Lookahead + Goal (max_depth = 1).
        assert_3way_max_depth(
            "r4_barrier_lookahead_goal_max_depth_1",
            &[
                ("r2", "'y'", toka),
                ("r1", "<r2>", toka),
                ("top", "'a' <?before 'y'> ('' ~ ')' <r1>) 'z' | 'a'", toka),
            ],
            "top",
            "ay",
            opts_1,
        );
        assert_3way_max_depth(
            "r4_barrier_lookahead_goal_opt_open_max_depth_1",
            &[
                ("r2", "'y'", toka),
                ("r1", "<r2>", toka),
                ("top", "'a' <?before 'y'> ('x'? ~ ')' <r1>) 'z' | 'a'", toka),
            ],
            "top",
            "ay",
            opts_1,
        );
        assert_3way_max_depth(
            "r4_barrier_lookahead_goal_rule_open_max_depth_1",
            &[
                ("r2", "'x'", toka),
                ("r1", "<r2>", toka),
                ("top", "'a' <?before 'y'> (<r1> ~ ')' 'z') | 'a'", toka),
            ],
            "top",
            "ay",
            opts_1,
        );
        assert_3way_max_depth(
            "r4_barrier_lookahead_goal_entry_max_depth_1",
            &[
                ("r", "'y'", toka),
                ("top", "'a' <?before 'y'> ('' ~ ')' <r>) 'z' | 'a'", toka),
                ("entry", "<top>", toka),
            ],
            "entry",
            "ay",
            opts_1,
        );
        assert_3way_len(
            "r4_barrier_lookahead_goal_wrapped_match",
            &[("top", "'a' <?before 'y'> ('' ~ ')' 'y') 'z' | 'a'", toka)],
            "top",
            "ay)z",
            opts_def,
            Some(4),
        );

        // 2b. <?r> + Goal (max_depth = 2).
        assert_3way_max_depth(
            "r4_barrier_zw_subrule_goal_max_depth_2",
            &[
                ("r", "'y'", toka),
                ("d2", "'y'", toka),
                ("d1", "<d2>", toka),
                ("d0", "<d1>", toka),
                ("top", "'a' <?r> ('' ~ ')' <d0>) 'z' | 'a'", toka),
            ],
            "top",
            "ay",
            opts_2,
        );
        assert_3way_max_depth(
            "r4_barrier_zw_subrule_goal_entry_max_depth_2",
            &[
                ("r", "'y'", toka),
                ("d1", "'y'", toka),
                ("d0", "<d1>", toka),
                ("top", "'a' <?r> ('' ~ ')' <d0>) 'z' | 'a'", toka),
                ("entry", "<top>", toka),
            ],
            "entry",
            "ay",
            opts_2,
        );

        // 2c. Default <ws> + Goal (max_depth = 1).
        assert_3way_max_depth(
            "r4_barrier_default_ws_goal_max_depth_1",
            &[
                ("r2", "':'", toka),
                ("r1", "<r2>", toka),
                ("top", "'a' <ws> ('' ~ ')' <r1>) 'z' | 'a'", toka),
            ],
            "top",
            "a:",
            opts_1,
        );
        assert_3way_len(
            "r4_barrier_default_ws_goal_match",
            &[("top", "'a' <ws> ('' ~ ')' ':') 'z' | 'a'", toka)],
            "top",
            "a:)z",
            opts_def,
            Some(4),
        );

        // 2d. Wrapped ('y'*?), (::: 'y'), and ('' ~ ')' 'y') behind lookahead and <ws>.
        assert_3way_len(
            "r4_barrier_wrapped_lazy_lookahead",
            &[("top", "'a' <?before 'y'> ('y'*?) 'z' | 'a'", toka)],
            "top",
            "ayyz",
            opts_def,
            Some(4),
        );
        assert_3way_len(
            "r4_barrier_wrapped_commit_rule_lookahead",
            &[("top", "'a' <?before 'y'> (::: 'y') 'z' | 'a'", toka)],
            "top",
            "ayz",
            opts_def,
            Some(3),
        );
        assert_3way_len(
            "r4_barrier_wrapped_commit_rule_fail_cut",
            &[("top", "'a' <?before 'q'> (::: 'y') 'z' | 'a'", toka)],
            "top",
            "aq",
            opts_def,
            None,
        );
        assert_3way_len(
            "r4_barrier_wrapped_goal_empty_open_fallback",
            &[("top", "'a' <?before 'y'> ('' ~ ')' 'y') 'z' | 'a'", toka)],
            "top",
            "ay",
            opts_def,
            Some(1),
        );
        assert_3way_len(
            "r4_barrier_wrapped_goal_empty_open_failgoal",
            &[("top", "'a' <?before 'y'> ('' ~ ')' 'y') 'z' | 'b'", toka)],
            "top",
            "ay",
            opts_def,
            None,
        );

        // 2e. Overridden <digit> (`:: 'y'`) and custom `ws` (`:: 'y'`).
        assert_3way_len(
            "r4_barrier_overridden_digit_commit_match",
            &[
                ("digit", ":: 'y'", toka),
                ("top", "'a' <?before 'y'> <digit> 'z' | 'a'", toka),
            ],
            "top",
            "ayz",
            opts_def,
            Some(3),
        );
        assert_3way_len(
            "r4_barrier_overridden_digit_commit_non_z",
            &[
                ("digit", ":: 'y'", toka),
                ("top", "'a' <?before 'q'> <digit> 'z' | 'a'", toka),
            ],
            "top",
            "aq",
            opts_def,
            Some(1),
        );
        assert_3way_len(
            "r4_barrier_custom_ws_commit_match",
            &[
                ("ws", ":: 'y'", toka),
                ("top", "'a' <?before 'y'> <ws> 'z' | 'a'", toka),
            ],
            "top",
            "ayz",
            opts_def,
            Some(3),
        );

        // 2f. `<ws> ('-'*?) 'z'` on `"a-z"` (must not lower `<ws>` to `\s+`).
        assert_3way_len(
            "r4_barrier_ws_wrapped_lazy_dash_z",
            &[("top", "'a' <ws> ('-'*?) 'z' | 'a'", toka)],
            "top",
            "a-z",
            opts_def,
            Some(3),
        );
        assert_3way_len(
            "r4_barrier_ws_wrapped_lazy_multi_dash_z",
            &[("top", "'a' <ws> ('-'*?) 'z' | 'a'", toka)],
            "top",
            "a--z",
            opts_def,
            Some(4),
        );

        // 2g. `$<first>=[ 'a' [ ('y'*?) 'z' || 'y' ] ] | $<second>=[ 'a' 'y' ]`
        //     must select `$<second>` (decl_len = 2) rather than `$<first>` (barrier at decl_len = 1).
        {
            let defs_alt = [(
                "top",
                "$<first>=[ 'a' [ ('y'*?) 'z' || 'y' ] ] | $<second>=[ 'a' 'y' ]",
                toka,
            )];
            let g_alt = make_grammar(&defs_alt);
            let cg_alt = CompiledGrammar::compile(g_alt.clone()).unwrap();
            let cg_alt_nd = cg_alt.without_ltm_dfa();
            let (mut b1, mut b2, mut b3) = (opts_def.max_steps, opts_def.max_steps, opts_def.max_steps);
            let r1 = cg_alt.parse_spans("top", "ay", opts_def, &mut b1).unwrap();
            let r2 = cg_alt_nd.parse_spans("top", "ay", opts_def, &mut b2).unwrap();
            let (r3, _) = parse_grammar_spans(&g_alt, "top", "ay", opts_def, &mut b3, false);
            let r3 = r3.unwrap();
            assert_eq!(r1, r2, "r4_barrier_alt_ordered_disjointness DFA vs no-DFA mismatch");
            assert_eq!(r1, r3, "r4_barrier_alt_ordered_disjointness DFA vs uncompiled mismatch");
            assert!(
                r1.captures.contains_key("second") && !r1.captures.contains_key("first"),
                "expected $<second> to win LTM over barriered $<first>, got captures `{:?}`",
                r1.captures
            );
        }

        // 2h. Non-tail inlined subrule with nullable prefix before lazy quant (`TailInfo::prepend` + `outer_stop_first`).
        assert_3way_len(
            "r4_barrier_non_tail_nullable_before_lazy_plus",
            &[
                ("sub", "<ws> 'x'? '-'+?", toka),
                ("top", "'a' <sub> 'z' | 'a'", toka),
            ],
            "top",
            "a-z",
            opts_def,
            Some(3),
        );

        // 2i. Multi-nullable AltLongest and min == 0 nullable-body Quant barriers.
        assert_3way_len(
            "r4_barrier_multi_nullable_alt_longest",
            &[("top", "'a' <ws> [ '-'? | '+'? ] 'z' | 'a'", toka)],
            "top",
            "a-z",
            opts_def,
            Some(3),
        );
        assert_3way_len(
            "r4_barrier_nullable_body_star_quant",
            &[("top", "'a' <ws> ('-'?)* 'z' | 'a'", toka)],
            "top",
            "a-z",
            opts_def,
            Some(3),
        );

        // 3. [A-R4-H3] 6-deep rule chain behind default `<ws>` on `"a:"` at `max_depth = 5`.
        let defs_ws_6 = [
            ("r6", "'w'", toka),
            ("r5", "<r6>", toka),
            ("r4", "<r5>", toka),
            ("r3", "<r4>", toka),
            ("r2", "<r3>", toka),
            ("r1", "<r2>", toka),
            ("top", "'a' <ws> <r1> | 'a'", toka),
        ];
        let opts_5 = GrammarOptions { max_depth: 5, ..GrammarOptions::default() };
        let opts_6 = GrammarOptions { max_depth: 6, ..GrammarOptions::default() };
        let cg_ws_6 = assert_3way_max_depth("r4_ws_6deep_max_depth_5", &defs_ws_6, "top", "a:", opts_5);
        let ws_6_dfa = cg_ws_6.bytecode.ltm_dfas.first().expect("6-deep default ws site must compile to DFA");
        assert!(
            ws_6_dfa.max_call_depth >= 6,
            "default <ws> fast return must record ti.min_call_depth >= 6, got {}",
            ws_6_dfa.max_call_depth
        );
        assert_3way_len("r4_ws_6deep_max_depth_6", &defs_ws_6, "top", "a:", opts_6, Some(1));
        assert_3way_len("r4_ws_6deep_max_depth_6_match", &defs_ws_6, "top", "a w", opts_6, Some(3));

        // 4. [A-R4-M1] Deep > 255 rule chain exercising cached `max_depth_delta` cap without u8 saturation.
        {
            let mut owned_defs: Vec<(String, String)> = Vec::with_capacity(520);
            owned_defs.push(("r000".to_string(), "'w'".to_string()));
            for i in 1..260usize {
                owned_defs.push((format!("r{i:03}"), format!("<r{:03}>", i - 1)));
            }
            for i in 0..260usize {
                owned_defs.push((
                    format!("site_{i:03}"),
                    format!("'a' <?before 'y'> <r{i:03}> | 'a'"),
                ));
            }
            let mut g_deep = BTreeMap::new();
            for (name, pat) in &owned_defs {
                g_deep.insert(name.clone(), Arc::new(RegexProgram::compile(pat, toka).unwrap()));
            }
            let mut compile_budget = 20_000_000usize;
            let cg_deep = CompiledGrammar::compile_budgeted(g_deep.clone(), &mut compile_budget).unwrap();
            let cg_deep_nd = cg_deep.without_ltm_dfa();
            assert!(
                cg_deep.bytecode.ltm_dfas.iter().any(|d| d.max_call_depth == 249),
                "expected site_248 DFA to reach exact max_call_depth = 249"
            );
            assert!(
                cg_deep.bytecode.ltm_dfas.iter().all(|d| d.max_call_depth <= 249),
                "no DFA may saturate max_call_depth past MAX_FIRST_DEPTH_DELTA = 249"
            );

            // `site_259` has depth 260 (> MAX_FIRST_DEPTH_DELTA = 249): must fail closed on
            // `conservative_first_info` and preserve MaxDepth at `max_depth = 256` (no u8::MAX saturation).
            let opts_256 = GrammarOptions {
                max_depth: 256,
                max_steps: 2_000_000,
                ..GrammarOptions::default()
            };
            let (mut b1, mut b2, mut b3) = (opts_256.max_steps, opts_256.max_steps, opts_256.max_steps);
            let r1 = cg_deep.parse_spans("site_259", "ay", opts_256, &mut b1).map_err(|e| *e);
            let r2 = cg_deep_nd.parse_spans("site_259", "ay", opts_256, &mut b2).map_err(|e| *e);
            let (r3, _) = parse_grammar_spans(&g_deep, "site_259", "ay", opts_256, &mut b3, false);
            assert_eq!(r1, r2, "r4_deep_260_max_depth_256 DFA vs no-DFA mismatch");
            assert_eq!(r1, r3, "r4_deep_260_max_depth_256 DFA vs uncompiled mismatch");
            assert_eq!(r1.unwrap_err().kind, ParseErrorKind::MaxDepth);

            // `site_248` has depth 249 (exact MAX_FIRST_DEPTH_DELTA): MaxDepth at 248, match len 1 at 249.
            let opts_248 = GrammarOptions {
                max_depth: 248,
                max_steps: 2_000_000,
                ..GrammarOptions::default()
            };
            let (mut b1, mut b2, mut b3) = (opts_248.max_steps, opts_248.max_steps, opts_248.max_steps);
            let r1 = cg_deep.parse_spans("site_248", "ay", opts_248, &mut b1).map_err(|e| *e);
            let r2 = cg_deep_nd.parse_spans("site_248", "ay", opts_248, &mut b2).map_err(|e| *e);
            let (r3, _) = parse_grammar_spans(&g_deep, "site_248", "ay", opts_248, &mut b3, false);
            assert_eq!(r1, r2, "r4_deep_249_max_depth_248 DFA vs no-DFA mismatch");
            assert_eq!(r1, r3, "r4_deep_249_max_depth_248 DFA vs uncompiled mismatch");
            assert_eq!(r1.unwrap_err().kind, ParseErrorKind::MaxDepth);

            let opts_249 = GrammarOptions {
                max_depth: 249,
                max_steps: 2_000_000,
                ..GrammarOptions::default()
            };
            let (mut b1, mut b2, mut b3) = (opts_249.max_steps, opts_249.max_steps, opts_249.max_steps);
            let r1 = cg_deep.parse_spans("site_248", "ay", opts_249, &mut b1).map_err(|e| *e);
            let r2 = cg_deep_nd.parse_spans("site_248", "ay", opts_249, &mut b2).map_err(|e| *e);
            let (r3, _) = parse_grammar_spans(&g_deep, "site_248", "ay", opts_249, &mut b3, false);
            assert_eq!(r1, r2, "r4_deep_249_max_depth_249 DFA vs no-DFA mismatch");
            assert_eq!(r1, r3, "r4_deep_249_max_depth_249 DFA vs uncompiled mismatch");
            assert_eq!(r1.unwrap().end, 1);
        }
    }

    #[test]
    fn wave12c_phase2a_flat_cst_arena_layout_parity_and_accessors() {
        use crate::regex::{FlatCap, FlatCst, FlatCstNode, FLAT_ALIAS_NONE};

        // 1. Layout invariants.
        assert_eq!(core::mem::size_of::<FlatCstNode>(), 32);
        assert_eq!(core::mem::size_of::<FlatCap>(), 12);
        assert!(core::mem::size_of::<FlatCst>() <= 64);

        // 2. Rich grammar exercising proto dispatch, sym literals, backtracking discard,
        //    named-capture aliasing undo, capture boundary overrides, and non-zero `&` driver.
        let tok = RegexFlags { ratchet: true, ..RegexFlags::default() };
        let rule = RegexFlags { ratchet: true, sigspace: true, ..RegexFlags::default() };
        let def = RegexFlags::default();
        let mut g = make_grammar(&[
            ("ws", r#"\s*"#, tok),
            ("top", r#"<stmt>+ % ';' <.ws> $"#, def),
            ("stmt", r#"<*>"#, def),
            ("stmt:sym<bt>", r#"$<first>=<ident> 'NOPE' || $<ok>=<ident> ':' <conj_val>"#, def),
            ("stmt:sym<clip>", r#"'[' <( <ident> )> ']'"#, def),
            ("conj_val", r#"[ <alpha>+ & $<exact>='foo' ]"#, def),
            ("ident", r#"<alpha> <alnum>*"#, tok),
            ("expr", r#"'(' <expr> ')' | <digit>+ | <ident>"#, def),
        ]);
        g.insert(
            "stmt:sym<let>".to_string(),
            Arc::new(
                RegexProgram::compile_with_sym(
                    r#"<sym> $<lhs>=<ident> '=' <expr>"#,
                    rule,
                    Some("let"),
                )
                .unwrap(),
            ),
        );
        let cg = CompiledGrammar::compile(g).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        let opts = GrammarOptions::default();

        // Accessor checks: `rule_name`, `rule_sym_literal`, `str_at`.
        let let_id = cg.rule_id("stmt:sym<let>").unwrap();
        assert_eq!(cg.rule_name(let_id), Some("stmt:sym<let>"));
        assert_eq!(cg.rule_sym_literal(let_id), Some("let"));
        let ident_id = cg.rule_id("ident").unwrap();
        assert_eq!(cg.rule_name(ident_id), Some("ident"));
        assert_eq!(cg.rule_sym_literal(ident_id), None);
        assert_eq!(cg.rule_name(RuleId(u32::MAX)), None);
        assert_eq!(cg.rule_sym_literal(RuleId(u32::MAX)), None);
        assert_eq!(cg.str_at(u32::MAX), None);

        for hay in [
            "let x = (42)",
            "abc:foo",
            "[hello]",
            "let a = 1;abc:foo;[bar]",
        ] {
            let (mut b1, mut b2, mut b3) = (200_000usize, 200_000usize, 200_000usize);
            let flat = cg.parse_flat_cst("top", hay, opts, &mut b1).unwrap().unwrap();
            let from_flat = cg
                .flat_cst_to_span_node(&flat, opts.max_alloc_bytes)
                .unwrap();
            let direct = cg.parse_spans("top", hay, opts, &mut b2).unwrap();
            let nodfa = cg_nd.parse_spans("top", hay, opts, &mut b3).unwrap();

            assert_eq!(from_flat, direct, "FlatCst conversion mismatch on `{hay}`");
            assert_eq!(direct, nodfa, "DFA vs no-DFA mismatch on `{hay}`");

            // Verify BFS invariants on the compacted arena.
            assert_eq!(flat.root, 0);
            assert!(!flat.nodes.is_empty());
            for (idx, node) in flat.nodes.iter().enumerate() {
                assert!(cg.rule_name(RuleId(node.rule_id)).is_some());
                if node.alias_id != FLAT_ALIAS_NONE {
                    assert!(cg.str_at(node.alias_id).is_some());
                }
                let child_start = node.first_child as usize;
                let child_end = child_start + node.child_count as usize;
                assert!(child_end <= flat.nodes.len());
                if node.child_count > 0 {
                    assert!(child_start > idx);
                }
                let cap_start = node.first_cap as usize;
                let cap_end = cap_start + node.cap_count as usize;
                assert!(cap_end <= flat.caps.len());
                for cap in flat.caps(node) {
                    assert!(cg.str_at(cap.name_id).is_some());
                    assert!(cap.start <= cap.end);
                    assert!(cap.end as usize <= hay.len());
                }
            }
        }

        // Verify `flat_cst_to_span_node` enforces `max_alloc_bytes` and handles deep trees iteratively.
        let deep_hay = format!("{}9{}", "(".repeat(250), ")".repeat(250));
        let deep_opts = GrammarOptions { max_depth: 512, max_steps: 2_000_000, ..opts };
        let mut b_deep = deep_opts.max_steps;
        let deep_flat = cg
            .parse_flat_cst("expr", &deep_hay, deep_opts, &mut b_deep)
            .unwrap()
            .unwrap();
        assert!(deep_flat.nodes.len() > 250);
        let deep_span = cg
            .flat_cst_to_span_node(&deep_flat, deep_opts.max_alloc_bytes)
            .unwrap();
        assert_eq!((deep_span.start, deep_span.end), (0, deep_hay.len()));
        assert!(matches!(
            cg.flat_cst_to_span_node(&deep_flat, 64),
            Err(RegexRuntimeError::OutputLimitExceeded(64))
        ));
    }

    #[test]
    fn wave12c_phase2a_grammar_inspect_disassemble_and_reject_reasons() {
        use crate::regex::{DfaRejectReason, DfaSiteInspectKind};

        let toka = RegexFlags { ratchet: true, ascii: true, ..RegexFlags::default() };
        let mut g = make_grammar(&[
            ("tok", "<*>", toka),
            ("tok:sym<id>", "<alpha>+", toka),
            ("tok:sym<num>", "<digit>+", toka),
            ("op", "'->' | '==' | '='", toka),
            ("cut_alt", "'a' :: 'b' | 'c'", toka),
            ("unroll_alt", "'a'**0..200 | 'b'", toka),
            ("conj_alt", "[ 'a' & 'a' ] | 'b'", toka),
            ("single_proto", "<*>", toka),
            ("single_proto:sym<only>", "'only'", toka),
            ("param_proto", "<*>", toka),
            ("dedup_a", "'x'+ '1'", toka),
            ("dedup_b", "'x'+ '2'", toka),
        ]);
        g.insert(
            "tok:sym<fn>".to_string(),
            Arc::new(RegexProgram::compile_with_sym("<sym> >>", toka, Some("fn")).unwrap()),
        );
        g.insert(
            "param_proto:sym<p>".to_string(),
            Arc::new(RegexProgram::compile_with_params("$p", toka, &["p"]).unwrap()),
        );
        g.insert(
            "param_proto:sym<q>".to_string(),
            Arc::new(RegexProgram::compile("'q'", toka).unwrap()),
        );

        let cg = CompiledGrammar::compile(g).unwrap();
        let insp = cg.inspect();

        assert!(insp.dfa_heap_bytes > 0);
        assert!(insp.bytecode_ops > 0);
        assert_eq!(insp.rules.len(), cg.rule_count());

        let tok_rule = insp.rules.iter().find(|r| r.name == "tok").unwrap();
        assert_eq!(tok_rule.proto_candidates.len(), 3);
        let fn_rule = insp.rules.iter().find(|r| r.name == "tok:sym<fn>").unwrap();
        assert_eq!(fn_rule.sym_literal.as_deref(), Some("fn"));

        // Compiled ProtoDispatch site.
        let tok_site = insp
            .dfa_sites
            .iter()
            .find(|s| s.owner_rule == "tok" && s.site_kind == DfaSiteInspectKind::ProtoDispatch)
            .unwrap();
        assert!(tok_site.reject_reason.is_none());
        let tok_tbl = tok_site.table.as_ref().unwrap();
        assert!(tok_tbl.num_classes >= 2);
        assert!(tok_tbl.state_count >= 2);
        assert_eq!(tok_tbl.branches.len(), 3);
        assert!(tok_tbl.all_ascii_mode);
        assert!(tok_tbl.branches.iter().any(|b| b.guard_mask != 0));

        // Compiled AltLongest site.
        let op_site = insp
            .dfa_sites
            .iter()
            .find(|s| s.owner_rule == "op" && s.site_kind == DfaSiteInspectKind::AltLongest)
            .unwrap();
        assert!(op_site.table.is_some());
        assert!(op_site.reject_reason.is_none());

        // Structured rejection reasons.
        let cut_site = insp
            .dfa_sites
            .iter()
            .find(|s| s.owner_rule == "cut_alt")
            .unwrap();
        assert!(cut_site.table.is_none());
        assert_eq!(cut_site.reject_reason, Some(DfaRejectReason::HasCut));

        let single_site = insp
            .dfa_sites
            .iter()
            .find(|s| s.owner_rule == "single_proto")
            .unwrap();
        assert_eq!(
            single_site.reject_reason,
            Some(DfaRejectReason::BranchCountOutOfRange { count: 1 })
        );

        let param_site = insp
            .dfa_sites
            .iter()
            .find(|s| s.owner_rule == "param_proto")
            .unwrap();
        assert_eq!(
            param_site.reject_reason,
            Some(DfaRejectReason::ParameterizedCandidate {
                rule: "param_proto:sym<p>".to_string(),
            })
        );

        let unroll_site = insp
            .dfa_sites
            .iter()
            .find(|s| s.owner_rule == "unroll_alt")
            .unwrap();
        assert!(unroll_site.table.is_none());
        assert!(matches!(
            unroll_site.reject_reason,
            Some(DfaRejectReason::QuantUnrollLimit { .. })
        ));

        let conj_site = insp
            .dfa_sites
            .iter()
            .find(|s| s.owner_rule == "conj_alt")
            .unwrap();
        assert!(conj_site.table.is_none());
        assert_eq!(
            conj_site.reject_reason,
            Some(DfaRejectReason::UnsupportedNode { kind: "conj-longest" })
        );

        // `without_ltm_dfa()` inspection reports `Disabled` on previously compiled sites.
        let cg_nd = cg.without_ltm_dfa();
        let insp_nd = cg_nd.inspect();
        assert_eq!(insp_nd.dfa_heap_bytes, 0);
        let tok_site_nd = insp_nd
            .dfa_sites
            .iter()
            .find(|s| s.owner_rule == "tok")
            .unwrap();
        assert!(tok_site_nd.table.is_none());
        assert_eq!(tok_site_nd.reject_reason, Some(DfaRejectReason::Disabled));

        // `Display` formatting for `DfaRejectReason`.
        assert!(!format!("{}", DfaRejectReason::Disabled).is_empty());
        assert!(!format!("{}", DfaRejectReason::HasCut).is_empty());
        assert!(!format!("{}", DfaRejectReason::DfaStateLimit { limit: 256 }).is_empty());

        // `disassemble_rule` works on proto, alt, and fast-quant deduped rules.
        for name in ["tok", "op", "dedup_a", "dedup_b"] {
            let dis = cg.disassemble_rule(name).unwrap();
            assert!(dis.contains(name), "disassembly for `{name}` missing rule name: {dis}");
            assert!(dis.contains("0000") || dis.contains(':'));
        }
        assert!(cg.disassemble_rule("missing_rule").is_none());
    }

    #[test]
    fn wave12c_phase2a_dfa_telemetry_and_trace_metrics() {
        use crate::regex::MAX_DFA_TELEMETRY_SAMPLES;

        let toka = RegexFlags { ratchet: true, ascii: true, ..RegexFlags::default() };
        let uni = RegexFlags { ratchet: true, ..RegexFlags::default() };
        let g = make_grammar(&[
            ("tok", "<*>", toka),
            ("tok:sym<fn>", "'fn' >>", toka),
            ("tok:sym<id>", "<alpha>+", toka),
            ("tok:sym<ws>", "' '+", toka),
            ("cut_alt", "'a' :: 'b' | 'c'", toka),
            ("leaf", "'x' | 'y'", toka),
            ("wrap", "<leaf> 'z' | 'q'", toka),
            ("outer_wrap", "<wrap>", toka),
            ("uni_alt", "'café' | <alpha>+", uni),
            ("top", "<tok>+", toka),
            ("many_cuts", "<cut_alt>+", toka),
        ]);
        let cg = CompiledGrammar::compile(g).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        let opts = GrammarOptions::default();

        // 1. Hot DFA execution records attempts and fast-path hits with zero fallbacks.
        let hay = "fn alpha fn beta";
        let (mut b1, mut b2) = (200_000usize, 200_000usize);
        let (res_tel, tel) = cg
            .parse_spans_with_telemetry("top", hay, opts, &mut b1)
            .unwrap();
        let res_plain = cg.parse_spans("top", hay, opts, &mut b2);
        assert_eq!(res_tel.unwrap(), res_plain.unwrap());
        assert!(tel.dfa_attempts > 0);
        assert!(tel.dfa_fast_pure + tel.dfa_fast_single + tel.dfa_ranked_multi > 0);
        assert_eq!(tel.vm_fallbacks, 0);
        assert!(tel.fallback_samples.is_empty());

        // 2. Disabled DFA records `DfaDisabled` fallbacks.
        let mut b_nd = 200_000usize;
        let (res_nd, tel_nd) = cg_nd
            .parse_spans_with_telemetry("top", hay, opts, &mut b_nd)
            .unwrap();
        assert!(res_nd.is_ok());
        assert!(
            tel_nd
                .fallback_by_reason
                .get(DfaFallbackReason::DfaDisabled.as_str())
                .copied()
                .unwrap_or(0)
                > 0
        );
        assert!(tel_nd
            .fallback_samples
            .iter()
            .any(|s| s.reason == DfaFallbackReason::DfaDisabled));

        // 3. Cut-rejected site records `NoDfaForSite` and respects `MAX_DFA_TELEMETRY_SAMPLES`.
        let many_c = "c".repeat(MAX_DFA_TELEMETRY_SAMPLES + 64);
        let mut b_cut = 500_000usize;
        let (res_cut, tel_cut) = cg
            .parse_spans_with_telemetry("many_cuts", &many_c, opts, &mut b_cut)
            .unwrap();
        assert!(res_cut.is_ok());
        assert!(
            tel_cut
                .fallback_by_reason
                .get(DfaFallbackReason::NoDfaForSite.as_str())
                .copied()
                .unwrap_or(0)
                > MAX_DFA_TELEMETRY_SAMPLES
        );
        assert_eq!(tel_cut.fallback_samples.len(), MAX_DFA_TELEMETRY_SAMPLES);

        // 4. Combining mark after dead transition triggers Unicode fallback attribution.
        let mut b_uni = 200_000usize;
        let (res_uni, tel_uni) = cg
            .parse_spans_with_telemetry("uni_alt", "café\u{0301}", opts, &mut b_uni)
            .unwrap();
        assert!(res_uni.is_ok());
        assert!(tel_uni.vm_fallbacks > 0);

        // 5. Tight `max_depth` triggers `RuleDepthLimit` fallback attribution.
        let tight_depth = GrammarOptions { max_depth: 1, ..opts };
        let mut b_depth = 200_000usize;
        let (res_depth, tel_depth) = cg
            .parse_spans_with_telemetry("outer_wrap", "q", tight_depth, &mut b_depth)
            .unwrap();
        assert!(res_depth.is_ok());
        assert!(
            tel_depth
                .fallback_by_reason
                .get(DfaFallbackReason::RuleDepthLimit.as_str())
                .copied()
                .unwrap_or(0)
                > 0
        );

        // 6. `TraceEvent::{steps_used, alloc_bytes}` progression is monotonic and non-zero.
        let init_budget = 200_000usize;
        let mut b_tr = init_budget;
        let (res_tr, trace) = cg.parse_spans_traced("top", hay, opts, &mut b_tr, true);
        assert!(res_tr.is_ok());
        assert!(!trace.is_empty());
        let mut prev_steps = 0usize;
        let mut prev_alloc = 0usize;
        for ev in &trace {
            assert!(ev.steps_used >= prev_steps, "steps_used went backwards");
            assert!(ev.alloc_bytes >= prev_alloc, "alloc_bytes went backwards");
            prev_steps = ev.steps_used;
            prev_alloc = ev.alloc_bytes;
        }
        let last = trace.last().unwrap();
        assert!(last.steps_used > 0);
        assert!(last.steps_used <= init_budget - b_tr);
        assert!(last.alloc_bytes > 0);
    }

    #[test]
    fn wave12c_stage2a_flat_cst_to_span_node_rejects_cycles_dags_and_oob() {
        use crate::regex::{FlatCap, FlatCst, FlatCstNode, FLAT_ALIAS_NONE};

        let def = RegexFlags::default();
        let g = make_grammar(&[
            ("top", r#"$<lhs>=<item>"#, def),
            ("item", r#"'a'"#, def),
        ]);
        let cg = CompiledGrammar::compile(g).unwrap();
        let top_id = cg.rule_id("top").unwrap().0;
        let item_id = cg.rule_id("item").unwrap().0;
        let lhs_id = cg.str_id("lhs").expect("named capture `lhs` must be interned");
        let item_str_id = cg.str_id("item").expect("rule name `item` must be interned");
        assert_eq!(cg.str_at(lhs_id), Some("lhs"));
        assert_eq!(cg.str_at(item_str_id), Some("item"));
        assert_eq!(cg.str_id("not_present_in_grammar"), None);

        let leaf_node = |rule_id: u32, alias_id: u32, first_child: u32, first_cap: u32| FlatCstNode {
            rule_id,
            alias_id,
            start: 0,
            end: 1,
            first_child,
            child_count: 0,
            first_cap,
            cap_count: 0,
        };

        // Sanity control: valid 2-node tree with valid alias and capture succeeds.
        let valid_cst = FlatCst {
            nodes: alloc::vec![
                FlatCstNode {
                    rule_id: top_id,
                    alias_id: FLAT_ALIAS_NONE,
                    start: 0,
                    end: 1,
                    first_child: 1,
                    child_count: 1,
                    first_cap: 0,
                    cap_count: 1,
                },
                leaf_node(item_id, lhs_id, 2, 1),
            ],
            caps: alloc::vec![FlatCap {
                name_id: lhs_id,
                start: 0,
                end: 1,
            }],
            root: 0,
        };
        let valid_span = cg.flat_cst_to_span_node(&valid_cst, 64 * 1024).unwrap();
        assert_eq!(valid_span.rule, "top");
        assert_eq!(valid_span.children.len(), 1);
        assert_eq!(valid_span.children[0].alias.as_deref(), Some("lhs"));

        // 1. Empty arena and OOB root.
        let empty_cst = FlatCst {
            nodes: Vec::new(),
            caps: Vec::new(),
            root: 0,
        };
        assert!(matches!(
            cg.flat_cst_to_span_node(&empty_cst, 64 * 1024),
            Err(RegexRuntimeError::OutputLimitExceeded(_))
        ));
        let oob_root = FlatCst {
            nodes: alloc::vec![leaf_node(top_id, FLAT_ALIAS_NONE, 1, 0)],
            caps: Vec::new(),
            root: 5,
        };
        assert!(matches!(
            cg.flat_cst_to_span_node(&oob_root, 64 * 1024),
            Err(RegexRuntimeError::OutputLimitExceeded(_))
        ));

        // 2. Self-cycle (`0 -> 0`) and 2-node cycle (`0 -> 1 -> 0`).
        let self_cycle = FlatCst {
            nodes: alloc::vec![FlatCstNode {
                rule_id: top_id,
                alias_id: FLAT_ALIAS_NONE,
                start: 0,
                end: 1,
                first_child: 0,
                child_count: 1,
                first_cap: 0,
                cap_count: 0,
            }],
            caps: Vec::new(),
            root: 0,
        };
        assert!(matches!(
            cg.flat_cst_to_span_node(&self_cycle, 64 * 1024),
            Err(RegexRuntimeError::OutputLimitExceeded(_))
        ));

        let two_cycle = FlatCst {
            nodes: alloc::vec![
                FlatCstNode {
                    rule_id: top_id,
                    alias_id: FLAT_ALIAS_NONE,
                    start: 0,
                    end: 1,
                    first_child: 1,
                    child_count: 1,
                    first_cap: 0,
                    cap_count: 0,
                },
                FlatCstNode {
                    rule_id: item_id,
                    alias_id: FLAT_ALIAS_NONE,
                    start: 0,
                    end: 1,
                    first_child: 0,
                    child_count: 1,
                    first_cap: 0,
                    cap_count: 0,
                },
            ],
            caps: Vec::new(),
            root: 0,
        };
        assert!(matches!(
            cg.flat_cst_to_span_node(&two_cycle, 64 * 1024),
            Err(RegexRuntimeError::OutputLimitExceeded(_))
        ));

        // 3. Shared DAG edges (diamond and exponential 50-node DAG with 2^48 paths).
        let diamond_dag = FlatCst {
            nodes: alloc::vec![
                FlatCstNode {
                    rule_id: top_id,
                    alias_id: FLAT_ALIAS_NONE,
                    start: 0,
                    end: 1,
                    first_child: 1,
                    child_count: 2,
                    first_cap: 0,
                    cap_count: 0,
                },
                FlatCstNode {
                    rule_id: item_id,
                    alias_id: FLAT_ALIAS_NONE,
                    start: 0,
                    end: 1,
                    first_child: 3,
                    child_count: 1,
                    first_cap: 0,
                    cap_count: 0,
                },
                FlatCstNode {
                    rule_id: item_id,
                    alias_id: FLAT_ALIAS_NONE,
                    start: 0,
                    end: 1,
                    first_child: 3,
                    child_count: 1,
                    first_cap: 0,
                    cap_count: 0,
                },
                leaf_node(item_id, FLAT_ALIAS_NONE, 4, 0),
            ],
            caps: Vec::new(),
            root: 0,
        };
        assert!(matches!(
            cg.flat_cst_to_span_node(&diamond_dag, 64 * 1024),
            Err(RegexRuntimeError::OutputLimitExceeded(_))
        ));

        let mut exp_nodes = Vec::with_capacity(50);
        for i in 0..48u32 {
            exp_nodes.push(FlatCstNode {
                rule_id: top_id,
                alias_id: FLAT_ALIAS_NONE,
                start: 0,
                end: 1,
                first_child: i + 1,
                child_count: 2,
                first_cap: 0,
                cap_count: 0,
            });
        }
        exp_nodes.push(leaf_node(item_id, FLAT_ALIAS_NONE, 50, 0));
        exp_nodes.push(leaf_node(item_id, FLAT_ALIAS_NONE, 50, 0));
        let exp_dag = FlatCst {
            nodes: exp_nodes,
            caps: Vec::new(),
            root: 0,
        };
        assert!(matches!(
            cg.flat_cst_to_span_node(&exp_dag, 64 * 1024 * 1024),
            Err(RegexRuntimeError::OutputLimitExceeded(_))
        ));

        // 4. OOB child ranges, capture ranges, rule_id, alias_id, and cap.name_id.
        let oob_children = FlatCst {
            nodes: alloc::vec![FlatCstNode {
                rule_id: top_id,
                alias_id: FLAT_ALIAS_NONE,
                start: 0,
                end: 1,
                first_child: 1,
                child_count: 3,
                first_cap: 0,
                cap_count: 0,
            }],
            caps: Vec::new(),
            root: 0,
        };
        assert!(matches!(
            cg.flat_cst_to_span_node(&oob_children, 64 * 1024),
            Err(RegexRuntimeError::OutputLimitExceeded(_))
        ));

        let oob_child_overflow = FlatCst {
            nodes: alloc::vec![FlatCstNode {
                rule_id: top_id,
                alias_id: FLAT_ALIAS_NONE,
                start: 0,
                end: 1,
                first_child: u32::MAX,
                child_count: 1,
                first_cap: 0,
                cap_count: 0,
            }],
            caps: Vec::new(),
            root: 0,
        };
        assert!(matches!(
            cg.flat_cst_to_span_node(&oob_child_overflow, 64 * 1024),
            Err(RegexRuntimeError::OutputLimitExceeded(_))
        ));

        let oob_caps = FlatCst {
            nodes: alloc::vec![FlatCstNode {
                rule_id: top_id,
                alias_id: FLAT_ALIAS_NONE,
                start: 0,
                end: 1,
                first_child: 1,
                child_count: 0,
                first_cap: 0,
                cap_count: 2,
            }],
            caps: Vec::new(),
            root: 0,
        };
        assert!(matches!(
            cg.flat_cst_to_span_node(&oob_caps, 64 * 1024),
            Err(RegexRuntimeError::OutputLimitExceeded(_))
        ));

        let oob_rule_id = FlatCst {
            nodes: alloc::vec![leaf_node(999_999, FLAT_ALIAS_NONE, 1, 0)],
            caps: Vec::new(),
            root: 0,
        };
        assert!(matches!(
            cg.flat_cst_to_span_node(&oob_rule_id, 64 * 1024),
            Err(RegexRuntimeError::OutputLimitExceeded(_))
        ));

        let oob_alias_id = FlatCst {
            nodes: alloc::vec![leaf_node(top_id, 999_999, 1, 0)],
            caps: Vec::new(),
            root: 0,
        };
        assert!(matches!(
            cg.flat_cst_to_span_node(&oob_alias_id, 64 * 1024),
            Err(RegexRuntimeError::OutputLimitExceeded(_))
        ));

        let oob_cap_name_id = FlatCst {
            nodes: alloc::vec![FlatCstNode {
                rule_id: top_id,
                alias_id: FLAT_ALIAS_NONE,
                start: 0,
                end: 1,
                first_child: 1,
                child_count: 0,
                first_cap: 0,
                cap_count: 1,
            }],
            caps: alloc::vec![FlatCap {
                name_id: 999_999,
                start: 0,
                end: 1,
            }],
            root: 0,
        };
        assert!(matches!(
            cg.flat_cst_to_span_node(&oob_cap_name_id, 64 * 1024),
            Err(RegexRuntimeError::OutputLimitExceeded(_))
        ));

        // 5. `visited` allocation pre-charge fails closed before allocating.
        let mut many_unreachable = Vec::with_capacity(200);
        many_unreachable.push(leaf_node(top_id, FLAT_ALIAS_NONE, 1, 0));
        for _ in 1..200 {
            many_unreachable.push(leaf_node(item_id, FLAT_ALIAS_NONE, 200, 0));
        }
        let wide_arena = FlatCst {
            nodes: many_unreachable,
            caps: Vec::new(),
            root: 0,
        };
        assert!(matches!(
            cg.flat_cst_to_span_node(&wide_arena, 64),
            Err(RegexRuntimeError::OutputLimitExceeded(64))
        ));

        // 6. Overlapping capture ranges shared across distinct tree nodes are
        //    metered per referencing node, not once per `caps` slot.
        let mut shared_cap_nodes = Vec::with_capacity(21);
        shared_cap_nodes.push(FlatCstNode {
            rule_id: top_id,
            alias_id: FLAT_ALIAS_NONE,
            start: 0,
            end: 1,
            first_child: 1,
            child_count: 20,
            first_cap: 0,
            cap_count: 0,
        });
        for _ in 0..20 {
            shared_cap_nodes.push(FlatCstNode {
                rule_id: item_id,
                alias_id: FLAT_ALIAS_NONE,
                start: 0,
                end: 1,
                first_child: 21,
                child_count: 0,
                first_cap: 0,
                cap_count: 10,
            });
        }
        let shared_cap_cst = FlatCst {
            nodes: shared_cap_nodes,
            caps: alloc::vec![
                FlatCap {
                    name_id: lhs_id,
                    start: 0,
                    end: 1,
                };
                10
            ],
            root: 0,
        };
        // 20 children * 10 captures * >=96 bytes = >=19,200 bytes, exceeding 8,000.
        assert!(matches!(
            cg.flat_cst_to_span_node(&shared_cap_cst, 8_000),
            Err(RegexRuntimeError::OutputLimitExceeded(8_000))
        ));
    }

    #[test]
    fn wave12c_stage2a_str_id_and_budget_precharge_edge_cases() {
        use super::exec::{Vm, VmLimits, VmMode};
        use crate::regex::{FlatCstNode, FLAT_ALIAS_NONE};

        let tok = RegexFlags { ratchet: true, ..RegexFlags::default() };
        let def = RegexFlags::default();

        // 1. Tight `max_alloc_bytes` during `ProtoDispatch` compilation propagates
        //    `OutputLimitExceeded` cleanly across every boundary.
        let mut proto_defs: Vec<(String, String, RegexFlags)> = Vec::new();
        for i in 0..16 {
            let pname = format!("p{i}");
            proto_defs.push((pname.clone(), "<*>".to_string(), tok));
            proto_defs.push((format!("{pname}:sym<a>"), "'a'".to_string(), tok));
            proto_defs.push((format!("{pname}:sym<b>"), "'b'".to_string(), tok));
        }
        let proto_map: BTreeMap<String, Arc<RegexProgram>> = proto_defs
            .iter()
            .map(|(n, pat, f)| (n.clone(), Arc::new(RegexProgram::compile(pat, *f).unwrap())))
            .collect();
        let mut full_budget = 5_000_000usize;
        let full_cg = CompiledGrammar::compile_budgeted_bounded(
            proto_map.clone(),
            &mut full_budget,
            64 * 1024 * 1024,
        )
        .unwrap();
        assert!(full_cg.compiled_bytes() > 0);
        // Verify `str_id` matches `str_at` for compiled rules and returns `None` for unknowns.
        for i in 0..16 {
            let pname = format!("p{i}");
            let sid = full_cg.str_id(&pname).expect("rule name must be interned");
            assert_eq!(full_cg.str_at(sid), Some(pname.as_str()));
        }
        assert_eq!(full_cg.str_id("__nonexistent__"), None);

        // Tight caps below compiled size must fail cleanly with `OutputLimitExceeded`.
        for cap in [0usize, 128, 1024, 2048, 4096] {
            let mut b = 5_000_000usize;
            let err = CompiledGrammar::compile_budgeted_bounded(proto_map.clone(), &mut b, cap);
            assert!(
                matches!(err, Err(RegexRuntimeError::OutputLimitExceeded(_))),
                "expected OutputLimitExceeded at cap={cap}, got {err:?}"
            );
        }

        // 2. `finish_rule_call_cst` reserving `cst_caps` in bulk handles many captures
        //    in a single subrule call cleanly and matches `parse_spans`.
        let cap_g = make_grammar(&[
            ("top", r#"<bag> $"#, def),
            ("bag", r#"[$<k>='a']+"#, def),
        ]);
        let cap_cg = CompiledGrammar::compile(cap_g).unwrap();
        let hay = "a".repeat(200);
        let opts = GrammarOptions::default();
        let (mut b1, mut b2) = (500_000usize, 500_000usize);
        let flat = cap_cg
            .parse_flat_cst("top", &hay, opts, &mut b1)
            .unwrap()
            .unwrap();
        let from_flat = cap_cg
            .flat_cst_to_span_node(&flat, opts.max_alloc_bytes)
            .unwrap();
        let direct = cap_cg.parse_spans("top", &hay, opts, &mut b2).unwrap();
        assert_eq!(from_flat, direct);
        assert_eq!(from_flat.children[0].captures_all["k"].len(), 200);

        // 3. `finalize_flat_cst` strictly meters step budget every 64 compacted nodes/caps.
        let simple_g = make_grammar(&[("top", r#"'a'"#, def), ("leaf", r#"'a'"#, def)]);
        let simple_cg = CompiledGrammar::compile(simple_g).unwrap();
        let root_id = simple_cg.rule_id("top").unwrap();
        let leaf_id = simple_cg.rule_id("leaf").unwrap();

        let seed_vm = |step_budget: usize| -> Vm<'_> {
            let mut vm = Vm::new(
                &simple_cg.bytecode,
                "a",
                root_id,
                VmLimits::standalone(step_budget, 64 * 1024 * 1024),
                VmMode::parse(false),
            );
            for i in 0..256u32 {
                vm.s.cst_nodes.push(FlatCstNode {
                    rule_id: leaf_id.0,
                    alias_id: FLAT_ALIAS_NONE,
                    start: 0,
                    end: 1,
                    first_child: 0,
                    child_count: 0,
                    first_cap: 0,
                    cap_count: 0,
                });
                vm.s.child_stage.push(i);
            }
            vm
        };

        let mut vm_ok = seed_vm(100);
        let finalized = vm_ok.finalize_flat_cst(root_id, 0, 1).unwrap();
        assert_eq!(finalized.nodes.len(), 257);
        assert!(
            vm_ok.step_budget <= 96,
            "expected >= 4 step ticks for 257 compacted nodes, remaining={}",
            vm_ok.step_budget
        );

        let mut vm_oom_steps = seed_vm(2);
        assert!(matches!(
            vm_oom_steps.finalize_flat_cst(root_id, 0, 1),
            Err(RegexRuntimeError::StepBudgetExceeded)
        ));
    }

    #[test]
    fn wave12c_stage2a_r1_str_index_has_dfa_budget_scan_spans_and_telemetry_conservation() {
        use crate::regex::types::{
            DfaFallbackReason, DfaTelemetry, FlatCst, FlatCstNode, SpanNode, FLAT_ALIAS_NONE,
        };

        let tok = RegexFlags { ratchet: true, ..RegexFlags::default() };
        let def = RegexFlags::default();

        // 1. O(log S) `str_id` + `string_count` + `BytecodeModule::heap_bytes` +
        //    zero-alloc `has_dfa_budget_rejection`.
        let mut alts = Vec::new();
        for i in 0..24 {
            alts.push(format!("'kw_{:02}_alpha_beta_gamma_{}'", i, (b'a' + (i as u8 % 26)) as char));
        }
        let dfa_map = make_grammar(&[("top", &alts.join(" | "), tok)]);
        let full_cg = CompiledGrammar::compile(dfa_map.clone()).unwrap();
        assert_eq!(full_cg.string_count(), full_cg.bytecode.string_count());
        assert_eq!(full_cg.bytecode.strings.len(), full_cg.bytecode.str_index.len());
        assert!(full_cg.string_count() >= 1);
        assert_eq!(
            full_cg.str_id("top").and_then(|id| full_cg.str_at(id)),
            Some("top")
        );
        assert_eq!(full_cg.str_id("__absent__"), None);
        assert!(!full_cg.has_dfa_budget_rejection());
        assert!(full_cg.bytecode.heap_bytes() > 0);

        let full_dfa_bytes = full_cg.inspect().dfa_heap_bytes;
        assert!(full_dfa_bytes > 4_096);
        let base_bytes = full_cg.compiled_bytes().saturating_sub(full_dfa_bytes);
        let tight_cap = base_bytes.saturating_mul(3).saturating_add(1_024).min(full_cg.compiled_bytes().saturating_sub(1_024));
        let mut b = 5_000_000usize;
        let stripped_cg = CompiledGrammar::compile_budgeted_bounded(dfa_map, &mut b, tight_cap).unwrap();
        assert!(stripped_cg.has_dfa_budget_rejection());

        // 2. `FlatCst::to_span_node_with_cost` includes root `SpanNode` cost and
        //    `scan_spans` enforces `options.max_alloc_bytes` across retained token trees.
        let nested_g = make_grammar(&[
            ("tok", r#"<wrap>"#, def),
            ("wrap", r#"'(' <item>+ ')'"#, def),
            ("item", r#"$<k>='a'"#, def),
        ]);
        let nested_cg = CompiledGrammar::compile(nested_g).unwrap();
        let root_id = nested_cg.rule_id("tok").unwrap();
        let single_root = FlatCst {
            nodes: alloc::vec![FlatCstNode {
                rule_id: root_id.0,
                alias_id: FLAT_ALIAS_NONE,
                start: 0,
                end: 1,
                first_child: 0,
                child_count: 0,
                first_cap: 0,
                cap_count: 0,
            }],
            caps: Vec::new(),
            root: 0,
        };
        let min_root_cost = core::mem::size_of::<SpanNode>() + 32;
        assert!(matches!(
            single_root.to_span_node_with_cost(&nested_cg.bytecode, core::mem::size_of::<SpanNode>()),
            Err(RegexRuntimeError::OutputLimitExceeded(_))
        ));
        let (_root_node, root_retained) = single_root
            .to_span_node_with_cost(&nested_cg.bytecode, 64 * 1024)
            .unwrap();
        assert!(
            root_retained >= min_root_cost + "tok".len(),
            "root retained cost {} must include root SpanNode + overhead ({})",
            root_retained,
            min_root_cost
        );

        let token_stream = "(aaaaaaaaaa)".repeat(20);
        let tight_scan_opts = GrammarOptions {
            max_alloc_bytes: 20_000,
            ..GrammarOptions::default()
        };
        let mut sb = 5_000_000usize;
        let tight_scan = nested_cg
            .bytecode
            .scan_spans(
                "tok",
                &token_stream,
                0,
                token_stream.len(),
                SliceContext::full_document(),
                tight_scan_opts,
                &mut sb,
            )
            .unwrap();
        assert!(
            matches!(
                tight_scan.truncated_by,
                Some(RegexRuntimeError::OutputLimitExceeded(20_000))
            ),
            "scan_spans must halt once retained SpanNode bytes exceed max_alloc_bytes, got: {:?}",
            tight_scan.truncated_by
        );
        assert!(
            !tight_scan.nodes.is_empty() && tight_scan.nodes.len() < 20,
            "expected partial scan before cap, got {} nodes",
            tight_scan.nodes.len()
        );

        let full_scan_opts = GrammarOptions {
            max_alloc_bytes: 512 * 1024,
            ..GrammarOptions::default()
        };
        let mut sb2 = 5_000_000usize;
        let full_scan = nested_cg
            .bytecode
            .scan_spans(
                "tok",
                &token_stream,
                0,
                token_stream.len(),
                SliceContext::full_document(),
                full_scan_opts,
                &mut sb2,
            )
            .unwrap();
        assert_eq!(full_scan.truncated_by, None);
        assert_eq!(full_scan.nodes.len(), 20);

        // 3. Exact `DfaTelemetry` conservation on ratchet loops with non-pure branches
        //    and on `GuardMismatch` fallbacks.
        let assert_conserved = |t: &DfaTelemetry, label: &str| {
            let pre_dfa = [
                DfaFallbackReason::NoDfaForSite,
                DfaFallbackReason::DfaDisabled,
                DfaFallbackReason::TraceMode,
            ]
            .iter()
            .map(|r| t.fallback_by_reason.get(r.as_str()).copied().unwrap_or(0))
            .sum::<usize>();
            let in_attempt_fb = t.vm_fallbacks.checked_sub(pre_dfa).unwrap_or_else(|| {
                panic!("{label}: pre_dfa_fallbacks ({pre_dfa}) > vm_fallbacks ({})", t.vm_fallbacks)
            });
            let handled = t.dfa_fast_single + t.dfa_fast_pure + t.dfa_ranked_multi + t.dfa_no_match;
            assert_eq!(
                handled + in_attempt_fb,
                t.dfa_attempts,
                "{label}: conservation broken: handled={handled} + in_attempt_fb={in_attempt_fb} != dfa_attempts={} (telemetry={t:?})",
                t.dfa_attempts
            );
            let reason_sum: usize = t.fallback_by_reason.values().copied().sum();
            assert_eq!(reason_sum, t.vm_fallbacks, "{label}: fallback_by_reason sum mismatch");
        };

        // 3a. Ratchet DFA loop (`token ws` with `sigspace` invokes `advance_ratchet_dfa_loop`
        //     with `suppress_failures > 0`) containing both pure 2-byte branches and a non-pure
        //     capture branch: must record zero phantom attempts on handoff to `q.body_pc`.
        let rule_flags = RegexFlags { ratchet: true, sigspace: true, ..RegexFlags::default() };
        let ratchet_g = make_grammar(&[
            ("top", r#"'S' 'Z'"#, rule_flags),
            ("ws", r#"[ 'aa' | 'bb' | $<c>='cc' ]*"#, tok),
        ]);
        let ratchet_cg = CompiledGrammar::compile(ratchet_g).unwrap();
        let mut tb1 = 5_000_000usize;
        let (r1, t1) = ratchet_cg
            .parse_spans_with_telemetry("top", "SaaccbbccaabbZ", GrammarOptions::default(), &mut tb1)
            .unwrap();
        assert!(r1.is_ok(), "ratchet loop input should match: {r1:?}");
        assert!(t1.dfa_fast_pure > 0, "expected pure ratchet DFA hits: {t1:?}");
        assert!(t1.dfa_fast_single > 0, "expected non-pure handoff hits: {t1:?}");
        assert!(t1.dfa_no_match > 0, "expected terminating DFA no-match at 'Z': {t1:?}");
        assert_conserved(&t1, "ratchet non-pure loop");

        // 3b. Ratchet DFA loop encountering non-ASCII fallback transition (`FallbackToVm`)
        //     must hand off to `q.body_pc` without double-counting fallback or attempt counters.
        let ratchet_sub_g = make_grammar(&[
            ("top", r#"'S' '9'"#, rule_flags),
            ("ws", r#"[ 'aa' | $<w>=<alpha>+ | 'bb' ]*"#, tok),
        ]);
        let ratchet_sub_cg = CompiledGrammar::compile(ratchet_sub_g).unwrap();
        let mut tb2 = 5_000_000usize;
        let (r2, t2) = ratchet_sub_cg
            .parse_spans_with_telemetry("top", "Saa\u{00E9}bb9", GrammarOptions::default(), &mut tb2)
            .unwrap();
        assert!(r2.is_ok(), "ratchet unicode fallback input should match: {r2:?}");
        assert!(t2.vm_fallbacks > 0, "expected non-ASCII VM fallback: {t2:?}");
        assert_conserved(&t2, "ratchet unicode fallback");

        // 3c. `GuardMismatch`: word boundary `>>` rejected on `"ifdef"` under `DIAG == true`.
        let guard_g = make_grammar(&[
            ("top", r#"'if' >> | 'in' >>"#, tok),
        ]);
        let guard_cg = CompiledGrammar::compile(guard_g).unwrap();
        let mut tb3 = 5_000_000usize;
        let (r3, t3) = guard_cg
            .parse_spans_with_telemetry("top", "ifdef", GrammarOptions::default(), &mut tb3)
            .unwrap();
        assert!(r3.is_err(), "guarded keyword must not match prefix of 'ifdef'");
        assert_eq!(
            t3.fallback_by_reason
                .get(DfaFallbackReason::GuardMismatch.as_str())
                .copied()
                .unwrap_or(0),
            1,
            "expected exactly one GuardMismatch fallback: {t3:?}"
        );
        assert_eq!(
            t3.dfa_no_match, 0,
            "GuardMismatch must not double-count dfa_no_match: {t3:?}"
        );
        assert_conserved(&t3, "guard mismatch");
    }

    #[test]
    fn wave12e_audit_with_flags_commit_propagates_in_seq_dfa_parity() {
        let d = RegexFlags::default();

        // 1. Ordered alternation (`||`) with `'a' :i ::` and `'a' :i :::`.
        let g_ord = make_grammar(&[
            ("cut_alt", r#"[ 'a' :i :: || 'a' 'y' ] $"#, d),
            ("cut_rule", r#"[ 'a' :i ::: || 'a' 'y' ] $"#, d),
        ]);
        let cg_ord_dfa = CompiledGrammar::compile(g_ord).unwrap();
        let cg_ord_vm = cg_ord_dfa.without_ltm_dfa();
        for rule in ["cut_alt", "cut_rule"] {
            for (input, expect_match) in [("ay", false), ("a", true), ("A", false)] {
                let mut b1 = 100_000;
                let mut b2 = 100_000;
                let r_dfa = cg_ord_dfa
                    .parse_spans(rule, input, GrammarOptions::default(), &mut b1)
                    .map_err(|e| *e);
                let r_vm = cg_ord_vm
                    .parse_spans(rule, input, GrammarOptions::default(), &mut b2)
                    .map_err(|e| *e);
                assert_eq!(r_dfa, r_vm, "DFA vs VM mismatch on rule={rule} input={input:?}");
                assert_eq!(r_dfa.is_ok(), expect_match, "DFA rule={rule} input={input:?}");
            }
        }

        // 2. LTM alternation (`|`) with inlined subrules containing `'a' :i ::` and `'a' :i :::`
        //    must match identically with LTM DFA enabled vs disabled.
        let g_ltm = make_grammar(&[
            ("sub_alt", r#"'a' :i ::"#, d),
            ("sub_rule", r#"'a' :i :::"#, d),
            ("top_alt", r#"[ <sub_alt> 'z' | 'a' 'y' ] $"#, d),
            ("top_rule", r#"[ <sub_rule> 'z' | 'a' 'y' ] $"#, d),
            ("top_inline", r#"[ 'a' :i :: 'z' | 'a' 'y' ] $"#, d),
        ]);
        let cg_ltm_dfa = CompiledGrammar::compile(g_ltm).unwrap();
        let cg_ltm_vm = cg_ltm_dfa.without_ltm_dfa();
        for rule in ["top_alt", "top_rule", "top_inline"] {
            for input in ["az", "ay", "a", "b"] {
                let mut b1 = 100_000;
                let mut b2 = 100_000;
                let r_dfa = cg_ltm_dfa
                    .parse_spans(rule, input, GrammarOptions::default(), &mut b1)
                    .map_err(|e| *e);
                let r_vm = cg_ltm_vm
                    .parse_spans(rule, input, GrammarOptions::default(), &mut b2)
                    .map_err(|e| *e);
                assert_eq!(
                    r_dfa, r_vm,
                    "DFA vs VM parity mismatch for rule={rule} input={input:?}"
                );
            }
        }
    }
}
