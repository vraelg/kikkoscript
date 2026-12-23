//! Hidden differential oracle exposing the legacy recursive-CPS `matcher/`
//! engine so fuzz targets and parity tests can cross-check the non-recursive
//! bytecode VM directly against the legacy semantics.

use alloc::{
    collections::BTreeMap,
    format,
    string::{String, ToString},
    sync::Arc,
    vec::Vec,
};

use super::{
    ast::RegexProgram,
    grammar::check_grammar_left_recursion_budgeted,
    matcher::{next_unit_end_budgeted, MatchSignal, Matcher, DEFAULT_MAX_RULE_DEPTH},
    program::append_expanded_replacement,
    types::{
        runtime_err_to_parse_error, FlatScanResult, GrammarOptions, HighlightSpan, ParseError,
        ParseErrorKind, ParseNode, RegexMatch, RegexRuntimeError, RuleId, SliceContext, SpanNode,
        TraceEvent, TraceEventKind,
    },
};

#[cfg(test)]
use super::types::PartialScanResult;

/// Legacy recursive-CPS oracle for [`super::parse_grammar_spans`].
pub fn parse_grammar_spans(
    grammar: &BTreeMap<String, Arc<RegexProgram>>,
    start_rule: &str,
    input: &str,
    options: GrammarOptions,
    step_budget: &mut usize,
    record_trace: bool,
) -> (Result<SpanNode, ParseError>, Vec<TraceEvent>) {
    if input.len() > options.max_bytes {
        return (
            Err(ParseError {
                kind: ParseErrorKind::InputTooLarge,
                offset: 0,
                line: 1,
                col: 1,
                rule: start_rule.to_string(),
                expected: Vec::new(),
                found: format!("{} bytes", input.len()),
                committed: false,
                message: format!(
                    "Input length ({} bytes) exceeds grammar max_bytes limit ({} bytes)",
                    input.len(),
                    options.max_bytes
                ),
            }),
            Vec::new(),
        );
    }

    let initial_outer = *step_budget;
    let mut effective_budget = initial_outer.min(options.max_steps);

    if let Err(err) = check_grammar_left_recursion_budgeted(grammar, &mut effective_budget) {
        let consumed = initial_outer
            .min(options.max_steps)
            .saturating_sub(effective_budget);
        *step_budget = initial_outer.saturating_sub(consumed);
        return (
            Err(runtime_err_to_parse_error(&err, start_rule, input, 0)),
            Vec::new(),
        );
    }

    let Some(root_prog) = grammar.get(start_rule) else {
        let consumed = initial_outer
            .min(options.max_steps)
            .saturating_sub(effective_budget);
        *step_budget = initial_outer.saturating_sub(consumed);
        let err = RegexRuntimeError::MissingRule(start_rule.to_string());
        return (
            Err(runtime_err_to_parse_error(&err, start_rule, input, 0)),
            Vec::new(),
        );
    };

    let mut matcher = Matcher::new(
        input,
        grammar,
        root_prog.flags,
        &mut effective_budget,
        options.max_depth.max(1),
        options.max_alloc_bytes,
        record_trace,
        start_rule,
    );
    matcher.max_lookbehind_bytes = options.max_lookbehind_bytes;
    if record_trace {
        if let Err(rt_err) = matcher.push_trace(TraceEvent {
            kind: TraceEventKind::Enter,
            rule: start_rule.to_string(),
            depth: 0,
            offset: 0,
            end: 0,
            detail: root_prog.source.clone(),
            captures: BTreeMap::new(),
        }) {
            let err = runtime_err_to_parse_error(&rt_err, start_rule, input, 0);
            return (Err(err), matcher.trace);
        }
    }

    let res = matcher.match_top(&root_prog.root, 0);
    let remaining_budget = *matcher.step_budget;
    let consumed = initial_outer
        .min(options.max_steps)
        .saturating_sub(remaining_budget);
    *step_budget = initial_outer.saturating_sub(consumed);

    match res {
        Ok(MatchSignal::Matched(end)) => {
            let (m_start, m_end) = matcher.effective_match_bounds(0, end);
            let mut captures = BTreeMap::new();
            let mut captures_all: BTreeMap<String, Vec<(usize, usize)>> = BTreeMap::new();
            for (k, s, e) in core::mem::take(&mut matcher.cap_trail) {
                captures_all.entry(k.clone()).or_default().push((s, e));
                captures.insert(k, (s, e));
            }
            if record_trace {
                if let Err(rt_err) = matcher.push_trace_from_map(
                    TraceEventKind::Match,
                    start_rule,
                    0,
                    m_start,
                    m_end,
                    (m_start, m_end),
                    &captures,
                ) {
                    let err = runtime_err_to_parse_error(&rt_err, start_rule, input, m_end);
                    return (Err(err), matcher.trace);
                }
            }
            let node = SpanNode {
                rule: start_rule.to_string(),
                alias: None,
                start: m_start,
                end: m_end,
                captures,
                captures_all,
                children: matcher.child_trail,
            };
            (Ok(node), matcher.trace)
        }
        Ok(
            MatchSignal::Fail
            | MatchSignal::CutAlt
            | MatchSignal::CutRule
            | MatchSignal::RatchetAbort,
        ) => {
            let err = matcher.build_parse_error(start_rule);
            if record_trace {
                if let Err(rt_err) = matcher.push_trace(TraceEvent {
                    kind: TraceEventKind::Fail,
                    rule: start_rule.to_string(),
                    depth: 0,
                    offset: 0,
                    end: err.offset,
                    detail: err.message.clone(),
                    captures: BTreeMap::new(),
                }) {
                    let pos = matcher.furthest_pos;
                    let rt = runtime_err_to_parse_error(&rt_err, start_rule, input, pos);
                    return (Err(rt), matcher.trace);
                }
            }
            (Err(err), matcher.trace)
        }
        Err(rt_err) => {
            let pos = matcher.furthest_pos;
            let err = runtime_err_to_parse_error(&rt_err, start_rule, input, pos);
            (Err(err), matcher.trace)
        }
    }
}

/// Legacy recursive-CPS oracle for [`super::parse_grammar`].
pub fn parse_grammar(
    grammar: &BTreeMap<String, Arc<RegexProgram>>,
    start_rule: &str,
    input: &str,
    step_budget: &mut usize,
    record_trace: bool,
) -> Result<(Option<ParseNode>, Vec<TraceEvent>), RegexRuntimeError> {
    let opts = GrammarOptions {
        max_depth: DEFAULT_MAX_RULE_DEPTH,
        max_steps: *step_budget,
        max_bytes: usize::MAX,
        max_alloc_bytes: 64 * 1024 * 1024,
        ..GrammarOptions::default()
    };
    let (res, trace) =
        parse_grammar_spans(grammar, start_rule, input, opts, step_budget, record_trace);
    match res {
        Ok(span_node) => Ok((Some(span_node.materialize(input)), trace)),
        Err(err) => match err.kind {
            ParseErrorKind::StepBudget => Err(RegexRuntimeError::StepBudgetExceeded),
            ParseErrorKind::OutputLimit => {
                Err(RegexRuntimeError::OutputLimitExceeded(opts.max_alloc_bytes))
            }
            ParseErrorKind::MaxDepth => Err(RegexRuntimeError::MaxDepthExceeded),
            ParseErrorKind::InputTooLarge => Err(RegexRuntimeError::InputTooLarge(opts.max_bytes)),
            ParseErrorKind::MissingRule => Err(RegexRuntimeError::MissingRule(err.rule)),
            ParseErrorKind::LeftRecursion => {
                let cycle = err
                    .message
                    .strip_prefix("Left-recursive grammar cycle detected: ")
                    .unwrap_or(&err.message)
                    .split(" -> ")
                    .map(str::to_string)
                    .collect();
                Err(RegexRuntimeError::LeftRecursion(cycle))
            }
            _ => Ok((None, trace)),
        },
    }
}

/// Legacy recursive-CPS oracle for [`super::scan_grammar_highlights_prechecked`].
#[allow(clippy::too_many_arguments)]
pub fn scan_grammar_highlights_prechecked(
    grammar: &BTreeMap<String, Arc<RegexProgram>>,
    rule_ids: &BTreeMap<String, RuleId>,
    token_rule: &str,
    input: &str,
    start_offset: usize,
    end_offset: usize,
    slice_ctx: SliceContext,
    options: GrammarOptions,
    step_budget: &mut usize,
) -> Result<FlatScanResult, RegexRuntimeError> {
    if input.len() > options.max_bytes {
        return Err(RegexRuntimeError::InputTooLarge(options.max_bytes));
    }
    let Some(root_prog) = grammar.get(token_rule) else {
        return Err(RegexRuntimeError::MissingRule(token_rule.to_string()));
    };

    let initial_outer = *step_budget;
    let mut effective_budget = initial_outer.min(options.max_steps);

    let limit = end_offset.min(input.len());
    let mut pos = start_offset.min(limit);
    while pos < limit && !input.is_char_boundary(pos) {
        pos += 1;
    }

    let root_rid = rule_ids.get(token_rule).copied();
    let mut skipped: Vec<(usize, usize)> = Vec::new();
    let mut truncated_by: Option<RegexRuntimeError> = None;

    let mut matcher = Matcher::new(
        input,
        grammar,
        root_prog.flags,
        &mut effective_budget,
        options.max_depth.max(1),
        options.max_alloc_bytes,
        false,
        token_rule,
    );
    matcher.max_lookbehind_bytes = options.max_lookbehind_bytes;
    matcher.slice_ctx = slice_ctx;
    matcher.track_diagnostics = false;
    matcher.flat_spans = true;
    matcher.record_pos_in_flat = root_prog.has_backrefs;
    matcher.rule_id_lookup = Some(rule_ids);

    while pos < limit {
        let mark_len = matcher.span_trail.len();
        matcher.pos_trail.clear();
        matcher.pos_base = 0;
        matcher.active_pos_scope = 0;
        matcher.next_pos_scope = 1;
        matcher.record_pos_in_flat = root_prog.has_backrefs;
        matcher.cap_start_override = None;
        matcher.cap_end_override = None;
        match matcher.match_top(&root_prog.root, pos) {
            Ok(MatchSignal::Matched(end)) if end > pos => {
                if let Some(rid) = root_rid {
                    let (m_start, m_end) = matcher.effective_match_bounds(pos, end);
                    if let Err(err) = matcher.push_highlight_span(rid, 0, m_start, m_end) {
                        truncated_by = Some(err);
                        break;
                    }
                }
                pos = end;
            }
            Ok(_) => {
                matcher.span_trail.truncate(mark_len);
                let ch_len = input[pos..].chars().next().map_or(1, char::len_utf8);
                let next_pos = (pos + ch_len).min(limit);
                if let Some(last) = skipped.last_mut() {
                    if last.1 == pos {
                        last.1 = next_pos;
                    } else {
                        skipped.push((pos, next_pos));
                    }
                } else {
                    skipped.push((pos, next_pos));
                }
                pos = next_pos;
            }
            Err(err) => {
                matcher.span_trail.truncate(mark_len);
                truncated_by = Some(err);
                break;
            }
        }
    }

    let spans: Vec<HighlightSpan> = matcher.span_trail;
    let remaining_budget = *matcher.step_budget;
    let consumed = initial_outer
        .min(options.max_steps)
        .saturating_sub(remaining_budget);
    *step_budget = initial_outer.saturating_sub(consumed);

    Ok(FlatScanResult {
        spans,
        skipped,
        end_offset: pos,
        truncated_by,
    })
}

/// Legacy recursive-CPS oracle for [`RegexProgram::match_at_bounded`].
pub fn match_at_bounded(
    rx: &RegexProgram,
    input: &str,
    start_offset: usize,
    step_budget: &mut usize,
    max_output_bytes: usize,
) -> Result<Option<RegexMatch>, RegexRuntimeError> {
    if start_offset > input.len() || !input.is_char_boundary(start_offset) {
        return Ok(None);
    }
    let empty = BTreeMap::new();
    let mut engine = Matcher::new(
        input,
        &empty,
        rx.flags,
        step_budget,
        DEFAULT_MAX_RULE_DEPTH,
        max_output_bytes,
        false,
        "<regex>",
    );
    if let MatchSignal::Matched(end) = engine.match_top(&rx.root, start_offset)? {
        let (m_start, m_end) = engine.effective_match_bounds(start_offset, end);
        let pos_slots = engine.materialize_top_pos_slots();
        let mut total_bytes = m_end.saturating_sub(m_start);
        for (k, s, e) in &engine.cap_trail {
            total_bytes = total_bytes.saturating_add(k.len() + (*e - *s) + 48);
        }
        for opt in &pos_slots {
            let len = opt.map_or(0, |(s, e)| e.saturating_sub(s));
            total_bytes = total_bytes.saturating_add(len + 24);
        }
        if total_bytes > max_output_bytes {
            return Err(RegexRuntimeError::OutputLimitExceeded(max_output_bytes));
        }
        let captures = engine
            .cap_trail
            .into_iter()
            .map(|(k, s, e)| (k, input[s..e].to_string()))
            .collect();
        let pos_caps = pos_slots
            .into_iter()
            .map(|opt| opt.map(|(s, e)| input[s..e].to_string()))
            .collect();
        return Ok(Some(RegexMatch {
            text: input[m_start..m_end].to_string(),
            start: m_start,
            end: m_end,
            captures,
            pos: pos_caps,
        }));
    }
    Ok(None)
}

/// Legacy recursive-CPS oracle for [`RegexProgram::find_first_bounded`].
pub fn find_first_bounded(
    rx: &RegexProgram,
    input: &str,
    step_budget: &mut usize,
    max_output_bytes: usize,
) -> Result<Option<RegexMatch>, RegexRuntimeError> {
    let mut pos = 0usize;
    loop {
        if let Some(m) = match_at_bounded(rx, input, pos, step_budget, max_output_bytes)? {
            return Ok(Some(m));
        }
        if pos >= input.len() {
            return Ok(None);
        }
        pos = match next_unit_end_budgeted(input, pos, input.len(), rx.flags.ascii, step_budget)? {
            Some(next) => next,
            None => return Ok(None),
        };
    }
}

/// Legacy recursive-CPS oracle for [`RegexProgram::replace_all_bounded`].
pub fn replace_all_bounded(
    rx: &RegexProgram,
    input: &str,
    replacement: &str,
    step_budget: &mut usize,
    max_output_bytes: usize,
) -> Result<String, RegexRuntimeError> {
    let empty = BTreeMap::new();
    let mut out = String::with_capacity(input.len().min(max_output_bytes).min(4096));
    let mut cursor = 0usize;
    let mut pos = 0usize;
    while pos <= input.len() {
        let rem_alloc = max_output_bytes.saturating_sub(out.len());
        let mut engine = Matcher::new(
            input,
            &empty,
            rx.flags,
            step_budget,
            DEFAULT_MAX_RULE_DEPTH,
            rem_alloc,
            false,
            "<regex>",
        );
        if let MatchSignal::Matched(end) = engine.match_top(&rx.root, pos)? {
            let (m_start, m_end) = engine.effective_match_bounds(pos, end);
            let replace_start = m_start.max(cursor);
            let prefix_len = replace_start.saturating_sub(cursor);
            if out.len().saturating_add(prefix_len) > max_output_bytes {
                return Err(RegexRuntimeError::OutputLimitExceeded(max_output_bytes));
            }
            out.push_str(&input[cursor..replace_start]);
            let pos_slots = engine.materialize_top_pos_slots();
            let cap_trail = core::mem::take(&mut engine.cap_trail);
            drop(engine);
            append_expanded_replacement(
                &mut out,
                replacement,
                input,
                &pos_slots,
                &cap_trail,
                step_budget,
                max_output_bytes,
            )?;
            cursor = m_end.max(replace_start);
            let advance = end.max(m_end);
            if advance > pos {
                pos = advance;
            } else if let Some(next) =
                next_unit_end_budgeted(input, pos, input.len(), rx.flags.ascii, step_budget)?
            {
                pos = next;
            } else {
                break;
            }
        } else if let Some(next) =
            next_unit_end_budgeted(input, pos, input.len(), rx.flags.ascii, step_budget)?
        {
            pos = next;
        } else {
            break;
        }
    }
    let tail_len = input.len().saturating_sub(cursor);
    if out.len().saturating_add(tail_len) > max_output_bytes {
        return Err(RegexRuntimeError::OutputLimitExceeded(max_output_bytes));
    }
    out.push_str(&input[cursor..]);
    Ok(out)
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub(super) fn match_grammar_rule_at(
    grammar: &BTreeMap<String, Arc<RegexProgram>>,
    start_rule: &str,
    input: &str,
    start_offset: usize,
    slice_ctx: SliceContext,
    options: GrammarOptions,
    step_budget: &mut usize,
    lr_prechecked: bool,
) -> Result<Option<SpanNode>, RegexRuntimeError> {
    if input.len() > options.max_bytes {
        return Err(RegexRuntimeError::InputTooLarge(options.max_bytes));
    }
    if start_offset > input.len() || !input.is_char_boundary(start_offset) {
        return Ok(None);
    }

    let initial_outer = *step_budget;
    let mut effective_budget = initial_outer.min(options.max_steps);

    if !lr_prechecked {
        let lr_res = check_grammar_left_recursion_budgeted(grammar, &mut effective_budget);
        let consumed = initial_outer
            .min(options.max_steps)
            .saturating_sub(effective_budget);
        *step_budget = initial_outer.saturating_sub(consumed);
        lr_res?;
    }

    let Some(root_prog) = grammar.get(start_rule) else {
        return Err(RegexRuntimeError::MissingRule(start_rule.to_string()));
    };

    let mut matcher = Matcher::new(
        input,
        grammar,
        root_prog.flags,
        &mut effective_budget,
        options.max_depth.max(1),
        options.max_alloc_bytes,
        false,
        start_rule,
    );
    matcher.max_lookbehind_bytes = options.max_lookbehind_bytes;
    matcher.slice_ctx = slice_ctx;
    matcher.track_diagnostics = false;

    let res = matcher.match_top(&root_prog.root, start_offset);
    let remaining_budget = *matcher.step_budget;
    let consumed = initial_outer
        .min(options.max_steps)
        .saturating_sub(remaining_budget);
    *step_budget = initial_outer.saturating_sub(consumed);

    match res? {
        MatchSignal::Matched(end) => {
            let (m_start, m_end) = matcher.effective_match_bounds(start_offset, end);
            let mut captures = BTreeMap::new();
            let mut captures_all: BTreeMap<String, Vec<(usize, usize)>> = BTreeMap::new();
            for (k, s, e) in core::mem::take(&mut matcher.cap_trail) {
                captures_all.entry(k.clone()).or_default().push((s, e));
                captures.insert(k, (s, e));
            }
            Ok(Some(SpanNode {
                rule: start_rule.to_string(),
                alias: None,
                start: m_start,
                end: m_end,
                captures,
                captures_all,
                children: matcher.child_trail,
            }))
        }
        MatchSignal::Fail
        | MatchSignal::CutAlt
        | MatchSignal::CutRule
        | MatchSignal::RatchetAbort => Ok(None),
    }
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub(super) fn scan_grammar_spans(
    grammar: &BTreeMap<String, Arc<RegexProgram>>,
    token_rule: &str,
    input: &str,
    start_offset: usize,
    end_offset: usize,
    slice_ctx: SliceContext,
    options: GrammarOptions,
    step_budget: &mut usize,
) -> Result<PartialScanResult, RegexRuntimeError> {
    if input.len() > options.max_bytes {
        return Err(RegexRuntimeError::InputTooLarge(options.max_bytes));
    }

    let initial_outer = *step_budget;
    let mut effective_budget = initial_outer.min(options.max_steps);

    let lr_res = check_grammar_left_recursion_budgeted(grammar, &mut effective_budget);
    let consumed = initial_outer
        .min(options.max_steps)
        .saturating_sub(effective_budget);
    *step_budget = initial_outer.saturating_sub(consumed);
    lr_res?;

    let Some(root_prog) = grammar.get(token_rule) else {
        return Err(RegexRuntimeError::MissingRule(token_rule.to_string()));
    };

    let limit = end_offset.min(input.len());
    let mut pos = start_offset.min(limit);
    while pos < limit && !input.is_char_boundary(pos) {
        pos += 1;
    }

    let mut nodes: Vec<SpanNode> = Vec::new();
    let mut skipped: Vec<(usize, usize)> = Vec::new();
    let mut alloc_used: usize = 0;
    let mut truncated_by: Option<RegexRuntimeError> = None;

    while pos < limit {
        let rem_alloc = options.max_alloc_bytes.saturating_sub(alloc_used);
        let mut matcher = Matcher::new(
            input,
            grammar,
            root_prog.flags,
            &mut effective_budget,
            options.max_depth.max(1),
            rem_alloc,
            false,
            token_rule,
        );
        matcher.max_lookbehind_bytes = options.max_lookbehind_bytes;
        matcher.slice_ctx = slice_ctx;
        matcher.track_diagnostics = false;

        match matcher.match_top(&root_prog.root, pos) {
            Ok(MatchSignal::Matched(end)) if end > pos => {
                let (m_start, m_end) = matcher.effective_match_bounds(pos, end);
                let mut captures = BTreeMap::new();
                let mut captures_all: BTreeMap<String, Vec<(usize, usize)>> = BTreeMap::new();
                for (k, s, e) in core::mem::take(&mut matcher.cap_trail) {
                    captures_all.entry(k.clone()).or_default().push((s, e));
                    captures.insert(k, (s, e));
                }
                let node_bytes = matcher.alloc_used.saturating_add(128);
                alloc_used = alloc_used.saturating_add(node_bytes);
                if alloc_used > options.max_alloc_bytes {
                    truncated_by = Some(RegexRuntimeError::OutputLimitExceeded(
                        options.max_alloc_bytes,
                    ));
                    break;
                }
                nodes.push(SpanNode {
                    rule: token_rule.to_string(),
                    alias: None,
                    start: m_start,
                    end: m_end,
                    captures,
                    captures_all,
                    children: matcher.child_trail,
                });
                pos = end;
            }
            Ok(_) => {
                let ch_len = input[pos..].chars().next().map_or(1, char::len_utf8);
                let next_pos = (pos + ch_len).min(limit);
                if let Some(last) = skipped.last_mut() {
                    if last.1 == pos {
                        last.1 = next_pos;
                    } else {
                        skipped.push((pos, next_pos));
                    }
                } else {
                    skipped.push((pos, next_pos));
                }
                pos = next_pos;
            }
            Err(err) => {
                truncated_by = Some(err);
                break;
            }
        }
    }

    let consumed = initial_outer
        .min(options.max_steps)
        .saturating_sub(effective_budget);
    *step_budget = initial_outer.saturating_sub(consumed);

    Ok(PartialScanResult {
        nodes,
        skipped,
        end_offset: pos,
        truncated_by,
    })
}
