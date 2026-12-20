use crate::{
    common::{
        Builtin, Data,
        regex::{
            check_grammar_left_recursion_budgeted, parse_grammar_spans_prechecked, GrammarOptions,
            ParseError, RegexMatch, RegexRuntimeError, SpanNode, TraceEvent,
            DEFAULT_MAX_RULE_DEPTH,
        },
        Span,
    },
    compat::*,
    vm::trace::Trace,
};

use super::{
    helpers::{
        expect_int, expect_str_ref, expect_tuple2, expect_tuple3, expect_tuple4, simple_condition,
        type_err,
    },
    BuiltinOutcome,
};
use crate::vm::fiber::Fiber;

fn regex_match_to_data(m: RegexMatch) -> Data {
    let mut caps = BTreeMap::new();
    for (k, v) in m.captures {
        caps.insert(Data::string(k), Data::string(v));
    }
    let pos_list: Vec<Data> = m
        .pos
        .into_iter()
        .map(|opt| match opt {
            Some(s) => Data::label("Some", Data::string(s)),
            None => Data::label("None", Data::Unit),
        })
        .collect();
    let mut fields = BTreeMap::new();
    fields.insert("text".into(), Data::string(m.text));
    fields.insert("start".into(), Data::Integer(m.start as i64));
    fields.insert("end".into(), Data::Integer(m.end as i64));
    fields.insert("captures".into(), Data::map(caps));
    fields.insert("pos".into(), Data::list(pos_list));
    Data::record(fields)
}

fn span_node_to_summary_data(
    node: &SpanNode,
    input: &str,
    max_bytes: usize,
    op: &str,
    span: &crate::common::Span,
) -> Result<Data, Trace> {
    let mut used = 0usize;
    let mut charge = |n: usize| -> Result<(), Trace> {
        used = used.saturating_add(n);
        if used > max_bytes {
            Err(Trace::error(
                "Resource",
                &format!(
                    "`{}` output exceeded memory budget limit ({} bytes)",
                    op, max_bytes
                ),
                vec![span.clone()],
            ))
        } else {
            Ok(())
        }
    };
    let mut caps = BTreeMap::new();
    for (k, &(s, e)) in &node.captures {
        let slice = input.get(s..e).unwrap_or("");
        charge(k.len().saturating_add(slice.len()).saturating_add(64))?;
        caps.insert(Data::string(k.clone()), Data::string(slice));
    }
    let mut grouped: BTreeMap<String, Vec<Data>> = BTreeMap::new();
    for child in &node.children {
        let slice = input.get(child.start..child.end).unwrap_or("");
        charge(child.rule.len().saturating_add(slice.len()).saturating_add(48))?;
        grouped
            .entry(child.rule.clone())
            .or_default()
            .push(Data::string(slice));
    }
    let mut subrules = BTreeMap::new();
    for (k, vals) in grouped {
        subrules.insert(Data::string(k), Data::list(vals));
    }
    let root_text = input.get(node.start..node.end).unwrap_or("");
    charge(node.rule.len().saturating_add(root_text.len()).saturating_add(128))?;
    let mut fields = BTreeMap::new();
    fields.insert("rule".into(), Data::string(node.rule.clone()));
    fields.insert("text".into(), Data::string(root_text));
    fields.insert("start".into(), Data::Integer(node.start as i64));
    fields.insert("end".into(), Data::Integer(node.end as i64));
    fields.insert("captures".into(), Data::map(caps));
    fields.insert("subrules".into(), Data::map(subrules));
    Ok(Data::record(fields))
}

/// Iterative post-order lowering of a zero-copy [`SpanNode`] tree directly into
/// nested `Span-Node` ADT values (zero substring allocations, zero Rust recursion,
/// bounded before allocating past `max_bytes`).
fn span_node_to_adt_data(
    root: SpanNode,
    max_bytes: usize,
    op: &str,
    span: &crate::common::Span,
) -> Result<Data, Trace> {
    struct Frame {
        rule: String,
        alias: Option<String>,
        start: usize,
        end: usize,
        captures: BTreeMap<String, (usize, usize)>,
        captures_all: BTreeMap<String, Vec<(usize, usize)>>,
        pending_children: Vec<SpanNode>,
        built_children: Vec<Data>,
    }

    let make_frame = |mut node: SpanNode| {
        let mut kids = core::mem::take(&mut node.children);
        kids.reverse();
        Frame {
            rule: core::mem::take(&mut node.rule),
            alias: node.alias.take(),
            start: node.start,
            end: node.end,
            captures: core::mem::take(&mut node.captures),
            captures_all: core::mem::take(&mut node.captures_all),
            pending_children: kids,
            built_children: Vec::new(),
        }
    };

    let mut used = 0usize;
    let mut stack = vec![make_frame(root)];
    while let Some(top) = stack.last_mut() {
        if let Some(child) = top.pending_children.pop() {
            stack.push(make_frame(child));
            continue;
        }
        let frame = stack.pop().unwrap();
        let all_cap_entries: usize = frame.captures_all.values().map(Vec::len).sum();
        let node_est = frame
            .rule
            .len()
            .saturating_add(frame.alias.as_ref().map_or(0, String::len))
            .saturating_add(frame.captures.len().saturating_mul(96))
            .saturating_add(all_cap_entries.saturating_mul(48))
            .saturating_add(frame.built_children.len().saturating_mul(24))
            .saturating_add(256);
        used = used.saturating_add(node_est);
        if used > max_bytes {
            return Err(Trace::error(
                "Resource",
                &format!(
                    "`{}` output exceeded memory budget limit ({} bytes)",
                    op, max_bytes
                ),
                vec![span.clone()],
            ));
        }
        let mut caps = BTreeMap::new();
        for (k, (s, e)) in frame.captures {
            caps.insert(
                Data::string(k),
                Data::tuple(vec![Data::Integer(s as i64), Data::Integer(e as i64)]),
            );
        }
        let mut caps_all = BTreeMap::new();
        for (k, spans) in frame.captures_all {
            let items: Vec<Data> = spans
                .into_iter()
                .map(|(s, e)| Data::tuple(vec![Data::Integer(s as i64), Data::Integer(e as i64)]))
                .collect();
            caps_all.insert(Data::string(k), Data::list(items));
        }
        let alias_val = match frame.alias {
            Some(a) => Data::label("Some", Data::string(a)),
            None => Data::label("None", Data::Unit),
        };
        let mut fields = BTreeMap::new();
        fields.insert("rule".into(), Data::string(frame.rule));
        fields.insert("alias".into(), alias_val);
        fields.insert("start".into(), Data::Integer(frame.start as i64));
        fields.insert("end".into(), Data::Integer(frame.end as i64));
        fields.insert("captures".into(), Data::map(caps));
        fields.insert("captures-all".into(), Data::map(caps_all));
        fields.insert("children".into(), Data::list(frame.built_children));
        let built = Data::label("Span-Node", Data::record(fields));
        if let Some(parent) = stack.last_mut() {
            parent.built_children.push(built);
        } else {
            return Ok(built);
        }
    }
    unreachable!("span_node_to_adt_data stack always starts with root")
}

/// Iterative post-order lowering of a [`SpanNode`] tree directly into
/// materialized `Parse-Node` ADT values without intermediate `ParseNode` trees,
/// enforcing `max_bytes` before allocating substrings.
fn span_node_to_parse_adt_data(
    root: SpanNode,
    input: &str,
    max_bytes: usize,
    op: &str,
    span: &crate::common::Span,
) -> Result<Data, Trace> {
    struct Frame {
        rule: String,
        alias: Option<String>,
        start: usize,
        end: usize,
        captures: BTreeMap<String, (usize, usize)>,
        captures_all: BTreeMap<String, Vec<(usize, usize)>>,
        pending_children: Vec<SpanNode>,
        built_children: Vec<Data>,
    }

    let make_frame = |mut node: SpanNode| {
        let mut kids = core::mem::take(&mut node.children);
        kids.reverse();
        Frame {
            rule: core::mem::take(&mut node.rule),
            alias: node.alias.take(),
            start: node.start,
            end: node.end,
            captures: core::mem::take(&mut node.captures),
            captures_all: core::mem::take(&mut node.captures_all),
            pending_children: kids,
            built_children: Vec::new(),
        }
    };

    let mut used = 0usize;
    let mut stack = vec![make_frame(root)];
    while let Some(top) = stack.last_mut() {
        if let Some(child) = top.pending_children.pop() {
            stack.push(make_frame(child));
            continue;
        }
        let frame = stack.pop().unwrap();
        let text_slice = input.get(frame.start..frame.end).unwrap_or("");
        let mut node_est = frame
            .rule
            .len()
            .saturating_add(frame.alias.as_ref().map_or(0, String::len))
            .saturating_add(text_slice.len())
            .saturating_add(frame.built_children.len().saturating_mul(24))
            .saturating_add(256);
        for (k, &(s, e)) in &frame.captures {
            node_est = node_est
                .saturating_add(k.len())
                .saturating_add(e.saturating_sub(s))
                .saturating_add(64);
        }
        for (k, spans) in &frame.captures_all {
            node_est = node_est.saturating_add(k.len()).saturating_add(32);
            for &(s, e) in spans {
                node_est = node_est.saturating_add(e.saturating_sub(s)).saturating_add(24);
            }
        }
        used = used.saturating_add(node_est);
        if used > max_bytes {
            return Err(Trace::error(
                "Resource",
                &format!(
                    "`{}` output exceeded memory budget limit ({} bytes)",
                    op, max_bytes
                ),
                vec![span.clone()],
            ));
        }
        let mut caps = BTreeMap::new();
        for (k, (s, e)) in frame.captures {
            caps.insert(Data::string(k), Data::string(input.get(s..e).unwrap_or("")));
        }
        let mut caps_all = BTreeMap::new();
        for (k, spans) in frame.captures_all {
            let items: Vec<Data> = spans
                .into_iter()
                .map(|(s, e)| Data::string(input.get(s..e).unwrap_or("")))
                .collect();
            caps_all.insert(Data::string(k), Data::list(items));
        }
        let alias_val = match frame.alias {
            Some(a) => Data::label("Some", Data::string(a)),
            None => Data::label("None", Data::Unit),
        };
        let mut fields = BTreeMap::new();
        fields.insert("rule".into(), Data::string(frame.rule));
        fields.insert("alias".into(), alias_val);
        fields.insert("text".into(), Data::string(text_slice));
        fields.insert("start".into(), Data::Integer(frame.start as i64));
        fields.insert("end".into(), Data::Integer(frame.end as i64));
        fields.insert("captures".into(), Data::map(caps));
        fields.insert("captures-all".into(), Data::map(caps_all));
        fields.insert("children".into(), Data::list(frame.built_children));
        let built = Data::label("Parse-Node", Data::record(fields));
        if let Some(parent) = stack.last_mut() {
            parent.built_children.push(built);
        } else {
            return Ok(built);
        }
    }
    unreachable!("span_node_to_parse_adt_data stack always starts with root")
}

fn parse_error_to_data(err: ParseError) -> Data {
    let mut fields = BTreeMap::new();
    fields.insert("kind".into(), Data::string(err.kind.as_str()));
    fields.insert("offset".into(), Data::Integer(err.offset as i64));
    fields.insert("line".into(), Data::Integer(err.line as i64));
    fields.insert("col".into(), Data::Integer(err.col as i64));
    fields.insert("rule".into(), Data::string(err.rule));
    fields.insert(
        "expected".into(),
        Data::list(err.expected.into_iter().map(Data::string).collect()),
    );
    fields.insert("found".into(), Data::string(err.found));
    fields.insert("committed".into(), Data::Boolean(err.committed));
    fields.insert("message".into(), Data::string(err.message));
    Data::record(fields)
}

fn extract_grammar_opts(
    val: Data,
    op: &str,
    type_err: &dyn Fn(&str) -> Trace,
) -> Result<GrammarOptions, Trace> {
    let Data::Record(rec) = val else {
        return Err(type_err(&format!(
            "`{}` expects an options Record `{{ max-depth, max-steps, max-bytes }}`, found '{}'",
            op,
            val.format_preview(256)
        )));
    };
    let mut opts = GrammarOptions::default();
    if let Some(v) = rec.get("max-depth") {
        let Data::Integer(n) = v else {
            return Err(type_err(&format!("`{}` option `max-depth` must be Int", op)));
        };
        opts.max_depth = usize::try_from((*n).clamp(1, 256)).unwrap_or(DEFAULT_MAX_RULE_DEPTH);
    }
    if let Some(v) = rec.get("max-steps") {
        let Data::Integer(n) = v else {
            return Err(type_err(&format!("`{}` option `max-steps` must be Int", op)));
        };
        opts.max_steps = usize::try_from((*n).max(1)).unwrap_or(usize::MAX);
    }
    if let Some(v) = rec.get("max-bytes") {
        let Data::Integer(n) = v else {
            return Err(type_err(&format!("`{}` option `max-bytes` must be Int", op)));
        };
        opts.max_bytes = usize::try_from((*n).max(0)).unwrap_or(usize::MAX);
    }
    Ok(opts)
}

fn trace_event_to_data(ev: TraceEvent) -> Data {
    let mut fields = BTreeMap::new();
    fields.insert("kind".into(), Data::string(ev.kind.as_str()));
    fields.insert("rule".into(), Data::string(ev.rule));
    fields.insert("depth".into(), Data::Integer(ev.depth as i64));
    fields.insert("offset".into(), Data::Integer(ev.offset as i64));
    fields.insert("end".into(), Data::Integer(ev.end as i64));
    fields.insert("detail".into(), Data::string(ev.detail));
    let mut cap_map = BTreeMap::new();
    for (k, v) in ev.captures {
        cap_map.insert(Data::string(k), Data::string(v));
    }
    fields.insert("captures".into(), Data::map(cap_map));
    Data::record(fields)
}

pub(in super::super) fn regex_err_to_outcome(err: RegexRuntimeError, op: &str, span: &crate::common::Span) -> Result<BuiltinOutcome, Trace> {
    match err {
        RegexRuntimeError::StepBudgetExceeded => Err(Trace::error(
            "Budget",
            &format!("`{}` exceeded Fiber step budget (possible pathological backtracking)", op),
            vec![span.clone()],
        )),
        RegexRuntimeError::OutputLimitExceeded(limit) => Err(Trace::error(
            "Resource",
            &format!(
                "`{}` output exceeded memory budget limit ({} bytes)",
                op, limit
            ),
            vec![span.clone()],
        )),
        RegexRuntimeError::MaxDepthExceeded => Ok(BuiltinOutcome::Condition(simple_condition(
            "std/grammar-error",
            op,
            "Grammar rule call depth limit exceeded",
        ))),
        RegexRuntimeError::MissingRule(r) => Ok(BuiltinOutcome::Condition(simple_condition(
            "std/grammar-error",
            op,
            format!("Grammar has no rule named `{}`", r),
        ))),
        RegexRuntimeError::LeftRecursion(cycle) => Ok(BuiltinOutcome::Condition(simple_condition(
            "std/grammar-left-recursion",
            op,
            format!("Left-recursive grammar cycle detected: {}", cycle.join(" -> ")),
        ))),
        RegexRuntimeError::InputTooLarge(limit) => Ok(BuiltinOutcome::Condition(simple_condition(
            "std/grammar-error",
            op,
            format!("Grammar input exceeded max_bytes limit ({} bytes)", limit),
        ))),
        other => Ok(BuiltinOutcome::Condition(simple_condition(
            "std/grammar-error",
            op,
            other.to_string(),
        ))),
    }
}

/// Converts fatal/non-match grammar runtime errors from a [`ParseError`] into
/// their canonical [`BuiltinOutcome`] condition or trace error, returning `None`
/// for ordinary parse misses (`"No-Match"`).
fn grammar_fatal_err_to_outcome(
    err: ParseError,
    max_out: usize,
    op: &str,
    span: &Span,
) -> Option<Result<BuiltinOutcome, Trace>> {
    use crate::common::regex::ParseErrorKind;
    match err.kind {
        ParseErrorKind::StepBudget => Some(regex_err_to_outcome(
            RegexRuntimeError::StepBudgetExceeded,
            op,
            span,
        )),
        ParseErrorKind::OutputLimit => Some(regex_err_to_outcome(
            RegexRuntimeError::OutputLimitExceeded(max_out),
            op,
            span,
        )),
        ParseErrorKind::MaxDepth => Some(regex_err_to_outcome(
            RegexRuntimeError::MaxDepthExceeded,
            op,
            span,
        )),
        ParseErrorKind::MissingRule => Some(regex_err_to_outcome(
            RegexRuntimeError::MissingRule(err.rule),
            op,
            span,
        )),
        ParseErrorKind::LeftRecursion => Some(regex_err_to_outcome(
            RegexRuntimeError::LeftRecursion(
                err.message
                    .strip_prefix("Left-recursive grammar cycle detected: ")
                    .unwrap_or(&err.message)
                    .split(" -> ")
                    .map(str::to_string)
                    .collect(),
            ),
            op,
            span,
        )),
        _ => None,
    }
}


/// Incrementally converts grammar [`TraceEvent`]s into a KikkoScript `List` of
/// event records, aborting with a `Resource` trace before exceeding `max_bytes`.
fn trace_events_to_data(
    events: Vec<TraceEvent>,
    max_bytes: usize,
    op: &str,
    span: &Span,
) -> Result<Data, Trace> {
    let mut used = 0usize;
    let mut list = Vec::with_capacity(events.len().min(4096));
    for ev in events {
        let cap_bytes = ev.captures.iter().fold(0usize, |acc, (k, v)| {
            acc.saturating_add(k.len())
                .saturating_add(v.len())
                .saturating_add(64)
        });
        let est = ev
            .rule
            .len()
            .saturating_add(ev.detail.len())
            .saturating_add(cap_bytes)
            .saturating_add(192);
        used = used.saturating_add(est);
        if used > max_bytes {
            return Err(Trace::error(
                "Resource",
                &format!(
                    "`{}` output exceeded memory budget limit ({} bytes)",
                    op, max_bytes
                ),
                vec![span.clone()],
            ));
        }
        list.push(trace_event_to_data(ev));
    }
    Ok(Data::list(list))
}

impl Fiber {
    /// Extracts a grammar record and caches its static left-recursion check
    /// keyed by the live immutable `Weak<RecordData>` pointer (zero ABA, zero
    /// memory leak, skips re-extracting and re-checking on repeated parses).
    #[allow(clippy::too_many_arguments)]
    fn parse_grammar_spans_cached(
        &mut self,
        g_data: Data,
        start_rule: &str,
        text: &str,
        opts: GrammarOptions,
        budget: &mut usize,
        record_trace: bool,
        op: &str,
        type_err: &dyn Fn(&str) -> Trace,
    ) -> Result<(Result<SpanNode, ParseError>, Vec<TraceEvent>), Trace> {
        let Data::Record(rec) = g_data else {
            return Err(type_err(&format!(
                "`{}` expects a grammar Record of Regex rules, found '{}'",
                op,
                g_data.format_preview(256)
            )));
        };

        // Prune dropped grammar entries and check for a live Weak pointer hit.
        self.grammar_lr_cache.retain(|(w, _, _)| w.strong_count() > 0);
        if let Some((_, cached_map, cached_lr)) = self
            .grammar_lr_cache
            .iter()
            .find(|(w, _, _)| w.as_ptr() == Arc::as_ptr(&rec))
        {
            let grammar = Arc::clone(cached_map);
            let lr_res = cached_lr.clone();
            if let Err(lr_err) = lr_res {
                return Ok((
                    Err(ParseError {
                        kind: crate::common::regex::ParseErrorKind::LeftRecursion,
                        offset: 0,
                        line: 1,
                        col: 1,
                        rule: start_rule.to_string(),
                        expected: Vec::new(),
                        found: String::new(),
                        committed: false,
                        message: lr_err.to_string(),
                    }),
                    Vec::new(),
                ));
            }
            return Ok(parse_grammar_spans_prechecked(
                &grammar,
                start_rule,
                text,
                opts,
                budget,
                record_trace,
            ));
        }

        let mut map = BTreeMap::new();
        for (k, v) in rec.iter() {
            match v {
                Data::Regex(rx) => {
                    map.insert(k.clone(), Arc::clone(rx));
                }
                other => {
                    return Err(type_err(&format!(
                        "`{}` grammar rule `{}` must be a Regex, found '{}'",
                        op,
                        k,
                        other.format_preview(256)
                    )));
                }
            }
        }
        let grammar = Arc::new(map);

        if text.len() > opts.max_bytes {
            return Ok(parse_grammar_spans_prechecked(
                &grammar,
                start_rule,
                text,
                opts,
                budget,
                record_trace,
            ));
        }

        let initial_outer = *budget;
        let mut eff_budget = initial_outer.min(opts.max_steps);
        let lr_res = check_grammar_left_recursion_budgeted(&grammar, &mut eff_budget);
        let consumed = initial_outer.min(opts.max_steps).saturating_sub(eff_budget);
        *budget = initial_outer.saturating_sub(consumed);

        match &lr_res {
            Ok(()) | Err(RegexRuntimeError::LeftRecursion(_)) => {
                if self.grammar_lr_cache.len() >= 16 {
                    let _ = self.grammar_lr_cache.pop_front();
                }
                self.grammar_lr_cache.push_back((
                    Arc::downgrade(&rec),
                    Arc::clone(&grammar),
                    lr_res.clone(),
                ));
            }
            Err(_) => {}
        }

        if let Err(err) = lr_res {
            let kind = match err {
                RegexRuntimeError::StepBudgetExceeded => {
                    crate::common::regex::ParseErrorKind::StepBudget
                }
                RegexRuntimeError::LeftRecursion(_) => {
                    crate::common::regex::ParseErrorKind::LeftRecursion
                }
                _ => crate::common::regex::ParseErrorKind::ParseError,
            };
            return Ok((
                Err(ParseError {
                    kind,
                    offset: 0,
                    line: 1,
                    col: 1,
                    rule: start_rule.to_string(),
                    expected: Vec::new(),
                    found: String::new(),
                    committed: false,
                    message: err.to_string(),
                }),
                Vec::new(),
            ));
        }

        let mut rem_opts = opts;
        rem_opts.max_steps = opts.max_steps.saturating_sub(consumed);
        Ok(parse_grammar_spans_prechecked(
            &grammar,
            start_rule,
            text,
            rem_opts,
            budget,
            record_trace,
        ))
    }


    pub(super) fn call_builtin_regex_grammar(
        &mut self,
        builtin: Builtin,
        arg: Data,
        span: &Span,
    ) -> Result<BuiltinOutcome, Trace> {
        match builtin {
            Builtin::RegexCompile => {
                let raw = expect_str_ref(span, &arg, "regex-compile")?;
                self.charge_work_steps(raw.len().max(1))?;
                let est_bytes = raw.len().saturating_mul(4).saturating_add(256);
                self.charge_bytes(est_bytes)?;
                match crate::common::regex::RegexProgram::compile_with_inline_adverbs(raw) {
                    Ok(prog) => Ok(BuiltinOutcome::Value(Data::label(
                        "Ok",
                        Data::Regex(Arc::new(prog)),
                    ))),
                    Err(err) => Ok(BuiltinOutcome::Value(Data::label(
                        "Err",
                        Data::string(err.message()),
                    ))),
                }
            }
            Builtin::RegexMatch => {
                let (rx_data, txt_data) = expect_tuple2(span, arg, "regex-match")?;
                let Data::Regex(rx) = rx_data else {
                    return Err(type_err(span, &format!(
                        "`regex-match` expects a Regex, found '{}'",
                        rx_data.format_preview(256)
                    )));
                };
                let text = expect_str_ref(span, &txt_data, "regex-match")?;
                let (_, init_budget) = self.take_op_step_budget(5_000_000);
                let mut budget = init_budget;
                let max_out = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                let res = rx.find_first_bounded(text, &mut budget, max_out);
                self.commit_op_step_budget(init_budget, budget);
                match res {
                    Ok(Some(m)) => {
                        let out = Data::label("Some", regex_match_to_data(m));
                        self.charge_host_value(&out)?;
                        Ok(BuiltinOutcome::Value(out))
                    }
                    Ok(None) => Ok(BuiltinOutcome::Value(Data::label("None", Data::Unit))),
                    Err(e) => regex_err_to_outcome(e, "regex-match", span),
                }
            }
            Builtin::RegexMatchAt | Builtin::RegexMatchFrom => {
                let op = builtin.name();
                let (rx_data, off_data, txt_data) = expect_tuple3(span, arg, op)?;
                let Data::Regex(rx) = rx_data else {
                    return Err(type_err(span, &format!(
                        "`{}` expects a Regex, found '{}'",
                        op,
                        rx_data.format_preview(256)
                    )));
                };
                let offset_i64 = expect_int(span, off_data, op)?;
                let text = expect_str_ref(span, &txt_data, op)?;
                let Ok(offset) = usize::try_from(offset_i64) else {
                    return Ok(BuiltinOutcome::Value(Data::label("None", Data::Unit)));
                };
                let (_, init_budget) = self.take_op_step_budget(5_000_000);
                let mut budget = init_budget;
                let max_out = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                let res = if builtin == Builtin::RegexMatchAt {
                    rx.match_at_bounded(text, offset, &mut budget, max_out)
                } else {
                    rx.find_from_bounded(text, offset, &mut budget, max_out)
                };
                self.commit_op_step_budget(init_budget, budget);
                match res {
                    Ok(Some(m)) => {
                        let out = Data::label("Some", regex_match_to_data(m));
                        self.charge_host_value(&out)?;
                        Ok(BuiltinOutcome::Value(out))
                    }
                    Ok(None) => Ok(BuiltinOutcome::Value(Data::label("None", Data::Unit))),
                    Err(e) => regex_err_to_outcome(e, op, span),
                }
            }
            Builtin::RegexFindAll => {
                let (rx_data, txt_data) = expect_tuple2(span, arg, "regex-find-all")?;
                let Data::Regex(rx) = rx_data else {
                    return Err(type_err(span, &format!(
                        "`regex-find-all` expects a Regex, found '{}'",
                        rx_data.format_preview(256)
                    )));
                };
                let text = expect_str_ref(span, &txt_data, "regex-find-all")?;
                let (_, init_budget) = self.take_op_step_budget(5_000_000);
                let mut budget = init_budget;
                let max_out = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                let res = rx.find_all_bounded(text, &mut budget, max_out);
                self.commit_op_step_budget(init_budget, budget);
                match res {
                    Ok(ms) => {
                        let items: Vec<Data> = ms.into_iter().map(regex_match_to_data).collect();
                        let out = Data::list(items);
                        self.charge_host_value(&out)?;
                        Ok(BuiltinOutcome::Value(out))
                    }
                    Err(e) => regex_err_to_outcome(e, "regex-find-all", span),
                }
            }
            Builtin::RegexReplace => {
                let (rx_data, rep_data, txt_data) = expect_tuple3(span, arg, "regex-replace")?;
                let Data::Regex(rx) = rx_data else {
                    return Err(type_err(span, &format!(
                        "`regex-replace` expects a Regex, found '{}'",
                        rx_data.format_preview(256)
                    )));
                };
                let rep = expect_str_ref(span, &rep_data, "regex-replace")?;
                let text = expect_str_ref(span, &txt_data, "regex-replace")?;
                let (_, init_budget) = self.take_op_step_budget(5_000_000);
                let mut budget = init_budget;
                let max_out = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                let res = rx.replace_all_bounded(text, rep, &mut budget, max_out);
                self.commit_op_step_budget(init_budget, budget);
                match res {
                    Ok(out) => {
                        self.charge_bytes(out.len())?;
                        Ok(BuiltinOutcome::Value(Data::string(out)))
                    }
                    Err(e) => regex_err_to_outcome(e, "regex-replace", span),
                }
            }
            Builtin::GrammarParse => {
                let (g_data, start_data, txt_data) = expect_tuple3(span, arg, "grammar-parse")?;
                let start_rule = expect_str_ref(span, &start_data, "grammar-parse")?;
                let text = expect_str_ref(span, &txt_data, "grammar-parse")?;
                let (_, init_budget) = self.take_op_step_budget(5_000_000);
                let mut budget = init_budget;
                let max_out = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                let opts = GrammarOptions {
                    max_depth: DEFAULT_MAX_RULE_DEPTH,
                    max_steps: budget,
                    max_bytes: usize::MAX,
                    max_alloc_bytes: max_out,
                    ..GrammarOptions::default()
                };
                let (res, _) = self.parse_grammar_spans_cached(
                    g_data,
                    start_rule,
                    text,
                    opts,
                    &mut budget,
                    false,
                    "grammar-parse",
                    &|msg| type_err(span, msg),
                )?;
                self.commit_op_step_budget(init_budget, budget);
                match res {
                    Ok(node) => {
                        let summary =
                            span_node_to_summary_data(&node, text, max_out, "grammar-parse", span)?;
                        let out = Data::label("Some", summary);
                        self.charge_host_value(&out)?;
                        Ok(BuiltinOutcome::Value(out))
                    }
                    Err(err) => {
                        if let Some(res) =
                            grammar_fatal_err_to_outcome(err, max_out, "grammar-parse", span)
                        {
                            res
                        } else {
                            Ok(BuiltinOutcome::Value(Data::label("None", Data::Unit)))
                        }
                    }
                }
            }
            Builtin::GrammarParseTree => {
                let (g_data, start_data, txt_data) = expect_tuple3(span, arg, "grammar-parse-tree")?;
                let start_rule = expect_str_ref(span, &start_data, "grammar-parse-tree")?;
                let text = expect_str_ref(span, &txt_data, "grammar-parse-tree")?;
                let (_, init_budget) = self.take_op_step_budget(5_000_000);
                let mut budget = init_budget;
                let max_out = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                let opts = GrammarOptions {
                    max_depth: DEFAULT_MAX_RULE_DEPTH,
                    max_steps: budget,
                    max_bytes: usize::MAX,
                    max_alloc_bytes: max_out,
                    ..GrammarOptions::default()
                };
                let (res, _) = self.parse_grammar_spans_cached(
                    g_data,
                    start_rule,
                    text,
                    opts,
                    &mut budget,
                    false,
                    "grammar-parse-tree",
                    &|msg| type_err(span, msg),
                )?;
                self.commit_op_step_budget(init_budget, budget);
                match res {
                    Ok(node) => {
                        let adt = span_node_to_parse_adt_data(
                            node,
                            text,
                            max_out,
                            "grammar-parse-tree",
                            span,
                        )?;
                        let out = Data::label("Some", adt);
                        self.charge_host_value(&out)?;
                        Ok(BuiltinOutcome::Value(out))
                    }
                    Err(err) => {
                        if let Some(res) =
                            grammar_fatal_err_to_outcome(err, max_out, "grammar-parse-tree", span)
                        {
                            res
                        } else {
                            Ok(BuiltinOutcome::Value(Data::label("None", Data::Unit)))
                        }
                    }
                }
            }
            Builtin::GrammarParseResult | Builtin::GrammarParseSpans => {
                let op = builtin.name();
                let (g_data, start_data, txt_data) = expect_tuple3(span, arg, op)?;
                let start_rule = expect_str_ref(span, &start_data, op)?;
                let text = expect_str_ref(span, &txt_data, op)?;
                let (outer_cap, init_budget) = self.take_op_step_budget(5_000_000);
                let mut budget = init_budget;
                let max_out = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                let opts = GrammarOptions {
                    max_alloc_bytes: max_out,
                    ..GrammarOptions::default()
                };
                let (res, _) = self.parse_grammar_spans_cached(
                    g_data,
                    start_rule,
                    text,
                    opts,
                    &mut budget,
                    false,
                    op,
                    &|msg| type_err(span, msg),
                )?;
                self.commit_op_step_budget(init_budget, budget);
                match res {
                    Ok(node) => {
                        let inner = if builtin == Builtin::GrammarParseSpans {
                            span_node_to_adt_data(node, max_out, op, span)?
                        } else {
                            span_node_to_parse_adt_data(node, text, max_out, op, span)?
                        };
                        let out = Data::label("Ok", inner);
                        self.charge_host_value(&out)?;
                        Ok(BuiltinOutcome::Value(out))
                    }
                    Err(err) => {
                        if err.kind == crate::common::regex::ParseErrorKind::StepBudget
                            && outer_cap
                            && budget == 0
                        {
                            return Err(Trace::error(
                                "Budget",
                                &format!("`{}` exceeded Fiber step budget (possible pathological backtracking)", op),
                                vec![span.clone()],
                            ));
                        }
                        if err.kind == crate::common::regex::ParseErrorKind::OutputLimit {
                            return Err(Trace::error(
                                "Resource",
                                &format!(
                                    "`{}` output exceeded memory budget limit ({} bytes)",
                                    op, max_out
                                ),
                                vec![span.clone()],
                            ));
                        }
                        let out = Data::label("Err", parse_error_to_data(err));
                        self.charge_host_value(&out)?;
                        Ok(BuiltinOutcome::Value(out))
                    }
                }
            }
            Builtin::GrammarParseOpts | Builtin::GrammarParseSpansOpts => {
                let op = builtin.name();
                let (opts_data, g_data, start_data, txt_data) = expect_tuple4(span, arg, op)?;
                let mut opts = extract_grammar_opts(opts_data, op, &|msg| type_err(span, msg))?;
                let start_rule = expect_str_ref(span, &start_data, op)?;
                let text = expect_str_ref(span, &txt_data, op)?;
                let (outer_cap, init_budget) = self.take_op_step_budget(5_000_000);
                let mut budget = init_budget;
                let max_out = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                opts.max_alloc_bytes = max_out;
                let (res, _) = self.parse_grammar_spans_cached(
                    g_data,
                    start_rule,
                    text,
                    opts,
                    &mut budget,
                    false,
                    op,
                    &|msg| type_err(span, msg),
                )?;
                self.commit_op_step_budget(init_budget, budget);
                match res {
                    Ok(node) => {
                        let inner = if builtin == Builtin::GrammarParseSpansOpts {
                            span_node_to_adt_data(node, max_out, op, span)?
                        } else {
                            span_node_to_parse_adt_data(node, text, max_out, op, span)?
                        };
                        let out = Data::label("Ok", inner);
                        self.charge_host_value(&out)?;
                        Ok(BuiltinOutcome::Value(out))
                    }
                    Err(err) => {
                        if err.kind == crate::common::regex::ParseErrorKind::StepBudget
                            && outer_cap
                            && budget == 0
                        {
                            return Err(Trace::error(
                                "Budget",
                                &format!("`{}` exceeded Fiber step budget (possible pathological backtracking)", op),
                                vec![span.clone()],
                            ));
                        }
                        if err.kind == crate::common::regex::ParseErrorKind::OutputLimit {
                            return Err(Trace::error(
                                "Resource",
                                &format!(
                                    "`{}` output exceeded memory budget limit ({} bytes)",
                                    op, max_out
                                ),
                                vec![span.clone()],
                            ));
                        }
                        let out = Data::label("Err", parse_error_to_data(err));
                        self.charge_host_value(&out)?;
                        Ok(BuiltinOutcome::Value(out))
                    }
                }
            }
            Builtin::GrammarTrace => {
                let (g_data, start_data, txt_data) = expect_tuple3(span, arg, "grammar-trace")?;
                let start_rule = expect_str_ref(span, &start_data, "grammar-trace")?;
                let text = expect_str_ref(span, &txt_data, "grammar-trace")?;
                let (_, init_budget) = self.take_op_step_budget(5_000_000);
                let mut budget = init_budget;
                let max_out = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                let opts = GrammarOptions {
                    max_depth: DEFAULT_MAX_RULE_DEPTH,
                    max_steps: budget,
                    max_bytes: usize::MAX,
                    max_alloc_bytes: max_out,
                    ..GrammarOptions::default()
                };
                let (res, events) = self.parse_grammar_spans_cached(
                    g_data,
                    start_rule,
                    text,
                    opts,
                    &mut budget,
                    true,
                    "grammar-trace",
                    &|msg| type_err(span, msg),
                )?;
                self.commit_op_step_budget(init_budget, budget);
                match res {
                    Ok(n) => {
                        let summary =
                            span_node_to_summary_data(&n, text, max_out, "grammar-trace", span)?;
                        let node_val = Data::label("Some", summary);
                        let ev_list =
                            trace_events_to_data(events, max_out, "grammar-trace", span)?;
                        let out = Data::tuple(vec![node_val, ev_list]);
                        self.charge_host_value(&out)?;
                        Ok(BuiltinOutcome::Value(out))
                    }
                    Err(err) => {
                        if let Some(res) =
                            grammar_fatal_err_to_outcome(err, max_out, "grammar-trace", span)
                        {
                            res
                        } else {
                            let ev_list =
                                trace_events_to_data(events, max_out, "grammar-trace", span)?;
                            let out =
                                Data::tuple(vec![Data::label("None", Data::Unit), ev_list]);
                            self.charge_host_value(&out)?;
                            Ok(BuiltinOutcome::Value(out))
                        }
                    }
                }
            }

            _ => unreachable!("non-regex/grammar builtin routed to regex_grammar"),
        }
    }
}
