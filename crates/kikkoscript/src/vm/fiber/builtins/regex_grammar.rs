use crate::{
    common::{
        Builtin, Data,
        regex::{
            CompiledGrammar, GrammarOptions, ParseError, RegexMatch, RegexRuntimeError, SpanNode,
            TraceEvent, DEFAULT_MAX_RULE_DEPTH,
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

/// Maximum caller-supplied grammar rule nesting depth permitted by
/// `grammar-parse-opts` and `grammar-parse-spans-opts` (backed by the explicit
/// heap-stack regex VM).
const MAX_GRAMMAR_OPT_DEPTH: i64 = 4096;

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
        opts.max_depth =
            usize::try_from((*n).clamp(1, MAX_GRAMMAR_OPT_DEPTH)).unwrap_or(DEFAULT_MAX_RULE_DEPTH);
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

fn input_too_large_error(start_rule: &str, text_len: usize, max_bytes: usize) -> ParseError {
    ParseError {
        kind: crate::common::regex::ParseErrorKind::InputTooLarge,
        offset: 0,
        line: 1,
        col: 1,
        rule: start_rule.to_string(),
        expected: Vec::new(),
        found: format!("{} bytes", text_len),
        committed: false,
        message: format!(
            "Input length ({} bytes) exceeds grammar max_bytes limit ({} bytes)",
            text_len, max_bytes
        ),
    }
}

fn compile_err_to_parse_error(err: &RegexRuntimeError, start_rule: &str) -> ParseError {
    use crate::common::regex::ParseErrorKind;
    let kind = match err {
        RegexRuntimeError::StepBudgetExceeded => ParseErrorKind::StepBudget,
        RegexRuntimeError::OutputLimitExceeded(_) => ParseErrorKind::OutputLimit,
        RegexRuntimeError::MaxDepthExceeded => ParseErrorKind::MaxDepth,
        RegexRuntimeError::InputTooLarge(_) => ParseErrorKind::InputTooLarge,
        RegexRuntimeError::MissingRule(_) => ParseErrorKind::MissingRule,
        RegexRuntimeError::LeftRecursion(_) => ParseErrorKind::LeftRecursion,
        _ => ParseErrorKind::ParseError,
    };
    let rule = match err {
        RegexRuntimeError::MissingRule(r) => r.clone(),
        _ => start_rule.to_string(),
    };
    ParseError {
        kind,
        offset: 0,
        line: 1,
        col: 1,
        rule,
        expected: Vec::new(),
        found: String::new(),
        committed: false,
        message: err.to_string(),
    }
}

impl Fiber {
    /// Extracts a grammar record and caches its compiled bytecode grammar (or
    /// static left-recursion error) keyed by the live immutable `Weak<RecordData>`
    /// pointer (zero ABA, zero memory leak, skips re-extracting, re-checking,
    /// and recompiling on repeated parses).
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

        // Prune dropped grammar entries, refresh retained byte accounting, and
        // check for a live Weak pointer hit.
        let mut kept_bytes = 0usize;
        self.grammar_lr_cache.retain(|(w, _, bytes)| {
            let alive = w.strong_count() > 0;
            if alive {
                kept_bytes = kept_bytes.saturating_add(*bytes);
            }
            alive
        });
        self.grammar_lr_cache_bytes = kept_bytes;
        if let Some(idx) = self
            .grammar_lr_cache
            .iter()
            .position(|(w, _, _)| w.as_ptr() == Arc::as_ptr(&rec))
        {
            let cached = self.grammar_lr_cache[idx].1.clone();
            if idx + 1 < self.grammar_lr_cache.len() {
                if let Some(entry) = self.grammar_lr_cache.remove(idx) {
                    self.grammar_lr_cache.push_back(entry);
                }
            }
            if text.len() > opts.max_bytes {
                return Ok((
                    Err(input_too_large_error(start_rule, text.len(), opts.max_bytes)),
                    Vec::new(),
                ));
            }
            return match cached {
                Ok(cg) => {
                    let (res, trace) =
                        cg.parse_spans_traced(start_rule, text, opts, budget, record_trace);
                    Ok((res.map_err(|b| *b), trace))
                }
                Err(lr_err) => Ok((
                    Err(compile_err_to_parse_error(&lr_err, start_rule)),
                    Vec::new(),
                )),
            };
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

        if text.len() > opts.max_bytes {
            return Ok((
                Err(input_too_large_error(start_rule, text.len(), opts.max_bytes)),
                Vec::new(),
            ));
        }

        let initial_outer = *budget;
        let clamped_budget = initial_outer.min(opts.max_steps);
        let mut eff_budget = clamped_budget;
        let compile_res =
            CompiledGrammar::compile_budgeted_bounded(map, &mut eff_budget, opts.max_alloc_bytes)
                .map(Arc::new);
        let consumed = clamped_budget.saturating_sub(eff_budget);
        *budget = initial_outer.saturating_sub(consumed);

        match &compile_res {
            Ok(_) | Err(RegexRuntimeError::LeftRecursion(_)) => {
                let entry_bytes = match &compile_res {
                    Ok(cg) => cg.compiled_bytes(),
                    Err(RegexRuntimeError::LeftRecursion(cycle)) => cycle.iter().fold(
                        core::mem::size_of::<RegexRuntimeError>().saturating_add(64),
                        |acc, s| {
                            acc.saturating_add(s.len())
                                .saturating_add(core::mem::size_of::<String>())
                        },
                    ),
                    Err(_) => unreachable!(),
                };
                let cache_cap = self
                    .remaining_memory_budget()
                    .map_or(8 * 1024 * 1024, |rem| rem / 2);
                while self.grammar_lr_cache_bytes > cache_cap {
                    let Some((_, _, evicted_bytes)) = self.grammar_lr_cache.pop_front() else {
                        break;
                    };
                    self.grammar_lr_cache_bytes =
                        self.grammar_lr_cache_bytes.saturating_sub(evicted_bytes);
                }
                if entry_bytes <= cache_cap {
                    while self.grammar_lr_cache.len() >= 16
                        || self.grammar_lr_cache_bytes.saturating_add(entry_bytes) > cache_cap
                    {
                        let Some((_, _, evicted_bytes)) = self.grammar_lr_cache.pop_front() else {
                            break;
                        };
                        self.grammar_lr_cache_bytes =
                            self.grammar_lr_cache_bytes.saturating_sub(evicted_bytes);
                    }
                    self.grammar_lr_cache.push_back((
                        Arc::downgrade(&rec),
                        compile_res.clone(),
                        entry_bytes,
                    ));
                    self.grammar_lr_cache_bytes =
                        self.grammar_lr_cache_bytes.saturating_add(entry_bytes);
                }
            }
            Err(_) => {}
        }

        let cg = match compile_res {
            Ok(cg) => cg,
            Err(err) => {
                return Ok((
                    Err(compile_err_to_parse_error(&err, start_rule)),
                    Vec::new(),
                ));
            }
        };

        let rem_opts = GrammarOptions {
            max_steps: opts.max_steps.saturating_sub(consumed),
            ..opts
        };
        let (res, trace) = cg.parse_spans_traced(start_rule, text, rem_opts, budget, record_trace);
        Ok((res.map_err(|b| *b), trace))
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::common::{
        lambda::Lambda,
        regex::{RegexFlags, RegexProgram},
        Closure,
    };

    fn make_medium_grammar_record(seed: usize) -> Data {
        let tok = RegexFlags {
            ratchet: true,
            ..RegexFlags::default()
        };
        let mut fields = BTreeMap::new();
        let mut top_alts = Vec::new();
        for i in 0..24 {
            let rname = format!("r_{}_{}", seed, i);
            let pat = format!(
                "'tok_{}_{}_a' | 'tok_{}_{}_b' | <alpha>+ <digit>*",
                seed, i, seed, i
            );
            fields.insert(
                rname.clone(),
                Data::Regex(Arc::new(RegexProgram::compile(&pat, tok).unwrap())),
            );
            top_alts.push(format!("<{}>", rname));
        }
        let top_pat = top_alts.join(" | ");
        fields.insert(
            "top".to_string(),
            Data::Regex(Arc::new(RegexProgram::compile(&top_pat, tok).unwrap())),
        );
        Data::record(fields)
    }

    #[test]
    fn wave11b_r1_h4_fiber_grammar_lr_cache_enforces_byte_cap() {
        let live_grammars: Vec<Data> = (0..16).map(make_medium_grammar_record).collect();
        let sample_cg = CompiledGrammar::from_data(&live_grammars[0]).unwrap();
        let single_bytes = sample_cg.compiled_bytes();
        assert!(
            single_bytes > 4_096,
            "expected medium grammar compiled_bytes > 4 KiB, got {}",
            single_bytes
        );

        // Configure Fiber memory budget so `cache_cap = rem / 2` fits ~3 grammars,
        // proving 16 live grammars cannot bypass the Fiber budget via LRU retention.
        let mem_budget = single_bytes.saturating_mul(6).max(64 * 1024);
        let mut fiber = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
            .with_memory_budget(mem_budget)
            .with_step_budget(5_000_000);
        let span = Span::point(&crate::common::Source::source("<test>"), 0);

        for (idx, g) in live_grammars.iter().enumerate() {
            let rem_before = fiber.remaining_memory_budget().unwrap();
            let arg = Data::tuple(vec![
                g.clone(),
                Data::string("top"),
                Data::string(format!("tok_{}_0_a", idx)),
            ]);
            let outcome = fiber
                .call_builtin_regex_grammar(Builtin::GrammarParse, arg, &span)
                .expect("grammar-parse must succeed within memory budget");
            assert!(matches!(outcome, BuiltinOutcome::Value(_)));
            assert!(
                fiber.grammar_lr_cache_bytes <= rem_before / 2,
                "cache bytes {} exceeded half of remaining budget {}",
                fiber.grammar_lr_cache_bytes,
                rem_before
            );
        }
        assert!(
            fiber.grammar_lr_cache.len() < 16,
            "expected LRU byte cap eviction across 16 live grammars, len={}",
            fiber.grammar_lr_cache.len()
        );

        // A single grammar whose compiled footprint exceeds `rem / 2` must skip
        // cache insertion rather than exceeding the cache byte cap.
        let tiny_mem = single_bytes.saturating_add(single_bytes / 2);
        let mut tiny_fiber = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
            .with_memory_budget(tiny_mem)
            .with_step_budget(5_000_000);
        let arg = Data::tuple(vec![
            live_grammars[0].clone(),
            Data::string("top"),
            Data::string("tok_0_0_a"),
        ]);
        let outcome = tiny_fiber
            .call_builtin_regex_grammar(Builtin::GrammarParse, arg, &span)
            .expect("grammar-parse must succeed even when grammar skips cache");
        assert!(matches!(outcome, BuiltinOutcome::Value(_)));
        assert_eq!(tiny_fiber.grammar_lr_cache.len(), 0);
        assert_eq!(tiny_fiber.grammar_lr_cache_bytes, 0);

        // Dropping all live grammar records and parsing a tiny grammar prunes dead
        // weak entries and accurately subtracts their cached bytes.
        drop(live_grammars);
        let mut small_fields = BTreeMap::new();
        small_fields.insert(
            "top".to_string(),
            Data::Regex(Arc::new(
                RegexProgram::compile("'ok'", RegexFlags::default()).unwrap(),
            )),
        );
        let small_g = Data::record(small_fields);
        let small_bytes = CompiledGrammar::from_data(&small_g).unwrap().compiled_bytes();
        let arg_small = Data::tuple(vec![small_g, Data::string("top"), Data::string("ok")]);
        let _ = fiber
            .call_builtin_regex_grammar(Builtin::GrammarParse, arg_small, &span)
            .expect("small grammar-parse must succeed");
        assert_eq!(fiber.grammar_lr_cache.len(), 1);
        assert_eq!(fiber.grammar_lr_cache_bytes, small_bytes);
    }

    #[test]
    fn wave12a_extract_grammar_opts_lifts_max_depth_cap_to_4096() {
        let span = Span::point(&crate::common::Source::source("<test>"), 0);
        let mk_opts = |depth: i64| {
            let mut m = BTreeMap::new();
            m.insert("max-depth".to_string(), Data::Integer(depth));
            Data::record(m)
        };
        let make_err = |msg: &str| Trace::error("Type", msg, vec![span.clone()]);

        // Default when omitted stays DEFAULT_MAX_RULE_DEPTH (96).
        let def_opts = extract_grammar_opts(Data::record(BTreeMap::new()), "test", &make_err)
            .expect("empty opts record succeeds");
        assert_eq!(def_opts.max_depth, DEFAULT_MAX_RULE_DEPTH);

        // Values > 256 up to 4096 are accepted accurately.
        assert_eq!(
            extract_grammar_opts(mk_opts(512), "test", &make_err)
                .unwrap()
                .max_depth,
            512
        );
        assert_eq!(
            extract_grammar_opts(mk_opts(4096), "test", &make_err)
                .unwrap()
                .max_depth,
            4096
        );

        // Values > 4096 clamp to 4096; non-positive / i64::MIN clamp to 1.
        assert_eq!(
            extract_grammar_opts(mk_opts(4097), "test", &make_err)
                .unwrap()
                .max_depth,
            4096
        );
        assert_eq!(
            extract_grammar_opts(mk_opts(i64::MAX), "test", &make_err)
                .unwrap()
                .max_depth,
            4096
        );
        assert_eq!(
            extract_grammar_opts(mk_opts(0), "test", &make_err)
                .unwrap()
                .max_depth,
            1
        );
        assert_eq!(
            extract_grammar_opts(mk_opts(-42), "test", &make_err)
                .unwrap()
                .max_depth,
            1
        );
        assert_eq!(
            extract_grammar_opts(mk_opts(i64::MIN), "test", &make_err)
                .unwrap()
                .max_depth,
            1
        );

        // Non-Int max-depth still raises a clean Type error.
        let mut bad = BTreeMap::new();
        bad.insert("max-depth".to_string(), Data::string("512"));
        let err = extract_grammar_opts(Data::record(bad), "test", &make_err)
            .expect_err("non-Int max-depth must be rejected");
        assert_eq!(err.kind(), "Type");

        // End-to-end check: a 300-deep recursive grammar succeeds under max-depth = 512
        // (would have failed under the legacy 256 clamp) and fails cleanly with Max-Depth
        // when nesting exceeds max-depth.
        let mut rec_fields = BTreeMap::new();
        rec_fields.insert(
            "top".to_string(),
            Data::Regex(Arc::new(
                RegexProgram::compile("'(' <top> ')' | 'x'", RegexFlags::default()).unwrap(),
            )),
        );
        let rec_grammar = Data::record(rec_fields);
        let input_300 = format!("{}x{}", "(".repeat(300), ")".repeat(300));
        let mut fiber = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
            .with_memory_budget(16 * 1024 * 1024)
            .with_step_budget(5_000_000);
        let ok_arg = Data::tuple(vec![
            mk_opts(512),
            rec_grammar.clone(),
            Data::string("top"),
            Data::string(input_300),
        ]);
        let ok_outcome = fiber
            .call_builtin_regex_grammar(Builtin::GrammarParseSpansOpts, ok_arg, &span)
            .expect("depth 300 with max-depth = 512 must succeed");
        match ok_outcome {
            BuiltinOutcome::Value(Data::Label(lbl)) => {
                assert_eq!(lbl.0.as_str(), "Ok", "expected Ok for depth 300 under max-depth = 512");
            }
            _ => panic!("expected Value(Ok(...)) outcome for depth 300"),
        }

        let input_520 = format!("{}x{}", "(".repeat(520), ")".repeat(520));
        let err_arg = Data::tuple(vec![
            mk_opts(512),
            rec_grammar,
            Data::string("top"),
            Data::string(input_520),
        ]);
        let err_outcome = fiber
            .call_builtin_regex_grammar(Builtin::GrammarParseSpansOpts, err_arg, &span)
            .expect("depth 520 with max-depth = 512 must return Err(Parse-Error)");
        match err_outcome {
            BuiltinOutcome::Value(Data::Label(lbl)) => {
                assert_eq!(lbl.0.as_str(), "Err");
                if let Data::Record(rec) = &lbl.1 {
                    assert_eq!(rec.get("kind"), Some(&Data::string("Max-Depth")));
                } else {
                    panic!("expected Parse-Error record");
                }
            }
            _ => panic!("expected Value(Err(Parse-Error)) outcome for depth 520"),
        }
    }
}
