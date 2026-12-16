use crate::{
    common::{
        data::{Builtin, Data, SharedMap, SharedSet},
        effect::Effect,
        rat::Rat,
        regex::{
            check_grammar_left_recursion_budgeted, parse_grammar_spans_prechecked, GrammarOptions,
            ParseError, RegexMatch, RegexRuntimeError, SpanNode, TraceEvent,
            DEFAULT_MAX_RULE_DEPTH,
        },
    },
    compat::*,
    vm::{math, trace::Trace},
};

use super::Fiber;

/// Outcome of invoking a built-in VM primitive: either an immediate value or a
/// recoverable Lisp condition yielded to enclosing `handle` / `restart` frames.
pub(super) enum BuiltinOutcome {
    Value(Data),
    Condition(Effect),
}

#[inline]
fn hrtb_str_ref<F: for<'a> Fn(&'a Data, &str) -> Result<&'a str, Trace>>(f: F) -> F {
    f
}

fn expect_str_ref_with_span<'a>(
    d: &'a Data,
    op: &str,
    span: &crate::common::span::Span,
) -> Result<&'a str, Trace> {
    match d {
        Data::String(s) => Ok(s.as_str()),
        other => Err(Trace::error(
            "Type",
            &format!(
                "`{}` expects a String, found '{}'",
                op,
                other.format_preview(256)
            ),
            vec![span.clone()],
        )),
    }
}

fn simple_condition(tag: &str, op: &str, message: impl Into<String>) -> Effect {
    let mut fields = BTreeMap::new();
    fields.insert("op".into(), Data::string(op));
    fields.insert("message".into(), Data::string(message.into()));
    Effect::condition(Data::tuple(vec![Data::keyword(tag), Data::record(fields)]))
}

fn regex_match_to_data(m: RegexMatch) -> Data {
    let mut caps = BTreeMap::new();
    for (k, v) in m.captures {
        caps.insert(Data::string(k), Data::string(v));
    }
    let pos_list: Vec<Data> = m.pos.into_iter().map(Data::string).collect();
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
    span: &crate::common::span::Span,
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
    span: &crate::common::span::Span,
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
    span: &crate::common::span::Span,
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
    fields.insert("kind".into(), Data::string(err.kind));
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
    fields.insert("kind".into(), Data::string(ev.kind));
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

pub(super) fn regex_err_to_outcome(err: RegexRuntimeError, op: &str, span: &crate::common::span::Span) -> Result<BuiltinOutcome, Trace> {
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
    }
}

impl Fiber {
    /// Extracts a grammar record and caches its static left-recursion check
    /// keyed by the live immutable `Weak<RecordData>` pointer (zero ABA, zero
    /// memory leak, skips re-extracting and re-checking on repeated parses).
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
                        kind: "Left-Recursion",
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
                    let _ = self.grammar_lr_cache.remove(0);
                }
                self.grammar_lr_cache.push((
                    Arc::downgrade(&rec),
                    Arc::clone(&grammar),
                    lr_res.clone(),
                ));
            }
            Err(_) => {}
        }

        if let Err(err) = lr_res {
            let kind = match err {
                RegexRuntimeError::StepBudgetExceeded => "Step-Budget",
                RegexRuntimeError::LeftRecursion(_) => "Left-Recursion",
                _ => "Parse-Error",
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

    /// Executes a built-in VM primitive, returning either a value or a
    /// recoverable condition.
    pub(super) fn call_builtin_tick(
        &mut self,
        builtin: Builtin,
        arg: Data,
    ) -> Result<BuiltinOutcome, Trace> {
        let span = self.current_span();
        let type_err = |msg: &str| Trace::error("Type", msg, vec![span.clone()]);
        let expect_int = |d: Data, op: &str| -> Result<i64, Trace> {
            match d {
                Data::Integer(n) => Ok(n),
                other => Err(type_err(&format!(
                    "`{}` expects an Int, found '{}'",
                    op,
                    other.format_preview(256)
                ))),
            }
        };
        let expect_float = |d: Data, op: &str| -> Result<f64, Trace> {
            match d {
                Data::Float(f) => Ok(f),
                other => Err(type_err(&format!(
                    "`{}` expects a Float, found '{}'",
                    op,
                    other.format_preview(256)
                ))),
            }
        };
        let expect_rat = |d: Data, op: &str| -> Result<Rat, Trace> {
            match d {
                Data::Rat(r) => Ok(*r),
                other => Err(type_err(&format!(
                    "`{}` expects a Rat, found '{}'",
                    op,
                    other.format_preview(256)
                ))),
            }
        };
        let expect_bytes = |d: Data, op: &str| -> Result<Arc<Vec<u8>>, Trace> {
            match d {
                Data::Bytes(b) => Ok(b),
                other => Err(type_err(&format!(
                    "`{}` expects Bytes, found '{}'",
                    op,
                    other.format_preview(256)
                ))),
            }
        };
        let expect_f64_arr = |d: Data, op: &str| -> Result<Arc<Vec<f64>>, Trace> {
            match d {
                Data::FloatArray(v) => Ok(v),
                other => Err(type_err(&format!(
                    "`{}` expects an F64Array, found '{}'",
                    op,
                    other.format_preview(256)
                ))),
            }
        };
        let expect_str_ref = hrtb_str_ref(|d, op| expect_str_ref_with_span(d, op, &span));
        let expect_str = |d: Data, op: &str| -> Result<String, Trace> {
            match d {
                Data::String(s) => Ok(s.into_string()),
                other => Err(type_err(&format!(
                    "`{}` expects a String, found '{}'",
                    op,
                    other.format_preview(256)
                ))),
            }
        };
        let expect_tuple2 = |d: Data, op: &str| -> Result<(Data, Data), Trace> {
            match d {
                Data::Tuple(elems) if elems.len() == 2 => {
                    let mut elems = elems.into_vec();
                    let b = elems.pop().unwrap();
                    let a = elems.pop().unwrap();
                    Ok((a, b))
                }
                other => Err(type_err(&format!(
                    "`{}` expects a 2-tuple, found '{}'",
                    op,
                    other.format_preview(256)
                ))),
            }
        };
        let expect_tuple3 = |d: Data, op: &str| -> Result<(Data, Data, Data), Trace> {
            match d {
                Data::Tuple(elems) if elems.len() == 3 => {
                    let mut elems = elems.into_vec();
                    let c = elems.pop().unwrap();
                    let b = elems.pop().unwrap();
                    let a = elems.pop().unwrap();
                    Ok((a, b, c))
                }
                other => Err(type_err(&format!(
                    "`{}` expects a 3-tuple, found '{}'",
                    op,
                    other.format_preview(256)
                ))),
            }
        };
        let expect_tuple4 = |d: Data, op: &str| -> Result<(Data, Data, Data, Data), Trace> {
            match d {
                Data::Tuple(elems) if elems.len() == 4 => {
                    let mut elems = elems.into_vec();
                    let d = elems.pop().unwrap();
                    let c = elems.pop().unwrap();
                    let b = elems.pop().unwrap();
                    let a = elems.pop().unwrap();
                    Ok((a, b, c, d))
                }
                other => Err(type_err(&format!(
                    "`{}` expects a 4-tuple, found '{}'",
                    op,
                    other.format_preview(256)
                ))),
            }
        };

        match builtin {
            Builtin::RatNew => {
                let (a, b) = expect_tuple2(arg, "rat")?;
                let num = expect_int(a, "rat")?;
                let den = expect_int(b, "rat")?;
                match Rat::new(num as i128, den as i128) {
                    Ok(r) => {
                        self.charge_bytes(core::mem::size_of::<Rat>())?;
                        Ok(BuiltinOutcome::Value(Data::rat(r)))
                    }
                    Err(msg) => Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/zero-div",
                        "rat",
                        msg.to_string(),
                    ))),
                }
            }
            Builtin::RatFromInt => {
                let n = expect_int(arg, "rat-from-int")?;
                self.charge_bytes(core::mem::size_of::<Rat>())?;
                Ok(BuiltinOutcome::Value(Data::rat(Rat::from_int(n))))
            }
            Builtin::RatNum => {
                let r = expect_rat(arg, "rat-num")?;
                match i64::try_from(r.num()) {
                    Ok(n) => Ok(BuiltinOutcome::Value(Data::Integer(n))),
                    Err(_) => Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/arithmetic-overflow",
                        "rat-num",
                        format!("Rational numerator {} does not fit in Int (i64)", r.num()),
                    ))),
                }
            }
            Builtin::RatDen => {
                let r = expect_rat(arg, "rat-den")?;
                match i64::try_from(r.den()) {
                    Ok(d) => Ok(BuiltinOutcome::Value(Data::Integer(d))),
                    Err(_) => Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/arithmetic-overflow",
                        "rat-den",
                        format!("Rational denominator {} does not fit in Int (i64)", r.den()),
                    ))),
                }
            }
            Builtin::RatToFloat => {
                let r = expect_rat(arg, "rat-to-float")?;
                Ok(BuiltinOutcome::Value(Data::Float(r.to_f64())))
            }
            Builtin::U64Div => {
                let (a_data, b_data) = expect_tuple2(arg, "u64-div")?;
                let a = expect_int(a_data, "u64-div")? as u64;
                let b = expect_int(b_data, "u64-div")? as u64;
                if b == 0 {
                    return Ok(BuiltinOutcome::Condition(Fiber::zero_div_condition(
                        Data::Integer(a as i64),
                        Data::Integer(0),
                        "u64-div",
                    )));
                }
                Ok(BuiltinOutcome::Value(Data::Integer((a / b) as i64)))
            }
            Builtin::U64Rem => {
                let (a_data, b_data) = expect_tuple2(arg, "u64-rem")?;
                let a = expect_int(a_data, "u64-rem")? as u64;
                let b = expect_int(b_data, "u64-rem")? as u64;
                if b == 0 {
                    return Ok(BuiltinOutcome::Condition(Fiber::zero_div_condition(
                        Data::Integer(a as i64),
                        Data::Integer(0),
                        "u64-rem",
                    )));
                }
                Ok(BuiltinOutcome::Value(Data::Integer((a % b) as i64)))
            }
            Builtin::RegexMatch => {
                let (rx_data, txt_data) = expect_tuple2(arg, "regex-match")?;
                let Data::Regex(rx) = rx_data else {
                    return Err(type_err(&format!(
                        "`regex-match` expects a Regex, found '{}'",
                        rx_data.format_preview(256)
                    )));
                };
                let text = expect_str_ref(&txt_data, "regex-match")?;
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
                    Err(e) => regex_err_to_outcome(e, "regex-match", &span),
                }
            }
            Builtin::RegexFindAll => {
                let (rx_data, txt_data) = expect_tuple2(arg, "regex-find-all")?;
                let Data::Regex(rx) = rx_data else {
                    return Err(type_err(&format!(
                        "`regex-find-all` expects a Regex, found '{}'",
                        rx_data.format_preview(256)
                    )));
                };
                let text = expect_str_ref(&txt_data, "regex-find-all")?;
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
                    Err(e) => regex_err_to_outcome(e, "regex-find-all", &span),
                }
            }
            Builtin::RegexReplace => {
                let (rx_data, rep_data, txt_data) = expect_tuple3(arg, "regex-replace")?;
                let Data::Regex(rx) = rx_data else {
                    return Err(type_err(&format!(
                        "`regex-replace` expects a Regex, found '{}'",
                        rx_data.format_preview(256)
                    )));
                };
                let rep = expect_str_ref(&rep_data, "regex-replace")?;
                let text = expect_str_ref(&txt_data, "regex-replace")?;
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
                    Err(e) => regex_err_to_outcome(e, "regex-replace", &span),
                }
            }
            Builtin::GrammarParse => {
                let (g_data, start_data, txt_data) = expect_tuple3(arg, "grammar-parse")?;
                let start_rule = expect_str_ref(&start_data, "grammar-parse")?;
                let text = expect_str_ref(&txt_data, "grammar-parse")?;
                let (_, init_budget) = self.take_op_step_budget(5_000_000);
                let mut budget = init_budget;
                let max_out = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                let opts = GrammarOptions {
                    max_depth: DEFAULT_MAX_RULE_DEPTH,
                    max_steps: budget,
                    max_bytes: usize::MAX,
                    max_alloc_bytes: max_out,
                };
                let (res, _) = self.parse_grammar_spans_cached(
                    g_data,
                    start_rule,
                    text,
                    opts,
                    &mut budget,
                    false,
                    "grammar-parse",
                    &type_err,
                )?;
                self.commit_op_step_budget(init_budget, budget);
                match res {
                    Ok(node) => {
                        let summary =
                            span_node_to_summary_data(&node, text, max_out, "grammar-parse", &span)?;
                        let out = Data::label("Some", summary);
                        self.charge_host_value(&out)?;
                        Ok(BuiltinOutcome::Value(out))
                    }
                    Err(err) => match err.kind {
                        "Step-Budget" => regex_err_to_outcome(
                            RegexRuntimeError::StepBudgetExceeded,
                            "grammar-parse",
                            &span,
                        ),
                        "Output-Limit" => regex_err_to_outcome(
                            RegexRuntimeError::OutputLimitExceeded(max_out),
                            "grammar-parse",
                            &span,
                        ),
                        "Max-Depth" => regex_err_to_outcome(
                            RegexRuntimeError::MaxDepthExceeded,
                            "grammar-parse",
                            &span,
                        ),
                        "Missing-Rule" => regex_err_to_outcome(
                            RegexRuntimeError::MissingRule(err.rule),
                            "grammar-parse",
                            &span,
                        ),
                        "Left-Recursion" => regex_err_to_outcome(
                            RegexRuntimeError::LeftRecursion(
                                err.message
                                    .strip_prefix("Left-recursive grammar cycle detected: ")
                                    .unwrap_or(&err.message)
                                    .split(" -> ")
                                    .map(str::to_string)
                                    .collect(),
                            ),
                            "grammar-parse",
                            &span,
                        ),
                        _ => Ok(BuiltinOutcome::Value(Data::label("None", Data::Unit))),
                    },
                }
            }
            Builtin::GrammarParseTree => {
                let (g_data, start_data, txt_data) = expect_tuple3(arg, "grammar-parse-tree")?;
                let start_rule = expect_str_ref(&start_data, "grammar-parse-tree")?;
                let text = expect_str_ref(&txt_data, "grammar-parse-tree")?;
                let (_, init_budget) = self.take_op_step_budget(5_000_000);
                let mut budget = init_budget;
                let max_out = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                let opts = GrammarOptions {
                    max_depth: DEFAULT_MAX_RULE_DEPTH,
                    max_steps: budget,
                    max_bytes: usize::MAX,
                    max_alloc_bytes: max_out,
                };
                let (res, _) = self.parse_grammar_spans_cached(
                    g_data,
                    start_rule,
                    text,
                    opts,
                    &mut budget,
                    false,
                    "grammar-parse-tree",
                    &type_err,
                )?;
                self.commit_op_step_budget(init_budget, budget);
                match res {
                    Ok(node) => {
                        let adt = span_node_to_parse_adt_data(
                            node,
                            text,
                            max_out,
                            "grammar-parse-tree",
                            &span,
                        )?;
                        let out = Data::label("Some", adt);
                        self.charge_host_value(&out)?;
                        Ok(BuiltinOutcome::Value(out))
                    }
                    Err(err) => match err.kind {
                        "Step-Budget" => regex_err_to_outcome(
                            RegexRuntimeError::StepBudgetExceeded,
                            "grammar-parse-tree",
                            &span,
                        ),
                        "Output-Limit" => regex_err_to_outcome(
                            RegexRuntimeError::OutputLimitExceeded(max_out),
                            "grammar-parse-tree",
                            &span,
                        ),
                        "Max-Depth" => regex_err_to_outcome(
                            RegexRuntimeError::MaxDepthExceeded,
                            "grammar-parse-tree",
                            &span,
                        ),
                        "Missing-Rule" => regex_err_to_outcome(
                            RegexRuntimeError::MissingRule(err.rule),
                            "grammar-parse-tree",
                            &span,
                        ),
                        "Left-Recursion" => regex_err_to_outcome(
                            RegexRuntimeError::LeftRecursion(
                                err.message
                                    .strip_prefix("Left-recursive grammar cycle detected: ")
                                    .unwrap_or(&err.message)
                                    .split(" -> ")
                                    .map(str::to_string)
                                    .collect(),
                            ),
                            "grammar-parse-tree",
                            &span,
                        ),
                        _ => Ok(BuiltinOutcome::Value(Data::label("None", Data::Unit))),
                    },
                }
            }
            Builtin::GrammarParseResult | Builtin::GrammarParseSpans => {
                let op = builtin.name();
                let (g_data, start_data, txt_data) = expect_tuple3(arg, op)?;
                let start_rule = expect_str_ref(&start_data, op)?;
                let text = expect_str_ref(&txt_data, op)?;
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
                    &type_err,
                )?;
                self.commit_op_step_budget(init_budget, budget);
                match res {
                    Ok(node) => {
                        let inner = if builtin == Builtin::GrammarParseSpans {
                            span_node_to_adt_data(node, max_out, op, &span)?
                        } else {
                            span_node_to_parse_adt_data(node, text, max_out, op, &span)?
                        };
                        let out = Data::label("Ok", inner);
                        self.charge_host_value(&out)?;
                        Ok(BuiltinOutcome::Value(out))
                    }
                    Err(err) => {
                        if err.kind == "Step-Budget" && outer_cap && budget == 0 {
                            return Err(Trace::error(
                                "Budget",
                                &format!("`{}` exceeded Fiber step budget (possible pathological backtracking)", op),
                                vec![span.clone()],
                            ));
                        }
                        if err.kind == "Output-Limit" {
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
                let (opts_data, g_data, start_data, txt_data) = expect_tuple4(arg, op)?;
                let mut opts = extract_grammar_opts(opts_data, op, &type_err)?;
                let start_rule = expect_str_ref(&start_data, op)?;
                let text = expect_str_ref(&txt_data, op)?;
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
                    &type_err,
                )?;
                self.commit_op_step_budget(init_budget, budget);
                match res {
                    Ok(node) => {
                        let inner = if builtin == Builtin::GrammarParseSpansOpts {
                            span_node_to_adt_data(node, max_out, op, &span)?
                        } else {
                            span_node_to_parse_adt_data(node, text, max_out, op, &span)?
                        };
                        let out = Data::label("Ok", inner);
                        self.charge_host_value(&out)?;
                        Ok(BuiltinOutcome::Value(out))
                    }
                    Err(err) => {
                        if err.kind == "Step-Budget" && outer_cap && budget == 0 {
                            return Err(Trace::error(
                                "Budget",
                                &format!("`{}` exceeded Fiber step budget (possible pathological backtracking)", op),
                                vec![span.clone()],
                            ));
                        }
                        if err.kind == "Output-Limit" {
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
                let (g_data, start_data, txt_data) = expect_tuple3(arg, "grammar-trace")?;
                let start_rule = expect_str_ref(&start_data, "grammar-trace")?;
                let text = expect_str_ref(&txt_data, "grammar-trace")?;
                let (_, init_budget) = self.take_op_step_budget(5_000_000);
                let mut budget = init_budget;
                let max_out = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                let opts = GrammarOptions {
                    max_depth: DEFAULT_MAX_RULE_DEPTH,
                    max_steps: budget,
                    max_bytes: usize::MAX,
                    max_alloc_bytes: max_out,
                };
                let (res, events) = self.parse_grammar_spans_cached(
                    g_data,
                    start_rule,
                    text,
                    opts,
                    &mut budget,
                    true,
                    "grammar-trace",
                    &type_err,
                )?;
                self.commit_op_step_budget(init_budget, budget);
                match res {
                    Ok(n) => {
                        let summary =
                            span_node_to_summary_data(&n, text, max_out, "grammar-trace", &span)?;
                        let node_val = Data::label("Some", summary);
                        let ev_list: Vec<Data> =
                            events.into_iter().map(trace_event_to_data).collect();
                        let out = Data::tuple(vec![node_val, Data::list(ev_list)]);
                        self.charge_host_value(&out)?;
                        Ok(BuiltinOutcome::Value(out))
                    }
                    Err(err) => match err.kind {
                        "Step-Budget" => regex_err_to_outcome(
                            RegexRuntimeError::StepBudgetExceeded,
                            "grammar-trace",
                            &span,
                        ),
                        "Output-Limit" => regex_err_to_outcome(
                            RegexRuntimeError::OutputLimitExceeded(max_out),
                            "grammar-trace",
                            &span,
                        ),
                        "Max-Depth" => regex_err_to_outcome(
                            RegexRuntimeError::MaxDepthExceeded,
                            "grammar-trace",
                            &span,
                        ),
                        "Missing-Rule" => regex_err_to_outcome(
                            RegexRuntimeError::MissingRule(err.rule),
                            "grammar-trace",
                            &span,
                        ),
                        "Left-Recursion" => regex_err_to_outcome(
                            RegexRuntimeError::LeftRecursion(
                                err.message
                                    .strip_prefix("Left-recursive grammar cycle detected: ")
                                    .unwrap_or(&err.message)
                                    .split(" -> ")
                                    .map(str::to_string)
                                    .collect(),
                            ),
                            "grammar-trace",
                            &span,
                        ),
                        _ => {
                            let ev_list: Vec<Data> =
                                events.into_iter().map(trace_event_to_data).collect();
                            let out = Data::tuple(vec![
                                Data::label("None", Data::Unit),
                                Data::list(ev_list),
                            ]);
                            self.charge_host_value(&out)?;
                            Ok(BuiltinOutcome::Value(out))
                        }
                    },
                }
            }

            Builtin::BytesEmpty => match arg {
                Data::Unit => Ok(BuiltinOutcome::Value(Data::bytes(Vec::new()))),
                other => Err(type_err(&format!(
                    "`bytes-empty` expects `()`, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::BytesFromList => match arg {
                Data::List(items) => {
                    self.charge_work_steps(items.len())?;
                    self.charge_bytes(items.len())?;
                    let mut out = Vec::with_capacity(items.len());
                    for item in items.iter() {
                        match item {
                            Data::Integer(n) if (0..=255).contains(n) => out.push(*n as u8),
                            Data::Integer(n) => {
                                return Ok(BuiltinOutcome::Condition(simple_condition(
                                    "std/invalid-byte",
                                    "bytes-from-list",
                                    format!("Byte value {} is outside 0..=255", n),
                                )));
                            }
                            other => {
                                return Err(type_err(&format!(
                                    "`bytes-from-list` expects a list of Int, found '{}'",
                                    other.format_preview(256)
                                )));
                            }
                        }
                    }
                    Ok(BuiltinOutcome::Value(Data::bytes(out)))
                }
                other => Err(type_err(&format!(
                    "`bytes-from-list` expects a List, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::BytesToList => {
                let buf = expect_bytes(arg, "bytes-to-list")?;
                self.charge_work_steps(buf.len())?;
                self.charge_bytes(buf.len().saturating_mul(core::mem::size_of::<Data>()))?;
                Ok(BuiltinOutcome::Value(Data::list(
                    buf.iter().map(|&b| Data::Integer(b as i64)).collect(),
                )))
            }
            Builtin::BytesFromStr => {
                let s = expect_str(arg, "bytes-from-str")?;
                let bytes = s.into_bytes();
                self.charge_bytes(bytes.len())?;
                Ok(BuiltinOutcome::Value(Data::bytes(bytes)))
            }
            Builtin::BytesToStr => {
                let buf = expect_bytes(arg, "bytes-to-str")?;
                match core::str::from_utf8(&buf) {
                    Ok(s) => {
                        self.charge_bytes(s.len())?;
                        Ok(BuiltinOutcome::Value(Data::label(
                            "Ok",
                            Data::string(s),
                        )))
                    }
                    Err(e) => Ok(BuiltinOutcome::Value(Data::label(
                        "Err",
                        Data::string(format!("Invalid UTF-8: {}", e)),
                    ))),
                }
            }
            Builtin::BytesLen => {
                let buf = expect_bytes(arg, "bytes-len")?;
                Ok(BuiltinOutcome::Value(Data::Integer(buf.len() as i64)))
            }
            Builtin::BytesGet => {
                let (idx_data, b_data) = expect_tuple2(arg, "bytes-get")?;
                let idx = expect_int(idx_data, "bytes-get")?;
                let buf = expect_bytes(b_data, "bytes-get")?;
                match usize::try_from(idx) {
                    Ok(i) if i < buf.len() => Ok(BuiltinOutcome::Value(Data::label(
                        "Some",
                        Data::Integer(buf[i] as i64),
                    ))),
                    _ => Ok(BuiltinOutcome::Value(Data::label("None", Data::Unit))),
                }
            }
            Builtin::BytesSet => {
                let (idx_data, val_data, b_data) = expect_tuple3(arg, "bytes-set")?;
                let idx = expect_int(idx_data, "bytes-set")?;
                let val = expect_int(val_data, "bytes-set")?;
                let mut buf = expect_bytes(b_data, "bytes-set")?;
                if !(0..=255).contains(&val) {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/invalid-byte",
                        "bytes-set",
                        format!("Byte value {} is outside 0..=255", val),
                    )));
                }
                let Ok(i) = usize::try_from(idx) else {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/index-out-of-bounds",
                        "bytes-set",
                        format!("Byte index {} out of bounds for length {}", idx, buf.len()),
                    )));
                };
                if i >= buf.len() {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/index-out-of-bounds",
                        "bytes-set",
                        format!("Byte index {} out of bounds for length {}", idx, buf.len()),
                    )));
                }
                if Arc::strong_count(&buf) > 1 {
                    self.charge_bytes(buf.len())?;
                }
                Arc::make_mut(&mut buf)[i] = val as u8;
                Ok(BuiltinOutcome::Value(Data::Bytes(buf)))
            }
            Builtin::BytesPush => {
                let (val_data, b_data) = expect_tuple2(arg, "bytes-push")?;
                let val = expect_int(val_data, "bytes-push")?;
                let mut buf = expect_bytes(b_data, "bytes-push")?;
                if !(0..=255).contains(&val) {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/invalid-byte",
                        "bytes-push",
                        format!("Byte value {} is outside 0..=255", val),
                    )));
                }
                let charge = if Arc::strong_count(&buf) == 1 {
                    1
                } else {
                    buf.len().saturating_add(1)
                };
                self.charge_bytes(charge)?;
                Arc::make_mut(&mut buf).push(val as u8);
                Ok(BuiltinOutcome::Value(Data::Bytes(buf)))
            }
            Builtin::BytesSlice => {
                let (start_data, end_data, b_data) = expect_tuple3(arg, "bytes-slice")?;
                let start = usize::try_from(expect_int(start_data, "bytes-slice")?.max(0))
                    .unwrap_or(usize::MAX);
                let end = usize::try_from(expect_int(end_data, "bytes-slice")?.max(0))
                    .unwrap_or(usize::MAX);
                let buf = expect_bytes(b_data, "bytes-slice")?;
                let s = start.min(buf.len());
                let e = end.min(buf.len()).max(s);
                self.charge_bytes(e - s)?;
                Ok(BuiltinOutcome::Value(Data::bytes(buf[s..e].to_vec())))
            }
            Builtin::BytesXor => {
                let (a_data, b_data) = expect_tuple2(arg, "bytes-xor")?;
                let a = expect_bytes(a_data, "bytes-xor")?;
                let b = expect_bytes(b_data, "bytes-xor")?;
                if a.len() != b.len() {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/length-mismatch",
                        "bytes-xor",
                        format!("Cannot XOR byte buffers of length {} and {}", a.len(), b.len()),
                    )));
                }
                self.charge_work_steps(a.len())?;
                self.charge_bytes(a.len())?;
                let out: Vec<u8> = a.iter().zip(b.iter()).map(|(x, y)| x ^ y).collect();
                Ok(BuiltinOutcome::Value(Data::bytes(out)))
            }
            Builtin::BytesToHex => {
                let buf = expect_bytes(arg, "bytes-to-hex")?;
                self.charge_work_steps(buf.len())?;
                self.charge_bytes(buf.len().saturating_mul(2))?;
                const HEX: &[u8; 16] = b"0123456789abcdef";
                let mut out = String::with_capacity(buf.len().saturating_mul(2));
                for &b in buf.iter() {
                    out.push(HEX[(b >> 4) as usize] as char);
                    out.push(HEX[(b & 0x0f) as usize] as char);
                }
                Ok(BuiltinOutcome::Value(Data::string(out)))
            }
            Builtin::Sha256Bytes => {
                let buf = expect_bytes(arg, "sha256-bytes")?;
                self.charge_work_steps((buf.len() / 64).saturating_add(1).saturating_mul(8))?;
                self.charge_bytes(32)?;
                let digest = crate::common::sha256::Sha256::digest_bytes(&buf);
                Ok(BuiltinOutcome::Value(Data::bytes(digest.to_vec())))
            }
            Builtin::Sha256Hex => {
                let buf = expect_bytes(arg, "sha256-hex")?;
                self.charge_work_steps((buf.len() / 64).saturating_add(1).saturating_mul(8))?;
                self.charge_bytes(64)?;
                let hex = crate::common::sha256::Sha256::digest_hex(&buf);
                Ok(BuiltinOutcome::Value(Data::string(hex)))
            }
            Builtin::BytesFromHex => {
                let s = expect_str_ref(&arg, "bytes-from-hex")?;
                let raw = s.trim().as_bytes();
                if raw.len() % 2 != 0 {
                    return Ok(BuiltinOutcome::Value(Data::label(
                        "Err",
                        Data::string("Hex string must have an even number of characters"),
                    )));
                }
                self.charge_bytes(raw.len() / 2)?;
                let hex_val = |b: u8| -> Option<u8> {
                    match b {
                        b'0'..=b'9' => Some(b - b'0'),
                        b'a'..=b'f' => Some(b - b'a' + 10),
                        b'A'..=b'F' => Some(b - b'A' + 10),
                        _ => None,
                    }
                };
                let mut out = Vec::with_capacity(raw.len() / 2);
                let mut i = 0;
                while i < raw.len() {
                    match (hex_val(raw[i]), hex_val(raw[i + 1])) {
                        (Some(hi), Some(lo)) => out.push((hi << 4) | lo),
                        _ => {
                            return Ok(BuiltinOutcome::Value(Data::label(
                                "Err",
                                Data::string(format!("Invalid hex character at offset {}", i)),
                            )));
                        }
                    }
                    i += 2;
                }
                Ok(BuiltinOutcome::Value(Data::label("Ok", Data::bytes(out))))
            }
            Builtin::BytesReadU32Be => {
                let (off_data, b_data) = expect_tuple2(arg, "bytes-read-u32-be")?;
                let off = expect_int(off_data, "bytes-read-u32-be")?;
                let buf = expect_bytes(b_data, "bytes-read-u32-be")?;
                match usize::try_from(off) {
                    Ok(o) if o.saturating_add(4) <= buf.len() => {
                        let v = u32::from_be_bytes([buf[o], buf[o + 1], buf[o + 2], buf[o + 3]]);
                        Ok(BuiltinOutcome::Value(Data::label(
                            "Some",
                            Data::Integer(v as i64),
                        )))
                    }
                    _ => Ok(BuiltinOutcome::Value(Data::label("None", Data::Unit))),
                }
            }
            Builtin::BytesWriteU32Be => {
                let n = expect_int(arg, "bytes-write-u32-be")?;
                if !(0..=(u32::MAX as i64)).contains(&n) {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/invalid-range",
                        "bytes-write-u32-be",
                        format!("Value {} is outside unsigned 32-bit range 0..=4294967295", n),
                    )));
                }
                self.charge_bytes(4)?;
                Ok(BuiltinOutcome::Value(Data::bytes(
                    (n as u32).to_be_bytes().to_vec(),
                )))
            }
            Builtin::BytesReadU64Be => {
                let (off_data, b_data) = expect_tuple2(arg, "bytes-read-u64-be")?;
                let off = expect_int(off_data, "bytes-read-u64-be")?;
                let buf = expect_bytes(b_data, "bytes-read-u64-be")?;
                match usize::try_from(off) {
                    Ok(o) if o.saturating_add(8) <= buf.len() => {
                        let v = i64::from_be_bytes([
                            buf[o],
                            buf[o + 1],
                            buf[o + 2],
                            buf[o + 3],
                            buf[o + 4],
                            buf[o + 5],
                            buf[o + 6],
                            buf[o + 7],
                        ]);
                        Ok(BuiltinOutcome::Value(Data::label("Some", Data::Integer(v))))
                    }
                    _ => Ok(BuiltinOutcome::Value(Data::label("None", Data::Unit))),
                }
            }
            Builtin::BytesWriteU64Be => {
                let n = expect_int(arg, "bytes-write-u64-be")?;
                self.charge_bytes(8)?;
                Ok(BuiltinOutcome::Value(Data::bytes(n.to_be_bytes().to_vec())))
            }

            Builtin::F64Zeros => {
                const MAX_F64_ZEROS: usize = 16 * 1024 * 1024;
                let raw_len = expect_int(arg, "f64-zeros")?;
                if raw_len < 0 {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/invalid-length",
                        "f64-zeros",
                        format!("F64Array length {} cannot be negative", raw_len),
                    )));
                }
                let Ok(len) = usize::try_from(raw_len) else {
                    return Err(Trace::error(
                        "Resource",
                        &format!("F64Array length {} exceeds addressable memory", raw_len),
                        vec![span.clone()],
                    ));
                };
                if len > MAX_F64_ZEROS {
                    return Err(Trace::error(
                        "Resource",
                        &format!(
                            "F64Array length {} exceeds maximum single allocation ({} elements)",
                            len, MAX_F64_ZEROS
                        ),
                        vec![span.clone()],
                    ));
                }
                self.charge_bytes(len.saturating_mul(core::mem::size_of::<f64>()))?;
                let mut buf = Vec::new();
                if buf.try_reserve_exact(len).is_err() {
                    return Err(Trace::error(
                        "Resource",
                        &format!("Unable to allocate F64Array of length {}", len),
                        vec![span.clone()],
                    ));
                }
                buf.resize(len, 0.0);
                Ok(BuiltinOutcome::Value(Data::float_array(buf)))
            }
            Builtin::F64FromList => match arg {
                Data::List(items) => {
                    self.charge_bytes(items.len().saturating_mul(core::mem::size_of::<f64>()))?;
                    let mut out = Vec::with_capacity(items.len());
                    for item in items.iter() {
                        match item {
                            Data::Float(f) => out.push(*f),
                            other => {
                                return Err(type_err(&format!(
                                    "`f64-from-list` expects a list of Float, found '{}'",
                                    other.format_preview(256)
                                )));
                            }
                        }
                    }
                    Ok(BuiltinOutcome::Value(Data::float_array(out)))
                }
                other => Err(type_err(&format!(
                    "`f64-from-list` expects a List, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::F64ToList => {
                let vals = expect_f64_arr(arg, "f64-to-list")?;
                self.charge_bytes(vals.len().saturating_mul(core::mem::size_of::<Data>()))?;
                Ok(BuiltinOutcome::Value(Data::list(
                    vals.iter().map(|&f| Data::Float(f)).collect(),
                )))
            }
            Builtin::F64Len => {
                let vals = expect_f64_arr(arg, "f64-len")?;
                Ok(BuiltinOutcome::Value(Data::Integer(vals.len() as i64)))
            }
            Builtin::F64Get => {
                let (idx_data, v_data) = expect_tuple2(arg, "f64-get")?;
                let idx = expect_int(idx_data, "f64-get")?;
                let vals = expect_f64_arr(v_data, "f64-get")?;
                match usize::try_from(idx) {
                    Ok(i) if i < vals.len() => Ok(BuiltinOutcome::Value(Data::label(
                        "Some",
                        Data::Float(vals[i]),
                    ))),
                    _ => Ok(BuiltinOutcome::Value(Data::label("None", Data::Unit))),
                }
            }
            Builtin::F64Set => {
                let (idx_data, f_data, v_data) = expect_tuple3(arg, "f64-set")?;
                let idx = expect_int(idx_data, "f64-set")?;
                let f = expect_float(f_data, "f64-set")?;
                let mut vals = expect_f64_arr(v_data, "f64-set")?;
                let Ok(i) = usize::try_from(idx) else {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/index-out-of-bounds",
                        "f64-set",
                        format!("F64Array index {} out of bounds for length {}", idx, vals.len()),
                    )));
                };
                if i >= vals.len() {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/index-out-of-bounds",
                        "f64-set",
                        format!("F64Array index {} out of bounds for length {}", idx, vals.len()),
                    )));
                }
                if Arc::strong_count(&vals) > 1 {
                    self.charge_bytes(vals.len().saturating_mul(core::mem::size_of::<f64>()))?;
                }
                Arc::make_mut(&mut vals)[i] = f;
                Ok(BuiltinOutcome::Value(Data::FloatArray(vals)))
            }
            Builtin::F64Push => {
                let (f_data, v_data) = expect_tuple2(arg, "f64-push")?;
                let f = expect_float(f_data, "f64-push")?;
                let mut vals = expect_f64_arr(v_data, "f64-push")?;
                let charge = if Arc::strong_count(&vals) == 1 {
                    core::mem::size_of::<f64>()
                } else {
                    vals.len()
                        .saturating_add(1)
                        .saturating_mul(core::mem::size_of::<f64>())
                };
                self.charge_bytes(charge)?;
                Arc::make_mut(&mut vals).push(f);
                Ok(BuiltinOutcome::Value(Data::FloatArray(vals)))
            }
            Builtin::F64Slice => {
                let (start_data, end_data, v_data) = expect_tuple3(arg, "f64-slice")?;
                let start = usize::try_from(expect_int(start_data, "f64-slice")?.max(0))
                    .unwrap_or(usize::MAX);
                let end = usize::try_from(expect_int(end_data, "f64-slice")?.max(0))
                    .unwrap_or(usize::MAX);
                let vals = expect_f64_arr(v_data, "f64-slice")?;
                let s = start.min(vals.len());
                let e = end.min(vals.len()).max(s);
                self.charge_bytes((e - s).saturating_mul(core::mem::size_of::<f64>()))?;
                Ok(BuiltinOutcome::Value(Data::float_array(vals[s..e].to_vec())))
            }
            Builtin::F64Sum => {
                let vals = expect_f64_arr(arg, "f64-sum")?;
                self.charge_work_steps(vals.len())?;
                let sum: f64 = vals.iter().copied().sum();
                Ok(BuiltinOutcome::Value(Data::Float(sum)))
            }
            Builtin::F64Dot => {
                let (a_data, b_data) = expect_tuple2(arg, "f64-dot")?;
                let a = expect_f64_arr(a_data, "f64-dot")?;
                let b = expect_f64_arr(b_data, "f64-dot")?;
                if a.len() != b.len() {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/length-mismatch",
                        "f64-dot",
                        format!(
                            "Cannot take dot product of F64Arrays of length {} and {}",
                            a.len(),
                            b.len()
                        ),
                    )));
                }
                self.charge_work_steps(a.len())?;
                let dot: f64 = a.iter().zip(b.iter()).map(|(x, y)| x * y).sum();
                Ok(BuiltinOutcome::Value(Data::Float(dot)))
            }
            Builtin::F64Add => {
                let (a_data, b_data) = expect_tuple2(arg, "f64-add")?;
                let a = expect_f64_arr(a_data, "f64-add")?;
                let b = expect_f64_arr(b_data, "f64-add")?;
                if a.len() != b.len() {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/length-mismatch",
                        "f64-add",
                        format!(
                            "Cannot add F64Arrays of length {} and {}",
                            a.len(),
                            b.len()
                        ),
                    )));
                }
                self.charge_work_steps(a.len())?;
                self.charge_bytes(a.len().saturating_mul(core::mem::size_of::<f64>()))?;
                let out: Vec<f64> = a.iter().zip(b.iter()).map(|(x, y)| x + y).collect();
                Ok(BuiltinOutcome::Value(Data::float_array(out)))
            }
            Builtin::F64Scale => {
                let (s_data, v_data) = expect_tuple2(arg, "f64-scale")?;
                let factor = expect_float(s_data, "f64-scale")?;
                let mut vals = expect_f64_arr(v_data, "f64-scale")?;
                self.charge_work_steps(vals.len())?;
                if Arc::strong_count(&vals) > 1 {
                    self.charge_bytes(vals.len().saturating_mul(core::mem::size_of::<f64>()))?;
                }
                for x in Arc::make_mut(&mut vals).iter_mut() {
                    *x *= factor;
                }
                Ok(BuiltinOutcome::Value(Data::FloatArray(vals)))
            }
            Builtin::Floor | Builtin::Ceil | Builtin::Round | Builtin::FloatToInt => {
                let op = builtin.name();
                let f = expect_float(arg, op)?;
                let v = match builtin {
                    Builtin::Floor => math::floor(f),
                    Builtin::Ceil => math::ceil(f),
                    Builtin::Round => math::round(f),
                    Builtin::FloatToInt => f,
                    _ => unreachable!(),
                };
                // `i64::MIN as f64 == -2^63` (exact); `i64::MAX as f64` rounds up to `2^63`.
                const TWO_POW_63: f64 = 9223372036854775808.0;
                if !v.is_finite() || v < (i64::MIN as f64) || v >= TWO_POW_63 {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/invalid-float",
                        op,
                        format!(
                            "`{}` cannot convert non-finite or out-of-range Float '{}' to Int (i64)",
                            op, f
                        ),
                    )));
                }
                Ok(BuiltinOutcome::Value(Data::Integer(v as i64)))
            }
            other => self.call_builtin(other, arg).map(BuiltinOutcome::Value),
        }
    }

    /// Executes a built-in pure immutable `Map` or `Set` primitive.
    /// Mutating-style transforms (`map-assoc`, `map-dissoc`, `map-merge`,
    /// `set-conj`, `set-disj`, `set-union`, `set-diff`) take ownership of
    /// moved `Arc` collections and reuse storage in-place via `Arc::make_mut`
    /// whenever uniquely owned.
    pub(super) fn call_builtin(&mut self, builtin: Builtin, arg: Data) -> Result<Data, Trace> {
        let span = self.current_span();
        let type_err = |msg: &str| Trace::error("Type", msg, vec![span.clone()]);
        let expect_map = |d: Data, op: &str| -> Result<SharedMap, Trace> {
            match d {
                Data::Map(m) => Ok(m),
                other => Err(type_err(&format!(
                    "`{}` expects a Map, found '{}'",
                    op,
                    other.format_preview(256)
                ))),
            }
        };
        let expect_set = |d: Data, op: &str| -> Result<SharedSet, Trace> {
            match d {
                Data::Set(s) => Ok(s),
                other => Err(type_err(&format!(
                    "`{}` expects a Set, found '{}'",
                    op,
                    other.format_preview(256)
                ))),
            }
        };
        let expect_str_ref = hrtb_str_ref(|d, op| expect_str_ref_with_span(d, op, &span));
        let expect_int = |d: Data, op: &str| -> Result<i64, Trace> {
            match d {
                Data::Integer(n) => Ok(n),
                other => Err(type_err(&format!(
                    "`{}` expects an Int, found '{}'",
                    op,
                    other.format_preview(256)
                ))),
            }
        };
        let expect_tuple2 = |d: Data, op: &str| -> Result<(Data, Data), Trace> {
            match d {
                Data::Tuple(elems) if elems.len() == 2 => {
                    let mut elems = elems.into_vec();
                    let b = elems.pop().unwrap();
                    let a = elems.pop().unwrap();
                    Ok((a, b))
                }
                other => Err(type_err(&format!(
                    "`{}` expects a 2-tuple, found '{}'",
                    op,
                    other.format_preview(256)
                ))),
            }
        };
        let expect_tuple3 = |d: Data, op: &str| -> Result<(Data, Data, Data), Trace> {
            match d {
                Data::Tuple(elems) if elems.len() == 3 => {
                    let mut elems = elems.into_vec();
                    let c = elems.pop().unwrap();
                    let b = elems.pop().unwrap();
                    let a = elems.pop().unwrap();
                    Ok((a, b, c))
                }
                other => Err(type_err(&format!(
                    "`{}` expects a 3-tuple, found '{}'",
                    op,
                    other.format_preview(256)
                ))),
            }
        };

        match builtin {
            Builtin::MapEmpty => match arg {
                Data::Unit => Ok(Data::map(BTreeMap::new())),
                other => Err(type_err(&format!(
                    "`map-empty` expects `()`, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::MapFrom => match arg {
                Data::List(items) => {
                    self.charge_work_steps(items.len())?;
                    self.charge_bytes(
                        items
                            .len()
                            .saturating_mul(core::mem::size_of::<Data>() * 2 + 24),
                    )?;
                    let raw = items.into_vec();
                    let mut out = BTreeMap::new();
                    for item in raw {
                        let (k, v) = expect_tuple2(item, "map-from")?;
                        out.insert(k, v);
                    }
                    Ok(Data::map(out))
                }
                other => Err(type_err(&format!(
                    "`map-from` expects a list of `(key, value)` pairs, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::MapGet => {
                let (key, m_data) = expect_tuple2(arg, "map-get")?;
                let m = expect_map(m_data, "map-get")?;
                match m.get(&key).cloned() {
                    Some(v) => Ok(Data::label("Some", v)),
                    None => Ok(Data::label("None", Data::Unit)),
                }
            }
            Builtin::MapGetIn => {
                let (path_data, m_data) = expect_tuple2(arg, "map-get-in")?;
                let path = match path_data {
                    Data::List(xs) => xs,
                    other => {
                        return Err(type_err(&format!(
                            "`map-get-in` expects a key path list, found '{}'",
                            other.format_preview(256)
                        )))
                    }
                };
                let m = expect_map(m_data, "map-get-in")?;
                self.charge_work_steps(path.len())?;
                let mut cur = Data::Map(m);
                for key in path.iter() {
                    match cur {
                        Data::Map(ref inner) => match inner.get(key) {
                            Some(next) => cur = next.clone(),
                            None => return Ok(Data::label("None", Data::Unit)),
                        },
                        _ => return Ok(Data::label("None", Data::Unit)),
                    }
                }
                Ok(Data::label("Some", cur))
            }
            Builtin::MapAssoc => {
                let (key, val, m_data) = expect_tuple3(arg, "map-assoc")?;
                let mut m = expect_map(m_data, "map-assoc")?;
                let entry_bytes = core::mem::size_of::<Data>() * 2 + 24;
                let needed = if m.strong_count() == 1 {
                    entry_bytes
                } else {
                    m.len().saturating_add(1).saturating_mul(entry_bytes)
                };
                self.charge_bytes(needed)?;
                m.make_mut().insert(key, val);
                Ok(Data::Map(m))
            }
            Builtin::MapAssocIn => {
                const MAX_ASSOC_IN_DEPTH: usize = 256;
                let (path_data, val, m_data) = expect_tuple3(arg, "map-assoc-in")?;
                let path = match path_data {
                    Data::List(xs) => xs,
                    other => {
                        return Err(type_err(&format!(
                            "`map-assoc-in` expects a key path list, found '{}'",
                            other.format_preview(256)
                        )))
                    }
                };
                let root = expect_map(m_data, "map-assoc-in")?;
                if path.is_empty() {
                    return Ok(Data::Map(root));
                }
                if path.len() > MAX_ASSOC_IN_DEPTH {
                    return Err(type_err(&format!(
                        "`map-assoc-in` path depth {} exceeds maximum {}",
                        path.len(),
                        MAX_ASSOC_IN_DEPTH
                    )));
                }
                self.charge_work_steps(path.len())?;
                let entry_bytes = core::mem::size_of::<Data>() * 2 + 24;
                let mut trail: Vec<(SharedMap, Data)> = Vec::with_capacity(path.len() - 1);
                let mut cur = root;
                for key in &path[..path.len() - 1] {
                    let next = match cur.get(key) {
                        Some(Data::Map(sub)) => sub.clone(),
                        None => SharedMap::new(BTreeMap::new()),
                        Some(other) => {
                            return Err(type_err(&format!(
                                "`map-assoc-in` cannot traverse through non-map value '{}' at key '{}'",
                                other.format_preview(128),
                                key.format_preview(64)
                            )));
                        }
                    };
                    trail.push((cur, key.clone()));
                    cur = next;
                }
                let leaf_key = path[path.len() - 1].clone();
                let needed = if cur.strong_count() == 1 {
                    entry_bytes
                } else {
                    cur.len().saturating_add(1).saturating_mul(entry_bytes)
                };
                self.charge_bytes(needed)?;
                cur.make_mut().insert(leaf_key, val);
                while let Some((mut parent, key)) = trail.pop() {
                    let needed = if parent.strong_count() == 1 {
                        entry_bytes
                    } else {
                        parent.len().saturating_add(1).saturating_mul(entry_bytes)
                    };
                    self.charge_bytes(needed)?;
                    parent.make_mut().insert(key, Data::Map(cur));
                    cur = parent;
                }
                Ok(Data::Map(cur))
            }
            Builtin::MapDissoc => {
                let (key, m_data) = expect_tuple2(arg, "map-dissoc")?;
                let mut m = expect_map(m_data, "map-dissoc")?;
                if m.contains_key(&key) {
                    if m.strong_count() > 1 {
                        self.charge_bytes(
                            m.len()
                                .saturating_mul(core::mem::size_of::<Data>() * 2 + 24),
                        )?;
                    }
                    m.make_mut().remove(&key);
                }
                Ok(Data::Map(m))
            }
            Builtin::MapMerge => {
                let (r_data, l_data) = expect_tuple2(arg, "map-merge")?;
                let mut left = expect_map(l_data, "map-merge")?;
                let right = expect_map(r_data, "map-merge")?;
                if !right.is_empty() {
                    self.charge_work_steps(left.len().saturating_add(right.len()))?;
                    let entry_bytes = core::mem::size_of::<Data>() * 2 + 24;
                    let needed = if left.strong_count() == 1 {
                        right.len().saturating_mul(entry_bytes)
                    } else {
                        left.len()
                            .saturating_add(right.len())
                            .saturating_mul(entry_bytes)
                    };
                    self.charge_bytes(needed)?;
                    let target = left.make_mut();
                    if right.strong_count() == 1 {
                        for (k, v) in right.into_btree_map() {
                            target.insert(k, v);
                        }
                    } else {
                        for (k, v) in right.iter() {
                            target.insert(k.clone(), v.clone());
                        }
                    }
                }
                Ok(Data::Map(left))
            }
            Builtin::MapHas => {
                let (key, m_data) = expect_tuple2(arg, "map-has")?;
                let m = expect_map(m_data, "map-has")?;
                Ok(Data::Boolean(m.contains_key(&key)))
            }
            Builtin::MapCount => {
                let m = expect_map(arg, "map-count")?;
                Ok(Data::Integer(m.len() as i64))
            }
            Builtin::MapKeys => {
                let m = expect_map(arg, "map-keys")?;
                self.charge_work_steps(m.len())?;
                self.charge_bytes(m.len().saturating_mul(core::mem::size_of::<Data>()))?;
                Ok(Data::list(m.keys().cloned().collect()))
            }
            Builtin::MapVals => {
                let m = expect_map(arg, "map-vals")?;
                self.charge_work_steps(m.len())?;
                self.charge_bytes(m.len().saturating_mul(core::mem::size_of::<Data>()))?;
                Ok(Data::list(m.values().cloned().collect()))
            }
            Builtin::MapEntries => {
                let m = expect_map(arg, "map-entries")?;
                self.charge_work_steps(m.len())?;
                self.charge_bytes(m.len().saturating_mul(core::mem::size_of::<Data>() * 3))?;
                Ok(Data::list(
                    m.iter()
                        .map(|(k, v)| Data::tuple(vec![k.clone(), v.clone()]))
                        .collect(),
                ))
            }
            Builtin::SetEmpty => match arg {
                Data::Unit => Ok(Data::set(BTreeSet::new())),
                other => Err(type_err(&format!(
                    "`set-empty` expects `()`, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::SetFrom => match arg {
                Data::List(items) => {
                    self.charge_work_steps(items.len())?;
                    self.charge_bytes(
                        items
                            .len()
                            .saturating_mul(core::mem::size_of::<Data>() + 24),
                    )?;
                    let out: BTreeSet<Data> = items.into_vec().into_iter().collect();
                    Ok(Data::set(out))
                }
                other => Err(type_err(&format!(
                    "`set-from` expects a List, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::SetConj => {
                let (item, s_data) = expect_tuple2(arg, "set-conj")?;
                let mut s = expect_set(s_data, "set-conj")?;
                if !s.contains(&item) {
                    let entry_bytes = core::mem::size_of::<Data>() + 24;
                    let needed = if s.strong_count() == 1 {
                        entry_bytes
                    } else {
                        s.len().saturating_add(1).saturating_mul(entry_bytes)
                    };
                    self.charge_bytes(needed)?;
                    s.make_mut().insert(item);
                }
                Ok(Data::Set(s))
            }
            Builtin::SetDisj => {
                let (item, s_data) = expect_tuple2(arg, "set-disj")?;
                let mut s = expect_set(s_data, "set-disj")?;
                if s.contains(&item) {
                    if s.strong_count() > 1 {
                        self.charge_bytes(
                            s.len().saturating_mul(core::mem::size_of::<Data>() + 24),
                        )?;
                    }
                    s.make_mut().remove(&item);
                }
                Ok(Data::Set(s))
            }
            Builtin::SetHas => {
                let (item, s_data) = expect_tuple2(arg, "set-has")?;
                let s = expect_set(s_data, "set-has")?;
                Ok(Data::Boolean(s.contains(&item)))
            }
            Builtin::SetCount => {
                let s = expect_set(arg, "set-count")?;
                Ok(Data::Integer(s.len() as i64))
            }
            Builtin::SetUnion => {
                let (r_data, l_data) = expect_tuple2(arg, "set-union")?;
                let mut left = expect_set(l_data, "set-union")?;
                let right = expect_set(r_data, "set-union")?;
                if !right.is_empty() {
                    self.charge_work_steps(left.len().saturating_add(right.len()))?;
                    let entry_bytes = core::mem::size_of::<Data>() + 24;
                    let needed = if left.strong_count() == 1 {
                        right.len().saturating_mul(entry_bytes)
                    } else {
                        left.len()
                            .saturating_add(right.len())
                            .saturating_mul(entry_bytes)
                    };
                    self.charge_bytes(needed)?;
                    let target = left.make_mut();
                    if right.strong_count() == 1 {
                        for item in right.into_btree_set() {
                            target.insert(item);
                        }
                    } else {
                        for item in right.iter() {
                            target.insert(item.clone());
                        }
                    }
                }
                Ok(Data::Set(left))
            }
            Builtin::SetIntersect => {
                let (l_data, r_data) = expect_tuple2(arg, "set-intersect")?;
                let left = expect_set(l_data, "set-intersect")?;
                let right = expect_set(r_data, "set-intersect")?;
                self.charge_work_steps(left.len().saturating_add(right.len()))?;
                let cap = left.len().min(right.len());
                self.charge_bytes(cap.saturating_mul(core::mem::size_of::<Data>() + 24))?;
                let out: BTreeSet<Data> = left.intersection(&right).cloned().collect();
                Ok(Data::set(out))
            }
            Builtin::SetDiff => {
                let (r_data, l_data) = expect_tuple2(arg, "set-diff")?;
                let mut left = expect_set(l_data, "set-diff")?;
                let right = expect_set(r_data, "set-diff")?;
                if !right.is_empty() && !left.is_empty() {
                    self.charge_work_steps(left.len().saturating_add(right.len()))?;
                    if left.strong_count() > 1 {
                        self.charge_bytes(
                            left.len()
                                .saturating_mul(core::mem::size_of::<Data>() + 24),
                        )?;
                    }
                    let target = left.make_mut();
                    for item in right.iter() {
                        target.remove(item);
                    }
                }
                Ok(Data::Set(left))
            }
            Builtin::SetToList => {
                let s = expect_set(arg, "set-to-list")?;
                self.charge_work_steps(s.len())?;
                self.charge_bytes(s.len().saturating_mul(core::mem::size_of::<Data>()))?;
                Ok(Data::list(s.iter().cloned().collect()))
            }
            Builtin::StrLen => {
                let s = expect_str_ref(&arg, "str-len")?;
                self.charge_work_steps(s.len())?;
                Ok(Data::Integer(s.chars().count() as i64))
            }
            Builtin::StrSplit => {
                let (delim_data, s_data) = expect_tuple2(arg, "str-split")?;
                let delim = expect_str_ref(&delim_data, "str-split")?;
                let s = expect_str_ref(&s_data, "str-split")?;
                self.charge_work_steps(s.len())?;
                let count = if delim.is_empty() {
                    s.chars().count()
                } else {
                    s.matches(delim).count() + 1
                };
                self.charge_bytes(
                    s.len()
                        .saturating_add(count.saturating_mul(core::mem::size_of::<Data>())),
                )?;
                let parts: Vec<Data> = if delim.is_empty() {
                    s.chars().map(|c| Data::string(c.to_string())).collect()
                } else {
                    s.split(delim)
                        .map(|part| Data::string(part))
                        .collect()
                };
                Ok(Data::list(parts))
            }
            Builtin::StrJoin => {
                let (sep_data, list_data) = expect_tuple2(arg, "str-join")?;
                let sep = expect_str_ref(&sep_data, "str-join")?;
                let items = match list_data {
                    Data::List(items) => items,
                    other => {
                        return Err(type_err(&format!(
                            "`str-join` expects a List of Strings, found '{}'",
                            other.format_preview(256)
                        )))
                    }
                };
                let mut parts = Vec::with_capacity(items.len());
                let mut total_bytes: usize = 0;
                for item in items.iter() {
                    match item {
                        Data::String(s) => {
                            total_bytes = total_bytes.saturating_add(s.len());
                            parts.push(s.as_str());
                        }
                        other => {
                            return Err(type_err(&format!(
                                "`str-join` expects a List of Strings, found element '{}'",
                                other.format_preview(256)
                            )))
                        }
                    }
                }
                if parts.len() > 1 {
                    total_bytes =
                        total_bytes.saturating_add(sep.len().saturating_mul(parts.len() - 1));
                }
                self.charge_work_steps(total_bytes)?;
                self.charge_bytes(total_bytes)?;
                Ok(Data::string(parts.join(sep)))
            }
            Builtin::StrTrim => {
                let s = expect_str_ref(&arg, "str-trim")?;
                let trimmed = s.trim();
                self.charge_work_steps(s.len())?;
                self.charge_bytes(trimmed.len())?;
                Ok(Data::string(trimmed))
            }
            Builtin::StrContains => {
                let (sub_data, s_data) = expect_tuple2(arg, "str-contains")?;
                let sub = expect_str_ref(&sub_data, "str-contains")?;
                let s = expect_str_ref(&s_data, "str-contains")?;
                self.charge_work_steps(s.len())?;
                Ok(Data::Boolean(s.contains(sub)))
            }
            Builtin::StrCompare => {
                let (a_data, b_data) = expect_tuple2(arg, "str-compare")?;
                let a = expect_str_ref(&a_data, "str-compare")?;
                let b = expect_str_ref(&b_data, "str-compare")?;
                self.charge_work_steps(a.len().min(b.len()))?;
                let ord = match a.cmp(b) {
                    core::cmp::Ordering::Less => -1,
                    core::cmp::Ordering::Equal => 0,
                    core::cmp::Ordering::Greater => 1,
                };
                Ok(Data::Integer(ord))
            }
            Builtin::StrStartsWith => {
                let (pre_data, s_data) = expect_tuple2(arg, "str-starts-with")?;
                let pre = expect_str_ref(&pre_data, "str-starts-with")?;
                let s = expect_str_ref(&s_data, "str-starts-with")?;
                Ok(Data::Boolean(s.starts_with(pre)))
            }
            Builtin::StrEndsWith => {
                let (suf_data, s_data) = expect_tuple2(arg, "str-ends-with")?;
                let suf = expect_str_ref(&suf_data, "str-ends-with")?;
                let s = expect_str_ref(&s_data, "str-ends-with")?;
                Ok(Data::Boolean(s.ends_with(suf)))
            }
            Builtin::StrReplace => {
                let (from_data, to_data, s_data) = expect_tuple3(arg, "str-replace")?;
                let from = expect_str_ref(&from_data, "str-replace")?;
                let to = expect_str_ref(&to_data, "str-replace")?;
                let s = expect_str_ref(&s_data, "str-replace")?;
                self.charge_work_steps(s.len())?;
                let matches = if from.is_empty() {
                    s.chars().count().saturating_add(1)
                } else {
                    s.matches(from).count()
                };
                let out_bytes = s
                    .len()
                    .saturating_sub(matches.saturating_mul(from.len()))
                    .saturating_add(matches.saturating_mul(to.len()));
                self.charge_work_steps(out_bytes)?;
                self.charge_bytes(out_bytes)?;
                Ok(Data::string(s.replace(from, to)))
            }
            Builtin::StrUpper => {
                let s = expect_str_ref(&arg, "str-upper")?;
                self.charge_work_steps(s.len())?;
                self.charge_bytes(s.len())?;
                Ok(Data::string(s.to_uppercase()))
            }
            Builtin::StrLower => {
                let s = expect_str_ref(&arg, "str-lower")?;
                self.charge_work_steps(s.len())?;
                self.charge_bytes(s.len())?;
                Ok(Data::string(s.to_lowercase()))
            }
            Builtin::StrChars | Builtin::StrScalars => {
                let name = if builtin == Builtin::StrChars {
                    "str-chars"
                } else {
                    "str-scalars"
                };
                let s = expect_str_ref(&arg, name)?;
                self.charge_work_steps(s.len())?;
                let n = s.chars().count();
                self.charge_bytes(s.len().saturating_add(n.saturating_mul(core::mem::size_of::<Data>())))?;
                let chars: Vec<Data> = s.chars().map(|c| Data::string(c.to_string())).collect();
                Ok(Data::list(chars))
            }
            Builtin::StrBytes => {
                let s = expect_str_ref(&arg, "str-bytes")?;
                self.charge_work_steps(s.len())?;
                self.charge_bytes(s.len().saturating_mul(core::mem::size_of::<Data>()))?;
                let bytes: Vec<Data> = s.bytes().map(|b| Data::Integer(b as i64)).collect();
                Ok(Data::list(bytes))
            }
            Builtin::StrGraphemes => {
                let s = expect_str_ref(&arg, "str-graphemes")?;
                self.charge_work_steps(s.len())?;
                // Pre-charge input bytes before running UAX #29 segmentation.
                self.charge_bytes(s.len())?;
                let clusters = super::grapheme::split_graphemes(s);
                self.charge_bytes(clusters.len().saturating_mul(core::mem::size_of::<Data>()))?;
                Ok(Data::list(clusters.into_iter().map(Data::string).collect()))
            }
            Builtin::StrSlice => {
                let (start_data, end_data, s_data) = expect_tuple3(arg, "str-slice")?;
                let start = expect_int(start_data, "str-slice")?;
                let end = expect_int(end_data, "str-slice")?;
                let s = expect_str_ref(&s_data, "str-slice")?;
                self.charge_work_steps(s.len())?;
                let lo = usize::try_from(start.max(0)).unwrap_or(usize::MAX);
                let hi = usize::try_from(end.max(0)).unwrap_or(usize::MAX);
                if lo >= hi {
                    Ok(Data::string(""))
                } else {
                    // Single pass over char_indices to locate exact [lo..hi) byte offsets.
                    let mut byte_lo = s.len();
                    let mut byte_hi = s.len();
                    let mut found_lo = false;
                    for (ci, (bi, _)) in s.char_indices().enumerate() {
                        if ci == lo {
                            byte_lo = bi;
                            found_lo = true;
                        }
                        if ci == hi {
                            byte_hi = bi;
                            break;
                        }
                    }
                    if !found_lo || byte_lo >= byte_hi {
                        Ok(Data::string(""))
                    } else {
                        let slice = &s[byte_lo..byte_hi];
                        self.charge_bytes(slice.len())?;
                        Ok(Data::string(slice))
                    }
                }
            }
            Builtin::StrByteSlice => {
                let (start_data, end_data, s_data) = expect_tuple3(arg, "str-byte-slice")?;
                let start = expect_int(start_data, "str-byte-slice")?;
                let end = expect_int(end_data, "str-byte-slice")?;
                let s = expect_str_ref(&s_data, "str-byte-slice")?;
                let lo = usize::try_from(start.max(0)).unwrap_or(usize::MAX).min(s.len());
                let hi = usize::try_from(end.max(0)).unwrap_or(usize::MAX).min(s.len());
                if lo >= hi || !s.is_char_boundary(lo) || !s.is_char_boundary(hi) {
                    Ok(Data::string(""))
                } else {
                    let slice = &s[lo..hi];
                    self.charge_bytes(slice.len())?;
                    Ok(Data::string(slice))
                }
            }
            Builtin::StrByteLen => {
                let s = expect_str_ref(&arg, "str-byte-len")?;
                Ok(Data::Integer(s.len() as i64))
            }
            Builtin::StrGraphemeLen => {
                let s = expect_str_ref(&arg, "str-grapheme-len")?;
                self.charge_work_steps(s.len())?;
                Ok(Data::Integer(super::grapheme::grapheme_len(s) as i64))
            }
            Builtin::StrGraphemeAt => {
                let (idx_data, s_data) = expect_tuple2(arg, "str-grapheme-at")?;
                let idx = expect_int(idx_data, "str-grapheme-at")?;
                let s = expect_str_ref(&s_data, "str-grapheme-at")?;
                self.charge_work_steps(s.len())?;
                if idx < 0 {
                    Ok(Data::label("None", Data::Unit))
                } else {
                    match super::grapheme::grapheme_at(s, idx as usize) {
                        Some(g) => {
                            self.charge_bytes(g.len())?;
                            Ok(Data::label("Some", Data::string(g)))
                        }
                        None => Ok(Data::label("None", Data::Unit)),
                    }
                }
            }
            Builtin::StrGraphemeSlice => {
                let (start_data, end_data, s_data) = expect_tuple3(arg, "str-grapheme-slice")?;
                let start = expect_int(start_data, "str-grapheme-slice")?;
                let end = expect_int(end_data, "str-grapheme-slice")?;
                let s = expect_str_ref(&s_data, "str-grapheme-slice")?;
                self.charge_work_steps(s.len())?;
                let lo = usize::try_from(start.max(0)).unwrap_or(usize::MAX);
                let hi = usize::try_from(end.max(0)).unwrap_or(usize::MAX);
                let slice = super::grapheme::grapheme_slice(s, lo, hi);
                self.charge_bytes(slice.len())?;
                Ok(Data::string(slice))
            }
            Builtin::StrDisplayWidth => {
                let s = expect_str_ref(&arg, "str-display-width")?;
                self.charge_work_steps(s.len())?;
                Ok(Data::Integer(super::grapheme::display_width(s) as i64))
            }
            Builtin::StrIndexOf => {
                let (needle_data, hay_data) = expect_tuple2(arg, "str-index-of")?;
                let needle = expect_str_ref(&needle_data, "str-index-of")?;
                let hay = expect_str_ref(&hay_data, "str-index-of")?;
                self.charge_work_steps(hay.len())?;
                match hay.find(needle) {
                    Some(byte_idx) => {
                        let scalar_idx = hay[..byte_idx].chars().count() as i64;
                        Ok(Data::label("Some", Data::Integer(scalar_idx)))
                    }
                    None => Ok(Data::label("None", Data::Unit)),
                }
            }
            Builtin::StrTrimStart => {
                let s = expect_str_ref(&arg, "str-trim-start")?;
                let trimmed = s.trim_start();
                self.charge_work_steps(s.len())?;
                self.charge_bytes(trimmed.len())?;
                Ok(Data::string(trimmed))
            }
            Builtin::StrTrimEnd => {
                let s = expect_str_ref(&arg, "str-trim-end")?;
                let trimmed = s.trim_end();
                self.charge_work_steps(s.len())?;
                self.charge_bytes(trimmed.len())?;
                Ok(Data::string(trimmed))
            }
            Builtin::StrCodepoints => {
                let s = expect_str_ref(&arg, "str-codepoints")?;
                self.charge_work_steps(s.len())?;
                let n = s.chars().count();
                self.charge_bytes(n.saturating_mul(core::mem::size_of::<Data>()))?;
                let cps: Vec<Data> = s.chars().map(|c| Data::Integer(c as u32 as i64)).collect();
                Ok(Data::list(cps))
            }
            Builtin::StrFromCodepoints => {
                let items = match arg {
                    Data::List(items) => items,
                    other => {
                        return Err(type_err(&format!(
                            "`str-from-codepoints` expects a List of Ints, found '{}'",
                            other.format_preview(256)
                        )))
                    }
                };
                self.charge_work_steps(items.len())?;
                // Worst-case 4 UTF-8 bytes per scalar value; pre-charge exact needed bytes.
                let mut total_utf8 = 0usize;
                for item in items.iter() {
                    let Data::Integer(n) = item else {
                        return Err(type_err(&format!(
                            "`str-from-codepoints` expects Int elements, found '{}'",
                            item.format_preview(256)
                        )));
                    };
                    if *n < 0 || *n > 0x10FFFF {
                        return Ok(Data::label(
                            "Err",
                            Data::string(format!("Invalid Unicode code point: {}", n)),
                        ));
                    }
                    match char::from_u32(*n as u32) {
                        Some(ch) => total_utf8 = total_utf8.saturating_add(ch.len_utf8()),
                        None => {
                            return Ok(Data::label(
                                "Err",
                                Data::string(format!("Invalid Unicode surrogate code point: 0x{:X}", n)),
                            ));
                        }
                    }
                }
                self.charge_bytes(total_utf8)?;
                let mut out = String::with_capacity(total_utf8);
                for item in items.iter() {
                    if let Data::Integer(n) = item {
                        if let Some(ch) = char::from_u32(*n as u32) {
                            out.push(ch);
                        }
                    }
                }
                Ok(Data::label("Ok", Data::string(out)))
            }
            Builtin::StrFoldCase => {
                let s = expect_str_ref(&arg, "str-fold-case")?;
                self.charge_work_steps(s.len())?;
                // Worst-case multi-scalar fold expands up to 3x; pre-charge input size, then delta.
                self.charge_bytes(s.len())?;
                let folded = super::grapheme::fold_case_unicode(s);
                if folded.len() > s.len() {
                    self.charge_bytes(folded.len() - s.len())?;
                }
                Ok(Data::string(folded))
            }
            Builtin::StrScrubAnsi => {
                let s = expect_str_ref(&arg, "str-scrub-ansi")?;
                self.charge_work_steps(s.len())?;
                let clean = super::grapheme::scrub_ansi(s);
                self.charge_bytes(clean.len())?;
                Ok(Data::string(clean))
            }
            Builtin::StrRepeat => {
                let (count_data, s_data) = expect_tuple2(arg, "str-repeat")?;
                let count = expect_int(count_data, "str-repeat")?;
                let s = expect_str_ref(&s_data, "str-repeat")?;
                if count <= 0 || s.is_empty() {
                    Ok(Data::string(""))
                } else {
                    let count_usize = usize::try_from(count).unwrap_or(usize::MAX);
                    let max_bytes = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                    let total_bytes = count_usize.checked_mul(s.len());
                    match total_bytes {
                        Some(n) if n <= max_bytes => {
                            self.charge_work_steps(n)?;
                            self.charge_bytes(n)?;
                            Ok(Data::string(s.repeat(count_usize)))
                        }
                        _ => {
                            if let Some(limit) = self.memory_budget {
                                self.charge_bytes(limit.saturating_add(1))?;
                            }
                            Err(Trace::error(
                                "Resource",
                                &format!(
                                    "`str-repeat` result size exceeds maximum memory limit ({} bytes)",
                                    max_bytes
                                ),
                                vec![span.clone()],
                            ))
                        }
                    }
                }
            }
            Builtin::StrWords => {
                let s = expect_str_ref(&arg, "str-words")?;
                self.charge_work_steps(s.len())?;
                let word_count = s.split_whitespace().count();
                self.charge_bytes(
                    s.len()
                        .saturating_add(word_count.saturating_mul(core::mem::size_of::<Data>())),
                )?;
                let words: Vec<Data> = s.split_whitespace().map(Data::string).collect();
                Ok(Data::list(words))
            }
            Builtin::IntToHex => {
                let n = expect_int(arg, "int-to-hex")?;
                let rendered = if n < 0 {
                    format!("-{:x}", n.unsigned_abs())
                } else {
                    format!("{:x}", n)
                };
                self.charge_bytes(rendered.len())?;
                Ok(Data::string(rendered))
            }
            Builtin::ParseIntRadix => {
                let (radix_data, s_data) = expect_tuple2(arg, "parse-int-radix")?;
                let radix = expect_int(radix_data, "parse-int-radix")?;
                let s = expect_str_ref(&s_data, "parse-int-radix")?;
                if !(2..=36).contains(&radix) {
                    return Ok(Data::label(
                        "Err",
                        Data::string(format!(
                            "parse-int-radix expects radix between 2 and 36, got {}",
                            radix
                        )),
                    ));
                }
                match i64::from_str_radix(s.trim(), radix as u32) {
                    Ok(n) => Ok(Data::label("Ok", Data::Integer(n))),
                    Err(e) => Ok(Data::label("Err", Data::string(e.to_string()))),
                }
            }
            Builtin::StrConcat => {
                let xs = match arg {
                    Data::List(items) => items,
                    other => {
                        return Err(type_err(&format!(
                            "`str-concat` expects a list of strings, found '{}'",
                            other.kind_name()
                        )));
                    }
                };
                let slice = xs.as_slice();
                self.charge_work_steps(slice.len())?;
                let mut total_bytes: usize = 0;
                for item in slice {
                    let Data::String(s) = item else {
                        return Err(type_err(&format!(
                            "`str-concat` expects string elements, found '{}'",
                            item.kind_name()
                        )));
                    };
                    total_bytes = total_bytes.checked_add(s.len()).ok_or_else(|| {
                        Trace::error(
                            "Resource",
                            "`str-concat` result length overflow",
                            vec![span.clone()],
                        )
                    })?;
                }
                self.charge_work_steps(total_bytes)?;
                self.charge_bytes(total_bytes)?;
                let mut out = String::with_capacity(total_bytes);
                for item in slice {
                    if let Data::String(s) = item {
                        out.push_str(s.as_str());
                    }
                }
                Ok(Data::string(out))
            }
            Builtin::ToString => match arg {
                Data::String(s) => Ok(Data::String(s)),
                other => {
                    // Format with a hard byte bound BEFORE allocating unbounded
                    // output so shared DAG bombs cannot OOM the host.
                    let max_bytes = self.remaining_memory_budget().unwrap_or(16 * 1024 * 1024);
                    match other.format_bounded(max_bytes) {
                        Ok(rendered) => {
                            self.charge_bytes(rendered.len())?;
                            Ok(Data::string(rendered))
                        }
                        Err(_) => {
                            if let Some(limit) = self.memory_budget {
                                self.charge_bytes(limit.saturating_add(1))?;
                            }
                            Err(Trace::error(
                                "Resource",
                                &format!(
                                    "`to-string` output exceeded maximum formatting limit ({} bytes)",
                                    max_bytes
                                ),
                                vec![span.clone()],
                            ))
                        }
                    }
                }
            },
            Builtin::Abs => match arg {
                Data::Integer(n) => n.checked_abs().map(Data::Integer).ok_or_else(|| {
                    Trace::error(
                        "Arithmetic",
                        "Integer overflow in `abs`",
                        vec![span.clone()],
                    )
                }),
                Data::Float(f) => Ok(Data::Float(f.abs())),
                Data::Rat(r) => r.checked_abs().map(Data::rat).ok_or_else(|| {
                    Trace::error(
                        "Arithmetic",
                        "Rational overflow in `abs`",
                        vec![span.clone()],
                    )
                }),
                other => Err(type_err(&format!(
                    "`abs` expects an Int, Float, or Rat, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::Min => {
                let (a, b) = expect_tuple2(arg, "min")?;
                match (a, b) {
                    (Data::Integer(x), Data::Integer(y)) => Ok(Data::Integer(x.min(y))),
                    (Data::Float(x), Data::Float(y)) => Ok(Data::Float(x.min(y))),
                    (Data::Rat(x), Data::Rat(y)) => Ok(Data::rat((*x).min(*y))),
                    (x, y) => Err(type_err(&format!(
                        "`min` expects matching Int, Float, or Rat pair, found '{}' and '{}'",
                        x.format_preview(128),
                        y.format_preview(128)
                    ))),
                }
            }
            Builtin::Max => {
                let (a, b) = expect_tuple2(arg, "max")?;
                match (a, b) {
                    (Data::Integer(x), Data::Integer(y)) => Ok(Data::Integer(x.max(y))),
                    (Data::Float(x), Data::Float(y)) => Ok(Data::Float(x.max(y))),
                    (Data::Rat(x), Data::Rat(y)) => Ok(Data::rat((*x).max(*y))),
                    (x, y) => Err(type_err(&format!(
                        "`max` expects matching Int, Float, or Rat pair, found '{}' and '{}'",
                        x.format_preview(128),
                        y.format_preview(128)
                    ))),
                }
            }
            Builtin::Clamp => {
                let (lo, hi, v) = expect_tuple3(arg, "clamp")?;
                match (v, lo, hi) {
                    (Data::Integer(x), Data::Integer(a), Data::Integer(b)) => {
                        let (min_b, max_b) = if a <= b { (a, b) } else { (b, a) };
                        Ok(Data::Integer(x.clamp(min_b, max_b)))
                    }
                    (Data::Float(x), Data::Float(a), Data::Float(b)) => {
                        if x.is_nan() || a.is_nan() || b.is_nan() {
                            Ok(Data::Float(f64::NAN))
                        } else {
                            let (min_b, max_b) = if a <= b { (a, b) } else { (b, a) };
                            Ok(Data::Float(x.clamp(min_b, max_b)))
                        }
                    }
                    (Data::Rat(x), Data::Rat(a), Data::Rat(b)) => {
                        let (min_b, max_b) = if *a <= *b { (*a, *b) } else { (*b, *a) };
                        Ok(Data::rat((*x).clamp(min_b, max_b)))
                    }
                    (x, a, b) => Err(type_err(&format!(
                        "`clamp` expects 3 matching numbers, found '{}', '{}', '{}'",
                        x.format_preview(96),
                        a.format_preview(96),
                        b.format_preview(96)
                    ))),
                }
            }
            Builtin::Sqrt => match arg {
                Data::Float(f) => Ok(Data::Float(math::sqrt(f))),
                other => Err(type_err(&format!(
                    "`sqrt` expects a Float, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::Exp => match arg {
                Data::Float(f) => Ok(Data::Float(math::exp(f))),
                other => Err(type_err(&format!(
                    "`exp` expects a Float, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::Ln => match arg {
                Data::Float(f) => Ok(Data::Float(math::ln(f))),
                other => Err(type_err(&format!(
                    "`ln` expects a Float, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::Sin => match arg {
                Data::Float(f) => Ok(Data::Float(math::sin(f))),
                other => Err(type_err(&format!(
                    "`sin` expects a Float, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::Cos => match arg {
                Data::Float(f) => Ok(Data::Float(math::cos(f))),
                other => Err(type_err(&format!(
                    "`cos` expects a Float, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::Tan => match arg {
                Data::Float(f) => Ok(Data::Float(math::tan(f))),
                other => Err(type_err(&format!(
                    "`tan` expects a Float, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::IntToFloat => match arg {
                Data::Integer(n) => Ok(Data::Float(n as f64)),
                other => Err(type_err(&format!(
                    "`int-to-float` expects an Int, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::ParseInt => {
                let s = expect_str_ref(&arg, "parse-int")?;
                match s.trim().parse::<i64>() {
                    Ok(n) => Ok(Data::label("Ok", Data::Integer(n))),
                    Err(e) => Ok(Data::label("Err", Data::string(e.to_string()))),
                }
            }
            Builtin::ParseFloat => {
                let s = expect_str_ref(&arg, "parse-float")?;
                match s.trim().parse::<f64>() {
                    Ok(f) if f.is_finite() => Ok(Data::label("Ok", Data::Float(f))),
                    Ok(_) => Ok(Data::label(
                        "Err",
                        Data::string("non-finite float literal"),
                    )),
                    Err(e) => Ok(Data::label("Err", Data::string(e.to_string()))),
                }
            }
            Builtin::BitAnd => {
                let (a, b) = expect_tuple2(arg, "bit-and")?;
                Ok(Data::Integer(expect_int(a, "bit-and")? & expect_int(b, "bit-and")?))
            }
            Builtin::BitOr => {
                let (a, b) = expect_tuple2(arg, "bit-or")?;
                Ok(Data::Integer(expect_int(a, "bit-or")? | expect_int(b, "bit-or")?))
            }
            Builtin::BitXor => {
                let (a, b) = expect_tuple2(arg, "bit-xor")?;
                Ok(Data::Integer(expect_int(a, "bit-xor")? ^ expect_int(b, "bit-xor")?))
            }
            Builtin::BitNot => Ok(Data::Integer(!expect_int(arg, "bit-not")?)),
            Builtin::BitShl => {
                let (a, b) = expect_tuple2(arg, "bit-shl")?;
                let lhs = expect_int(a, "bit-shl")?;
                let shift = (expect_int(b, "bit-shl")? as u32) & 63;
                Ok(Data::Integer(lhs.wrapping_shl(shift)))
            }
            Builtin::BitShr => {
                let (a, b) = expect_tuple2(arg, "bit-shr")?;
                let lhs = expect_int(a, "bit-shr")?;
                let shift = (expect_int(b, "bit-shr")? as u32) & 63;
                Ok(Data::Integer(lhs.wrapping_shr(shift)))
            }
            Builtin::RecordKeys => match arg {
                Data::Record(rec) => {
                    self.charge_work_steps(rec.len())?;
                    self.charge_bytes(rec.len().saturating_mul(core::mem::size_of::<Data>() + 16))?;
                    Ok(Data::list(rec.keys().cloned().map(Data::string).collect()))
                }
                other => Err(type_err(&format!(
                    "`record-keys` expects a Record, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::RecordHas => {
                let (k_data, r_data) = expect_tuple2(arg, "record-has")?;
                let key = expect_str_ref(&k_data, "record-has")?;
                match r_data {
                    Data::Record(rec) => Ok(Data::Boolean(rec.contains_key(key))),
                    other => Err(type_err(&format!(
                        "`record-has` expects a Record, found '{}'",
                        other.format_preview(256)
                    ))),
                }
            }
            Builtin::RecordToMap => match arg {
                Data::Record(rec) => {
                    self.charge_work_steps(rec.len())?;
                    self.charge_bytes(rec.len().saturating_mul(core::mem::size_of::<Data>() + 32))?;
                    let mut out = BTreeMap::new();
                    for (k, v) in rec.iter() {
                        out.insert(Data::string(k.clone()), v.clone());
                    }
                    Ok(Data::map(out))
                }
                other => Err(type_err(&format!(
                    "`record-to-map` expects a Record, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::RecordMerge => {
                let (lhs_data, rhs_data) = expect_tuple2(arg, "record-merge")?;
                match (lhs_data, rhs_data) {
                    (Data::Record(lhs), Data::Record(rhs)) => {
                        let total = lhs.len().saturating_add(rhs.len());
                        self.charge_work_steps(total)?;
                        self.charge_bytes(total.saturating_mul(core::mem::size_of::<Data>() + 24))?;
                        let mut out = BTreeMap::new();
                        for (k, v) in lhs.iter() {
                            out.insert(k.clone(), v.clone());
                        }
                        for (k, v) in rhs.iter() {
                            out.insert(k.clone(), v.clone());
                        }
                        Ok(Data::record(out))
                    }
                    (lhs, rhs) => Err(type_err(&format!(
                        "`record-merge` expects two Records, found '{}' and '{}'",
                        lhs.format_preview(128),
                        rhs.format_preview(128)
                    ))),
                }
            }
            Builtin::ListReverse => match arg {
                Data::List(mut list) => {
                    self.charge_work_steps(list.len())?;
                    if list.offset() > 0 || list.strong_count() > 1 {
                        self.charge_bytes(list.len().saturating_mul(core::mem::size_of::<Data>()))?;
                    }
                    list.reverse_in_place();
                    Ok(Data::List(list))
                }
                other => Err(type_err(&format!(
                    "`list-reverse` expects a List, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::ListLen => match arg {
                Data::List(list) => Ok(Data::Integer(list.len() as i64)),
                other => Err(type_err(&format!(
                    "`list-len` expects a List, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::JsonParse | Builtin::JsonParseExact => {
                let op = builtin.name();
                let exact_ints = builtin == Builtin::JsonParseExact;
                let s = expect_str_ref(&arg, op)?;
                let max_bytes = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                match super::json::parse_json(s, exact_ints, super::json::MAX_JSON_DEPTH, max_bytes)
                {
                    Ok((val, steps, used_bytes)) => {
                        self.charge_work_steps(steps)?;
                        self.charge_bytes(used_bytes)?;
                        Ok(Data::label("Ok", val))
                    }
                    Err(super::json::JsonError::Syntax(msg)) => {
                        self.charge_work_steps(s.len())?;
                        self.charge_bytes(msg.len())?;
                        Ok(Data::label("Err", Data::string(msg)))
                    }
                    Err(super::json::JsonError::MemoryLimit(limit)) => {
                        if let Some(budget) = self.memory_budget {
                            self.charge_bytes(budget.saturating_add(1))?;
                        }
                        Err(Trace::error(
                            "Resource",
                            &format!(
                                "`{}` output exceeded memory budget limit ({} bytes)",
                                op, limit
                            ),
                            vec![span.clone()],
                        ))
                    }
                    Err(super::json::JsonError::Type(msg)) => Err(type_err(&msg)),
                }
            }
            Builtin::JsonStringify | Builtin::JsonStringifyPretty => {
                let op = builtin.name();
                let pretty = builtin == Builtin::JsonStringifyPretty;
                let max_bytes = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                match super::json::stringify_json(&arg, pretty, max_bytes) {
                    Ok((rendered, steps)) => {
                        self.charge_work_steps(steps)?;
                        self.charge_bytes(rendered.len())?;
                        Ok(Data::string(rendered))
                    }
                    Err(super::json::JsonError::MemoryLimit(limit)) => {
                        if let Some(budget) = self.memory_budget {
                            self.charge_bytes(budget.saturating_add(1))?;
                        }
                        Err(Trace::error(
                            "Resource",
                            &format!(
                                "`{}` output exceeded memory budget limit ({} bytes)",
                                op, limit
                            ),
                            vec![span.clone()],
                        ))
                    }
                    Err(super::json::JsonError::Type(msg)) => Err(type_err(&msg)),
                    Err(super::json::JsonError::Syntax(msg)) => Err(type_err(&msg)),
                }
            }
            Builtin::U64Add => {
                let (a, b) = expect_tuple2(arg, "u64-add")?;
                let x = expect_int(a, "u64-add")? as u64;
                let y = expect_int(b, "u64-add")? as u64;
                Ok(Data::Integer(x.wrapping_add(y) as i64))
            }
            Builtin::U64Sub => {
                let (a, b) = expect_tuple2(arg, "u64-sub")?;
                let x = expect_int(a, "u64-sub")? as u64;
                let y = expect_int(b, "u64-sub")? as u64;
                Ok(Data::Integer(x.wrapping_sub(y) as i64))
            }
            Builtin::U64Mul => {
                let (a, b) = expect_tuple2(arg, "u64-mul")?;
                let x = expect_int(a, "u64-mul")? as u64;
                let y = expect_int(b, "u64-mul")? as u64;
                Ok(Data::Integer(x.wrapping_mul(y) as i64))
            }
            Builtin::U64Lt => {
                let (a, b) = expect_tuple2(arg, "u64-lt")?;
                let x = expect_int(a, "u64-lt")? as u64;
                let y = expect_int(b, "u64-lt")? as u64;
                Ok(Data::Boolean(x < y))
            }
            Builtin::U64Le => {
                let (a, b) = expect_tuple2(arg, "u64-le")?;
                let x = expect_int(a, "u64-le")? as u64;
                let y = expect_int(b, "u64-le")? as u64;
                Ok(Data::Boolean(x <= y))
            }
            Builtin::U64Shr => {
                let (a, b) = expect_tuple2(arg, "u64-shr")?;
                let x = expect_int(a, "u64-shr")? as u64;
                let s = (expect_int(b, "u64-shr")? as u32) & 63;
                Ok(Data::Integer(x.wrapping_shr(s) as i64))
            }
            Builtin::U64Rotl => {
                let (a, b) = expect_tuple2(arg, "u64-rotl")?;
                let x = expect_int(a, "u64-rotl")? as u64;
                let s = (expect_int(b, "u64-rotl")? as u32) & 63;
                Ok(Data::Integer(x.rotate_left(s) as i64))
            }
            Builtin::U64Rotr => {
                let (a, b) = expect_tuple2(arg, "u64-rotr")?;
                let x = expect_int(a, "u64-rotr")? as u64;
                let s = (expect_int(b, "u64-rotr")? as u32) & 63;
                Ok(Data::Integer(x.rotate_right(s) as i64))
            }
            Builtin::U64ToString => {
                let x = expect_int(arg, "u64-to-string")? as u64;
                let s = format!("{}", x);
                self.charge_bytes(s.len())?;
                Ok(Data::string(s))
            }
            Builtin::IsUnit => Ok(Data::Boolean(matches!(arg, Data::Unit))),
            Builtin::IsInt => Ok(Data::Boolean(matches!(arg, Data::Integer(_)))),
            Builtin::IsFloat => Ok(Data::Boolean(matches!(arg, Data::Float(_)))),
            Builtin::IsRat => Ok(Data::Boolean(matches!(arg, Data::Rat(_)))),
            Builtin::IsBool => Ok(Data::Boolean(matches!(arg, Data::Boolean(_)))),
            Builtin::IsString => Ok(Data::Boolean(matches!(arg, Data::String(_)))),
            Builtin::IsList => Ok(Data::Boolean(matches!(arg, Data::List(_)))),
            Builtin::IsRecord => Ok(Data::Boolean(matches!(arg, Data::Record(_)))),
            Builtin::IsMap => Ok(Data::Boolean(matches!(arg, Data::Map(_)))),
            Builtin::IsSet => Ok(Data::Boolean(matches!(arg, Data::Set(_)))),
            Builtin::IsBytes => Ok(Data::Boolean(matches!(arg, Data::Bytes(_)))),
            Builtin::IsFloatArray => Ok(Data::Boolean(matches!(arg, Data::FloatArray(_)))),
            Builtin::IsRegex => Ok(Data::Boolean(matches!(arg, Data::Regex(_)))),
            Builtin::IsKeyword => Ok(Data::Boolean(matches!(arg, Data::Keyword(_)))),
            Builtin::KeywordName => match arg {
                Data::Keyword(k) => {
                    let local = k
                        .as_str()
                        .rsplit_once('/')
                        .map(|(_, name)| name)
                        .unwrap_or(k.as_str());
                    self.charge_bytes(local.len())?;
                    Ok(Data::string(local))
                }
                other => Err(Trace::error(
                    "Type",
                    &format!(
                        "`keyword-name` expects a Keyword, found '{}'",
                        other.format_preview(256)
                    ),
                    vec![self.current_span()],
                )),
            },
            Builtin::KeywordNs => match arg {
                Data::Keyword(k) => match k.as_str().split_once('/') {
                    Some((ns, _)) => {
                        self.charge_bytes(ns.len())?;
                        Ok(Data::label("Some", Data::string(ns)))
                    }
                    None => Ok(Data::label("None", Data::Unit)),
                },
                other => Err(Trace::error(
                    "Type",
                    &format!(
                        "`keyword-ns` expects a Keyword, found '{}'",
                        other.format_preview(256)
                    ),
                    vec![self.current_span()],
                )),
            },
            Builtin::InvokeRestart => Err(Trace::error(
                "Restart",
                "`restart` may only be invoked via a handler capability record",
                vec![self.current_span()],
            )),
            Builtin::TryRestart => Err(Trace::error(
                "Restart",
                "`try-restart` may only be invoked via a handler capability record",
                vec![self.current_span()],
            )),
            Builtin::SmartMatch => Err(Trace::error(
                "Type",
                "`~~` smartmatch must be invoked via operator call dispatch",
                vec![self.current_span()],
            )),
            Builtin::Floor
            | Builtin::Ceil
            | Builtin::Round
            | Builtin::FloatToInt
            | Builtin::RatNew
            | Builtin::RatFromInt
            | Builtin::RatNum
            | Builtin::RatDen
            | Builtin::RatToFloat
            | Builtin::U64Div
            | Builtin::U64Rem
            | Builtin::RegexMatch
            | Builtin::RegexFindAll
            | Builtin::RegexReplace
            | Builtin::GrammarParse
            | Builtin::GrammarParseTree
            | Builtin::GrammarParseResult
            | Builtin::GrammarParseSpans
            | Builtin::GrammarParseOpts
            | Builtin::GrammarParseSpansOpts
            | Builtin::GrammarTrace
            | Builtin::BytesEmpty
            | Builtin::BytesFromList
            | Builtin::BytesToList
            | Builtin::BytesFromStr
            | Builtin::BytesToStr
            | Builtin::BytesLen
            | Builtin::BytesGet
            | Builtin::BytesSet
            | Builtin::BytesPush
            | Builtin::BytesSlice
            | Builtin::BytesXor
            | Builtin::BytesToHex
            | Builtin::BytesFromHex
            | Builtin::BytesReadU32Be
            | Builtin::BytesWriteU32Be
            | Builtin::BytesReadU64Be
            | Builtin::BytesWriteU64Be
            | Builtin::Sha256Bytes
            | Builtin::Sha256Hex
            | Builtin::F64Zeros
            | Builtin::F64FromList
            | Builtin::F64ToList
            | Builtin::F64Len
            | Builtin::F64Get
            | Builtin::F64Set
            | Builtin::F64Push
            | Builtin::F64Slice
            | Builtin::F64Sum
            | Builtin::F64Dot
            | Builtin::F64Add
            | Builtin::F64Scale => unreachable!("handled in call_builtin_tick"),
        }
    }
}
