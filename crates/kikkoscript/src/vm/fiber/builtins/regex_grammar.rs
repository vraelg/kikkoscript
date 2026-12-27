use crate::{
    common::{
        Builtin, Data, RecordData, SharedString, Span, KKSTR_INLINE_CAP,
        regex::{
            format_found_at, line_col_at, CompiledGrammar, FlatCap, FlatCst, FlatCstNode,
            GrammarOptions, ParseError, ParseErrorKind, RegexMatch, RegexRuntimeError, RuleCard,
            RuleId, SliceContext, SpanNode, TraceEvent, DEFAULT_MAX_RULE_DEPTH, FLAT_ALIAS_NONE,
        },
        sync::lock_unpoisoned,
    },
    compat::*,
    vm::trace::Trace,
};

use super::{
    helpers::{
        expect_int, expect_kk_str_ref, expect_str_ref, expect_tuple2, expect_tuple3, expect_tuple4,
        simple_condition, type_err,
    },
    BuiltinOutcome,
};
use crate::vm::fiber::{Fiber, Prompt, PromptKind, Tick, HOST_GRAMMAR_CACHE_MAX_BYTES};

const LABEL_WRAPPER_BYTES: usize = core::mem::size_of::<(String, Data)>();
const TUPLE2_WRAPPER_BYTES: usize = core::mem::size_of::<Data>() * 2;
const RESERVED_CTX_FIELDS: &[&str] = &["captures", "children", "end", "rule", "start", "text"];

#[inline]
fn predict_slice_alloc(ss: &SharedString, s: usize, e: usize) -> usize {
    let len = e.saturating_sub(s);
    if len <= KKSTR_INLINE_CAP {
        0
    } else {
        let backing = ss.heap_backing_bytes();
        if backing >= 4 * 1024 && len.saturating_mul(4) <= backing {
            len
        } else if len > 0x00FF_FFFF {
            32
        } else {
            0
        }
    }
}

#[inline]
fn slice_shared_str_checked(ss: &SharedString, s: usize, e: usize) -> (SharedString, usize) {
    ss.slice_bytes_with_alloc(s, e)
        .unwrap_or_else(|| (SharedString::from(""), 0))
}

#[inline]
fn str_heap_cost(s: &str) -> usize {
    if s.len() <= KKSTR_INLINE_CAP {
        0
    } else {
        s.len()
    }
}

fn regex_match_to_data(m: RegexMatch) -> Data {
    let caps_val = if m.captures.is_empty() {
        Data::empty_map_shared()
    } else {
        let mut caps = BTreeMap::new();
        for (k, v) in m.captures {
            caps.insert(Data::string(k), Data::string(v));
        }
        Data::map(caps)
    };
    let pos_val = if m.pos.is_empty() {
        Data::empty_list_shared()
    } else {
        let pos_list: Vec<Data> = m
            .pos
            .into_iter()
            .map(|opt| match opt {
                Some(s) => Data::label("Some", Data::string(s)),
                None => Data::none_shared(),
            })
            .collect();
        Data::list(pos_list)
    };
    Data::record_from_sorted_small(vec![
        (String::from("captures"), caps_val),
        (String::from("end"), Data::Integer(m.end as i64)),
        (String::from("pos"), pos_val),
        (String::from("start"), Data::Integer(m.start as i64)),
        (String::from("text"), Data::string(m.text)),
    ])
}

fn resource_limit_err(op: &str, max_bytes: usize, span: &Span) -> Trace {
    Trace::error(
        "Resource",
        &format!(
            "`{}` output exceeded memory budget limit ({} bytes)",
            op, max_bytes
        ),
        vec![span.clone()],
    )
}

fn flat_cst_to_summary_data(
    cg: &CompiledGrammar,
    cst: &FlatCst,
    input: &SharedString,
    max_bytes: usize,
    op: &str,
    span: &Span,
) -> Result<(Data, usize), Trace> {
    let Some(root) = cst.root_node() else {
        return Err(resource_limit_err(op, max_bytes, span));
    };
    let mut used = 0usize;
    let mut charge = |n: usize| -> Result<(), Trace> {
        used = used.saturating_add(n);
        if used > max_bytes {
            Err(resource_limit_err(op, max_bytes, span))
        } else {
            Ok(())
        }
    };
    let caps_slice = cst.caps(root);
    let caps_val = if caps_slice.is_empty() {
        Data::empty_map_shared()
    } else {
        let mut caps = BTreeMap::new();
        for cap in caps_slice {
            let k = cg.str_at(cap.name_id).unwrap_or("");
            let s = cap.start as usize;
            let e = cap.end as usize;
            let pred = predict_slice_alloc(input, s, e);
            charge(str_heap_cost(k).saturating_add(pred).saturating_add(64))?;
            let (sliced, actual) = slice_shared_str_checked(input, s, e);
            if actual > pred {
                charge(actual - pred)?;
            }
            caps.insert(Data::string(k), Data::String(sliced));
        }
        Data::map(caps)
    };
    let kids = cst.children(root);
    let subrules_val = if kids.is_empty() {
        Data::empty_map_shared()
    } else {
        let mut grouped: BTreeMap<&str, Vec<Data>> = BTreeMap::new();
        for child in kids {
            let rname = cg.rule_name(RuleId(child.rule_id)).unwrap_or("");
            let s = child.start as usize;
            let e = child.end as usize;
            let pred = predict_slice_alloc(input, s, e);
            charge(str_heap_cost(rname).saturating_add(pred).saturating_add(48))?;
            let (sliced, actual) = slice_shared_str_checked(input, s, e);
            if actual > pred {
                charge(actual - pred)?;
            }
            grouped.entry(rname).or_default().push(Data::String(sliced));
        }
        let mut subrules = BTreeMap::new();
        for (k, vals) in grouped {
            subrules.insert(Data::string(k), Data::list(vals));
        }
        Data::map(subrules)
    };
    let root_rule = cg.rule_name(RuleId(root.rule_id)).unwrap_or("");
    let rs = root.start as usize;
    let re = root.end as usize;
    let root_pred = predict_slice_alloc(input, rs, re);
    charge(
        str_heap_cost(root_rule)
            .saturating_add(root_pred)
            .saturating_add(6 * (core::mem::size_of::<Data>() + 24)),
    )?;
    let (root_text, root_actual) = slice_shared_str_checked(input, rs, re);
    if root_actual > root_pred {
        charge(root_actual - root_pred)?;
    }
    Ok((
        Data::record_from_sorted_small(vec![
            (String::from("captures"), caps_val),
            (String::from("end"), Data::Integer(root.end as i64)),
            (String::from("rule"), Data::string(root_rule)),
            (String::from("start"), Data::Integer(root.start as i64)),
            (String::from("subrules"), subrules_val),
            (String::from("text"), Data::String(root_text)),
        ]),
        used,
    ))
}

fn span_node_to_summary_data(
    node: &SpanNode,
    input: &SharedString,
    max_bytes: usize,
    op: &str,
    span: &Span,
) -> Result<(Data, usize), Trace> {
    let mut used = 0usize;
    let mut charge = |n: usize| -> Result<(), Trace> {
        used = used.saturating_add(n);
        if used > max_bytes {
            Err(resource_limit_err(op, max_bytes, span))
        } else {
            Ok(())
        }
    };
    let caps_val = if node.captures.is_empty() {
        Data::empty_map_shared()
    } else {
        let mut caps = BTreeMap::new();
        for (k, &(s, e)) in &node.captures {
            let pred = predict_slice_alloc(input, s, e);
            charge(str_heap_cost(k).saturating_add(pred).saturating_add(64))?;
            let (sliced, actual) = slice_shared_str_checked(input, s, e);
            if actual > pred {
                charge(actual - pred)?;
            }
            caps.insert(Data::string(k.clone()), Data::String(sliced));
        }
        Data::map(caps)
    };
    let subrules_val = if node.children.is_empty() {
        Data::empty_map_shared()
    } else {
        let mut grouped: BTreeMap<&str, Vec<Data>> = BTreeMap::new();
        for child in &node.children {
            let pred = predict_slice_alloc(input, child.start, child.end);
            charge(
                str_heap_cost(&child.rule)
                    .saturating_add(pred)
                    .saturating_add(48),
            )?;
            let (sliced, actual) = slice_shared_str_checked(input, child.start, child.end);
            if actual > pred {
                charge(actual - pred)?;
            }
            grouped
                .entry(child.rule.as_str())
                .or_default()
                .push(Data::String(sliced));
        }
        let mut subrules = BTreeMap::new();
        for (k, vals) in grouped {
            subrules.insert(Data::string(k), Data::list(vals));
        }
        Data::map(subrules)
    };
    let root_pred = predict_slice_alloc(input, node.start, node.end);
    charge(
        str_heap_cost(&node.rule)
            .saturating_add(root_pred)
            .saturating_add(6 * (core::mem::size_of::<Data>() + 24)),
    )?;
    let (root_text, root_actual) = slice_shared_str_checked(input, node.start, node.end);
    if root_actual > root_pred {
        charge(root_actual - root_pred)?;
    }
    Ok((
        Data::record_from_sorted_small(vec![
            (String::from("captures"), caps_val),
            (String::from("end"), Data::Integer(node.end as i64)),
            (String::from("rule"), Data::string(node.rule.clone())),
            (String::from("start"), Data::Integer(node.start as i64)),
            (String::from("subrules"), subrules_val),
            (String::from("text"), Data::String(root_text)),
        ]),
        used,
    ))
}

fn parse_error_to_data_with_bytes(err: ParseError) -> (Data, usize) {
    // Static key bytes for the 9 `Parse-Error` fields:
    // "col"(3) + "committed"(9) + "expected"(8) + "found"(5) + "kind"(4)
    // + "line"(4) + "message"(7) + "offset"(6) + "rule"(4) = 50 bytes.
    const PARSE_ERROR_KEY_BYTES: usize = 50;
    let expected_bytes = err.expected.iter().fold(
        err.expected
            .len()
            .saturating_mul(core::mem::size_of::<Data>()),
        |acc, s| acc.saturating_add(str_heap_cost(s)),
    );
    let est = 9usize
        .saturating_mul(core::mem::size_of::<Data>() + 24)
        .saturating_add(PARSE_ERROR_KEY_BYTES)
        .saturating_add(str_heap_cost(err.kind.as_str()))
        .saturating_add(str_heap_cost(&err.rule))
        .saturating_add(str_heap_cost(&err.found))
        .saturating_add(str_heap_cost(&err.message))
        .saturating_add(expected_bytes);
    let expected_val = if err.expected.is_empty() {
        Data::empty_list_shared()
    } else {
        Data::list(err.expected.into_iter().map(Data::string).collect())
    };
    let mut fields = BTreeMap::new();
    fields.insert(String::from("col"), Data::Integer(err.col as i64));
    fields.insert(String::from("committed"), Data::Boolean(err.committed));
    fields.insert(String::from("expected"), expected_val);
    fields.insert(String::from("found"), Data::string(err.found));
    fields.insert(String::from("kind"), Data::string(err.kind.as_str()));
    fields.insert(String::from("line"), Data::Integer(err.line as i64));
    fields.insert(String::from("message"), Data::string(err.message));
    fields.insert(String::from("offset"), Data::Integer(err.offset as i64));
    fields.insert(String::from("rule"), Data::string(err.rule));
    (Data::record(fields), est)
}

fn make_cst_mismatch_data(
    rule_name: &str,
    offset: usize,
    input: &str,
    message: &str,
) -> (Data, usize) {
    const PARSE_ERROR_KEY_BYTES: usize = 50;
    let safe_off = offset.min(input.len());
    let (line, col) = line_col_at(input, safe_off);
    let found = format_found_at(input, safe_off);
    let est = 9usize
        .saturating_mul(core::mem::size_of::<Data>() + 24)
        .saturating_add(PARSE_ERROR_KEY_BYTES)
        .saturating_add(str_heap_cost("cst-mismatch"))
        .saturating_add(str_heap_cost(rule_name))
        .saturating_add(str_heap_cost(&found))
        .saturating_add(str_heap_cost(message));
    let mut fields = BTreeMap::new();
    fields.insert(String::from("col"), Data::Integer(col as i64));
    fields.insert(String::from("committed"), Data::Boolean(false));
    fields.insert(String::from("expected"), Data::empty_list_shared());
    fields.insert(String::from("found"), Data::string(found));
    fields.insert(String::from("kind"), Data::string("cst-mismatch"));
    fields.insert(String::from("line"), Data::Integer(line as i64));
    fields.insert(String::from("message"), Data::string(message));
    fields.insert(String::from("offset"), Data::Integer(safe_off as i64));
    fields.insert(String::from("rule"), Data::string(rule_name));
    (Data::record(fields), est)
}

/// Maximum caller-supplied grammar rule nesting depth permitted by
/// `grammar-parse-opts` and `grammar-parse-spans-opts` (backed by the explicit
/// heap-stack regex VM).
const MAX_GRAMMAR_OPT_DEPTH: i64 = 4096;

/// Hard upper ceiling on caller-supplied `max-steps` in `grammar-parse-opts`
/// and `grammar-parse-spans-opts` when no outer fiber `step_budget` is set.
const MAX_GRAMMAR_OPT_STEPS: usize = 100_000_000;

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
    let caps_val = if ev.captures.is_empty() {
        Data::empty_map_shared()
    } else {
        let mut cap_map = BTreeMap::new();
        for (k, v) in ev.captures {
            cap_map.insert(Data::string(k), Data::string(v));
        }
        Data::map(cap_map)
    };
    Data::record_from_sorted_small(vec![
        (String::from("captures"), caps_val),
        (String::from("depth"), Data::Integer(ev.depth as i64)),
        (String::from("detail"), Data::string(ev.detail)),
        (String::from("end"), Data::Integer(ev.end as i64)),
        (String::from("kind"), Data::string(ev.kind.as_str())),
        (String::from("offset"), Data::Integer(ev.offset as i64)),
        (String::from("rule"), Data::string(ev.rule)),
    ])
}

pub(in super::super) fn regex_err_to_outcome(err: RegexRuntimeError, op: &str, span: &crate::common::Span) -> Result<BuiltinOutcome, Trace> {
    match err {
        RegexRuntimeError::StepBudgetExceeded => Err(Trace::error(
            "Budget",
            &format!("`{}` exceeded Fiber step budget (possible pathological backtracking)", op),
            vec![span.clone()],
        )),
        RegexRuntimeError::OutputLimitExceeded(limit) => Err(resource_limit_err(op, limit, span)),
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
    max_bytes: usize,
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
        ParseErrorKind::InputTooLarge => Some(regex_err_to_outcome(
            RegexRuntimeError::InputTooLarge(max_bytes),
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
) -> Result<(Data, usize), Trace> {
    if events.is_empty() {
        return Ok((Data::empty_list_shared(), 0));
    }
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
            return Err(resource_limit_err(op, max_bytes, span));
        }
        list.push(trace_event_to_data(ev));
    }
    Ok((Data::list(list), used))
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

fn runtime_err_to_parse_error(
    err: &RegexRuntimeError,
    start_rule: &str,
    text_len: usize,
) -> ParseError {
    if let RegexRuntimeError::InputTooLarge(limit) = err {
        return input_too_large_error(start_rule, text_len, *limit);
    }
    compile_err_to_parse_error(err, start_rule)
}

#[derive(Debug)]
struct CompiledCapSpec {
    name: String,
    name_id: Option<u32>,
    card: RuleCard,
}

#[derive(Debug)]
struct CompiledSubSpec {
    target_rule_name: String,
    target_rule_id: Option<RuleId>,
    alias_id: Option<u32>,
    card: RuleCard,
}

#[derive(Debug, Clone, Copy)]
enum CtxFieldSource {
    Captures,
    Children,
    End,
    Rule,
    Start,
    Text,
    Subrule(usize),
}

#[derive(Debug)]
struct UserActionPlan {
    reducer_idx: usize,
    needs_children: bool,
    captures: Vec<CompiledCapSpec>,
    cap_by_id: Vec<(u32, usize)>,
    cap_key_bytes: usize,
    subrules: Vec<CompiledSubSpec>,
    ctx_layout: Vec<(String, CtxFieldSource)>,
    ctx_key_bytes: usize,
}

#[derive(Debug)]
enum CompiledRulePlan {
    DefaultText,
    ProtoAuto { allowed_variants: Vec<RuleId> },
    UserAction(UserActionPlan),
    MissingReducer(String),
}

#[derive(Debug)]
enum SubSlot {
    One(Option<Data>),
    ZeroOrOne(Option<Data>),
    Many(Vec<Data>),
}

#[derive(Debug)]
struct ReduceFrame {
    node_idx: usize,
    rule_id: usize,
    queued_children: Vec<(usize, usize)>,
    next_queued: usize,
    sub_vals: Vec<SubSlot>,
}

/// Iterative post-order reduction state stored inside `PromptKind::GrammarReduce`
/// on the active [`Fiber`], driving `actions Name for Grammar` directly over an
/// arena-allocated [`FlatCst`] with full support for algebraic effects, `defer`,
/// `restart`, and `mut` captures.
#[derive(Debug)]
pub(in super::super) struct GrammarReduceState {
    op: &'static str,
    cg: Arc<CompiledGrammar>,
    cst: Arc<FlatCst>,
    input: SharedString,
    start_rule: String,
    rule_plans: Vec<CompiledRulePlan>,
    reducers: Vec<Data>,
    frames: Vec<ReduceFrame>,
    pending_node: Option<usize>,
    span: Span,
}

/// Step outcome produced when starting or resuming a `GrammarReduce` prompt.
pub(in super::super) enum GrammarReduceStep {
    Continue(Tick),
    Finished(Data),
}

fn decode_rule_card(code: i64, op: &str, span: &Span) -> Result<RuleCard, Trace> {
    match code {
        0 => Ok(RuleCard::One),
        1 => Ok(RuleCard::ZeroOrOne),
        2 => Ok(RuleCard::Many),
        other => Err(type_err(
            span,
            &format!("`{}` invalid cardinality tag {} in schema plan", op, other),
        )),
    }
}

#[inline]
fn child_matches_spec(child: &FlatCstNode, spec: &CompiledSubSpec) -> bool {
    let Some(target_id) = spec.target_rule_id else {
        return false;
    };
    if child.rule_id != target_id.0 {
        return false;
    }
    match spec.alias_id {
        Some(expected_id) => child.alias_id == expected_id,
        None => true,
    }
}

impl Fiber {
    /// Iterative, stack-safe lowering of an arena-allocated [`FlatCst`] directly
    /// into nested `Span-Node` (`input == None`) or zero-copy `Parse-Node`
    /// (`input == Some(ss)`) ADT values using pre-sorted small records and shared
    /// canonical empty singletons, pre-charging every allocation against `max_out`
    /// and metering every materialized node against the active step budget.
    fn flat_cst_to_adt(
        &mut self,
        cg: &CompiledGrammar,
        cst: &FlatCst,
        input: Option<&SharedString>,
        max_out: usize,
        op: &str,
        span: &Span,
    ) -> Result<(Data, usize), Trace> {
        self.flat_cst_subtree_to_adt(cg, cst, cst.root as usize, input, max_out, op, span)
    }

    #[allow(clippy::too_many_arguments)]
    fn flat_cst_subtree_to_adt(
        &mut self,
        cg: &CompiledGrammar,
        cst: &FlatCst,
        root_idx: usize,
        input: Option<&SharedString>,
        max_out: usize,
        op: &str,
        span: &Span,
    ) -> Result<(Data, usize), Trace> {
        if root_idx >= cst.nodes.len() {
            return Err(resource_limit_err(op, max_out, span));
        }

        struct BuildFrame {
            node_idx: usize,
            next_child: usize,
            end_child: usize,
            children: Vec<Data>,
        }

        let mut used = 0usize;
        let charge_err = |used: &mut usize, delta: usize| -> Result<(), Trace> {
            let next = used.saturating_add(delta);
            if next > max_out {
                Err(resource_limit_err(op, max_out, span))
            } else {
                *used = next;
                Ok(())
            }
        };

        let push_frame = |stack: &mut Vec<BuildFrame>,
                          node_idx: usize,
                          used: &mut usize|
         -> Result<(), Trace> {
            let node = cst.nodes[node_idx];
            let first_c = node.first_child as usize;
            let end_c = first_c
                .saturating_add(node.child_count as usize)
                .min(cst.nodes.len());
            let child_len = end_c.saturating_sub(first_c);
            charge_err(
                used,
                child_len.saturating_mul(core::mem::size_of::<Data>()),
            )?;
            stack.push(BuildFrame {
                node_idx,
                next_child: first_c,
                end_child: end_c,
                children: Vec::with_capacity(child_len),
            });
            Ok(())
        };

        // Include static key `String` bytes for exact parity with `estimate_data_heap_bytes`:
        // "alias"(5) + "captures"(8) + "captures-all"(12) + "children"(8)
        // + "end"(3) + "rule"(4) + "start"(5) = 45 bytes (+ "text"(4) = 49 bytes).
        let (field_count, static_key_bytes): (usize, usize) = if input.is_some() {
            (8, 49)
        } else {
            (7, 45)
        };
        let base_record_bytes = field_count
            .saturating_mul(core::mem::size_of::<Data>() + 24)
            .saturating_add(static_key_bytes)
            .saturating_add(LABEL_WRAPPER_BYTES);
        let mut stack: Vec<BuildFrame> = Vec::new();
        push_frame(&mut stack, root_idx, &mut used)?;
        let mut cap_work_units = 0usize;

        while let Some(top) = stack.last_mut() {
            if top.next_child < top.end_child {
                let child_idx = top.next_child;
                top.next_child += 1;
                self.charge_single_step()?;
                push_frame(&mut stack, child_idx, &mut used)?;
                continue;
            }
            self.charge_single_step()?;
            let frame = stack.pop().unwrap();
            let n = cst.nodes[frame.node_idx];
            let rule = cg.rule_name(RuleId(n.rule_id)).unwrap_or("");
            let alias_str =
                (n.alias_id != FLAT_ALIAS_NONE).then(|| cg.str_at(n.alias_id).unwrap_or(""));

            let text_pred = input.map_or(0, |ss| {
                predict_slice_alloc(ss, n.start as usize, n.end as usize)
            });
            let node_est = base_record_bytes
                .saturating_add(str_heap_cost(rule))
                .saturating_add(alias_str.map_or(0, |a| {
                    LABEL_WRAPPER_BYTES.saturating_add(str_heap_cost(a))
                }))
                .saturating_add(text_pred);
            charge_err(&mut used, node_est)?;

            let caps_slice = cst.caps(&n);
            let (caps_val, caps_all_val) = if caps_slice.is_empty() {
                (Data::empty_map_shared(), Data::empty_map_shared())
            } else {
                let mut caps: BTreeMap<Data, Data> = BTreeMap::new();
                let mut caps_all_vecs: BTreeMap<Data, Vec<Data>> = BTreeMap::new();
                for cap in caps_slice {
                    cap_work_units = cap_work_units.saturating_add(8);
                    if cap_work_units >= 64 {
                        self.charge_work_steps(cap_work_units)?;
                        cap_work_units = 0;
                    }
                    let k = cg.str_at(cap.name_id).unwrap_or("");
                    let s = cap.start as usize;
                    let e = cap.end as usize;
                    let val_pred = match input {
                        Some(ss) => predict_slice_alloc(ss, s, e),
                        None => TUPLE2_WRAPPER_BYTES,
                    };
                    let cap_est = str_heap_cost(k)
                        .saturating_mul(2)
                        .saturating_add(val_pred)
                        .saturating_add(96);
                    charge_err(&mut used, cap_est)?;
                    let encoded = match input {
                        Some(ss) => {
                            let (sliced, actual) = slice_shared_str_checked(ss, s, e);
                            if actual > val_pred {
                                charge_err(&mut used, actual - val_pred)?;
                            }
                            Data::String(sliced)
                        }
                        None => Data::tuple(vec![Data::Integer(s as i64), Data::Integer(e as i64)]),
                    };
                    let key_data = Data::string(k);
                    caps_all_vecs
                        .entry(key_data.clone())
                        .or_default()
                        .push(encoded.clone());
                    caps.insert(key_data, encoded);
                }
                let mut caps_all: BTreeMap<Data, Data> = BTreeMap::new();
                for (k, items) in caps_all_vecs {
                    caps_all.insert(k, Data::list(items));
                }
                (Data::map(caps), Data::map(caps_all))
            };

            let text_data = match input {
                Some(ss) => {
                    let (sliced, actual) =
                        slice_shared_str_checked(ss, n.start as usize, n.end as usize);
                    if actual > text_pred {
                        charge_err(&mut used, actual - text_pred)?;
                    }
                    Some(Data::String(sliced))
                }
                None => None,
            };

            let alias_val = match alias_str {
                Some(a) => Data::label("Some", Data::string(a)),
                None => Data::none_shared(),
            };
            let children_val = if frame.children.is_empty() {
                Data::empty_list_shared()
            } else {
                Data::list(frame.children)
            };

            let mut fields = Vec::with_capacity(field_count);
            fields.push((String::from("alias"), alias_val));
            fields.push((String::from("captures"), caps_val));
            fields.push((String::from("captures-all"), caps_all_val));
            fields.push((String::from("children"), children_val));
            fields.push((String::from("end"), Data::Integer(n.end as i64)));
            fields.push((String::from("rule"), Data::string(rule)));
            fields.push((String::from("start"), Data::Integer(n.start as i64)));
            let label = if let Some(text_val) = text_data {
                fields.push((String::from("text"), text_val));
                "Parse-Node"
            } else {
                "Span-Node"
            };
            let built = Data::label(label, Data::record_from_sorted_small(fields));
            if let Some(parent) = stack.last_mut() {
                parent.children.push(built);
            } else {
                return Ok((built, used));
            }
        }
        unreachable!("flat_cst_subtree_to_adt stack always starts with root")
    }

    #[allow(clippy::too_many_arguments)]
    fn build_action_ctx(
        &mut self,
        cg: &CompiledGrammar,
        cst: &FlatCst,
        input: &SharedString,
        node: &FlatCstNode,
        ua: &UserActionPlan,
        sub_vals: Vec<SubSlot>,
        max_out: usize,
        span: &Span,
    ) -> Result<(Data, usize), Trace> {
        let mut used = 0usize;
        let charge = |used: &mut usize, delta: usize| -> Result<(), Trace> {
            *used = used.saturating_add(delta);
            if *used > max_out {
                Err(resource_limit_err("__grammar-reduce-flat", max_out, span))
            } else {
                Ok(())
            }
        };

        let rule_name = cg.rule_name(RuleId(node.rule_id)).unwrap_or("");
        let ns = node.start as usize;
        let ne = node.end as usize;
        let text_pred = predict_slice_alloc(input, ns, ne);
        let base_ctx_bytes = ua
            .ctx_layout
            .len()
            .saturating_mul(core::mem::size_of::<Data>() + 24)
            .saturating_add(ua.ctx_key_bytes)
            .saturating_add(str_heap_cost(rule_name))
            .saturating_add(text_pred);
        charge(&mut used, base_ctx_bytes)?;
        let (text_ss, text_actual) = slice_shared_str_checked(input, ns, ne);
        if text_actual > text_pred {
            charge(&mut used, text_actual - text_pred)?;
        }

        // Build pre-sorted `captures` record matching `schema.captures` in a single
        // linear pass over `caps_slice` using pre-resolved `u32` capture IDs.
        let caps_slice = cst.caps(node);
        let captures_val = if ua.captures.is_empty() {
            Data::empty_record_shared()
        } else {
            let cap_count = ua.captures.len();
            charge(
                &mut used,
                cap_count
                    .saturating_mul(core::mem::size_of::<Data>() + 24)
                    .saturating_add(ua.cap_key_bytes),
            )?;
            let per_cap_work = if ua.cap_by_id.len() <= 8 {
                ua.cap_by_id.len().max(1)
            } else {
                (usize::BITS - ua.cap_by_id.len().leading_zeros()) as usize
            };
            self.charge_work_steps(
                caps_slice
                    .len()
                    .saturating_mul(per_cap_work)
                    .saturating_add(cap_count),
            )?;

            enum CapAcc {
                One(Option<(usize, usize)>),
                ZeroOrOne(Option<(usize, usize)>),
                Many(Vec<Data>),
            }

            let mut slots: Vec<CapAcc> = Vec::with_capacity(cap_count);
            for cap_spec in &ua.captures {
                slots.push(match cap_spec.card {
                    RuleCard::One => CapAcc::One(None),
                    RuleCard::ZeroOrOne => CapAcc::ZeroOrOne(None),
                    RuleCard::Many => CapAcc::Many(Vec::new()),
                });
            }

            for cap in caps_slice {
                let spec_idx = if ua.cap_by_id.len() <= 8 {
                    ua.cap_by_id
                        .iter()
                        .find(|&&(id, _)| id == cap.name_id)
                        .map(|&(_, idx)| idx)
                } else {
                    ua.cap_by_id
                        .binary_search_by_key(&cap.name_id, |&(id, _)| id)
                        .ok()
                        .map(|pos| ua.cap_by_id[pos].1)
                };
                if let Some(idx) = spec_idx {
                    let cs = cap.start as usize;
                    let ce = cap.end as usize;
                    match &mut slots[idx] {
                        CapAcc::One(last) | CapAcc::ZeroOrOne(last) => {
                            *last = Some((cs, ce));
                        }
                        CapAcc::Many(items) => {
                            let pred = predict_slice_alloc(input, cs, ce);
                            charge(&mut used, pred.saturating_add(core::mem::size_of::<Data>()))?;
                            let (sl, actual) = slice_shared_str_checked(input, cs, ce);
                            if actual > pred {
                                charge(&mut used, actual - pred)?;
                            }
                            items.push(Data::String(sl));
                        }
                    }
                }
            }

            let mut cap_fields = Vec::with_capacity(cap_count);
            for (cap_spec, slot) in ua.captures.iter().zip(slots) {
                let val = match slot {
                    CapAcc::One(last_span) => {
                        let (cs, ce) = last_span.unwrap_or((0, 0));
                        let pred = predict_slice_alloc(input, cs, ce);
                        charge(&mut used, pred)?;
                        let (sl, actual) = slice_shared_str_checked(input, cs, ce);
                        if actual > pred {
                            charge(&mut used, actual - pred)?;
                        }
                        Data::String(sl)
                    }
                    CapAcc::ZeroOrOne(Some((cs, ce))) => {
                        let pred = predict_slice_alloc(input, cs, ce);
                        charge(&mut used, pred.saturating_add(LABEL_WRAPPER_BYTES))?;
                        let (sl, actual) = slice_shared_str_checked(input, cs, ce);
                        if actual > pred {
                            charge(&mut used, actual - pred)?;
                        }
                        Data::label("Some", Data::String(sl))
                    }
                    CapAcc::ZeroOrOne(None) => Data::none_shared(),
                    CapAcc::Many(items) => {
                        if items.is_empty() {
                            Data::empty_list_shared()
                        } else {
                            Data::list(items)
                        }
                    }
                };
                cap_fields.push((cap_spec.name.clone(), val));
            }
            Data::record_from_sorted_small(cap_fields)
        };

        // Materialize `children :: List[Parse-Node]` strictly on demand when the
        // action body may inspect `ctx.children` or lets `ctx` escape.
        let children_val = if !ua.needs_children || node.child_count == 0 {
            Data::empty_list_shared()
        } else {
            let first_c = node.first_child as usize;
            let end_c = first_c
                .saturating_add(node.child_count as usize)
                .min(cst.nodes.len());
            let child_len = end_c.saturating_sub(first_c);
            charge(
                &mut used,
                child_len.saturating_mul(core::mem::size_of::<Data>()),
            )?;
            let mut built_kids = Vec::with_capacity(child_len);
            for cidx in first_c..end_c {
                let rem = max_out.saturating_sub(used);
                let (kid_adt, kid_bytes) = self.flat_cst_subtree_to_adt(
                    cg,
                    cst,
                    cidx,
                    Some(input),
                    rem,
                    "__grammar-reduce-flat",
                    span,
                )?;
                charge(&mut used, kid_bytes)?;
                built_kids.push(kid_adt);
            }
            Data::list(built_kids)
        };

        // Finalize subrule values (`One`, `ZeroOrOne`, `Many`).
        let mut final_subs: Vec<Data> = Vec::with_capacity(sub_vals.len());
        for slot in sub_vals {
            let val = match slot {
                SubSlot::One(Some(v)) => v,
                SubSlot::One(None) => Data::Unit,
                SubSlot::ZeroOrOne(Some(v)) => {
                    charge(&mut used, LABEL_WRAPPER_BYTES)?;
                    Data::label("Some", v)
                }
                SubSlot::ZeroOrOne(None) => Data::none_shared(),
                SubSlot::Many(items) => {
                    if items.is_empty() {
                        Data::empty_list_shared()
                    } else {
                        Data::list(items)
                    }
                }
            };
            final_subs.push(val);
        }

        self.charge_work_steps(ua.ctx_layout.len())?;
        let mut caps_opt = Some(captures_val);
        let mut kids_opt = Some(children_val);
        let mut text_opt = Some(Data::String(text_ss));
        let mut ctx_fields = Vec::with_capacity(ua.ctx_layout.len());
        for (field_name, src) in &ua.ctx_layout {
            let val = match *src {
                CtxFieldSource::Captures => caps_opt.take().unwrap_or(Data::Unit),
                CtxFieldSource::Children => kids_opt.take().unwrap_or_else(Data::empty_list_shared),
                CtxFieldSource::End => Data::Integer(node.end as i64),
                CtxFieldSource::Rule => Data::string(rule_name),
                CtxFieldSource::Start => Data::Integer(node.start as i64),
                CtxFieldSource::Text => text_opt.take().unwrap_or_else(|| Data::string("")),
                CtxFieldSource::Subrule(i) => core::mem::replace(&mut final_subs[i], Data::Unit),
            };
            ctx_fields.push((field_name.clone(), val));
        }
        Ok((Data::record_from_sorted_small(ctx_fields), used))
    }

    fn lookup_compiled_grammar_cache(
        &mut self,
        rec: &Arc<RecordData>,
    ) -> Option<Result<Arc<CompiledGrammar>, RegexRuntimeError>> {
        if let Some(ref host_cache) = self.host_grammar_cache {
            if let Some(hit) = lock_unpoisoned(host_cache).get(rec) {
                return Some(hit);
            }
        }
        let mut kept_bytes = 0usize;
        self.grammar_lr_cache.retain(|(w, _, bytes)| {
            let alive = w.strong_count() > 0;
            if alive {
                kept_bytes = kept_bytes.saturating_add(*bytes);
            }
            alive
        });
        self.grammar_lr_cache_bytes = kept_bytes;
        let idx = self
            .grammar_lr_cache
            .iter()
            .position(|(w, _, _)| w.as_ptr() == Arc::as_ptr(rec))?;
        let cached = self.grammar_lr_cache[idx].1.clone();
        if idx + 1 < self.grammar_lr_cache.len() {
            if let Some(entry) = self.grammar_lr_cache.remove(idx) {
                self.grammar_lr_cache.push_back(entry);
            }
        }
        Some(cached)
    }

    fn insert_compiled_grammar_cache(
        &mut self,
        rec: &Arc<RecordData>,
        compile_res: &Result<Arc<CompiledGrammar>, RegexRuntimeError>,
    ) {
        let entry_bytes = match compile_res {
            Ok(cg) => cg.compiled_bytes(),
            Err(RegexRuntimeError::LeftRecursion(cycle)) => cycle.iter().fold(
                core::mem::size_of::<RegexRuntimeError>().saturating_add(64),
                |acc, s| {
                    acc.saturating_add(s.len())
                        .saturating_add(core::mem::size_of::<String>())
                },
            ),
            Err(_) => return,
        };
        let rem_mem = self.remaining_memory_budget();
        if let Some(ref host_cache) = self.host_grammar_cache {
            // Security guard: sandboxed fibers with active memory budgets cannot
            // pollute or inflate the shared Host cache with oversized grammars
            // or DFA-stripped grammars compiled under a tight fiber budget.
            let dfa_budget_stripped = rem_mem.is_some()
                && matches!(compile_res, Ok(cg) if cg.has_dfa_budget_rejection());
            let allow_host = !dfa_budget_stripped
                && match rem_mem {
                    Some(rem) => {
                        entry_bytes <= rem / 2 && entry_bytes <= HOST_GRAMMAR_CACHE_MAX_BYTES / 4
                    }
                    None => entry_bytes <= HOST_GRAMMAR_CACHE_MAX_BYTES,
                };
            if allow_host {
                lock_unpoisoned(host_cache).insert(rec, compile_res.clone(), entry_bytes);
                return;
            }
        }
        let cache_cap = rem_mem.map_or(8 * 1024 * 1024, |rem| rem / 2);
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
                Arc::downgrade(rec),
                compile_res.clone(),
                entry_bytes,
            ));
            self.grammar_lr_cache_bytes =
                self.grammar_lr_cache_bytes.saturating_add(entry_bytes);
        }
    }

    /// Resolves a grammar record via the shared `Host` weak-keyed cache (or
    /// fiber-local fallback cache), compiling and inserting on miss.
    #[allow(clippy::too_many_arguments)]
    fn compile_or_lookup_grammar(
        &mut self,
        g_data: Data,
        start_rule: &str,
        text_len: usize,
        opts: GrammarOptions,
        budget: &mut usize,
        op: &str,
        type_err: &dyn Fn(&str) -> Trace,
    ) -> Result<Result<(Arc<CompiledGrammar>, GrammarOptions), ParseError>, Trace> {
        let Data::Record(rec) = g_data else {
            return Err(type_err(&format!(
                "`{}` expects a grammar Record of Regex rules, found '{}'",
                op,
                g_data.format_preview(256)
            )));
        };

        if let Some(cached) = self.lookup_compiled_grammar_cache(&rec) {
            if text_len > opts.max_bytes {
                return Ok(Err(input_too_large_error(
                    start_rule,
                    text_len,
                    opts.max_bytes,
                )));
            }
            return match cached {
                Ok(cg) => Ok(Ok((cg, opts))),
                Err(lr_err) => Ok(Err(compile_err_to_parse_error(&lr_err, start_rule))),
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

        if text_len > opts.max_bytes {
            return Ok(Err(input_too_large_error(
                start_rule,
                text_len,
                opts.max_bytes,
            )));
        }

        let initial_outer = *budget;
        let clamped_budget = initial_outer.min(opts.max_steps);
        let mut eff_budget = clamped_budget;
        let compile_res =
            CompiledGrammar::compile_budgeted_bounded(map, &mut eff_budget, opts.max_alloc_bytes)
                .map(Arc::new);
        let consumed = clamped_budget.saturating_sub(eff_budget);
        *budget = initial_outer.saturating_sub(consumed);

        self.insert_compiled_grammar_cache(&rec, &compile_res);

        let cg = match compile_res {
            Ok(cg) => cg,
            Err(err) => {
                return Ok(Err(compile_err_to_parse_error(&err, start_rule)));
            }
        };

        let rem_opts = GrammarOptions {
            max_steps: opts.max_steps.saturating_sub(consumed),
            ..opts
        };
        Ok(Ok((cg, rem_opts)))
    }

    /// Parses `text` directly into an arena-allocated [`FlatCst`] using the
    /// cached [`CompiledGrammar`] without materializing intermediate `SpanNode`s.
    #[allow(clippy::too_many_arguments)]
    fn parse_grammar_flat_cached(
        &mut self,
        g_data: Data,
        start_rule: &str,
        text: &str,
        opts: GrammarOptions,
        budget: &mut usize,
        op: &str,
        type_err: &dyn Fn(&str) -> Trace,
    ) -> Result<Result<(Arc<CompiledGrammar>, FlatCst), ParseError>, Trace> {
        let (cg, rem_opts) = match self.compile_or_lookup_grammar(
            g_data,
            start_rule,
            text.len(),
            opts,
            budget,
            op,
            type_err,
        )? {
            Ok(pair) => pair,
            Err(err) => return Ok(Err(err)),
        };
        match cg.parse_flat_cst(start_rule, text, rem_opts, budget) {
            Ok(Ok(flat)) => Ok(Ok((cg, flat))),
            Ok(Err(parse_err)) => Ok(Err(parse_err)),
            Err(rt_err) => Ok(Err(runtime_err_to_parse_error(
                &rt_err,
                start_rule,
                text.len(),
            ))),
        }
    }

    /// Parses `text` with tracing enabled for `grammar-trace` using the shared
    /// cached [`CompiledGrammar`].
    #[allow(clippy::too_many_arguments)]
    fn parse_grammar_traced_cached(
        &mut self,
        g_data: Data,
        start_rule: &str,
        text: &str,
        opts: GrammarOptions,
        budget: &mut usize,
        op: &str,
        type_err: &dyn Fn(&str) -> Trace,
    ) -> Result<(Result<SpanNode, ParseError>, Vec<TraceEvent>), Trace> {
        let (cg, rem_opts) = match self.compile_or_lookup_grammar(
            g_data,
            start_rule,
            text.len(),
            opts,
            budget,
            op,
            type_err,
        )? {
            Ok(pair) => pair,
            Err(err) => return Ok((Err(err), Vec::new())),
        };
        let (res, trace) = cg.parse_spans_traced(start_rule, text, rem_opts, budget, true);
        Ok((res.map_err(|b| *b), trace))
    }

    /// Unified dispatch entry point for `Builtin::GrammarReduceFlat` (`with_opts = false`)
    /// and `Builtin::GrammarReduceFlatOpts` (`with_opts = true`) so `exec_call_n`
    /// avoids duplicating stack slots across both branches in debug builds.
    #[inline(never)]
    pub(in super::super) fn start_grammar_reduce_flat_dispatch(
        &mut self,
        with_opts: bool,
        args: Vec<Data>,
        base_frame: usize,
        over_apply: Option<(u8, Option<usize>)>,
        span: &Span,
    ) -> Result<GrammarReduceStep, Trace> {
        if with_opts {
            self.start_grammar_reduce_flat_opts(args, base_frame, over_apply, span)
        } else {
            self.start_grammar_reduce_flat(args, base_frame, over_apply, span)
        }
    }

    /// Entry point for compiler-internal `Builtin::GrammarReduceFlat`: validates
    /// all 5 arguments fail-closed, parses directly into `Arc<FlatCst>`, compiles
    /// the dense per-rule action plan, and drives iterative post-order reduction.
    #[inline(never)]
    fn start_grammar_reduce_flat(
        &mut self,
        args: Vec<Data>,
        base_frame: usize,
        over_apply: Option<(u8, Option<usize>)>,
        span: &Span,
    ) -> Result<GrammarReduceStep, Trace> {
        let op = Builtin::GrammarReduceFlat.name();
        let Ok([g_data, start_data, reducers_data, plan_data, input_data]) =
            <[Data; 5]>::try_from(args)
        else {
            return Err(type_err(
                span,
                &format!("`{}` expects exactly 5 arguments", op),
            ));
        };
        self.start_grammar_reduce_flat_inner(
            op,
            GrammarOptions::default(),
            false,
            g_data,
            start_data,
            reducers_data,
            plan_data,
            input_data,
            base_frame,
            over_apply,
            span,
        )
    }

    /// Entry point for compiler-internal `Builtin::GrammarReduceFlatOpts`: validates
    /// `Grammar-Opts` plus all 5 reduction arguments fail-closed, parses directly into
    /// `Arc<FlatCst>` under caller-specified `max-depth` / `max-steps` / `max-bytes`,
    /// and drives iterative post-order reduction.
    #[inline(never)]
    fn start_grammar_reduce_flat_opts(
        &mut self,
        args: Vec<Data>,
        base_frame: usize,
        over_apply: Option<(u8, Option<usize>)>,
        span: &Span,
    ) -> Result<GrammarReduceStep, Trace> {
        let op = Builtin::GrammarReduceFlatOpts.name();
        let Ok([opts_data, g_data, start_data, reducers_data, plan_data, input_data]) =
            <[Data; 6]>::try_from(args)
        else {
            return Err(type_err(
                span,
                &format!("`{}` expects exactly 6 arguments", op),
            ));
        };
        let opts = extract_grammar_opts(opts_data, op, &|msg| type_err(span, msg))?;
        self.start_grammar_reduce_flat_inner(
            op,
            opts,
            true,
            g_data,
            start_data,
            reducers_data,
            plan_data,
            input_data,
            base_frame,
            over_apply,
            span,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn start_grammar_reduce_flat_inner(
        &mut self,
        op: &'static str,
        mut opts: GrammarOptions,
        has_opts: bool,
        g_data: Data,
        start_data: Data,
        reducers_data: Data,
        plan_data: Data,
        input_data: Data,
        base_frame: usize,
        over_apply: Option<(u8, Option<usize>)>,
        span: &Span,
    ) -> Result<GrammarReduceStep, Trace> {
        let start_rule_ref = expect_str_ref(span, &start_data, op)?;
        self.charge_bytes(start_rule_ref.len())?;
        let start_rule = start_rule_ref.to_string();
        let Data::Record(reducers_rec) = reducers_data else {
            return Err(type_err(
                span,
                &format!(
                    "`{}` expects a reducers Record, found '{}'",
                    op,
                    reducers_data.format_preview(256)
                ),
            ));
        };
        let Data::List(plan_list) = plan_data else {
            return Err(type_err(
                span,
                &format!(
                    "`{}` expects a schema plan List, found '{}'",
                    op,
                    plan_data.format_preview(256)
                ),
            ));
        };
        let Data::String(input_ss) = input_data else {
            return Err(type_err(
                span,
                &format!(
                    "`{}` expects a String input, found '{}'",
                    op,
                    input_data.format_preview(256)
                ),
            ));
        };

        // Pre-validate schema plan structure fail-closed before compiling or parsing
        // so malformed untrusted `.kkb` bytecode is always rejected cleanly,
        // pre-billing every container and cloned string byte before allocating.
        struct RawPlanEntry {
            rname: String,
            kind: i64,
            needs_children: bool,
            proto_variants: Vec<String>,
            captures: Vec<(String, RuleCard)>,
            subrules: Vec<(String, String, RuleCard)>,
        }

        let plan_slice = plan_list.as_slice();
        let mut work_units: usize = 0;
        let charge_acc_work =
            |fiber: &mut Fiber, units: &mut usize, add: usize| -> Result<(), Trace> {
                *units = units.saturating_add(add);
                if *units >= 64 {
                    let batch = *units & !63usize;
                    fiber.charge_work_steps(batch)?;
                    *units &= 63usize;
                }
                Ok(())
            };

        charge_acc_work(self, &mut work_units, plan_slice.len().saturating_add(1))?;
        self.charge_bytes(
            plan_slice.len().saturating_mul(
                core::mem::size_of::<RawPlanEntry>()
                    .saturating_add(core::mem::size_of::<&str>().saturating_mul(2)),
            ),
        )?;

        let mut seen_rules: HashSet<&str> = HashSet::new();
        let mut raw_entries: Vec<RawPlanEntry> = Vec::with_capacity(plan_slice.len().min(1024));
        for entry_data in plan_slice {
            let Data::Tuple(elems) = entry_data else {
                return Err(type_err(
                    span,
                    &format!("`{}` schema plan entry must be a 6-tuple", op),
                ));
            };
            if elems.len() != 6 {
                return Err(type_err(
                    span,
                    &format!(
                        "`{}` schema plan entry expects 6 elements, found {}",
                        op,
                        elems.len()
                    ),
                ));
            }
            let rname_ref = expect_str_ref(span, &elems[0], op)?;
            charge_acc_work(self, &mut work_units, rname_ref.len().saturating_add(1))?;
            if !seen_rules.insert(rname_ref) {
                return Err(type_err(
                    span,
                    &format!("`{}` duplicate rule `{}` in schema plan", op, rname_ref),
                ));
            }
            self.charge_bytes(rname_ref.len())?;
            let rname = rname_ref.to_string();
            let Data::Integer(kind) = elems[1] else {
                return Err(type_err(
                    span,
                    &format!("`{}` schema plan kind must be Int", op),
                ));
            };
            if !matches!(kind, 0..=2) {
                return Err(type_err(
                    span,
                    &format!("`{}` invalid schema plan kind {}", op, kind),
                ));
            }
            let Data::Boolean(needs_children) = elems[2] else {
                return Err(type_err(
                    span,
                    &format!("`{}` schema plan needs_children must be Bool", op),
                ));
            };
            let Data::List(pv_list) = &elems[3] else {
                return Err(type_err(
                    span,
                    &format!("`{}` schema plan proto_variants must be List[String]", op),
                ));
            };
            charge_acc_work(self, &mut work_units, pv_list.len().saturating_add(1))?;
            let mut seen_pvs: HashSet<&str> = HashSet::new();
            let mut proto_variants: Vec<String> = Vec::new();
            for pv in pv_list.iter() {
                let pv_ref = expect_str_ref(span, pv, op)?;
                charge_acc_work(self, &mut work_units, pv_ref.len().saturating_add(1))?;
                if !seen_pvs.contains(pv_ref) {
                    self.charge_bytes(
                        core::mem::size_of::<&str>()
                            .saturating_mul(2)
                            .saturating_add(core::mem::size_of::<String>())
                            .saturating_add(pv_ref.len()),
                    )?;
                    charge_acc_work(self, &mut work_units, pv_ref.len())?;
                    seen_pvs.insert(pv_ref);
                    proto_variants.push(pv_ref.to_string());
                }
            }

            let Data::List(cap_list) = &elems[4] else {
                return Err(type_err(
                    span,
                    &format!("`{}` schema plan captures must be List[(String, Int)]", op),
                ));
            };
            charge_acc_work(self, &mut work_units, cap_list.len().saturating_add(1))?;
            self.charge_bytes(cap_list.len().saturating_mul(
                core::mem::size_of::<(String, RuleCard)>()
                    .saturating_add(core::mem::size_of::<&str>().saturating_mul(2)),
            ))?;
            let mut seen_caps: HashSet<&str> = HashSet::new();
            let mut captures = Vec::with_capacity(cap_list.len());
            for cd in cap_list.iter() {
                let Data::Tuple(ce) = cd else {
                    return Err(type_err(
                        span,
                        &format!("`{}` schema plan capture entry must be a 2-tuple", op),
                    ));
                };
                if ce.len() != 2 {
                    return Err(type_err(
                        span,
                        &format!("`{}` schema plan capture entry must be a 2-tuple", op),
                    ));
                }
                let cname_ref = expect_str_ref(span, &ce[0], op)?;
                charge_acc_work(self, &mut work_units, cname_ref.len().saturating_add(1))?;
                let Data::Integer(ccode) = ce[1] else {
                    return Err(type_err(
                        span,
                        &format!("`{}` schema plan capture cardinality must be Int", op),
                    ));
                };
                let card = decode_rule_card(ccode, op, span)?;
                if !seen_caps.insert(cname_ref) {
                    return Err(type_err(
                        span,
                        &format!(
                            "`{}` duplicate capture `{}` in rule `{}` schema plan",
                            op, cname_ref, rname
                        ),
                    ));
                }
                self.charge_bytes(cname_ref.len())?;
                captures.push((cname_ref.to_string(), card));
            }
            if captures.len() > 1 {
                let log_k = (usize::BITS - captures.len().leading_zeros()) as usize;
                charge_acc_work(
                    self,
                    &mut work_units,
                    captures.len().saturating_mul(log_k),
                )?;
                captures.sort_by(|a, b| a.0.cmp(&b.0));
            }

            let Data::List(sub_list) = &elems[5] else {
                return Err(type_err(
                    span,
                    &format!(
                        "`{}` schema plan subrules must be List[(String, String, Int)]",
                        op
                    ),
                ));
            };
            charge_acc_work(self, &mut work_units, sub_list.len().saturating_add(1))?;
            self.charge_bytes(sub_list.len().saturating_mul(
                core::mem::size_of::<(String, String, RuleCard)>()
                    .saturating_add(core::mem::size_of::<&str>().saturating_mul(2)),
            ))?;
            let mut seen_subs: HashSet<&str> = HashSet::new();
            let mut subrules = Vec::with_capacity(sub_list.len());
            for sd in sub_list.iter() {
                let Data::Tuple(se) = sd else {
                    return Err(type_err(
                        span,
                        &format!("`{}` schema plan subrule entry must be a 3-tuple", op),
                    ));
                };
                if se.len() != 3 {
                    return Err(type_err(
                        span,
                        &format!("`{}` schema plan subrule entry must be a 3-tuple", op),
                    ));
                }
                let fname_ref = expect_str_ref(span, &se[0], op)?;
                let target_ref = expect_str_ref(span, &se[1], op)?;
                charge_acc_work(
                    self,
                    &mut work_units,
                    fname_ref
                        .len()
                        .saturating_add(target_ref.len())
                        .saturating_add(1),
                )?;
                let Data::Integer(scode) = se[2] else {
                    return Err(type_err(
                        span,
                        &format!("`{}` schema plan subrule cardinality must be Int", op),
                    ));
                };
                let card = decode_rule_card(scode, op, span)?;
                if RESERVED_CTX_FIELDS.contains(&fname_ref) {
                    return Err(type_err(
                        span,
                        &format!(
                            "`{}` schema plan subrule `{}` collides with reserved ctx field",
                            op, fname_ref
                        ),
                    ));
                }
                if !seen_subs.insert(fname_ref) {
                    return Err(type_err(
                        span,
                        &format!(
                            "`{}` duplicate subrule field `{}` in rule `{}` schema plan",
                            op, fname_ref, rname
                        ),
                    ));
                }
                self.charge_bytes(fname_ref.len().saturating_add(target_ref.len()))?;
                subrules.push((fname_ref.to_string(), target_ref.to_string(), card));
            }
            if subrules.len() > 1 {
                let log_k = (usize::BITS - subrules.len().leading_zeros()) as usize;
                charge_acc_work(
                    self,
                    &mut work_units,
                    subrules.len().saturating_mul(log_k),
                )?;
                subrules.sort_by(|a, b| a.0.cmp(&b.0));
            }

            raw_entries.push(RawPlanEntry {
                rname,
                kind,
                needs_children,
                proto_variants,
                captures,
                subrules,
            });
        }
        drop(seen_rules);

        // Parse directly into compact `FlatCst` via the shared weak-keyed Host cache.
        let step_cap = if has_opts {
            opts.max_steps = opts.max_steps.min(MAX_GRAMMAR_OPT_STEPS);
            opts.max_steps
        } else {
            5_000_000
        };
        let (outer_cap, init_budget) = self.take_op_step_budget(step_cap);
        let mut budget = init_budget;
        let max_out = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
        opts.max_alloc_bytes = max_out;
        let parse_res = self.parse_grammar_flat_cached(
            g_data,
            &start_rule,
            input_ss.as_str(),
            opts,
            &mut budget,
            op,
            &|msg| type_err(span, msg),
        )?;
        self.commit_op_step_budget(init_budget, budget);

        let (cg, flat_cst) = match parse_res {
            Ok(pair) => pair,
            Err(err) => {
                if err.kind == ParseErrorKind::StepBudget && outer_cap && budget == 0 {
                    return Err(Trace::error(
                        "Budget",
                        &format!(
                            "`{}` exceeded Fiber step budget (possible pathological backtracking)",
                            op
                        ),
                        vec![span.clone()],
                    ));
                }
                if err.kind == ParseErrorKind::OutputLimit {
                    return Err(resource_limit_err(op, max_out, span));
                }
                if work_units > 0 {
                    self.charge_work_steps(64)?;
                }
                let (err_data, err_bytes) = parse_error_to_data_with_bytes(err);
                self.charge_bytes(err_bytes.saturating_add(LABEL_WRAPPER_BYTES))?;
                return Ok(GrammarReduceStep::Finished(Data::label("Err", err_data)));
            }
        };

        // Pre-charge the compact `FlatCst` arena, dense per-rule plan table, and
        // `GrammarReduceState` allocation before constructing them.
        let arena_bytes = flat_cst
            .nodes
            .len()
            .saturating_mul(core::mem::size_of::<FlatCstNode>())
            .saturating_add(
                flat_cst
                    .caps
                    .len()
                    .saturating_mul(core::mem::size_of::<FlatCap>()),
            )
            .saturating_add(
                cg.rule_count()
                    .saturating_mul(core::mem::size_of::<CompiledRulePlan>()),
            )
            .saturating_add(core::mem::size_of::<GrammarReduceState>());
        self.charge_bytes(arena_bytes)?;

        // Static key bytes for the 6 base ctx fields:
        // "captures"(8) + "children"(8) + "end"(3) + "rule"(4) + "start"(5) + "text"(4) = 32 bytes.
        const BASE_CTX_KEY_BYTES: usize = 32;

        charge_acc_work(self, &mut work_units, cg.rule_count().saturating_add(1))?;
        let mut rule_plans: Vec<CompiledRulePlan> =
            (0..cg.rule_count()).map(|_| CompiledRulePlan::DefaultText).collect();
        let mut reducers: Vec<Data> = Vec::new();
        let rule_count = cg.rule_count().max(1);
        let log2_rules = (usize::BITS - rule_count.leading_zeros()) as usize;
        let str_count = cg.string_count().max(1);
        let log2_strings = (usize::BITS - str_count.leading_zeros()) as usize;
        for raw in raw_entries {
            charge_acc_work(
                self,
                &mut work_units,
                log2_rules.saturating_add(raw.rname.len()).saturating_add(1),
            )?;
            let Some(rid) = cg.rule_id(&raw.rname) else {
                continue;
            };
            match raw.kind {
                0 => {
                    rule_plans[rid.0 as usize] = CompiledRulePlan::DefaultText;
                }
                1 => {
                    self.charge_bytes(
                        raw.proto_variants
                            .len()
                            .saturating_mul(core::mem::size_of::<RuleId>()),
                    )?;
                    let mut allowed_variants = Vec::with_capacity(raw.proto_variants.len());
                    for v in &raw.proto_variants {
                        charge_acc_work(
                            self,
                            &mut work_units,
                            log2_rules.saturating_add(v.len()).saturating_add(1),
                        )?;
                        if let Some(vid) = cg.rule_id(v) {
                            allowed_variants.push(vid);
                        }
                    }
                    rule_plans[rid.0 as usize] = CompiledRulePlan::ProtoAuto { allowed_variants };
                }
                2 => {
                    charge_acc_work(self, &mut work_units, raw.rname.len().saturating_add(1))?;
                    // Rules unreachable from `start_rule` may omit their closure
                    // from a reachability-filtered `reducers_rec`; mark them as
                    // `MissingReducer` so any reached rule without a closure
                    // fails closed with a Type error.
                    let Some(reducer_val) = reducers_rec.get(&raw.rname) else {
                        rule_plans[rid.0 as usize] = CompiledRulePlan::MissingReducer(raw.rname);
                        continue;
                    };

                    let cap_count = raw.captures.len();
                    let sub_count = raw.subrules.len();
                    let ctx_len = 6usize.saturating_add(sub_count);
                    let plan_alloc_bytes = core::mem::size_of::<Data>()
                        .saturating_add(cap_count.saturating_mul(
                            core::mem::size_of::<CompiledCapSpec>()
                                .saturating_add(core::mem::size_of::<(u32, usize)>()),
                        ))
                        .saturating_add(
                            ctx_len.saturating_mul(core::mem::size_of::<(String, CtxFieldSource)>()),
                        )
                        .saturating_add(BASE_CTX_KEY_BYTES)
                        .saturating_add(
                            sub_count.saturating_mul(core::mem::size_of::<CompiledSubSpec>()),
                        );
                    self.charge_bytes(plan_alloc_bytes)?;

                    let reducer_idx = reducers.len();
                    reducers.push(reducer_val.clone());

                    let mut cap_key_bytes = 0usize;
                    let mut cap_by_id: Vec<(u32, usize)> = Vec::with_capacity(cap_count);
                    let mut captures: Vec<CompiledCapSpec> = Vec::with_capacity(cap_count);
                    for (cap_idx, (name, card)) in raw.captures.into_iter().enumerate() {
                        charge_acc_work(
                            self,
                            &mut work_units,
                            log2_strings.saturating_add(name.len()).saturating_add(1),
                        )?;
                        cap_key_bytes = cap_key_bytes.saturating_add(name.len());
                        let name_id = cg.str_id(&name);
                        if let Some(id) = name_id {
                            cap_by_id.push((id, cap_idx));
                        }
                        captures.push(CompiledCapSpec {
                            name,
                            name_id,
                            card,
                        });
                    }
                    if cap_by_id.len() > 8 {
                        let log_k = (usize::BITS - cap_by_id.len().leading_zeros()) as usize;
                        charge_acc_work(
                            self,
                            &mut work_units,
                            cap_by_id.len().saturating_mul(log_k),
                        )?;
                        cap_by_id.sort_by_key(|&(id, _)| id);
                    }

                    let mut ctx_key_bytes = BASE_CTX_KEY_BYTES;
                    let mut ctx_layout: Vec<(String, CtxFieldSource)> =
                        Vec::with_capacity(ctx_len);
                    ctx_layout.push((String::from("captures"), CtxFieldSource::Captures));
                    ctx_layout.push((String::from("children"), CtxFieldSource::Children));
                    ctx_layout.push((String::from("end"), CtxFieldSource::End));
                    ctx_layout.push((String::from("rule"), CtxFieldSource::Rule));
                    ctx_layout.push((String::from("start"), CtxFieldSource::Start));
                    ctx_layout.push((String::from("text"), CtxFieldSource::Text));

                    let mut subrules: Vec<CompiledSubSpec> = Vec::with_capacity(sub_count);
                    for (sub_idx, (fname, target_rule, card)) in raw.subrules.into_iter().enumerate()
                    {
                        charge_acc_work(
                            self,
                            &mut work_units,
                            log2_rules
                                .saturating_add(target_rule.len())
                                .saturating_add(1),
                        )?;
                        let mut target_rule_id = cg.rule_id(&target_rule);
                        let alias_id = if fname != target_rule {
                            charge_acc_work(
                                self,
                                &mut work_units,
                                log2_strings.saturating_add(fname.len()).saturating_add(1),
                            )?;
                            match cg.str_id(&fname) {
                                Some(id) => Some(id),
                                None => {
                                    // Alias string is absent from the compiled grammar's
                                    // string pool, so no CST child can satisfy this spec.
                                    target_rule_id = None;
                                    None
                                }
                            }
                        } else {
                            None
                        };
                        ctx_key_bytes = ctx_key_bytes.saturating_add(fname.len());
                        ctx_layout.push((fname, CtxFieldSource::Subrule(sub_idx)));
                        subrules.push(CompiledSubSpec {
                            target_rule_name: target_rule,
                            target_rule_id,
                            alias_id,
                            card,
                        });
                    }
                    if ctx_layout.len() > 1 {
                        let log_k = (usize::BITS - ctx_layout.len().leading_zeros()) as usize;
                        charge_acc_work(
                            self,
                            &mut work_units,
                            ctx_layout.len().saturating_mul(log_k),
                        )?;
                        ctx_layout.sort_by(|a, b| a.0.cmp(&b.0));
                    }

                    rule_plans[rid.0 as usize] = CompiledRulePlan::UserAction(UserActionPlan {
                        reducer_idx,
                        needs_children: raw.needs_children,
                        captures,
                        cap_by_id,
                        cap_key_bytes,
                        subrules,
                        ctx_layout,
                        ctx_key_bytes,
                    });
                }
                _ => unreachable!(),
            }
        }
        if work_units > 0 {
            self.charge_work_steps(64)?;
        }

        let root_idx = flat_cst.root as usize;
        let state = Box::new(GrammarReduceState {
            op,
            cg,
            cst: Arc::new(flat_cst),
            input: input_ss,
            start_rule,
            rule_plans,
            reducers,
            frames: Vec::new(),
            pending_node: Some(root_idx),
            span: span.clone(),
        });
        self.drive_grammar_reduce(base_frame, state, None, over_apply)
    }

    fn finish_cst_mismatch(
        &mut self,
        rule_name: &str,
        offset: usize,
        input: &str,
        message: &str,
    ) -> Result<GrammarReduceStep, Trace> {
        let safe_off = offset.min(input.len());
        self.charge_work_steps(safe_off / 64)?;
        let (err_data, err_bytes) = make_cst_mismatch_data(rule_name, safe_off, input, message);
        self.charge_bytes(err_bytes.saturating_add(LABEL_WRAPPER_BYTES))?;
        Ok(GrammarReduceStep::Finished(Data::label("Err", err_data)))
    }

    /// Resumes the top `PromptKind::GrammarReduce` prompt anchored at the current
    /// frame after a reducer closure returns (or a yielded effect resumes) `val`.
    pub(in super::super) fn resume_grammar_reduce(
        &mut self,
        val: Data,
    ) -> Result<GrammarReduceStep, Trace> {
        let prompt = self.prompts.pop().unwrap();
        let base_frame = prompt.base_frame;
        let PromptKind::GrammarReduce(state) = prompt.kind else {
            unreachable!("resume_grammar_reduce called without GrammarReduce prompt")
        };
        self.drive_grammar_reduce(base_frame, state, Some(val), None)
    }

    fn drive_grammar_reduce(
        &mut self,
        base_frame: usize,
        mut state: Box<GrammarReduceState>,
        mut completed_val: Option<Data>,
        mut over_apply: Option<(u8, Option<usize>)>,
    ) -> Result<GrammarReduceStep, Trace> {
        loop {
            // 1. Deliver a completed child/leaf value into the parent frame or finish root.
            if let Some(val) = completed_val.take() {
                let Some(parent) = state.frames.last_mut() else {
                    self.charge_bytes(LABEL_WRAPPER_BYTES)?;
                    return Ok(GrammarReduceStep::Finished(Data::label("Ok", val)));
                };
                let (sub_slot_idx, _) = parent.queued_children[parent.next_queued - 1];
                match &mut parent.sub_vals[sub_slot_idx] {
                    SubSlot::One(slot) => *slot = Some(val),
                    SubSlot::ZeroOrOne(slot) => *slot = Some(val),
                    SubSlot::Many(vec) => {
                        self.charge_bytes(core::mem::size_of::<Data>())?;
                        vec.push(val);
                    }
                }
            }

            // 2. Enter pending CST node (iterative, tail-looping over `ProtoAuto`).
            if let Some(mut node_idx) = state.pending_node.take() {
                self.charge_single_step()?;
                let mut proto_hops = 0usize;
                loop {
                    let Some(node) = state.cst.nodes.get(node_idx).copied() else {
                        return self.finish_cst_mismatch(
                            &state.start_rule,
                            0,
                            state.input.as_str(),
                            "Invalid CST node index during flat reduction",
                        );
                    };
                    let rid = node.rule_id as usize;
                    let plan = state
                        .rule_plans
                        .get(rid)
                        .unwrap_or(&CompiledRulePlan::DefaultText);
                    match plan {
                        CompiledRulePlan::DefaultText => {
                            let ns = node.start as usize;
                            let ne = node.end as usize;
                            let pred = predict_slice_alloc(&state.input, ns, ne);
                            self.charge_bytes(pred)?;
                            let (text_val, alloc_bytes) =
                                slice_shared_str_checked(&state.input, ns, ne);
                            if alloc_bytes > pred {
                                self.charge_bytes(alloc_bytes - pred)?;
                            }
                            completed_val = Some(Data::String(text_val));
                            break;
                        }
                        CompiledRulePlan::ProtoAuto { allowed_variants } => {
                            proto_hops += 1;
                            if proto_hops > state.cst.nodes.len().max(1) {
                                let rname = state
                                    .cg
                                    .rule_name(RuleId(node.rule_id))
                                    .unwrap_or(&state.start_rule);
                                return self.finish_cst_mismatch(
                                    rname,
                                    node.start as usize,
                                    state.input.as_str(),
                                    &format!("Proto rule `{}` cyclic dispatch", rname),
                                );
                            }
                            if node.child_count == 0 {
                                let rname = state
                                    .cg
                                    .rule_name(RuleId(node.rule_id))
                                    .unwrap_or(&state.start_rule);
                                return self.finish_cst_mismatch(
                                    rname,
                                    node.start as usize,
                                    state.input.as_str(),
                                    &format!("Proto rule `{}` matched without variant child", rname),
                                );
                            }
                            let child_idx = node.first_child as usize;
                            let Some(child_node) = state.cst.nodes.get(child_idx) else {
                                let rname = state
                                    .cg
                                    .rule_name(RuleId(node.rule_id))
                                    .unwrap_or(&state.start_rule);
                                return self.finish_cst_mismatch(
                                    rname,
                                    node.start as usize,
                                    state.input.as_str(),
                                    &format!("Proto rule `{}` matched without variant child", rname),
                                );
                            };
                            self.charge_work_steps(allowed_variants.len())?;
                            if !allowed_variants.contains(&RuleId(child_node.rule_id)) {
                                let rname = state
                                    .cg
                                    .rule_name(RuleId(node.rule_id))
                                    .unwrap_or(&state.start_rule);
                                return self.finish_cst_mismatch(
                                    rname,
                                    node.start as usize,
                                    state.input.as_str(),
                                    &format!(
                                        "No matching `:sym` variant for proto rule `{}`",
                                        rname
                                    ),
                                );
                            }
                            self.charge_single_step()?;
                            node_idx = child_idx;
                            continue;
                        }
                        CompiledRulePlan::MissingReducer(rname) => {
                            return Err(type_err(
                                &state.span,
                                &format!(
                                    "`{}` missing reducer closure for rule `{}`",
                                    state.op, rname
                                ),
                            ));
                        }
                        CompiledRulePlan::UserAction(ua) => {
                            // Verify all `RuleCard::One` captures first (exact error parity)
                            // using pre-resolved `u32` capture IDs with bounded step metering.
                            let caps_slice = state.cst.caps(&node);
                            let mut scan_units = 0usize;
                            for cap_spec in &ua.captures {
                                scan_units = scan_units.saturating_add(1);
                                if scan_units >= 64 {
                                    self.charge_work_steps(scan_units)?;
                                    scan_units = 0;
                                }
                                if cap_spec.card == RuleCard::One {
                                    let mut found = false;
                                    if let Some(want_id) = cap_spec.name_id {
                                        for c in caps_slice {
                                            scan_units = scan_units.saturating_add(1);
                                            if scan_units >= 64 {
                                                self.charge_work_steps(scan_units)?;
                                                scan_units = 0;
                                            }
                                            if c.name_id == want_id {
                                                found = true;
                                                break;
                                            }
                                        }
                                    }
                                    if !found {
                                        let rname = state
                                            .cg
                                            .rule_name(RuleId(node.rule_id))
                                            .unwrap_or(&state.start_rule);
                                        return self.finish_cst_mismatch(
                                            rname,
                                            node.start as usize,
                                            state.input.as_str(),
                                            &format!(
                                                "Missing expected capture `{}` in CST",
                                                cap_spec.name
                                            ),
                                        );
                                    }
                                }
                            }

                            let first_c = node.first_child as usize;
                            let end_c = first_c
                                .saturating_add(node.child_count as usize)
                                .min(state.cst.nodes.len());
                            let base_frame_bytes = core::mem::size_of::<ReduceFrame>()
                                .saturating_add(
                                    ua.subrules
                                        .len()
                                        .saturating_mul(core::mem::size_of::<SubSlot>()),
                                );
                            self.charge_bytes(base_frame_bytes)?;
                            let mut queued_children: Vec<(usize, usize)> = Vec::new();
                            let mut sub_vals: Vec<SubSlot> = Vec::with_capacity(ua.subrules.len());
                            for (sub_idx, sub_spec) in ua.subrules.iter().enumerate() {
                                scan_units = scan_units.saturating_add(1);
                                if scan_units >= 64 {
                                    self.charge_work_steps(scan_units)?;
                                    scan_units = 0;
                                }
                                match sub_spec.card {
                                    RuleCard::One => {
                                        let mut found = None;
                                        for cidx in first_c..end_c {
                                            scan_units = scan_units.saturating_add(1);
                                            if scan_units >= 64 {
                                                self.charge_work_steps(scan_units)?;
                                                scan_units = 0;
                                            }
                                            if child_matches_spec(
                                                &state.cst.nodes[cidx],
                                                sub_spec,
                                            ) {
                                                found = Some(cidx);
                                                break;
                                            }
                                        }
                                        let Some(cidx) = found else {
                                            let rname = state
                                                .cg
                                                .rule_name(RuleId(node.rule_id))
                                                .unwrap_or(&state.start_rule);
                                            return self.finish_cst_mismatch(
                                                rname,
                                                node.start as usize,
                                                state.input.as_str(),
                                                &format!(
                                                    "Missing expected child `{}` in CST",
                                                    sub_spec.target_rule_name
                                                ),
                                            );
                                        };
                                        self.charge_bytes(core::mem::size_of::<(usize, usize)>())?;
                                        queued_children.push((sub_idx, cidx));
                                        sub_vals.push(SubSlot::One(None));
                                    }
                                    RuleCard::ZeroOrOne => {
                                        let mut found = None;
                                        for cidx in first_c..end_c {
                                            scan_units = scan_units.saturating_add(1);
                                            if scan_units >= 64 {
                                                self.charge_work_steps(scan_units)?;
                                                scan_units = 0;
                                            }
                                            if child_matches_spec(
                                                &state.cst.nodes[cidx],
                                                sub_spec,
                                            ) {
                                                found = Some(cidx);
                                                break;
                                            }
                                        }
                                        if let Some(cidx) = found {
                                            self.charge_bytes(core::mem::size_of::<(usize, usize)>())?;
                                            queued_children.push((sub_idx, cidx));
                                        }
                                        sub_vals.push(SubSlot::ZeroOrOne(None));
                                    }
                                    RuleCard::Many => {
                                        for cidx in first_c..end_c {
                                            scan_units = scan_units.saturating_add(1);
                                            if scan_units >= 64 {
                                                self.charge_work_steps(scan_units)?;
                                                scan_units = 0;
                                            }
                                            if child_matches_spec(
                                                &state.cst.nodes[cidx],
                                                sub_spec,
                                            ) {
                                                self.charge_bytes(core::mem::size_of::<(usize, usize)>())?;
                                                queued_children.push((sub_idx, cidx));
                                            }
                                        }
                                        sub_vals.push(SubSlot::Many(Vec::new()));
                                    }
                                }
                            }

                            state.frames.push(ReduceFrame {
                                node_idx,
                                rule_id: rid,
                                queued_children,
                                next_queued: 0,
                                sub_vals,
                            });
                            break;
                        }
                    }
                }
                if completed_val.is_some() {
                    continue;
                }
            }

            // 3. Advance the top frame: queue next child or invoke this node's reducer.
            let Some(top) = state.frames.last_mut() else {
                return Err(Trace::error(
                    "Grammar",
                    "Empty grammar reduction stack",
                    vec![state.span.clone()],
                ));
            };
            if top.next_queued < top.queued_children.len() {
                let (_, child_idx) = top.queued_children[top.next_queued];
                top.next_queued += 1;
                state.pending_node = Some(child_idx);
                continue;
            }

            let frame = state.frames.pop().unwrap();
            let node = state.cst.nodes[frame.node_idx];
            let CompiledRulePlan::UserAction(ref ua) = state.rule_plans[frame.rule_id] else {
                unreachable!("ReduceFrame is only pushed for UserAction")
            };
            let max_out = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
            let (ctx_rec, ctx_bytes) = self.build_action_ctx(
                &state.cg,
                &state.cst,
                &state.input,
                &node,
                ua,
                frame.sub_vals,
                max_out,
                &state.span,
            )?;
            self.charge_bytes(ctx_bytes)?;
            let reducer = state.reducers[ua.reducer_idx].clone();

            // Push `OverApply` (if pending) BEFORE `GrammarReduce` AND BEFORE
            // entering or invoking `reducer` so any effect yield, decliner, or
            // restart captures both prompts in exact stack order without needing
            // a post-call `prompts.insert` that could panic out-of-bounds.
            let over_apply_pushed = over_apply.take();
            let has_over_apply = over_apply_pushed.is_some();
            let prompt_start = self.prompts.len();
            if let Some((remaining_argc, tail_locals)) = over_apply_pushed {
                self.prompts.push(Prompt {
                    base_frame,
                    kind: PromptKind::OverApply {
                        remaining_argc,
                        tail_locals,
                    },
                });
            }
            let reduce_prompt_idx = self.prompts.len();
            self.prompts.push(Prompt {
                base_frame,
                kind: PromptKind::GrammarReduce(state),
            });

            // Remove only the exact prompts pushed above so any `PromptKind::Cleanup`
            // spliced onto `self.prompts` by a failing `Data::Continuation` stays
            // intact and an already-unwound prompt stack never panics.
            let rollback_pushed_prompts = |prompts: &mut Vec<Prompt>| {
                if prompts.get(reduce_prompt_idx).is_some_and(|p| {
                    p.base_frame == base_frame && matches!(p.kind, PromptKind::GrammarReduce(_))
                }) {
                    prompts.remove(reduce_prompt_idx);
                }
                if has_over_apply
                    && prompts.get(prompt_start).is_some_and(|p| {
                        p.base_frame == base_frame
                            && matches!(p.kind, PromptKind::OverApply { .. })
                    })
                {
                    prompts.remove(prompt_start);
                }
            };

            // Fast path: unary closure taking `ctx_rec` directly.
            let reducer = match reducer {
                Data::Closure(c)
                    if c.lambda.arity as usize == c.partial_args.len().saturating_add(1) =>
                {
                    if let Err(err) = self.enter_closure(*c, ctx_rec, None) {
                        rollback_pushed_prompts(&mut self.prompts);
                        return Err(err);
                    }
                    return Ok(GrammarReduceStep::Continue(Tick::Continue));
                }
                other => other,
            };

            // Unified general callable path (non-unary `Closure`, `Lambda`, `Effect`,
            // `HostFn`, `Builtin`, `PartialBuiltin`, `Label`, `Continuation`, etc.).
            let prev_depth = self.stack.frame_depth();
            self.stack.push_data(ctx_rec);
            match self.call_callee_n(reducer, 1, None, 0) {
                Ok(Tick::Continue)
                    if self.stack.frame_depth() == prev_depth
                        && self.prompts.len() == reduce_prompt_idx + 1
                        && matches!(
                            self.prompts.last().map(|p| &p.kind),
                            Some(PromptKind::GrammarReduce(_))
                        ) =>
                {
                    let val = self.stack.pop_data();
                    let popped = self.prompts.pop().unwrap();
                    let PromptKind::GrammarReduce(st) = popped.kind else {
                        unreachable!()
                    };
                    if has_over_apply {
                        let oa = self.prompts.pop().unwrap();
                        let PromptKind::OverApply {
                            remaining_argc,
                            tail_locals,
                        } = oa.kind
                        else {
                            unreachable!()
                        };
                        over_apply = Some((remaining_argc, tail_locals));
                    }
                    state = st;
                    completed_val = Some(val);
                    continue;
                }
                Ok(other) => {
                    return Ok(GrammarReduceStep::Continue(other));
                }
                Err(err) => {
                    rollback_pushed_prompts(&mut self.prompts);
                    return Err(err);
                }
            }
        }
    }

    #[inline(never)]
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
                    Ok(None) => Ok(BuiltinOutcome::Value(Data::none_shared())),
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
                    return Ok(BuiltinOutcome::Value(Data::none_shared()));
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
                    Ok(None) => Ok(BuiltinOutcome::Value(Data::none_shared())),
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
                        let out = if ms.is_empty() {
                            Data::empty_list_shared()
                        } else {
                            let items: Vec<Data> = ms.into_iter().map(regex_match_to_data).collect();
                            Data::list(items)
                        };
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
            Builtin::GrammarParse | Builtin::GrammarParseTree => {
                let op = builtin.name();
                let (g_data, start_data, txt_data) = expect_tuple3(span, arg, op)?;
                let start_rule = expect_str_ref(span, &start_data, op)?;
                let text_ss = expect_kk_str_ref(span, &txt_data, op)?;
                let (_, init_budget) = self.take_op_step_budget(5_000_000);
                let mut budget = init_budget;
                let max_out = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                let opts = GrammarOptions {
                    max_depth: DEFAULT_MAX_RULE_DEPTH,
                    max_steps: budget,
                    max_alloc_bytes: max_out,
                    ..GrammarOptions::default()
                };
                let res = self.parse_grammar_flat_cached(
                    g_data,
                    start_rule,
                    text_ss.as_str(),
                    opts,
                    &mut budget,
                    op,
                    &|msg| type_err(span, msg),
                )?;
                self.commit_op_step_budget(init_budget, budget);
                match res {
                    Ok((cg, cst)) => {
                        let inner_max = max_out.saturating_sub(LABEL_WRAPPER_BYTES);
                        let (inner, used) = if builtin == Builtin::GrammarParseTree {
                            self.flat_cst_to_adt(&cg, &cst, Some(text_ss), inner_max, op, span)?
                        } else {
                            self.charge_work_steps(
                                cst.root_node().map_or(0, |r| {
                                    (r.cap_count as usize).saturating_add(r.child_count as usize)
                                }),
                            )?;
                            flat_cst_to_summary_data(&cg, &cst, text_ss, inner_max, op, span)?
                        };
                        self.charge_bytes(used.saturating_add(LABEL_WRAPPER_BYTES))?;
                        Ok(BuiltinOutcome::Value(Data::label("Some", inner)))
                    }
                    Err(err) => {
                        if let Some(res) =
                            grammar_fatal_err_to_outcome(err, opts.max_bytes, max_out, op, span)
                        {
                            res
                        } else {
                            Ok(BuiltinOutcome::Value(Data::none_shared()))
                        }
                    }
                }
            }
            Builtin::GrammarParseResult
            | Builtin::GrammarParseSpans
            | Builtin::GrammarParseOpts
            | Builtin::GrammarParseSpansOpts => {
                let op = builtin.name();
                let has_opts = matches!(
                    builtin,
                    Builtin::GrammarParseOpts | Builtin::GrammarParseSpansOpts
                );
                let spans_only = matches!(
                    builtin,
                    Builtin::GrammarParseSpans | Builtin::GrammarParseSpansOpts
                );
                let (mut opts, g_data, start_data, txt_data) = if has_opts {
                    let (opts_data, g, s, t) = expect_tuple4(span, arg, op)?;
                    (
                        extract_grammar_opts(opts_data, op, &|msg| type_err(span, msg))?,
                        g,
                        s,
                        t,
                    )
                } else {
                    let (g, s, t) = expect_tuple3(span, arg, op)?;
                    (GrammarOptions::default(), g, s, t)
                };
                let start_rule = expect_str_ref(span, &start_data, op)?;
                let text_ss = expect_kk_str_ref(span, &txt_data, op)?;
                let step_cap = if has_opts {
                    opts.max_steps = opts.max_steps.min(MAX_GRAMMAR_OPT_STEPS);
                    opts.max_steps
                } else {
                    5_000_000
                };
                let (outer_cap, init_budget) = self.take_op_step_budget(step_cap);
                let mut budget = init_budget;
                let max_out = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                opts.max_alloc_bytes = max_out;
                let res = self.parse_grammar_flat_cached(
                    g_data,
                    start_rule,
                    text_ss.as_str(),
                    opts,
                    &mut budget,
                    op,
                    &|msg| type_err(span, msg),
                )?;
                self.commit_op_step_budget(init_budget, budget);
                match res {
                    Ok((cg, cst)) => {
                        let inner_max = max_out.saturating_sub(LABEL_WRAPPER_BYTES);
                        let (inner, used) = self.flat_cst_to_adt(
                            &cg,
                            &cst,
                            (!spans_only).then_some(text_ss),
                            inner_max,
                            op,
                            span,
                        )?;
                        self.charge_bytes(used.saturating_add(LABEL_WRAPPER_BYTES))?;
                        Ok(BuiltinOutcome::Value(Data::label("Ok", inner)))
                    }
                    Err(err) => {
                        if err.kind == ParseErrorKind::StepBudget && outer_cap && budget == 0 {
                            return Err(Trace::error(
                                "Budget",
                                &format!(
                                    "`{}` exceeded Fiber step budget (possible pathological backtracking)",
                                    op
                                ),
                                vec![span.clone()],
                            ));
                        }
                        if err.kind == ParseErrorKind::OutputLimit {
                            return Err(resource_limit_err(op, max_out, span));
                        }
                        let (err_data, err_bytes) = parse_error_to_data_with_bytes(err);
                        self.charge_bytes(err_bytes.saturating_add(LABEL_WRAPPER_BYTES))?;
                        Ok(BuiltinOutcome::Value(Data::label("Err", err_data)))
                    }
                }
            }
            Builtin::GrammarTrace | Builtin::GrammarTraceOpts => {
                let op = builtin.name();
                let has_opts = builtin == Builtin::GrammarTraceOpts;
                let (mut opts, g_data, start_data, txt_data) = if has_opts {
                    let (opts_data, g, s, t) = expect_tuple4(span, arg, op)?;
                    (
                        extract_grammar_opts(opts_data, op, &|msg| type_err(span, msg))?,
                        g,
                        s,
                        t,
                    )
                } else {
                    let (g, s, t) = expect_tuple3(span, arg, op)?;
                    (GrammarOptions::default(), g, s, t)
                };
                let start_rule = expect_str_ref(span, &start_data, op)?;
                let text_ss = expect_kk_str_ref(span, &txt_data, op)?;
                let step_cap = if has_opts {
                    opts.max_steps = opts.max_steps.min(MAX_GRAMMAR_OPT_STEPS);
                    opts.max_steps
                } else {
                    5_000_000
                };
                let (outer_cap, init_budget) = self.take_op_step_budget(step_cap);
                let mut budget = init_budget;
                let max_out = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                opts.max_alloc_bytes = max_out;
                let (res, events) = self.parse_grammar_traced_cached(
                    g_data,
                    start_rule,
                    text_ss.as_str(),
                    opts,
                    &mut budget,
                    op,
                    &|msg| type_err(span, msg),
                )?;
                self.commit_op_step_budget(init_budget, budget);
                match res {
                    Ok(n) => {
                        let wrap_bytes = LABEL_WRAPPER_BYTES.saturating_add(TUPLE2_WRAPPER_BYTES);
                        let (summary, sum_bytes) = span_node_to_summary_data(
                            &n,
                            text_ss,
                            max_out.saturating_sub(wrap_bytes),
                            op,
                            span,
                        )?;
                        let (ev_list, ev_bytes) = trace_events_to_data(
                            events,
                            max_out.saturating_sub(sum_bytes.saturating_add(wrap_bytes)),
                            op,
                            span,
                        )?;
                        self.charge_bytes(
                            sum_bytes
                                .saturating_add(ev_bytes)
                                .saturating_add(wrap_bytes),
                        )?;
                        let node_val = Data::label("Some", summary);
                        Ok(BuiltinOutcome::Value(Data::tuple(vec![node_val, ev_list])))
                    }
                    Err(err) => {
                        if err.kind == ParseErrorKind::StepBudget {
                            if outer_cap && budget == 0 {
                                return Err(Trace::error(
                                    "Budget",
                                    &format!(
                                        "`{}` exceeded Fiber step budget (possible pathological backtracking)",
                                        op
                                    ),
                                    vec![span.clone()],
                                ));
                            }
                            if has_opts {
                                return Ok(BuiltinOutcome::Condition(simple_condition(
                                    "std/grammar-error",
                                    op,
                                    format!(
                                        "Grammar execution exceeded max_steps limit ({} steps)",
                                        opts.max_steps
                                    ),
                                )));
                            }
                        }
                        if let Some(res) =
                            grammar_fatal_err_to_outcome(err, opts.max_bytes, max_out, op, span)
                        {
                            res
                        } else {
                            let (ev_list, ev_bytes) = trace_events_to_data(
                                events,
                                max_out.saturating_sub(TUPLE2_WRAPPER_BYTES),
                                op,
                                span,
                            )?;
                            self.charge_bytes(ev_bytes.saturating_add(TUPLE2_WRAPPER_BYTES))?;
                            Ok(BuiltinOutcome::Value(Data::tuple(vec![
                                Data::none_shared(),
                                ev_list,
                            ])))
                        }
                    }
                }
            }
            Builtin::GrammarScanSpans | Builtin::GrammarScanSpansOpts => {
                let op = builtin.name();
                let has_opts = builtin == Builtin::GrammarScanSpansOpts;
                let (mut opts, g_data, token_data, txt_data) = if has_opts {
                    let (opts_data, g, t, txt) = expect_tuple4(span, arg, op)?;
                    (
                        extract_grammar_opts(opts_data, op, &|msg| type_err(span, msg))?,
                        g,
                        t,
                        txt,
                    )
                } else {
                    let (g, t, txt) = expect_tuple3(span, arg, op)?;
                    (GrammarOptions::default(), g, t, txt)
                };
                let token_rule = expect_str_ref(span, &token_data, op)?;
                let text_ss = expect_kk_str_ref(span, &txt_data, op)?;
                let text = text_ss.as_str();
                let step_cap = if has_opts {
                    opts.max_steps = opts.max_steps.min(MAX_GRAMMAR_OPT_STEPS);
                    opts.max_steps
                } else {
                    5_000_000
                };
                let (outer_cap, init_budget) = self.take_op_step_budget(step_cap);
                let mut budget = init_budget;
                let max_out = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                opts.max_alloc_bytes = max_out;
                let (cg, rem_opts) = match self.compile_or_lookup_grammar(
                    g_data,
                    token_rule,
                    text.len(),
                    opts,
                    &mut budget,
                    op,
                    &|msg| type_err(span, msg),
                )? {
                    Ok(pair) => pair,
                    Err(err) => {
                        self.commit_op_step_budget(init_budget, budget);
                        if err.kind == ParseErrorKind::StepBudget && outer_cap && budget == 0 {
                            return Err(Trace::error(
                                "Budget",
                                &format!(
                                    "`{}` exceeded Fiber step budget (possible pathological backtracking)",
                                    op
                                ),
                                vec![span.clone()],
                            ));
                        }
                        if err.kind == ParseErrorKind::OutputLimit {
                            return Err(resource_limit_err(op, max_out, span));
                        }
                        let (err_data, err_bytes) = parse_error_to_data_with_bytes(err);
                        self.charge_bytes(err_bytes.saturating_add(LABEL_WRAPPER_BYTES))?;
                        return Ok(BuiltinOutcome::Value(Data::label("Err", err_data)));
                    }
                };
                let Some(rid) = cg.rule_id(token_rule) else {
                    self.commit_op_step_budget(init_budget, budget);
                    let err = compile_err_to_parse_error(
                        &RegexRuntimeError::MissingRule(token_rule.to_string()),
                        token_rule,
                    );
                    let (err_data, err_bytes) = parse_error_to_data_with_bytes(err);
                    self.charge_bytes(err_bytes.saturating_add(LABEL_WRAPPER_BYTES))?;
                    return Ok(BuiltinOutcome::Value(Data::label("Err", err_data)));
                };
                let scan_res = cg.scan_highlights(
                    rid,
                    text,
                    0,
                    text.len(),
                    SliceContext::full_document(),
                    rem_opts,
                    &mut budget,
                );
                self.commit_op_step_budget(init_budget, budget);
                match scan_res {
                    Ok(flat) => {
                        if let Some(trunc) = flat.truncated_by {
                            match trunc {
                                RegexRuntimeError::StepBudgetExceeded
                                    if outer_cap && budget == 0 =>
                                {
                                    return Err(Trace::error(
                                        "Budget",
                                        &format!(
                                            "`{}` exceeded Fiber step budget (possible pathological backtracking)",
                                            op
                                        ),
                                        vec![span.clone()],
                                    ));
                                }
                                RegexRuntimeError::OutputLimitExceeded(_) => {
                                    return Err(resource_limit_err(op, max_out, span));
                                }
                                other => {
                                    let err =
                                        runtime_err_to_parse_error(&other, token_rule, text.len());
                                    let (err_data, err_bytes) =
                                        parse_error_to_data_with_bytes(err);
                                    self.charge_bytes(
                                        err_bytes.saturating_add(LABEL_WRAPPER_BYTES),
                                    )?;
                                    return Ok(BuiltinOutcome::Value(Data::label(
                                        "Err", err_data,
                                    )));
                                }
                            }
                        }
                        // Static key bytes for the 4 `Scan-Span` fields:
                        // "depth"(5) + "end"(3) + "rule"(4) + "start"(5) = 17 bytes.
                        const SCAN_SPAN_KEY_BYTES: usize = 17;
                        let per_span_base = 4usize
                            .saturating_mul(core::mem::size_of::<Data>() + 24)
                            .saturating_add(SCAN_SPAN_KEY_BYTES)
                            .saturating_add(core::mem::size_of::<Data>());
                        let inner_max = max_out.saturating_sub(LABEL_WRAPPER_BYTES);
                        let mut used = 0usize;
                        for sp in &flat.spans {
                            let rname = cg.rule_name(sp.rule_id).unwrap_or("");
                            let est = per_span_base.saturating_add(str_heap_cost(rname));
                            used = used.saturating_add(est);
                            if used > inner_max {
                                return Err(resource_limit_err(op, max_out, span));
                            }
                        }
                        self.charge_work_steps(flat.spans.len().saturating_mul(4))?;
                        self.charge_bytes(used.saturating_add(LABEL_WRAPPER_BYTES))?;
                        let list_val = if flat.spans.is_empty() {
                            Data::empty_list_shared()
                        } else {
                            let mut items = Vec::with_capacity(flat.spans.len());
                            for sp in flat.spans {
                                let rname = cg.rule_name(sp.rule_id).unwrap_or("");
                                items.push(Data::record_from_sorted_small(vec![
                                    (String::from("depth"), Data::Integer(sp.depth as i64)),
                                    (String::from("end"), Data::Integer(sp.end as i64)),
                                    (String::from("rule"), Data::string(rname)),
                                    (String::from("start"), Data::Integer(sp.start as i64)),
                                ]));
                            }
                            Data::list(items)
                        };
                        Ok(BuiltinOutcome::Value(Data::label("Ok", list_val)))
                    }
                    Err(rt_err) => match rt_err {
                        RegexRuntimeError::StepBudgetExceeded if outer_cap && budget == 0 => {
                            Err(Trace::error(
                                "Budget",
                                &format!(
                                    "`{}` exceeded Fiber step budget (possible pathological backtracking)",
                                    op
                                ),
                                vec![span.clone()],
                            ))
                        }
                        RegexRuntimeError::OutputLimitExceeded(_) => {
                            Err(resource_limit_err(op, max_out, span))
                        }
                        other => {
                            let err = runtime_err_to_parse_error(&other, token_rule, text.len());
                            let (err_data, err_bytes) = parse_error_to_data_with_bytes(err);
                            self.charge_bytes(err_bytes.saturating_add(LABEL_WRAPPER_BYTES))?;
                            Ok(BuiltinOutcome::Value(Data::label("Err", err_data)))
                        }
                    },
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
        regex::{DfaRejectReason, RegexFlags, RegexProgram},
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

    #[test]
    fn wave12b_grammar_parse_opts_honors_max_steps_above_5m_and_outer_fiber_budget() {
        let span = Span::point(&crate::common::Source::source("<test>"), 0);
        let mk_opts = |steps: i64| {
            let mut m = BTreeMap::new();
            m.insert("max-steps".to_string(), Data::Integer(steps));
            m.insert("max-bytes".to_string(), Data::Integer(16 * 1024 * 1024));
            Data::record(m)
        };

        // Construct a deterministic grammar whose parse exceeds 5_000_000 VM
        // steps while allocating only a single root SpanNode (using silent
        // `<.step>` calls so CST memory stays negligible).
        let tok_flags = RegexFlags {
            ratchet: true,
            ..RegexFlags::default()
        };
        let mut fields = BTreeMap::new();
        fields.insert(
            "step".to_string(),
            Data::Regex(Arc::new(
                RegexProgram::compile(
                    "'a' '1' || 'a' '2' || 'a' '3' || 'a' '4' || 'a' '5' || 'a' '6' || 'a' '7' || 'a' '8' || 'a'",
                    tok_flags,
                )
                .unwrap(),
            )),
        );
        fields.insert(
            "top".to_string(),
            Data::Regex(Arc::new(
                RegexProgram::compile("<.step>+", tok_flags).unwrap(),
            )),
        );
        let grammar = Data::record(fields);
        let input = "a".repeat(300_000);

        // 1. Default 5_000_000 step cap fails with `Err(Parse-Error { kind = "Step-Budget" })`.
        let mut fiber_default = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())));
        let default_arg = Data::tuple(vec![
            mk_opts(5_000_000),
            grammar.clone(),
            Data::string("top"),
            Data::string(input.clone()),
        ]);
        let default_out = fiber_default
            .call_builtin_regex_grammar(Builtin::GrammarParseSpansOpts, default_arg, &span)
            .expect("5M cap must return Err(Parse-Error), not Trace");
        match default_out {
            BuiltinOutcome::Value(Data::Label(lbl)) => {
                assert_eq!(lbl.0.as_str(), "Err", "expected Err under 5M step limit");
                if let Data::Record(rec) = &lbl.1 {
                    assert_eq!(rec.get("kind"), Some(&Data::string("Step-Budget")));
                } else {
                    panic!("expected Parse-Error record");
                }
            }
            _ => panic!("expected Value(Err(Parse-Error)) under 5M step limit"),
        }

        // 2. Raising `max-steps` to 20_000_000 without an outer fiber budget
        //    is NOT silently truncated to 5_000_000 and succeeds cleanly.
        let mut fiber_high = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())));
        let high_arg = Data::tuple(vec![
            mk_opts(20_000_000),
            grammar.clone(),
            Data::string("top"),
            Data::string(input.clone()),
        ]);
        let high_out = fiber_high
            .call_builtin_regex_grammar(Builtin::GrammarParseSpansOpts, high_arg, &span)
            .expect("20M max-steps without outer fiber budget must succeed");
        match high_out {
            BuiltinOutcome::Value(Data::Label(lbl)) => {
                assert_eq!(
                    lbl.0.as_str(),
                    "Ok",
                    "expected Ok with max-steps = 20_000_000, got {:?}",
                    lbl
                );
            }
            _ => panic!("expected Value(Ok(...)) with max-steps = 20_000_000"),
        }

        // 3. When an outer fiber `step_budget` is configured, it still caps
        //    execution fail-closed even if `opts.max-steps` asks for 20_000_000.
        let mut fiber_outer = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
            .with_step_budget(100_000);
        let outer_arg = Data::tuple(vec![
            mk_opts(20_000_000),
            grammar,
            Data::string("top"),
            Data::string(input),
        ]);
        let outer_err = match fiber_outer
            .call_builtin_regex_grammar(Builtin::GrammarParseSpansOpts, outer_arg, &span)
        {
            Err(e) => e,
            Ok(_) => panic!("active outer fiber step_budget must cap opts.max-steps"),
        };
        assert_eq!(outer_err.kind(), "Budget");
    }

    #[test]
    fn wave12c_opt1_tight_budget_fiber_never_poisons_host_grammar_cache_with_dfa_stripped_grammar() {
        use crate::common::sync::Lock;
        use crate::vm::fiber::HostGrammarCache;

        let span = Span::point(&crate::common::Source::source("<test>"), 0);
        let tok_flags = RegexFlags {
            ratchet: true,
            ..RegexFlags::default()
        };
        // Build a single-rule LTM alternation whose compiled LTM-DFA table is
        // substantially larger than the non-DFA bytecode footprint, so a tight
        // fiber budget can compile the bytecode (fitting within `rem / 2`) while
        // rejecting the LTM-DFA with `DfaRejectReason::DfaByteBudget`.
        let mut alts = Vec::new();
        for i in 0..24 {
            alts.push(format!("'kw_{:02}_alpha_beta_gamma_{}'", i, (b'a' + (i as u8 % 26)) as char));
        }
        let pat = alts.join(" | ");
        let mut fields = BTreeMap::new();
        fields.insert(
            "top".to_string(),
            Data::Regex(Arc::new(RegexProgram::compile(&pat, tok_flags).unwrap())),
        );
        let grammar = Data::record(fields);
        let Data::Record(ref rec_arc) = grammar else {
            unreachable!()
        };

        let full_cg = CompiledGrammar::from_data(&grammar).expect("unconstrained compile");
        let full_insp = full_cg.inspect();
        let full_bytes = full_cg.compiled_bytes();
        let full_dfa_bytes = full_insp.dfa_heap_bytes;
        assert!(
            full_dfa_bytes > 4_096,
            "expected substantial LTM-DFA heap bytes, got {}",
            full_dfa_bytes
        );
        let base_bytes = full_bytes.saturating_sub(full_dfa_bytes);
        // Choose a fiber memory budget strictly below `full_bytes` (so the LTM-DFA
        // hits `DfaByteBudget`), yet large enough that the stripped bytecode
        // (`~base_bytes`) easily satisfies `entry_bytes <= rem / 2`.
        let tight_budget = base_bytes
            .saturating_mul(3)
            .saturating_add(1_024)
            .min(full_bytes.saturating_sub(1_024));
        assert!(
            tight_budget < full_bytes && tight_budget > base_bytes.saturating_mul(2),
            "expected budget window 2*base ({}) < tight ({}) < full ({})",
            base_bytes.saturating_mul(2),
            tight_budget,
            full_bytes
        );

        let shared_cache = Arc::new(Lock::new(HostGrammarCache::new()));

        let mut tight_fiber = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
            .with_grammar_cache(Arc::clone(&shared_cache))
            .with_memory_budget(tight_budget)
            .with_step_budget(5_000_000);
        let arg = Data::tuple(vec![
            grammar.clone(),
            Data::string("top"),
            Data::string("kw_00_alpha_beta_gamma_a"),
        ]);
        let out = tight_fiber
            .call_builtin_regex_grammar(Builtin::GrammarParse, arg.clone(), &span)
            .expect("tight-budget grammar-parse must still succeed via VM fallback");
        assert!(matches!(out, BuiltinOutcome::Value(Data::Label(_))));

        // Tight-budget fiber must have compiled a DFA-stripped grammar and stored it
        // ONLY in its fiber-local cache, never polluting the shared HostGrammarCache.
        assert_eq!(
            lock_unpoisoned(&shared_cache).len_pruned(),
            0,
            "DFA-stripped grammar from tight-budget fiber must not pollute HostGrammarCache"
        );
        assert_eq!(
            tight_fiber.grammar_lr_cache.len(),
            1,
            "tight-budget fiber should retain stripped grammar in fiber-local cache"
        );
        let local_cg = tight_fiber.grammar_lr_cache[0]
            .1
            .as_ref()
            .expect("cached CompiledGrammar");
        assert!(
            local_cg.has_dfa_budget_rejection(),
            "zero-alloc has_dfa_budget_rejection must report true for DFA-stripped grammar"
        );
        assert!(
            local_cg.inspect().dfa_sites.iter().any(|s| {
                matches!(s.reject_reason, Some(DfaRejectReason::DfaByteBudget { .. }))
            }),
            "expected tight-budget compilation to record DfaRejectReason::DfaByteBudget"
        );

        // Subsequent unconstrained fiber sharing the same HostGrammarCache compiles
        // and caches the full DFA-accelerated grammar cleanly.
        let mut full_fiber = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
            .with_grammar_cache(Arc::clone(&shared_cache))
            .with_step_budget(5_000_000);
        let out2 = full_fiber
            .call_builtin_regex_grammar(Builtin::GrammarParse, arg, &span)
            .expect("unconstrained grammar-parse must succeed");
        assert!(matches!(out2, BuiltinOutcome::Value(Data::Label(_))));

        let mut guard = lock_unpoisoned(&shared_cache);
        assert_eq!(guard.len_pruned(), 1);
        let cached_cg = guard
            .get(rec_arc)
            .expect("shared HostGrammarCache must hold full grammar")
            .expect("cached entry must be Ok(CompiledGrammar)");
        assert!(
            !cached_cg.has_dfa_budget_rejection(),
            "shared HostGrammarCache entry must report has_dfa_budget_rejection == false"
        );
        let cached_insp = cached_cg.inspect();
        assert_eq!(cached_insp.dfa_heap_bytes, full_dfa_bytes);
        assert!(
            cached_insp.dfa_sites.iter().all(|s| {
                !matches!(s.reject_reason, Some(DfaRejectReason::DfaByteBudget { .. }))
            }),
            "shared HostGrammarCache entry must retain all LTM-DFAs intact"
        );
    }
}
