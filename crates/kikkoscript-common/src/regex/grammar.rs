use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    sync::Arc,
    vec::Vec,
};
use super::{
    ast::{builtin_class_name, BuiltinClass, RegexFlags, RegexProgram, RuleArg, RxNode},
    matcher::{eq_param_strings_budgeted, MatchSignal, Matcher, DEFAULT_MAX_RULE_DEPTH},
    types::{
        runtime_err_to_parse_error, FlatScanResult, GrammarOptions, HighlightSpan, ParseError,
        ParseErrorKind, ParseNode, PartialScanResult, RegexRuntimeError, RuleId, SliceContext,
        SpanNode, TraceEvent, TraceEventKind,
    },
};

/// Checks the grammar's static left-call graph for zero-consumption left-recursion
/// cycles iteratively (safe against deep rule chains with zero stack recursion).
pub fn check_grammar_left_recursion(
    grammar: &BTreeMap<String, Arc<RegexProgram>>,
) -> Result<(), RegexRuntimeError> {
    let mut budget = 5_000_000usize;
    check_grammar_left_recursion_budgeted(grammar, &mut budget)
}

/// Budgeted static left-recursion check charging `step_budget` on every AST node
/// visit and deduplicating shared `Arc<RegexProgram>` pointers across passes.
pub fn check_grammar_left_recursion_budgeted(
    grammar: &BTreeMap<String, Arc<RegexProgram>>,
    step_budget: &mut usize,
) -> Result<(), RegexRuntimeError> {
    let defined: BTreeSet<&str> = grammar.keys().map(String::as_str).collect();
    // Detect whether any subrule call in the grammar passes an empty literal `""`
    // argument; otherwise `$0` is treated as non-nullable for recursive delimiters.
    let mut has_empty_arg = false;
    let mut seen_ptrs: BTreeSet<usize> = BTreeSet::new();
    for prog in grammar.values() {
        let ptr = Arc::as_ptr(prog) as usize;
        if seen_ptrs.insert(ptr) && node_has_empty_arg(&prog.root, step_budget)? {
            has_empty_arg = true;
            break;
        }
    }

    let mut proto_owners: BTreeSet<&str> = BTreeSet::new();
    for &rule_name in &defined {
        if let Some((owner, rest)) = rule_name.split_once(":sym<") {
            if rest.ends_with('>') {
                proto_owners.insert(owner);
            }
        }
    }

    let mut nullable: BTreeSet<String> = BTreeSet::new();
    // Bounded fixed-point nullability over grammar rules with per-pass Arc dedup.
    for _ in 0..=grammar.len() {
        let mut changed = false;
        let mut pass_cache: BTreeMap<usize, bool> = BTreeMap::new();
        for (name, prog) in grammar {
            if nullable.contains(name) {
                continue;
            }
            let ptr = Arc::as_ptr(prog) as usize;
            let uses_proto_owner = proto_owners.contains(name.as_str());
            let is_null = if !uses_proto_owner {
                if let Some(&cached) = pass_cache.get(&ptr) {
                    cached
                } else {
                    let v = node_nullable(
                        name,
                        &prog.root,
                        &nullable,
                        &defined,
                        has_empty_arg,
                        step_budget,
                    )?;
                    pass_cache.insert(ptr, v);
                    v
                }
            } else {
                node_nullable(
                    name,
                    &prog.root,
                    &nullable,
                    &defined,
                    has_empty_arg,
                    step_budget,
                )?
            };
            if is_null {
                nullable.insert(name.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut edges: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (name, prog) in grammar {
        let mut targets = BTreeSet::new();
        collect_left_calls(
            name,
            &prog.root,
            prog.flags,
            &nullable,
            &defined,
            has_empty_arg,
            None,
            &mut targets,
            step_budget,
        )?;
        edges.insert(name.clone(), targets.into_iter().collect());
    }

    // Iterative DFS cycle check over the left-call graph.
    let mut visited: BTreeSet<&str> = BTreeSet::new();
    let mut on_stack: BTreeSet<&str> = BTreeSet::new();
    let mut path: Vec<&str> = Vec::new();
    let mut frames: Vec<(&str, usize)> = Vec::new();

    for rule in grammar.keys() {
        let start = rule.as_str();
        if visited.contains(start) {
            continue;
        }
        visited.insert(start);
        on_stack.insert(start);
        path.push(start);
        frames.push((start, 0));

        while let Some((node, next_idx)) = frames.last_mut() {
            if *step_budget == 0 {
                return Err(RegexRuntimeError::StepBudgetExceeded);
            }
            *step_budget -= 1;
            let cur_node = *node;
            let idx = *next_idx;
            let nexts = edges.get(cur_node);
            if let Some(target) = nexts.and_then(|v| v.get(idx)) {
                *next_idx += 1;
                let t = target.as_str();
                if on_stack.contains(t) {
                    let pos = path.iter().position(|x| *x == t).unwrap_or(0);
                    let mut cycle: Vec<String> =
                        path[pos..].iter().map(|s| (*s).to_string()).collect();
                    cycle.push(t.to_string());
                    return Err(RegexRuntimeError::LeftRecursion(cycle));
                }
                if !visited.contains(t) && edges.contains_key(t) {
                    visited.insert(t);
                    on_stack.insert(t);
                    path.push(t);
                    frames.push((t, 0));
                }
            } else {
                frames.pop();
                path.pop();
                on_stack.remove(cur_node);
            }
        }
    }
    Ok(())
}

fn charge_static_step(step_budget: &mut usize) -> Result<(), RegexRuntimeError> {
    if *step_budget == 0 {
        return Err(RegexRuntimeError::StepBudgetExceeded);
    }
    *step_budget -= 1;
    Ok(())
}

fn node_has_empty_arg(node: &RxNode, step_budget: &mut usize) -> Result<bool, RegexRuntimeError> {
    charge_static_step(step_budget)?;
    Ok(match node {
        RxNode::Subrule { args, .. } => args
            .iter()
            .any(|a| matches!(a, RuleArg::Lit(s) if s.is_empty())),
        RxNode::Seq(xs)
        | RxNode::AltOrdered(xs)
        | RxNode::AltLongest(xs)
        | RxNode::ConjOrdered { branches: xs, .. }
        | RxNode::ConjLongest { branches: xs, .. } => {
            for x in xs {
                if node_has_empty_arg(x, step_budget)? {
                    return Ok(true);
                }
            }
            false
        }
        RxNode::Goal {
            open, goal, inner, ..
        } => {
            node_has_empty_arg(open, step_budget)?
                || node_has_empty_arg(goal, step_budget)?
                || node_has_empty_arg(inner, step_budget)?
        }
        RxNode::Quant { body, sep, .. } => {
            node_has_empty_arg(body, step_budget)?
                || match sep {
                    Some(s) => node_has_empty_arg(s, step_budget)?,
                    None => false,
                }
        }
        RxNode::PosCapture(_, inner)
        | RxNode::NamedCapture(_, inner)
        | RxNode::WithFlags { body: inner, .. }
        | RxNode::Lookahead { body: inner, .. }
        | RxNode::Lookbehind { body: inner, .. } => node_has_empty_arg(inner, step_budget)?,
        _ => false,
    })
}

fn node_nullable(
    current_rule: &str,
    node: &RxNode,
    nullable_rules: &BTreeSet<String>,
    defined_rules: &BTreeSet<&str>,
    has_empty_arg: bool,
    step_budget: &mut usize,
) -> Result<bool, RegexRuntimeError> {
    charge_static_step(step_budget)?;
    Ok(match node {
        RxNode::Empty
        | RxNode::Anchor(_)
        | RxNode::Commit
        | RxNode::CommitRule
        | RxNode::CaptureStart
        | RxNode::CaptureEnd
        | RxNode::Lookahead { .. }
        | RxNode::Lookbehind { .. }
        | RxNode::ParamEq { .. } => true,
        RxNode::ParamRef(_) => has_empty_arg,
        RxNode::Backref(_) => true,
        RxNode::Literal(s) => s.is_empty(),
        RxNode::SigSpace | RxNode::Builtin(BuiltinClass::Ws) => {
            if defined_rules.contains("ws") {
                nullable_rules.contains("ws")
            } else {
                true
            }
        }
        RxNode::Builtin(cls) => {
            let name = builtin_class_name(*cls);
            if defined_rules.contains(name) {
                nullable_rules.contains(name)
            } else {
                false
            }
        }
        RxNode::AnyChar
        | RxNode::LogicalNewline
        | RxNode::NotNewline
        | RxNode::CharBuiltin(_)
        | RxNode::NegBuiltin(_)
        | RxNode::Class(_)
        | RxNode::CompositeClass(_) => false,
        RxNode::ProtoDispatch => {
            let prefix = format!("{}:sym<", current_rule);
            nullable_rules
                .iter()
                .any(|r| r.starts_with(&prefix) && r.ends_with('>'))
        }
        RxNode::Seq(xs) => {
            for x in xs {
                if !node_nullable(
                    current_rule,
                    x,
                    nullable_rules,
                    defined_rules,
                    has_empty_arg,
                    step_budget,
                )? {
                    return Ok(false);
                }
            }
            true
        }
        RxNode::AltOrdered(xs) | RxNode::AltLongest(xs) => {
            for x in xs {
                if node_nullable(
                    current_rule,
                    x,
                    nullable_rules,
                    defined_rules,
                    has_empty_arg,
                    step_budget,
                )? {
                    return Ok(true);
                }
            }
            false
        }
        RxNode::ConjOrdered { branches: xs, .. } | RxNode::ConjLongest { branches: xs, .. } => {
            for x in xs {
                if !node_nullable(
                    current_rule,
                    x,
                    nullable_rules,
                    defined_rules,
                    has_empty_arg,
                    step_budget,
                )? {
                    return Ok(false);
                }
            }
            true
        }
        RxNode::Goal {
            open,
            goal,
            inner,
            sigspace,
            ..
        } => {
            let ws_ok = !*sigspace || !defined_rules.contains("ws") || nullable_rules.contains("ws");
            ws_ok
                && node_nullable(
                    current_rule,
                    open,
                    nullable_rules,
                    defined_rules,
                    has_empty_arg,
                    step_budget,
                )?
                && node_nullable(
                    current_rule,
                    inner,
                    nullable_rules,
                    defined_rules,
                    has_empty_arg,
                    step_budget,
                )?
                && node_nullable(
                    current_rule,
                    goal,
                    nullable_rules,
                    defined_rules,
                    has_empty_arg,
                    step_budget,
                )?
        }
        RxNode::Quant { body, min, sep, .. } => {
            if *min == 0 {
                true
            } else if !node_nullable(
                current_rule,
                body,
                nullable_rules,
                defined_rules,
                has_empty_arg,
                step_budget,
            )? {
                false
            } else if *min >= 2 {
                match sep {
                    Some(s) => node_nullable(
                        current_rule,
                        s,
                        nullable_rules,
                        defined_rules,
                        has_empty_arg,
                        step_budget,
                    )?,
                    None => true,
                }
            } else {
                true
            }
        }
        RxNode::PosCapture(_, inner)
        | RxNode::NamedCapture(_, inner)
        | RxNode::WithFlags { body: inner, .. } => node_nullable(
            current_rule,
            inner,
            nullable_rules,
            defined_rules,
            has_empty_arg,
            step_budget,
        )?,
        RxNode::Subrule {
            name,
            zero_width,
            negated,
            ..
        } => *zero_width || *negated || nullable_rules.contains(name),
    })
}

#[allow(clippy::too_many_arguments)]
fn collect_left_calls(
    current_rule: &str,
    node: &RxNode,
    flags: RegexFlags,
    nullable_rules: &BTreeSet<String>,
    defined_rules: &BTreeSet<&str>,
    has_empty_arg: bool,
    param_guard: Option<(usize, &str, RegexFlags)>,
    out: &mut BTreeSet<String>,
    step_budget: &mut usize,
) -> Result<(), RegexRuntimeError> {
    charge_static_step(step_budget)?;
    match node {
        RxNode::Subrule { name, args, .. } => {
            // Skip terminating parameterized mode transitions such as
            // `<?eq($mode, 'a')> <val('b')>` where the called arg differs from the guard.
            if name == current_rule {
                if let Some((idx, expected, guard_flags)) = param_guard {
                    if let Some(RuleArg::Lit(arg_lit)) = args.get(idx) {
                        if !eq_param_strings_budgeted(
                            arg_lit.as_str(),
                            expected,
                            guard_flags,
                            step_budget,
                        )? {
                            return Ok(());
                        }
                    }
                }
            }
            if defined_rules.contains(name.as_str()) {
                out.insert(name.clone());
            }
        }
        RxNode::SigSpace | RxNode::Builtin(BuiltinClass::Ws) => {
            if defined_rules.contains("ws") {
                out.insert("ws".to_string());
            }
        }
        RxNode::Builtin(cls) => {
            let name = builtin_class_name(*cls);
            if defined_rules.contains(name) {
                out.insert(name.to_string());
            }
        }
        RxNode::Lookahead { body, .. } | RxNode::Lookbehind { body, .. } => {
            collect_left_calls(
                current_rule,
                body,
                flags,
                nullable_rules,
                defined_rules,
                has_empty_arg,
                param_guard,
                out,
                step_budget,
            )?;
        }
        RxNode::Seq(xs) => {
            let mut active_guard = param_guard;
            for x in xs {
                if let RxNode::ParamEq {
                    index,
                    rhs: RuleArg::Lit(value),
                    positive: true,
                } = x
                {
                    active_guard = Some((*index, value.as_str(), flags));
                }
                collect_left_calls(
                    current_rule,
                    x,
                    flags,
                    nullable_rules,
                    defined_rules,
                    has_empty_arg,
                    active_guard,
                    out,
                    step_budget,
                )?;
                if !node_nullable(
                    current_rule,
                    x,
                    nullable_rules,
                    defined_rules,
                    has_empty_arg,
                    step_budget,
                )? {
                    break;
                }
            }
        }
        RxNode::AltOrdered(xs)
        | RxNode::AltLongest(xs)
        | RxNode::ConjOrdered { branches: xs, .. }
        | RxNode::ConjLongest { branches: xs, .. } => {
            for x in xs {
                collect_left_calls(
                    current_rule,
                    x,
                    flags,
                    nullable_rules,
                    defined_rules,
                    has_empty_arg,
                    param_guard,
                    out,
                    step_budget,
                )?;
            }
        }
        RxNode::Goal {
            open,
            goal,
            inner,
            sigspace,
            ..
        } => {
            collect_left_calls(
                current_rule,
                open,
                flags,
                nullable_rules,
                defined_rules,
                has_empty_arg,
                param_guard,
                out,
                step_budget,
            )?;
            if node_nullable(
                current_rule,
                open,
                nullable_rules,
                defined_rules,
                has_empty_arg,
                step_budget,
            )? {
                let ws_null = if *sigspace {
                    if defined_rules.contains("ws") {
                        out.insert("ws".to_string());
                        nullable_rules.contains("ws")
                    } else {
                        true
                    }
                } else {
                    true
                };
                if ws_null {
                    collect_left_calls(
                        current_rule,
                        inner,
                        flags,
                        nullable_rules,
                        defined_rules,
                        has_empty_arg,
                        param_guard,
                        out,
                        step_budget,
                    )?;
                    if node_nullable(
                        current_rule,
                        inner,
                        nullable_rules,
                        defined_rules,
                        has_empty_arg,
                        step_budget,
                    )? {
                        collect_left_calls(
                            current_rule,
                            goal,
                            flags,
                            nullable_rules,
                            defined_rules,
                            has_empty_arg,
                            param_guard,
                            out,
                            step_budget,
                        )?;
                    }
                }
            }
        }
        RxNode::Quant { body, max, sep, .. } => {
            if *max == Some(0) {
                return Ok(());
            }
            collect_left_calls(
                current_rule,
                body,
                flags,
                nullable_rules,
                defined_rules,
                has_empty_arg,
                param_guard,
                out,
                step_budget,
            )?;
            if node_nullable(
                current_rule,
                body,
                nullable_rules,
                defined_rules,
                has_empty_arg,
                step_budget,
            )? {
                if let Some(s) = sep {
                    collect_left_calls(
                        current_rule,
                        s,
                        flags,
                        nullable_rules,
                        defined_rules,
                        has_empty_arg,
                        param_guard,
                        out,
                        step_budget,
                    )?;
                }
            }
        }
        RxNode::PosCapture(_, inner) | RxNode::NamedCapture(_, inner) => {
            collect_left_calls(
                current_rule,
                inner,
                flags,
                nullable_rules,
                defined_rules,
                has_empty_arg,
                param_guard,
                out,
                step_budget,
            )?;
        }
        RxNode::WithFlags {
            flags: inner_flags,
            body: inner,
        } => {
            collect_left_calls(
                current_rule,
                inner,
                *inner_flags,
                nullable_rules,
                defined_rules,
                has_empty_arg,
                param_guard,
                out,
                step_budget,
            )?;
        }
        RxNode::ProtoDispatch => {
            let prefix = format!("{}:sym<", current_rule);
            for &name in defined_rules {
                if name.starts_with(&prefix) && name.ends_with('>') {
                    out.insert(name.to_string());
                }
            }
        }
        _ => {}
    }
    Ok(())
}

/// Parses `input` against a composable record grammar starting at `start_rule`
/// (anchored at offset 0), returning zero-copy [`SpanNode`]s or a detailed
/// [`ParseError`] (plus optional [`TraceEvent`] log), while enforcing
/// [`GrammarOptions`].
pub fn parse_grammar_spans(
    grammar: &BTreeMap<String, Arc<RegexProgram>>,
    start_rule: &str,
    input: &str,
    options: GrammarOptions,
    step_budget: &mut usize,
    record_trace: bool,
) -> (Result<SpanNode, ParseError>, Vec<TraceEvent>) {
    parse_grammar_spans_inner(
        grammar,
        start_rule,
        input,
        options,
        step_budget,
        record_trace,
        false,
    )
}

/// Same as [`parse_grammar_spans`], skipping the static left-recursion pass
/// when the caller has already verified and cached `check_grammar_left_recursion_budgeted`
/// for this immutable grammar instance.
pub fn parse_grammar_spans_prechecked(
    grammar: &BTreeMap<String, Arc<RegexProgram>>,
    start_rule: &str,
    input: &str,
    options: GrammarOptions,
    step_budget: &mut usize,
    record_trace: bool,
) -> (Result<SpanNode, ParseError>, Vec<TraceEvent>) {
    parse_grammar_spans_inner(
        grammar,
        start_rule,
        input,
        options,
        step_budget,
        record_trace,
        true,
    )
}

fn parse_grammar_spans_inner(
    grammar: &BTreeMap<String, Arc<RegexProgram>>,
    start_rule: &str,
    input: &str,
    options: GrammarOptions,
    step_budget: &mut usize,
    record_trace: bool,
    lr_prechecked: bool,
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

    // Enforce the stricter of caller's `options.max_steps` and fiber's remaining `step_budget`
    // BEFORE running static left-recursion analysis (blocking unbudgeted CPU DoS).
    let initial_outer = *step_budget;
    let mut effective_budget = initial_outer.min(options.max_steps);

    if !lr_prechecked {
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

/// Parses `input` against a composable record grammar starting at `start_rule`
/// (anchored at offset 0), returning the materialized [`ParseNode`] tree and
/// optional [`TraceEvent`] log (backward-compatible `Option` API).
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
    let (res, trace) = parse_grammar_spans(grammar, start_rule, input, opts, step_budget, record_trace);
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
                // Re-extract cycle list from formatted message cleanly.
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

/// Matches `start_rule` anchored at UTF-8 byte offset `start_offset` within `input`
/// (preserving anchor and `<ws>` boundary semantics via `slice_ctx`), returning
/// `Ok(Some(SpanNode))` on match or `Ok(None)` on ordinary non-match.
///
/// Returned byte offsets are slice-relative into `input`; hosts translating to
/// document coordinates add `slice_ctx.doc_byte_offset`.
#[allow(clippy::too_many_arguments)]
pub fn match_grammar_rule_at(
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

/// Scans `input[start_offset..end_offset]` using `token_rule` in resynchronizing
/// live-editing mode: matched tokens append to `PartialScanResult::nodes`, while
/// unmatched or zero-width positions advance by one UTF-8 scalar and record coalesced
/// `skipped` byte ranges instead of discarding previously matched spans.
///
/// If a resource bound (`StepBudgetExceeded`, `OutputLimitExceeded`, `MaxDepthExceeded`)
/// trips mid-scan, already-collected spans are preserved and `truncated_by` reports
/// the triggering limit.
#[allow(clippy::too_many_arguments)]
pub fn scan_grammar_spans(
    grammar: &BTreeMap<String, Arc<RegexProgram>>,
    token_rule: &str,
    input: &str,
    start_offset: usize,
    end_offset: usize,
    slice_ctx: SliceContext,
    options: GrammarOptions,
    step_budget: &mut usize,
) -> Result<PartialScanResult, RegexRuntimeError> {
    scan_grammar_spans_inner(
        grammar,
        token_rule,
        input,
        start_offset,
        end_offset,
        slice_ctx,
        options,
        step_budget,
        false,
    )
}

/// Same as [`scan_grammar_spans`], skipping the static left-recursion check when
/// already verified for this immutable grammar instance.
#[allow(clippy::too_many_arguments)]
pub fn scan_grammar_spans_prechecked(
    grammar: &BTreeMap<String, Arc<RegexProgram>>,
    token_rule: &str,
    input: &str,
    start_offset: usize,
    end_offset: usize,
    slice_ctx: SliceContext,
    options: GrammarOptions,
    step_budget: &mut usize,
) -> Result<PartialScanResult, RegexRuntimeError> {
    scan_grammar_spans_inner(
        grammar,
        token_rule,
        input,
        start_offset,
        end_offset,
        slice_ctx,
        options,
        step_budget,
        true,
    )
}

#[allow(clippy::too_many_arguments)]
fn scan_grammar_spans_inner(
    grammar: &BTreeMap<String, Arc<RegexProgram>>,
    token_rule: &str,
    input: &str,
    start_offset: usize,
    end_offset: usize,
    slice_ctx: SliceContext,
    options: GrammarOptions,
    step_budget: &mut usize,
    lr_prechecked: bool,
) -> Result<PartialScanResult, RegexRuntimeError> {
    if input.len() > options.max_bytes {
        return Err(RegexRuntimeError::InputTooLarge(options.max_bytes));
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

/// Scans `input[start_offset..end_offset]` in flat, zero-`SpanNode` highlight
/// mode using `rule_ids` to intern matched rule names into `Copy` [`HighlightSpan`]s.
///
/// Reuses a single [`Matcher`] and flat `span_trail` across the scan range so no
/// intermediate `SpanNode`, `BTreeMap`, or per-token `String` allocations occur.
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
