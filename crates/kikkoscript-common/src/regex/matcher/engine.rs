use alloc::{
    collections::BTreeMap,
    format,
    string::{String, ToString},
    vec::Vec,
};
use super::{LtmScore, MatchSignal, Matcher, MAX_CPS_DEPTH};
use crate::regex::{
    ast::{builtin_class_name, BuiltinClass, RuleArg, RxNode},
    types::{RegexRuntimeError, SpanNode, TraceEvent, TraceEventKind},
};

impl<'a> Matcher<'a> {
    pub(super) fn match_lookbehind(
        &mut self,
        body: &RxNode,
        pos: usize,
        depth: usize,
    ) -> Result<bool, RegexRuntimeError> {
        let prefix = &self.input[..pos];
        let mut rem_alloc = self.alloc_budget.saturating_sub(self.alloc_used);
        let max_depth = self.max_depth.saturating_sub(depth).max(1);
        // Fast path for a literal lookbehind when case-sensitive: check exact suffix.
        if !self.flags.ignore_case {
            if let RxNode::Literal(lit) = body {
                self.tick()?;
                return Ok(prefix.ends_with(lit.as_str()));
            }
        }
        // Scan backwards over UTF-8 char boundaries from `pos` down to `0` so
        // nearby matches succeed in O(suffix_len) without scanning the whole prefix.
        let mut starts = Vec::new();
        starts.push(pos);
        for (idx, _) in prefix.char_indices().rev() {
            starts.push(idx);
        }
        for start in starts {
            self.tick()?;
            let mut sub = Matcher::new(
                prefix,
                self.grammar,
                self.flags,
                self.step_budget,
                max_depth,
                rem_alloc,
                false,
                &self.current_rule,
            );
            sub.param_stack = self.param_stack.clone();
            sub.suppress_failures = 1;
            let sig = sub.match_with_k(body, start, 0, &mut |_, end| {
                if end == pos {
                    Ok(MatchSignal::Matched(end))
                } else {
                    Ok(MatchSignal::Fail)
                }
            })?;
            rem_alloc = rem_alloc.saturating_sub(sub.alloc_used);
            if matches!(sig, MatchSignal::Matched(e) if e == pos) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Collects all `<current_rule>:sym<...>` candidate rule names in the grammar.

    pub(super) fn match_node(
        &mut self,
        node: &RxNode,
        pos: usize,
        depth: usize,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        self.tick()?;
        match node {
            RxNode::Empty | RxNode::Commit | RxNode::CommitRule => Ok(MatchSignal::Matched(pos)),
            RxNode::Literal(lit) => match self.match_literal(lit, pos)? {
                Some(end) => Ok(MatchSignal::Matched(end)),
                None => {
                    self.note_failure(pos, node);
                    Ok(MatchSignal::Fail)
                }
            },
            RxNode::ParamRef(idx) => {
                let Some(lit) = self.current_param(*idx).map(str::to_string) else {
                    self.note_failure_desc(pos, format!("${}", idx));
                    return Ok(MatchSignal::Fail);
                };
                match self.match_literal(&lit, pos)? {
                    Some(end) => Ok(MatchSignal::Matched(end)),
                    None => {
                        self.note_failure_desc(pos, format!("'{}'", lit));
                        Ok(MatchSignal::Fail)
                    }
                }
            }
            RxNode::ParamEq {
                index,
                value,
                positive,
            } => {
                let eq = self.current_param(*index) == Some(value.as_str());
                if eq == *positive {
                    Ok(MatchSignal::Matched(pos))
                } else {
                    Ok(MatchSignal::Fail)
                }
            }
            RxNode::AnyChar => {
                let rest = &self.input[pos..];
                let Some(ch) = rest.chars().next() else {
                    self.note_failure(pos, node);
                    return Ok(MatchSignal::Fail);
                };
                if ch == '\n' {
                    self.note_failure(pos, node);
                    return Ok(MatchSignal::Fail);
                }
                Ok(MatchSignal::Matched(pos + ch.len_utf8()))
            }
            RxNode::LogicalNewline => {
                let rest = &self.input[pos..];
                if rest.starts_with("\r\n") {
                    Ok(MatchSignal::Matched(pos + 2))
                } else if let Some(ch) = rest.chars().next() {
                    if BuiltinClass::VSpace.matches_char(ch, false, self.flags.ascii) {
                        Ok(MatchSignal::Matched(pos + ch.len_utf8()))
                    } else {
                        self.note_failure(pos, node);
                        Ok(MatchSignal::Fail)
                    }
                } else {
                    self.note_failure(pos, node);
                    Ok(MatchSignal::Fail)
                }
            }
            RxNode::NotNewline => {
                let rest = &self.input[pos..];
                let Some(ch) = rest.chars().next() else {
                    self.note_failure(pos, node);
                    return Ok(MatchSignal::Fail);
                };
                if !BuiltinClass::VSpace.matches_char(ch, false, self.flags.ascii) {
                    Ok(MatchSignal::Matched(pos + ch.len_utf8()))
                } else {
                    self.note_failure(pos, node);
                    Ok(MatchSignal::Fail)
                }
            }
            RxNode::CaptureStart => {
                self.cap_start_override = Some(pos);
                Ok(MatchSignal::Matched(pos))
            }
            RxNode::CaptureEnd => {
                self.cap_end_override = Some(pos);
                Ok(MatchSignal::Matched(pos))
            }
            RxNode::WithFlags { flags, body } => {
                let prev = self.flags;
                self.flags = *flags;
                let res = self.match_node(body, pos, depth);
                self.flags = prev;
                res
            }
            RxNode::Lookbehind { positive, body } => {
                let matched = self.match_lookbehind(body, pos, depth)?;
                if matched == *positive {
                    Ok(MatchSignal::Matched(pos))
                } else {
                    Ok(MatchSignal::Fail)
                }
            }
            RxNode::ProtoDispatch => {
                self.match_with_k(node, pos, depth, &mut |_, end| {
                    Ok(MatchSignal::Matched(end))
                })
            }
            RxNode::Anchor(anchor) => {
                if self.check_anchor(*anchor, pos) {
                    Ok(MatchSignal::Matched(pos))
                } else {
                    self.note_failure(pos, node);
                    Ok(MatchSignal::Fail)
                }
            }
            RxNode::SigSpace => self.match_ws(pos, depth),
            RxNode::Builtin(BuiltinClass::Ws) => self.match_ws(pos, depth),
            RxNode::Builtin(cls) => {
                let bname = builtin_class_name(*cls);
                if self.grammar.contains_key(bname) {
                    return self.match_subrule(bname, false, false, false, &[], pos, depth);
                }
                match self.match_builtin(*cls, pos)? {
                    Some(end) => Ok(MatchSignal::Matched(end)),
                    None => {
                        self.note_failure(pos, node);
                        Ok(MatchSignal::Fail)
                    }
                }
            }
            RxNode::CharBuiltin(cls) => match self.match_builtin(*cls, pos)? {
                Some(end) => Ok(MatchSignal::Matched(end)),
                None => {
                    self.note_failure(pos, node);
                    Ok(MatchSignal::Fail)
                }
            },
            RxNode::NegBuiltin(cls) => {
                let rest = &self.input[pos..];
                let Some(ch) = rest.chars().next() else {
                    self.note_failure(pos, node);
                    return Ok(MatchSignal::Fail);
                };
                if !cls.matches_char(ch, self.flags.ignore_case, self.flags.ascii) {
                    Ok(MatchSignal::Matched(pos + ch.len_utf8()))
                } else {
                    self.note_failure(pos, node);
                    Ok(MatchSignal::Fail)
                }
            }
            RxNode::Class(set) => {
                let rest = &self.input[pos..];
                let Some(ch) = rest.chars().next() else {
                    self.note_failure(pos, node);
                    return Ok(MatchSignal::Fail);
                };
                if set.matches(ch, self.flags.ignore_case, self.flags.ascii) {
                    Ok(MatchSignal::Matched(pos + ch.len_utf8()))
                } else {
                    self.note_failure(pos, node);
                    Ok(MatchSignal::Fail)
                }
            }
            RxNode::CompositeClass(cc) => {
                let rest = &self.input[pos..];
                let Some(ch) = rest.chars().next() else {
                    self.note_failure(pos, node);
                    return Ok(MatchSignal::Fail);
                };
                if cc.matches(ch, self.flags.ignore_case, self.flags.ascii) {
                    Ok(MatchSignal::Matched(pos + ch.len_utf8()))
                } else {
                    self.note_failure(pos, node);
                    Ok(MatchSignal::Fail)
                }
            }
            RxNode::Lookahead { positive, body } => {
                let m = self.mark();
                let saved_committed = self.committed_fail.clone();
                if !*positive {
                    self.suppress_failures += 1;
                }
                let res = self.match_node(body, pos, depth);
                if !*positive {
                    self.suppress_failures -= 1;
                }
                self.rewind(m);
                self.committed_fail = saved_committed;
                let sig = res?;
                let matched = matches!(sig, MatchSignal::Matched(_));
                if matched == *positive {
                    Ok(MatchSignal::Matched(pos))
                } else {
                    Ok(MatchSignal::Fail)
                }
            }
            RxNode::Seq(items) => {
                self.match_seq_with_k(items, 0, pos, depth, &mut |_, end| {
                    Ok(MatchSignal::Matched(end))
                })
            }
            RxNode::AltOrdered(_) | RxNode::AltLongest(_) => {
                self.match_with_k(node, pos, depth, &mut |_, end| {
                    Ok(MatchSignal::Matched(end))
                })
            }
            RxNode::Quant {
                body,
                min,
                max,
                mode,
                sep,
                trailing_sep,
                body_backtracks,
                sep_backtracks,
            } => self.match_quant_with_k(
                body,
                *min,
                *max,
                *mode,
                sep.as_deref(),
                *trailing_sep,
                *body_backtracks,
                *sep_backtracks,
                pos,
                depth,
                &mut |_, end| Ok(MatchSignal::Matched(end)),
            ),
            RxNode::PosCapture(inner) => {
                let m = self.mark();
                match self.match_node(inner, pos, depth)? {
                    MatchSignal::Matched(end) => {
                        self.push_pos(pos, end)?;
                        Ok(MatchSignal::Matched(end))
                    }
                    other => {
                        self.rewind(m);
                        Ok(other)
                    }
                }
            }
            RxNode::NamedCapture(name, inner) => {
                let m = self.mark();
                match self.match_node(inner, pos, depth)? {
                    MatchSignal::Matched(end) => {
                        for child in &mut self.child_trail[m.child_len..] {
                            if child.alias.is_none() {
                                child.alias = Some(name.clone());
                            }
                        }
                        self.push_cap(name.clone(), pos, end)?;
                        Ok(MatchSignal::Matched(end))
                    }
                    other => {
                        self.rewind(m);
                        Ok(other)
                    }
                }
            }
            RxNode::Subrule {
                name,
                silent,
                zero_width,
                negated,
                args,
            } => self.match_subrule(name, *silent, *zero_width, *negated, args, pos, depth),
        }
    }

    pub(super) fn match_ws(&mut self, pos: usize, depth: usize) -> Result<MatchSignal, RegexRuntimeError> {
        if self.grammar.contains_key("ws") {
            self.suppress_failures += 1;
            let res = self.match_subrule("ws", true, false, false, &[], pos, depth);
            self.suppress_failures -= 1;
            let sig = res?;
            if !matches!(sig, MatchSignal::Matched(_)) {
                self.note_failure_desc(pos, "<ws>".to_string());
            }
            return Ok(sig);
        }
        match self.match_default_ws(pos)? {
            Some(end) => Ok(MatchSignal::Matched(end)),
            None => {
                self.note_failure_desc(pos, "<ws>".to_string());
                Ok(MatchSignal::Fail)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn match_subrule(
        &mut self,
        rule_name: &str,
        silent: bool,
        zero_width: bool,
        negated: bool,
        args: &[RuleArg],
        pos: usize,
        depth: usize,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        if depth >= self.max_depth {
            return Err(RegexRuntimeError::MaxDepthExceeded);
        }
        let Some(prog) = self.grammar.get(rule_name).cloned() else {
            // Allow `<.ident>` / `<.digit>` silent calls to fall back to builtins when not overridden.
            if args.is_empty() {
                if let Some(cls) = BuiltinClass::from_name(rule_name) {
                    let matched = self.match_builtin(cls, pos)?;
                    return Ok(if zero_width {
                        if matched.is_some() != negated {
                            MatchSignal::Matched(pos)
                        } else {
                            MatchSignal::Fail
                        }
                    } else if let Some(end) = matched {
                        MatchSignal::Matched(end)
                    } else {
                        self.note_failure_desc(pos, format!("<{}>", rule_name));
                        MatchSignal::Fail
                    });
                }
            }
            return Err(RegexRuntimeError::MissingRule(rule_name.to_string()));
        };

        let mut eval_args = Vec::with_capacity(args.len());
        for a in args {
            match a {
                RuleArg::Lit(s) => eval_args.push(s.clone()),
                RuleArg::Param(i) => {
                    eval_args.push(self.current_param(*i).unwrap_or("").to_string());
                }
            }
        }

        if self.record_trace && !silent {
            self.push_trace(TraceEvent {
                kind: TraceEventKind::Enter,
                rule: rule_name.to_string(),
                depth: depth + 1,
                offset: pos,
                end: pos,
                detail: prog.source.clone(),
                captures: BTreeMap::new(),
            })?;
        }

        let sub_mark = self.mark();
        let prev_flags = self.flags;
        let prev_cap_start = self.cap_start_override.take();
        let prev_cap_end = self.cap_end_override.take();
        let prev_rule = core::mem::replace(&mut self.current_rule, rule_name.to_string());
        let outer_furthest_pos = self.furthest_pos;
        let outer_furthest_rule = core::mem::take(&mut self.furthest_rule);
        let outer_furthest_expected = core::mem::take(&mut self.furthest_expected);
        let saved_committed = if zero_width {
            Some(self.committed_fail.clone())
        } else {
            None
        };
        self.furthest_pos = pos;
        self.furthest_rule = rule_name.to_string();
        self.flags = prog.flags;
        // Always push a parameter frame (even empty) so `$0` is strictly lexically scoped.
        self.param_stack.push(eval_args);
        if negated {
            self.suppress_failures += 1;
        }

        let sub_res = self.match_node(&prog.root, pos, depth + 1);
        let sub_cap_start = self.cap_start_override;
        let sub_cap_end = self.cap_end_override;

        if negated {
            self.suppress_failures -= 1;
        }
        self.param_stack.pop();
        self.flags = prev_flags;
        self.cap_start_override = prev_cap_start;
        self.cap_end_override = prev_cap_end;
        self.current_rule = prev_rule;

        let sub_furthest_pos = self.furthest_pos;
        let sub_furthest_rule = core::mem::replace(&mut self.furthest_rule, outer_furthest_rule);
        let sub_furthest_expected =
            core::mem::replace(&mut self.furthest_expected, outer_furthest_expected);
        self.furthest_pos = outer_furthest_pos;
        if let Some(prev_cf) = saved_committed {
            self.committed_fail = prev_cf;
        }

        let sig = sub_res?;

        if zero_width {
            self.rewind(sub_mark);
            let matched = matches!(sig, MatchSignal::Matched(_));
            return if matched != negated {
                Ok(MatchSignal::Matched(pos))
            } else {
                if !negated && self.suppress_failures == 0 {
                    self.note_failure_desc(pos, format!("<{}>", rule_name));
                }
                Ok(MatchSignal::Fail)
            };
        }

        // Merge subrule high-water mark into the enclosing matcher:
        // - On failure: always merge non-empty expectations (or fall back to `<rule>`).
        // - On success: only merge if an inner branch reached strictly past `end`
        //   (never pollute `end` with `*`/`+` termination probes from `<ident>`).
        if self.suppress_failures == 0 {
            let should_merge = match sig {
                MatchSignal::Matched(end) => {
                    sub_furthest_pos > end && !sub_furthest_expected.is_empty()
                }
                MatchSignal::Fail | MatchSignal::CutAlt | MatchSignal::CutRule => {
                    !sub_furthest_expected.is_empty()
                }
            };
            if should_merge {
                if sub_furthest_pos > self.furthest_pos {
                    self.furthest_pos = sub_furthest_pos;
                    self.furthest_rule = sub_furthest_rule.clone();
                    self.furthest_expected = sub_furthest_expected.clone();
                } else if sub_furthest_pos == self.furthest_pos {
                    if self.furthest_expected.is_empty() && !sub_furthest_rule.is_empty() {
                        self.furthest_rule = sub_furthest_rule.clone();
                    }
                    for item in &sub_furthest_expected {
                        if self.furthest_expected.len() < 12
                            && !self.furthest_expected.contains(item)
                        {
                            self.furthest_expected.push(item.clone());
                        }
                    }
                }
            } else if !matches!(sig, MatchSignal::Matched(_)) {
                self.note_failure_desc(pos, format!("<{}>", rule_name));
            }
        }

        match sig {
            MatchSignal::Matched(end) => {
                if silent {
                    self.rewind(sub_mark);
                    return Ok(MatchSignal::Matched(end));
                }
                let node_start = sub_cap_start.unwrap_or(pos).clamp(pos, end);
                let node_end = sub_cap_end.unwrap_or(end).clamp(node_start, end);
                let mut sub_caps = BTreeMap::new();
                let mut sub_caps_all: BTreeMap<String, Vec<(usize, usize)>> = BTreeMap::new();
                for (k, s, e) in self.cap_trail.drain(sub_mark.cap_len..) {
                    sub_caps_all.entry(k.clone()).or_default().push((s, e));
                    sub_caps.insert(k, (s, e));
                }
                self.pos_trail.truncate(sub_mark.pos_len);
                let sub_children: Vec<SpanNode> =
                    self.child_trail.drain(sub_mark.child_len..).collect();

                if self.record_trace {
                    let mat_caps: BTreeMap<String, String> = sub_caps
                        .iter()
                        .map(|(k, &(s, e))| (k.clone(), self.input[s..e].to_string()))
                        .collect();
                    self.push_trace(TraceEvent {
                        kind: TraceEventKind::Match,
                        rule: rule_name.to_string(),
                        depth: depth + 1,
                        offset: node_start,
                        end: node_end,
                        detail: self.input[node_start..node_end].to_string(),
                        captures: mat_caps,
                    })?;
                }
                self.push_cap(rule_name.to_string(), node_start, node_end)?;
                self.push_child(SpanNode {
                    rule: rule_name.to_string(),
                    alias: None,
                    start: node_start,
                    end: node_end,
                    captures: sub_caps,
                    captures_all: sub_caps_all,
                    children: sub_children,
                })?;
                Ok(MatchSignal::Matched(end))
            }
            MatchSignal::Fail | MatchSignal::CutAlt | MatchSignal::CutRule => {
                self.rewind(sub_mark);
                if self.record_trace && !silent {
                    let detail = if sub_furthest_expected.is_empty() {
                        String::new()
                    } else {
                        format!("expected {}", sub_furthest_expected.join(" or "))
                    };
                    self.push_trace(TraceEvent {
                        kind: TraceEventKind::Fail,
                        rule: rule_name.to_string(),
                        depth: depth + 1,
                        offset: pos,
                        end: sub_furthest_pos.max(pos),
                        detail,
                        captures: BTreeMap::new(),
                    })?;
                }
                // `:::` cuts the enclosing rule and converts to soft `Fail` for the caller;
                // `::` inside a subrule also stops at the subrule boundary.
                Ok(MatchSignal::Fail)
            }
        }
    }

    /// Continuation-passing matcher that threads `k` through sequences,
    /// positional/named captures, alternations, cuts, and quantified groups.
    pub(super) fn match_with_k(
        &mut self,
        node: &RxNode,
        pos: usize,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, usize) -> Result<MatchSignal, RegexRuntimeError>,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        self.tick()?;
        if self.cps_depth >= MAX_CPS_DEPTH {
            return Err(RegexRuntimeError::MaxDepthExceeded);
        }
        self.cps_depth += 1;
        let res = self.match_with_k_inner(node, pos, depth, k);
        self.cps_depth -= 1;
        res
    }

    pub(super) fn match_with_k_inner(
        &mut self,
        node: &RxNode,
        pos: usize,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, usize) -> Result<MatchSignal, RegexRuntimeError>,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        match node {
            RxNode::Seq(items) => self.match_seq_with_k(items, 0, pos, depth, k),
            RxNode::PosCapture(inner) => {
                let start = pos;
                let m = self.mark();
                let res = self.match_with_k(inner, pos, depth, &mut |eng, mid| {
                    let cap_mark = eng.mark();
                    eng.push_pos(start, mid)?;
                    let r = k(eng, mid)?;
                    if !matches!(r, MatchSignal::Matched(_)) {
                        eng.rewind(cap_mark);
                    }
                    Ok(r)
                })?;
                if !matches!(res, MatchSignal::Matched(_)) {
                    self.rewind(m);
                }
                Ok(res)
            }
            RxNode::NamedCapture(name, inner) => {
                let start = pos;
                let name = name.clone();
                let m = self.mark();
                let res = self.match_with_k(inner, pos, depth, &mut |eng, mid| {
                    let cap_mark = eng.mark();
                    let mut tagged_indices = Vec::new();
                    for (idx, child) in eng.child_trail[m.child_len..].iter_mut().enumerate() {
                        if child.alias.is_none() {
                            child.alias = Some(name.clone());
                            tagged_indices.push(m.child_len + idx);
                        }
                    }
                    eng.push_cap(name.clone(), start, mid)?;
                    let r = k(eng, mid)?;
                    if !matches!(r, MatchSignal::Matched(_)) {
                        eng.rewind(cap_mark);
                        for idx in tagged_indices {
                            if let Some(child) = eng.child_trail.get_mut(idx) {
                                child.alias = None;
                            }
                        }
                    }
                    Ok(r)
                })?;
                if !matches!(res, MatchSignal::Matched(_)) {
                    self.rewind(m);
                }
                Ok(res)
            }
            RxNode::WithFlags { flags, body } => {
                let prev = self.flags;
                let new_flags = *flags;
                self.flags = new_flags;
                let res = self.match_with_k(body, pos, depth, &mut |eng, mid| {
                    eng.flags = prev;
                    let r = k(eng, mid)?;
                    if !matches!(r, MatchSignal::Matched(_)) {
                        eng.flags = new_flags;
                    }
                    Ok(r)
                });
                self.flags = prev;
                res
            }
            RxNode::ProtoDispatch => {
                let cands = self.proto_candidates();
                if cands.is_empty() {
                    return Ok(MatchSignal::Fail);
                }
                let prev_trace = self.record_trace;
                let saved_furthest_pos = self.furthest_pos;
                let saved_furthest_rule = self.furthest_rule.clone();
                let saved_furthest_expected = self.furthest_expected.clone();
                let saved_committed = self.committed_fail.clone();
                self.record_trace = false;

                let mut ranked: Vec<(usize, usize, usize)> = Vec::with_capacity(cands.len());
                let probe_res: Result<(), RegexRuntimeError> = (|| {
                    for (ci, cname) in cands.iter().enumerate() {
                        let Some(prog) = self.grammar.get(cname).cloned() else {
                            continue;
                        };
                        let pm = self.mark();
                        let prev_flags = self.flags;
                        let prev_rule =
                            core::mem::replace(&mut self.current_rule, cname.clone());
                        self.flags = prog.flags;
                        self.param_stack.push(Vec::new());
                        let probed = self.probe_declarative_prefix(
                            &prog.root,
                            pos,
                            depth + 1,
                            LtmScore::zero(),
                        );
                        self.param_stack.pop();
                        self.flags = prev_flags;
                        self.current_rule = prev_rule;
                        self.rewind(pm);
                        if let Some((_, score)) = probed? {
                            ranked.push((score.decl_len, score.lit_prefix, ci));
                        }
                    }
                    Ok(())
                })();
                self.record_trace = prev_trace;
                probe_res?;

                if ranked.is_empty() {
                    self.committed_fail = saved_committed;
                    return Ok(MatchSignal::Fail);
                }
                self.furthest_pos = saved_furthest_pos;
                self.furthest_rule = saved_furthest_rule;
                self.furthest_expected = saved_furthest_expected;
                self.committed_fail = saved_committed.clone();

                ranked.sort_by(|a, b| {
                    b.0.cmp(&a.0)
                        .then_with(|| b.1.cmp(&a.1))
                        .then_with(|| a.2.cmp(&b.2))
                });

                let m = self.mark();
                for &(_, _, ci) in &ranked {
                    let cname = &cands[ci];
                    let sig = self.match_subrule(cname, false, false, false, &[], pos, depth)?;
                    match sig {
                        MatchSignal::Matched(mid) => {
                            let r = k(self, mid)?;
                            if matches!(r, MatchSignal::Matched(_)) {
                                return Ok(r);
                            }
                            self.rewind(m);
                            if self.flags.ratchet {
                                return Ok(MatchSignal::Fail);
                            }
                        }
                        MatchSignal::CutAlt => {
                            self.rewind(m);
                            return Ok(MatchSignal::Fail);
                        }
                        MatchSignal::CutRule => {
                            self.rewind(m);
                            return Ok(MatchSignal::CutRule);
                        }
                        MatchSignal::Fail => {
                            self.rewind(m);
                        }
                    }
                }
                Ok(MatchSignal::Fail)
            }
            RxNode::AltOrdered(branches) => {
                let m = self.mark();
                let saved_committed = self.committed_fail.clone();
                for b in branches {
                    let mut body_matched = false;
                    let sig = self.match_with_k(b, pos, depth, &mut |eng, mid| {
                        body_matched = true;
                        // Branch body succeeded; any earlier abandoned inner cut is superseded.
                        if eng.committed_fail.as_ref().is_some_and(|(p, _, _)| *p < mid) {
                            eng.committed_fail = saved_committed.clone();
                        }
                        k(eng, mid)
                    })?;
                    match sig {
                        MatchSignal::Matched(end) => return Ok(MatchSignal::Matched(end)),
                        MatchSignal::Fail => {
                            self.rewind(m);
                            if self.flags.ratchet && body_matched {
                                return Ok(MatchSignal::Fail);
                            }
                        }
                        MatchSignal::CutAlt => {
                            self.rewind(m);
                            return Ok(MatchSignal::Fail);
                        }
                        MatchSignal::CutRule => {
                            self.rewind(m);
                            return Ok(MatchSignal::CutRule);
                        }
                    }
                }
                Ok(MatchSignal::Fail)
            }
            RxNode::AltLongest(branches) => {
                // True Raku S05 Longest-Token Matching (`|`):
                // 1. Probe each branch's declarative prefix without emitting
                //    speculative trace events, computing `(decl_len, lit_prefix)`.
                // 2. Rank surviving branches by:
                //      (decl_len DESC, lit_prefix DESC, declaration_order ASC).
                // 3. If ALL branches fail probing, preserve probe failures for
                //    exact farthest-failure diagnostics.
                // 4. Execute ranked branches via CPS `k` (honoring `::`, `:::`,
                //    and `:r` ratchet cuts).
                let prev_trace = self.record_trace;
                let saved_furthest_pos = self.furthest_pos;
                let saved_furthest_rule = self.furthest_rule.clone();
                let saved_furthest_expected = self.furthest_expected.clone();
                let saved_committed = self.committed_fail.clone();
                self.record_trace = false;

                let mut ranked: Vec<(usize, usize, usize)> = Vec::with_capacity(branches.len());
                let probe_res: Result<(), RegexRuntimeError> = (|| {
                    for (bi, b) in branches.iter().enumerate() {
                        let pm = self.mark();
                        let probed =
                            self.probe_declarative_prefix(b, pos, depth, LtmScore::zero())?;
                        self.rewind(pm);
                        if let Some((_, score)) = probed {
                            ranked.push((score.decl_len, score.lit_prefix, bi));
                        }
                    }
                    Ok(())
                })();

                self.record_trace = prev_trace;
                probe_res?;

                if ranked.is_empty() {
                    // Keep the probe failure expectations so the error reports
                    // every branch token that could have started at `pos`.
                    self.committed_fail = saved_committed;
                    return Ok(MatchSignal::Fail);
                }

                // At least one branch matched its declarative prefix; restore
                // pre-probe failure state so real execution records clean errors.
                self.furthest_pos = saved_furthest_pos;
                self.furthest_rule = saved_furthest_rule;
                self.furthest_expected = saved_furthest_expected;
                self.committed_fail = saved_committed.clone();

                ranked.sort_by(|a, b| {
                    b.0.cmp(&a.0)
                        .then_with(|| b.1.cmp(&a.1))
                        .then_with(|| a.2.cmp(&b.2))
                });

                if self.record_trace && ranked.len() > 1 {
                    let (w_decl, w_lit, w_idx) = ranked[0];
                    let caps = self.current_trace_captures();
                    self.push_trace(TraceEvent {
                        kind: TraceEventKind::Ltm,
                        rule: "<ltm>".to_string(),
                        depth,
                        offset: pos,
                        end: pos + w_decl,
                        detail: format!(
                            "branch #{} won (decl={}, lit={}) over {} alt(s)",
                            w_idx,
                            w_decl,
                            w_lit,
                            ranked.len() - 1
                        ),
                        captures: caps,
                    })?;
                }

                let m = self.mark();
                for (rank_pos, &(_, _, bi)) in ranked.iter().enumerate() {
                    if rank_pos > 0 && self.record_trace {
                        let caps = self.current_trace_captures();
                        self.push_trace(TraceEvent {
                            kind: TraceEventKind::Backtrack,
                            rule: "<ltm>".to_string(),
                            depth,
                            offset: pos,
                            end: pos,
                            detail: format!("try branch #{}", bi),
                            captures: caps,
                        })?;
                    }
                    let mut body_matched = false;
                    let sig = self.match_with_k(&branches[bi], pos, depth, &mut |eng, mid| {
                        body_matched = true;
                        if eng.committed_fail.as_ref().is_some_and(|(p, _, _)| *p < mid) {
                            eng.committed_fail = saved_committed.clone();
                        }
                        k(eng, mid)
                    })?;
                    match sig {
                        MatchSignal::Matched(end) => return Ok(MatchSignal::Matched(end)),
                        MatchSignal::CutAlt => {
                            self.rewind(m);
                            return Ok(MatchSignal::Fail);
                        }
                        MatchSignal::CutRule => {
                            self.rewind(m);
                            return Ok(MatchSignal::CutRule);
                        }
                        MatchSignal::Fail => {
                            self.rewind(m);
                            if self.flags.ratchet && body_matched {
                                return Ok(MatchSignal::Fail);
                            }
                        }
                    }
                }
                Ok(MatchSignal::Fail)
            }
            RxNode::Quant {
                body,
                min,
                max,
                mode,
                sep,
                trailing_sep,
                body_backtracks,
                sep_backtracks,
            } => self.match_quant_with_k(
                body,
                *min,
                *max,
                *mode,
                sep.as_deref(),
                *trailing_sep,
                *body_backtracks,
                *sep_backtracks,
                pos,
                depth,
                k,
            ),
            other => {
                let m = self.mark();
                match self.match_node(other, pos, depth)? {
                    MatchSignal::Matched(mid) => {
                        let r = k(self, mid)?;
                        if !matches!(r, MatchSignal::Matched(_)) {
                            self.rewind(m);
                        }
                        Ok(r)
                    }
                    fail => {
                        self.rewind(m);
                        Ok(fail)
                    }
                }
            }
        }
    }

}
