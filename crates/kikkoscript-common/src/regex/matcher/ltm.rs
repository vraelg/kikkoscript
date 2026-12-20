use alloc::{format, string::ToString, vec::Vec};
use super::{LtmScore, MatchSignal, Matcher, SubruleArgs, MAX_CPS_DEPTH};
use crate::regex::{
    ast::{builtin_class_name, BuiltinClass, QuantMode, RxNode},
    types::RegexRuntimeError,
};

impl<'a> Matcher<'a> {
    /// Probes the Raku S05 declarative prefix of `node` starting at `pos`
    /// without emitting trace events, returning the best reachable
    /// `(end_pos, LtmScore)` before any frugal/lazy quantifier or cut barrier.
    pub(super) fn probe_declarative_prefix(
        &mut self,
        node: &RxNode,
        pos: usize,
        depth: usize,
        score: LtmScore,
    ) -> Result<Option<(usize, LtmScore)>, RegexRuntimeError> {
        self.tick()?;
        match node {
            RxNode::Empty | RxNode::CaptureStart | RxNode::CaptureEnd => Ok(Some((pos, score))),
            RxNode::Commit | RxNode::CommitRule => Ok(Some((
                pos,
                LtmScore {
                    terminated: true,
                    ..score
                },
            ))),
            RxNode::Anchor(anchor) => {
                if self.check_anchor(*anchor, pos)? {
                    Ok(Some((pos, score)))
                } else {
                    self.note_failure(pos, node);
                    Ok(None)
                }
            }
            RxNode::ParamEq {
                index,
                rhs,
                positive,
            } => {
                if self.eval_param_eq(*index, rhs, *positive)? {
                    Ok(Some((pos, score)))
                } else {
                    Ok(None)
                }
            }
            RxNode::Lookahead { positive, body } => {
                let m = self.mark();
                let saved_committed = self.committed_fail.clone();
                let saved_goal = self.goal_fail.clone();
                let saved_end = core::mem::replace(&mut self.match_end, self.input.len());
                self.suppress_failures += 1;
                let res = self.match_node(body, pos, depth);
                self.suppress_failures -= 1;
                self.match_end = saved_end;
                self.rewind(m);
                self.committed_fail = saved_committed;
                self.goal_fail = saved_goal;
                let matched = matches!(res?, MatchSignal::Matched(_));
                if matched == *positive {
                    Ok(Some((pos, score)))
                } else {
                    Ok(None)
                }
            }
            RxNode::Lookbehind { positive, body } => {
                let matched = self.match_lookbehind(body, pos, depth)?;
                if matched == *positive {
                    Ok(Some((pos, score)))
                } else {
                    Ok(None)
                }
            }
            RxNode::WithFlags { flags, body } => {
                let prev = self.flags;
                self.flags = *flags;
                let res = self.probe_declarative_prefix(body, pos, depth, score);
                self.flags = prev;
                res
            }
            RxNode::ProtoDispatch => {
                if depth >= self.max_depth {
                    return Err(RegexRuntimeError::MaxDepthExceeded);
                }
                if let (Some(cg), Some(cur_rid)) = (self.compiled, self.current_rule_id) {
                    let cands = cg.proto_candidates(cur_rid);
                    let mut best: Option<(usize, LtmScore)> = None;
                    let mut match_count = 0usize;
                    for &cid in cands {
                        let crule = cg.rule(cid);
                        if !self.first_set_may_match_at(crule.first_set, pos) {
                            continue;
                        }
                        let prev_flags = self.flags;
                        let prev_rid = self.current_rule_id.replace(cid);
                        self.flags = crule.program.flags;
                        let fwd = self.param_stack.last().cloned().flatten();
                        self.param_stack.push(fwd);
                        let cand = self.probe_declarative_prefix(
                            &crule.program.root,
                            pos,
                            depth + 1,
                            score,
                        );
                        self.param_stack.pop();
                        self.flags = prev_flags;
                        self.current_rule_id = prev_rid;
                        if let Some(c) = cand? {
                            match_count += 1;
                            if best.is_none_or(|(_, cur)| c.1.key() > cur.key()) {
                                best = Some(c);
                            }
                        }
                    }
                    if match_count > 1 {
                        if let Some((end, mut s)) = best {
                            s.terminated = true;
                            return Ok(Some((end, s)));
                        }
                    }
                    return Ok(best);
                }
                let cands = self.proto_candidates();
                let mut best: Option<(usize, LtmScore)> = None;
                let mut match_count = 0usize;
                for cname in &cands {
                    let Some(prog) = self.grammar.get(cname).cloned() else {
                        continue;
                    };
                    let prev_flags = self.flags;
                    let prev_rule =
                        core::mem::replace(&mut self.current_rule, cname.clone());
                    self.flags = prog.flags;
                    let fwd = self.param_stack.last().cloned().flatten();
                    self.param_stack.push(fwd);
                    let cand = self.probe_declarative_prefix(&prog.root, pos, depth + 1, score);
                    self.param_stack.pop();
                    self.flags = prev_flags;
                    self.current_rule = prev_rule;
                    if let Some(c) = cand? {
                        match_count += 1;
                        if best.is_none_or(|(_, cur)| c.1.key() > cur.key()) {
                            best = Some(c);
                        }
                    }
                }
                if match_count > 1 {
                    if let Some((end, mut s)) = best {
                        s.terminated = true;
                        return Ok(Some((end, s)));
                    }
                }
                Ok(best)
            }
            RxNode::Literal(lit) => match self.match_literal(lit, pos)? {
                Some(end) => {
                    let consumed = end - pos;
                    let mut next_score = score;
                    next_score.decl_len += consumed;
                    if next_score.still_lit {
                        next_score.lit_prefix += consumed;
                    }
                    Ok(Some((end, next_score)))
                }
                None => {
                    self.note_failure(pos, node);
                    Ok(None)
                }
            },
            RxNode::ParamRef(idx) => {
                let Some(lit) = self.current_param(*idx).map(str::to_string) else {
                    return Ok(None);
                };
                match self.match_literal(&lit, pos)? {
                    Some(end) => {
                        let consumed = end - pos;
                        let mut next_score = score;
                        next_score.decl_len += consumed;
                        if next_score.still_lit {
                            next_score.lit_prefix += consumed;
                        }
                        Ok(Some((end, next_score)))
                    }
                    None => {
                        self.note_failure_desc(pos, format!("'{}'", lit));
                        Ok(None)
                    }
                }
            }
            RxNode::Backref(idx) => {
                let Some(lit) = self.current_backref(*idx) else {
                    return Ok(Some((
                        pos,
                        LtmScore {
                            terminated: true,
                            ..score
                        },
                    )));
                };
                match self.match_literal(lit, pos)? {
                    Some(end) => {
                        let consumed = end - pos;
                        Ok(Some((
                            end,
                            LtmScore {
                                decl_len: score.decl_len + consumed,
                                lit_prefix: score.lit_prefix,
                                still_lit: false,
                                terminated: score.terminated,
                            },
                        )))
                    }
                    None => {
                        self.note_failure_desc(
                            pos,
                            format!("'{}'", crate::regex::ast::sanitize_display_snippet(lit)),
                        );
                        Ok(None)
                    }
                }
            }
            RxNode::AnyChar
            | RxNode::LogicalNewline
            | RxNode::NotNewline
            | RxNode::Builtin(_)
            | RxNode::CharBuiltin(_)
            | RxNode::NegBuiltin(_)
            | RxNode::Class(_)
            | RxNode::CompositeClass(_)
            | RxNode::SigSpace => {
                if let RxNode::Builtin(cls) = node {
                    if *cls != BuiltinClass::Ws {
                        let name = builtin_class_name(*cls);
                        if let Some(prog) = self.grammar.get(name).cloned() {
                            if depth >= self.max_depth {
                                return Err(RegexRuntimeError::MaxDepthExceeded);
                            }
                            let prev_flags = self.flags;
                            self.flags = prog.flags;
                            self.param_stack.push(None);
                            let res =
                                self.probe_declarative_prefix(&prog.root, pos, depth + 1, score);
                            self.param_stack.pop();
                            self.flags = prev_flags;
                            return res;
                        }
                    }
                }
                let m = self.mark();
                let sig = self.match_node(node, pos, depth)?;
                self.rewind(m);
                match sig {
                    MatchSignal::Matched(end) => {
                        let consumed = end - pos;
                        Ok(Some((
                            end,
                            LtmScore {
                                decl_len: score.decl_len + consumed,
                                lit_prefix: score.lit_prefix,
                                still_lit: false,
                                terminated: score.terminated,
                            },
                        )))
                    }
                    _ => Ok(None),
                }
            }
            RxNode::PosCapture(_, inner) | RxNode::NamedCapture(_, inner) => {
                self.probe_declarative_prefix(inner, pos, depth, score)
            }
            RxNode::Seq(items) => self.probe_seq_declarative(items, 0, pos, depth, score),
            RxNode::AltOrdered(branches) => {
                // Raku S05: `||` is procedural (first matching branch wins and
                // terminates the declarative prefix so outer `Seq` probing never
                // over-scores later branches or drops backtracking alternatives).
                for b in branches {
                    if let Some((end, mut cand)) =
                        self.probe_declarative_prefix(b, pos, depth, score)?
                    {
                        cand.terminated = true;
                        return Ok(Some((end, cand)));
                    }
                }
                Ok(None)
            }
            RxNode::AltLongest(branches) => {
                let mut best: Option<(usize, LtmScore)> = None;
                let mut match_count = 0usize;
                for b in branches {
                    if let Some(cand) = self.probe_declarative_prefix(b, pos, depth, score)? {
                        match_count += 1;
                        let better = match best {
                            None => true,
                            Some((_, cur)) => cand.1.key() > cur.key(),
                        };
                        if better {
                            best = Some(cand);
                        }
                    }
                }
                // If multiple branches matched (potential backtracking across
                // alternatives for an outer `Seq`), terminate declarative probing
                // here so an outer item never drops a valid shorter alternative.
                if match_count > 1 {
                    if let Some((end, mut s)) = best {
                        s.terminated = true;
                        return Ok(Some((end, s)));
                    }
                }
                Ok(best)
            }
            RxNode::ConjOrdered(branches) => {
                if branches.is_empty() {
                    return Ok(Some((pos, score)));
                }
                // Raku S05: `&&` is procedural; probe branch 0 and verify remaining
                // branches can start at `pos`, terminating the declarative prefix.
                let m0 = self.mark();
                let first = self.probe_declarative_prefix(&branches[0], pos, depth, score)?;
                self.rewind(m0);
                let Some((end0, mut s0)) = first else {
                    return Ok(None);
                };
                for b in &branches[1..] {
                    let mb = self.mark();
                    let ok = self
                        .probe_declarative_prefix(b, pos, depth, LtmScore::zero())?
                        .is_some();
                    self.rewind(mb);
                    if !ok {
                        return Ok(None);
                    }
                }
                s0.terminated = true;
                Ok(Some((end0, s0)))
            }
            RxNode::ConjLongest(branches) => {
                if branches.is_empty() {
                    return Ok(Some((pos, score)));
                }
                let mut probed: Vec<(usize, LtmScore)> = Vec::with_capacity(branches.len());
                for b in branches {
                    let mb = self.mark();
                    let cand = self.probe_declarative_prefix(b, pos, depth, LtmScore::zero())?;
                    self.rewind(mb);
                    let Some(c) = cand else {
                        return Ok(None);
                    };
                    probed.push(c);
                }
                let min_end = probed.iter().map(|(e, _)| *e).min().unwrap_or(pos);
                let min_decl = min_end.saturating_sub(pos);
                let all_same_end = probed.iter().all(|(e, _)| *e == min_end);
                let any_terminated = probed.iter().any(|(_, s)| s.terminated);
                let best_lit_inc = probed
                    .iter()
                    .map(|(_, s)| s.lit_prefix.min(min_decl))
                    .max()
                    .unwrap_or(0);
                let any_full_lit = probed
                    .iter()
                    .any(|(_, s)| s.still_lit && s.lit_prefix >= min_decl);
                Ok(Some((
                    min_end,
                    LtmScore {
                        decl_len: score.decl_len + min_decl,
                        lit_prefix: if score.still_lit {
                            score.lit_prefix + best_lit_inc
                        } else {
                            score.lit_prefix
                        },
                        still_lit: score.still_lit && any_full_lit,
                        terminated: score.terminated || any_terminated || !all_same_end,
                    },
                )))
            }
            RxNode::Goal { open, .. } => {
                // Raku S05: `open ~ goal inner` is declarative through `open` and
                // procedural at the `~` goal boundary so outer LTM always runs the
                // branch once `open` matches (preserving expected-closer diagnostics).
                let Some((after_open, mut s)) =
                    self.probe_declarative_prefix(open, pos, depth, score)?
                else {
                    return Ok(None);
                };
                s.terminated = true;
                Ok(Some((after_open, s)))
            }
            RxNode::Quant {
                mode: QuantMode::Lazy,
                ..
            } => Ok(Some((
                pos,
                LtmScore {
                    terminated: true,
                    ..score
                },
            ))),
            RxNode::Quant {
                body,
                min,
                max,
                sep,
                trailing_sep,
                ..
            } => {
                let is_fixed_lit = matches!(body.as_ref(), RxNode::Literal(_))
                    && sep.is_none()
                    && *max == Some(*min);
                let mut cur_pos = pos;
                let mut cur_score = LtmScore {
                    still_lit: score.still_lit && is_fixed_lit,
                    ..score
                };
                let mut best: Option<(usize, LtmScore)> = None;
                let mut valid_counts = 0usize;
                let mut count = 0usize;
                let mut hit_barrier = false;
                if *min == 0 {
                    best = Some((cur_pos, cur_score));
                    valid_counts += 1;
                }
                let mut broke_on_zero_progress = false;
                while max.is_none_or(|m| count < m) {
                    self.tick()?;
                    let mut trailing_cand: Option<(usize, LtmScore)> = None;
                    let mut probed_sep = false;
                    let (iter_pos, iter_score) = if count > 0 {
                        if let Some(sep_node) = sep.as_deref() {
                            probed_sep = true;
                            match self.probe_declarative_prefix(
                                sep_node, cur_pos, depth, cur_score,
                            )? {
                                Some((after_sep, mut sep_score)) => {
                                    if !is_fixed_lit {
                                        sep_score.lit_prefix = score.lit_prefix;
                                        sep_score.still_lit = false;
                                    }
                                    if sep_score.terminated {
                                        if *trailing_sep && count >= *min {
                                            hit_barrier = true;
                                            if best.is_none_or(|(_, cur)| {
                                                sep_score.key() > cur.key()
                                            }) {
                                                best = Some((after_sep, sep_score));
                                            }
                                        } else {
                                            let probe_score = LtmScore {
                                                terminated: false,
                                                ..sep_score
                                            };
                                            if let Some((after_body, mut body_score)) = self
                                                .probe_declarative_prefix(
                                                    body,
                                                    after_sep,
                                                    depth,
                                                    probe_score,
                                                )?
                                            {
                                                if !is_fixed_lit {
                                                    body_score.lit_prefix = score.lit_prefix;
                                                    body_score.still_lit = false;
                                                }
                                                body_score.terminated = true;
                                                if count + 1 >= *min {
                                                    hit_barrier = true;
                                                    if best.is_none_or(|(_, cur)| {
                                                        body_score.key() > cur.key()
                                                    }) {
                                                        best = Some((after_body, body_score));
                                                    }
                                                }
                                            }
                                        }
                                        break;
                                    }
                                    if *trailing_sep {
                                        trailing_cand = Some((after_sep, sep_score));
                                    }
                                    (after_sep, sep_score)
                                }
                                None => break,
                            }
                        } else {
                            (cur_pos, cur_score)
                        }
                    } else {
                        (cur_pos, cur_score)
                    };
                    match self.probe_declarative_prefix(body, iter_pos, depth, iter_score)? {
                        Some((after_body, mut body_score)) => {
                            if !is_fixed_lit {
                                body_score.lit_prefix = score.lit_prefix;
                                body_score.still_lit = false;
                            }
                            count += 1;
                            if body_score.terminated {
                                hit_barrier = true;
                                if best.is_none_or(|(_, cur)| body_score.key() > cur.key()) {
                                    best = Some((after_body, body_score));
                                }
                                break;
                            }
                            if count >= *min {
                                valid_counts += 1;
                                if best.is_none_or(|(_, cur)| body_score.key() > cur.key()) {
                                    best = Some((after_body, body_score));
                                }
                            }
                            if after_body == cur_pos {
                                cur_score = body_score;
                                if count >= *min {
                                    broke_on_zero_progress = true;
                                    break;
                                }
                                if sep.is_none() || probed_sep {
                                    count = *min;
                                    valid_counts += 1;
                                    if best.is_none_or(|(_, cur)| body_score.key() > cur.key()) {
                                        best = Some((after_body, body_score));
                                    }
                                    broke_on_zero_progress = true;
                                    break;
                                }
                            } else {
                                cur_pos = after_body;
                                cur_score = body_score;
                            }
                        }
                        None => {
                            if count >= *min {
                                if let Some((after_sep, sep_score)) = trailing_cand {
                                    valid_counts += 1;
                                    if best.is_none_or(|(_, cur)| sep_score.key() > cur.key()) {
                                        best = Some((after_sep, sep_score));
                                    }
                                }
                            }
                            break;
                        }
                    }
                }
                if !hit_barrier
                    && count > 0
                    && count >= *min
                    && *trailing_sep
                    && (*max == Some(count) || broke_on_zero_progress)
                {
                    if let Some(sep_node) = sep.as_deref() {
                        if let Some((after_sep, mut sep_score)) =
                            self.probe_declarative_prefix(sep_node, cur_pos, depth, cur_score)?
                        {
                            if !is_fixed_lit {
                                sep_score.lit_prefix = score.lit_prefix;
                                sep_score.still_lit = false;
                            }
                            valid_counts += 1;
                            if best.is_none_or(|(_, cur)| sep_score.key() > cur.key()) {
                                best = Some((after_sep, sep_score));
                            }
                        }
                    }
                }
                if valid_counts > 1 {
                    if let Some((end, mut s)) = best {
                        s.terminated = true;
                        return Ok(Some((end, s)));
                    }
                }
                Ok(best)
            }
            RxNode::Subrule {
                name,
                zero_width,
                negated,
                args,
                ..
            } => {
                if *zero_width {
                    let m = self.mark();
                    let sig = self.match_subrule(
                        name,
                        true,
                        true,
                        *negated,
                        SubruleArgs::Eval(args),
                        pos,
                        depth,
                    )?;
                    self.rewind(m);
                    return if matches!(sig, MatchSignal::Matched(_)) {
                        Ok(Some((pos, score)))
                    } else {
                        Ok(None)
                    };
                }
                if depth >= self.max_depth {
                    return Err(RegexRuntimeError::MaxDepthExceeded);
                }
                if let Some(cg) = self.compiled {
                    if let Some(rid) = cg.rule_id(name) {
                        let crule = cg.rule(rid);
                        if args.is_empty() && !self.first_set_may_match_at(crule.first_set, pos) {
                            return Ok(None);
                        }
                        let Some(eval_args) = self.eval_param_frame(SubruleArgs::Eval(args))? else {
                            return Ok(None);
                        };
                        let prev_flags = self.flags;
                        let prev_rid = self.current_rule_id.replace(rid);
                        self.flags = crule.program.flags;
                        self.param_stack.push(eval_args);
                        let res = self.probe_declarative_prefix(
                            &crule.program.root,
                            pos,
                            depth + 1,
                            score,
                        );
                        self.param_stack.pop();
                        self.flags = prev_flags;
                        self.current_rule_id = prev_rid;
                        return res;
                    }
                }
                let Some(prog) = self.grammar.get(name).cloned() else {
                    if args.is_empty() {
                        if let Some(cls) = BuiltinClass::from_name(name) {
                            let m = self.mark();
                            let matched = self.match_builtin(cls, pos)?;
                            self.rewind(m);
                            return Ok(matched.map(|end| {
                                let consumed = end - pos;
                                (
                                    end,
                                    LtmScore {
                                        decl_len: score.decl_len + consumed,
                                        lit_prefix: score.lit_prefix,
                                        still_lit: false,
                                        terminated: score.terminated,
                                    },
                                )
                            }));
                        }
                    }
                    return Err(RegexRuntimeError::MissingRule(name.clone()));
                };
                let Some(eval_args) = self.eval_param_frame(SubruleArgs::Eval(args))? else {
                    return Ok(None);
                };
                let prev_flags = self.flags;
                let prev_rule = core::mem::replace(&mut self.current_rule, name.clone());
                self.flags = prog.flags;
                self.param_stack.push(eval_args);
                let res = self.probe_declarative_prefix(&prog.root, pos, depth + 1, score);
                self.param_stack.pop();
                self.flags = prev_flags;
                self.current_rule = prev_rule;
                res
            }
        }
    }

    pub(super) fn probe_seq_declarative(
        &mut self,
        items: &[RxNode],
        start_idx: usize,
        start_pos: usize,
        depth: usize,
        start_score: LtmScore,
    ) -> Result<Option<(usize, LtmScore)>, RegexRuntimeError> {
        let mut idx = start_idx;
        let mut pos = start_pos;
        let mut score = start_score;
        while idx < items.len() {
            if score.terminated {
                return Ok(Some((pos, score)));
            }
            match &items[idx] {
                // Raku S05: cut/commit (`::` / `:::`) and frugal/lazy quantifiers end the declarative prefix.
                RxNode::Commit | RxNode::CommitRule => {
                    score.terminated = true;
                    return Ok(Some((pos, score)));
                }
                RxNode::Quant {
                    mode: QuantMode::Lazy,
                    ..
                } => {
                    score.terminated = true;
                    return Ok(Some((pos, score)));
                }
                RxNode::Quant {
                    body,
                    min,
                    max,
                    mode,
                    sep,
                    trailing_sep,
                    ..
                } => {
                    if self.cps_depth >= MAX_CPS_DEPTH {
                        return Err(RegexRuntimeError::MaxDepthExceeded);
                    }
                    let is_fixed_lit = matches!(body.as_ref(), RxNode::Literal(_))
                        && sep.is_none()
                        && *max == Some(*min);
                    let mut cur_pos = pos;
                    let mut cur_score = LtmScore {
                        still_lit: score.still_lit && is_fixed_lit,
                        ..score
                    };
                    let mut candidates: Vec<(usize, LtmScore)> = Vec::new();
                    let mut barrier_best: Option<(usize, LtmScore)> = None;
                    let mut count = 0usize;
                    let mut hit_barrier = false;

                    if *min == 0 {
                        self.charge_alloc(core::mem::size_of::<(usize, LtmScore)>())?;
                        candidates.push((cur_pos, cur_score));
                    }

                    let mut broke_on_zero_progress = false;
                    while max.is_none_or(|m| count < m) {
                        self.tick()?;
                        let mut trailing_cand: Option<(usize, LtmScore)> = None;
                        let mut probed_sep = false;
                        let (iter_pos, iter_score) = if count > 0 {
                            if let Some(sep_node) = sep.as_deref() {
                                probed_sep = true;
                                match self.probe_declarative_prefix(
                                    sep_node, cur_pos, depth, cur_score,
                                )? {
                                    Some((after_sep, mut sep_score)) => {
                                        if !is_fixed_lit {
                                            sep_score.lit_prefix = score.lit_prefix;
                                            sep_score.still_lit = false;
                                        }
                                        if sep_score.terminated {
                                            if *trailing_sep && count >= *min {
                                                hit_barrier = true;
                                                if barrier_best.is_none_or(|(_, cur)| {
                                                    sep_score.key() > cur.key()
                                                }) {
                                                    barrier_best = Some((after_sep, sep_score));
                                                }
                                            } else {
                                                let probe_score = LtmScore {
                                                    terminated: false,
                                                    ..sep_score
                                                };
                                                if let Some((after_body, mut body_score)) = self
                                                    .probe_declarative_prefix(
                                                        body,
                                                        after_sep,
                                                        depth,
                                                        probe_score,
                                                    )?
                                                {
                                                    if !is_fixed_lit {
                                                        body_score.lit_prefix = score.lit_prefix;
                                                        body_score.still_lit = false;
                                                    }
                                                    body_score.terminated = true;
                                                    if count + 1 >= *min {
                                                        hit_barrier = true;
                                                        if barrier_best.is_none_or(|(_, cur)| {
                                                            body_score.key() > cur.key()
                                                        }) {
                                                            barrier_best =
                                                                Some((after_body, body_score));
                                                        }
                                                    }
                                                }
                                            }
                                            break;
                                        }
                                        if *trailing_sep {
                                            trailing_cand = Some((after_sep, sep_score));
                                        }
                                        (after_sep, sep_score)
                                    }
                                    None => break,
                                }
                            } else {
                                (cur_pos, cur_score)
                            }
                        } else {
                            (cur_pos, cur_score)
                        };

                        match self.probe_declarative_prefix(body, iter_pos, depth, iter_score)? {
                            Some((after_body, mut body_score)) => {
                                if !is_fixed_lit {
                                    body_score.lit_prefix = score.lit_prefix;
                                    body_score.still_lit = false;
                                }
                                count += 1;
                                if body_score.terminated {
                                    hit_barrier = true;
                                    if barrier_best
                                        .is_none_or(|(_, cur)| body_score.key() > cur.key())
                                    {
                                        barrier_best = Some((after_body, body_score));
                                    }
                                    break;
                                }
                                if count >= *min {
                                    self.charge_alloc(core::mem::size_of::<(usize, LtmScore)>())?;
                                    candidates.push((after_body, body_score));
                                }
                                if after_body == cur_pos {
                                    cur_score = body_score;
                                    if count >= *min {
                                        broke_on_zero_progress = true;
                                        break;
                                    }
                                    if sep.is_none() || probed_sep {
                                        count = *min;
                                        self.charge_alloc(core::mem::size_of::<(
                                            usize,
                                            LtmScore,
                                        )>())?;
                                        candidates.push((after_body, body_score));
                                        broke_on_zero_progress = true;
                                        break;
                                    }
                                } else {
                                    cur_pos = after_body;
                                    cur_score = body_score;
                                }
                            }
                            None => {
                                if count >= *min {
                                    if let Some((after_sep, sep_score)) = trailing_cand {
                                        self.charge_alloc(core::mem::size_of::<(
                                            usize,
                                            LtmScore,
                                        )>())?;
                                        candidates.push((after_sep, sep_score));
                                    }
                                }
                                break;
                            }
                        }
                    }

                    if !hit_barrier
                        && count > 0
                        && count >= *min
                        && *trailing_sep
                        && (*max == Some(count) || broke_on_zero_progress)
                    {
                        if let Some(sep_node) = sep.as_deref() {
                            if let Some((after_sep, mut sep_score)) =
                                self.probe_declarative_prefix(sep_node, cur_pos, depth, cur_score)?
                            {
                                if !is_fixed_lit {
                                    sep_score.lit_prefix = score.lit_prefix;
                                    sep_score.still_lit = false;
                                }
                                if sep_score.terminated {
                                    hit_barrier = true;
                                    if barrier_best
                                        .is_none_or(|(_, cur)| sep_score.key() > cur.key())
                                    {
                                        barrier_best = Some((after_sep, sep_score));
                                    }
                                } else {
                                    self.charge_alloc(core::mem::size_of::<(usize, LtmScore)>())?;
                                    candidates.push((after_sep, sep_score));
                                }
                            }
                        }
                    }

                    let mut best = barrier_best;
                    let mut yields = usize::from(barrier_best.is_some());
                    self.cps_depth += 1;
                    let tail_res: Result<(), RegexRuntimeError> = (|| {
                        match mode {
                            QuantMode::Ratchet => {
                                if !hit_barrier {
                                    if let Some(&(mid, mid_score)) = candidates.last() {
                                        if let Some(done) = self.probe_seq_declarative(
                                            items,
                                            idx + 1,
                                            mid,
                                            depth,
                                            mid_score,
                                        )? {
                                            yields += 1;
                                            if best
                                                .is_none_or(|(_, cur)| done.1.key() > cur.key())
                                            {
                                                best = Some(done);
                                            }
                                        }
                                    }
                                }
                            }
                            _ => {
                                for &(mid, mid_score) in candidates.iter().rev() {
                                    self.tick()?;
                                    if let Some(done) = self.probe_seq_declarative(
                                        items,
                                        idx + 1,
                                        mid,
                                        depth,
                                        mid_score,
                                    )? {
                                        yields += 1;
                                        if best.is_none_or(|(_, cur)| done.1.key() > cur.key()) {
                                            best = Some(done);
                                        }
                                    }
                                }
                            }
                        }
                        Ok(())
                    })();
                    self.cps_depth -= 1;
                    tail_res?;
                    if yields > 1 {
                        if let Some((end, mut s)) = best {
                            s.terminated = true;
                            return Ok(Some((end, s)));
                        }
                    }
                    return Ok(best);
                }
                other => {
                    let Some((mid_pos, mid_score)) =
                        self.probe_declarative_prefix(other, pos, depth, score)?
                    else {
                        return Ok(None);
                    };
                    pos = mid_pos;
                    score = mid_score;
                    idx += 1;
                }
            }
        }
        Ok(Some((pos, score)))
    }
}
