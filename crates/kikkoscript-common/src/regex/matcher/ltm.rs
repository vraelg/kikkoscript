use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    string::ToString,
    vec::Vec,
};
use super::{LtmScore, MatchSignal, Matcher, SubruleArgs, MAX_CPS_DEPTH};
use crate::regex::{
    ast::{builtin_class_name, BuiltinClass, QuantMode, RxNode},
    types::RegexRuntimeError,
};

const MAX_QUANT_DFS_STATES: usize = 64;

impl<'a> Matcher<'a> {
    /// Merges a barrier or cut `score` into `slot`, preserving `terminated`,
    /// `cut_alt`, and `cut_rule` across equal-key ties (zero-consumption
    /// barriers) and never losing previously recorded cut flags on replacement.
    fn merge_barrier_score(slot: &mut Option<(usize, LtmScore)>, end: usize, mut score: LtmScore) {
        match slot {
            None => *slot = Some((end, score)),
            Some((cur_end, cur)) => match score.key().cmp(&cur.key()) {
                core::cmp::Ordering::Greater => {
                    score.cut_alt |= cur.cut_alt;
                    score.cut_rule |= cur.cut_rule;
                    if score.has_cut() {
                        score.terminated = true;
                    }
                    *cur_end = end;
                    *cur = score;
                }
                core::cmp::Ordering::Equal => {
                    cur.terminated |= score.terminated;
                    cur.cut_alt |= score.cut_alt;
                    cur.cut_rule |= score.cut_rule;
                }
                core::cmp::Ordering::Less => {
                    if score.has_cut() {
                        cur.terminated = true;
                        cur.cut_alt |= score.cut_alt;
                        cur.cut_rule |= score.cut_rule;
                    }
                }
            },
        }
    }

    /// Merges a candidate visited in descending runtime priority order into
    /// `slot`: a strictly higher key replaces the current best, while a
    /// lower-priority cut propagates only onto an already-terminated procedural
    /// winner and never poisons a purely declarative higher-priority match.
    fn merge_priority_score(slot: &mut Option<(usize, LtmScore)>, end: usize, score: LtmScore) {
        match slot {
            None => *slot = Some((end, score)),
            Some((cur_end, cur)) => match score.key().cmp(&cur.key()) {
                core::cmp::Ordering::Greater => {
                    *cur_end = end;
                    *cur = score;
                }
                core::cmp::Ordering::Equal | core::cmp::Ordering::Less => {
                    if cur.terminated && score.has_cut() {
                        cur.cut_alt |= score.cut_alt;
                        cur.cut_rule |= score.cut_rule;
                    }
                }
            },
        }
    }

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
            RxNode::Commit => Ok(Some((
                pos,
                LtmScore {
                    terminated: true,
                    cut_alt: true,
                    ..score
                },
            ))),
            RxNode::CommitRule => Ok(Some((
                pos,
                LtmScore {
                    terminated: true,
                    cut_rule: true,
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
                let branch_score = LtmScore {
                    cut_alt: false,
                    cut_rule: false,
                    ..score
                };
                if let (Some(cg), Some(cur_rid)) = (self.compiled, self.current_rule_id) {
                    let cands = cg.proto_candidates(cur_rid);
                    let mut best: Option<(usize, LtmScore)> = None;
                    let mut match_count = 0usize;
                    for (ci, &cid) in cands.iter().enumerate() {
                        if ci & 63 == 0 {
                            self.tick()?;
                        }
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
                            branch_score,
                        );
                        self.param_stack.pop();
                        self.flags = prev_flags;
                        self.current_rule_id = prev_rid;
                        if let Some((end, mut c_score)) = cand? {
                            c_score.cut_alt = false;
                            c_score.cut_rule = false;
                            match_count += 1;
                            if best.is_none_or(|(_, cur)| c_score.key() > cur.key()) {
                                best = Some((end, c_score));
                            }
                        }
                    }
                    if let Some((end, mut s)) = best {
                        if match_count > 1 && !s.has_cut() {
                            s.ambiguous = true;
                        }
                        s.cut_alt = score.cut_alt;
                        s.cut_rule = score.cut_rule;
                        return Ok(Some((end, s)));
                    }
                    return Ok(None);
                }
                let cands = self.proto_candidates()?;
                let mut best: Option<(usize, LtmScore)> = None;
                let mut match_count = 0usize;
                for (ci, &cname) in cands.iter().enumerate() {
                    if ci & 63 == 0 {
                        self.tick()?;
                    }
                    let Some(prog) = self.grammar.get(cname).cloned() else {
                        continue;
                    };
                    let prev_flags = self.flags;
                    let prev_rule =
                        core::mem::replace(&mut self.current_rule, cname.to_string());
                    self.flags = prog.flags;
                    let fwd = self.param_stack.last().cloned().flatten();
                    self.param_stack.push(fwd);
                    let cand =
                        self.probe_declarative_prefix(&prog.root, pos, depth + 1, branch_score);
                    self.param_stack.pop();
                    self.flags = prev_flags;
                    self.current_rule = prev_rule;
                    if let Some((end, mut c_score)) = cand? {
                        c_score.cut_alt = false;
                        c_score.cut_rule = false;
                        match_count += 1;
                        if best.is_none_or(|(_, cur)| c_score.key() > cur.key()) {
                            best = Some((end, c_score));
                        }
                    }
                }
                if let Some((end, mut s)) = best {
                    if match_count > 1 && !s.has_cut() {
                        s.ambiguous = true;
                    }
                    s.cut_alt = score.cut_alt;
                    s.cut_rule = score.cut_rule;
                    return Ok(Some((end, s)));
                }
                Ok(None)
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
                                cut_alt: score.cut_alt,
                                cut_rule: score.cut_rule,
                                ambiguous: score.ambiguous,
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
                        if let Some(cg) = self.compiled {
                            if let Some(rid) = cg.rule_id(name) {
                                if depth >= self.max_depth {
                                    return Err(RegexRuntimeError::MaxDepthExceeded);
                                }
                                let crule = cg.rule(rid);
                                if !self.first_set_may_match_at(crule.first_set, pos) {
                                    return Ok(None);
                                }
                                let prev_flags = self.flags;
                                let prev_rid = self.current_rule_id.replace(rid);
                                self.flags = crule.program.flags;
                                self.param_stack.push(None);
                                let res = self.probe_declarative_prefix(
                                    &crule.program.root,
                                    pos,
                                    depth + 1,
                                    score,
                                );
                                self.param_stack.pop();
                                self.flags = prev_flags;
                                self.current_rule_id = prev_rid;
                                return res.map(|opt| {
                                    opt.map(|(end, mut s)| {
                                        s.cut_alt = score.cut_alt;
                                        s.cut_rule = score.cut_rule;
                                        (end, s)
                                    })
                                });
                            }
                        }
                        if let Some(prog) = self.grammar.get(name).cloned() {
                            if depth >= self.max_depth {
                                return Err(RegexRuntimeError::MaxDepthExceeded);
                            }
                            let prev_flags = self.flags;
                            let prev_rule =
                                core::mem::replace(&mut self.current_rule, name.to_string());
                            self.flags = prog.flags;
                            self.param_stack.push(None);
                            let res =
                                self.probe_declarative_prefix(&prog.root, pos, depth + 1, score);
                            self.param_stack.pop();
                            self.flags = prev_flags;
                            self.current_rule = prev_rule;
                            return res.map(|opt| {
                                opt.map(|(end, mut s)| {
                                    s.cut_alt = score.cut_alt;
                                    s.cut_rule = score.cut_rule;
                                    (end, s)
                                })
                            });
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
                                cut_alt: score.cut_alt,
                                cut_rule: score.cut_rule,
                                ambiguous: score.ambiguous,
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
                        cand.cut_alt = score.cut_alt;
                        return Ok(Some((end, cand)));
                    }
                }
                Ok(None)
            }
            RxNode::AltLongest(branches) => {
                let branch_score = LtmScore {
                    cut_alt: false,
                    cut_rule: false,
                    ..score
                };
                let mut best: Option<(usize, LtmScore)> = None;
                let mut match_count = 0usize;
                let mut best_cut_alt_rank: Option<((usize, usize), core::cmp::Reverse<usize>)> =
                    None;
                let mut best_cut_rule_rank: Option<((usize, usize), core::cmp::Reverse<usize>)> =
                    None;
                for (bi, b) in branches.iter().enumerate() {
                    if let Some(cand) =
                        self.probe_declarative_prefix(b, pos, depth, branch_score)?
                    {
                        match_count += 1;
                        let rank = (cand.1.key(), core::cmp::Reverse(bi));
                        if cand.1.cut_alt && best_cut_alt_rank.is_none_or(|cur| rank > cur) {
                            best_cut_alt_rank = Some(rank);
                        }
                        if cand.1.cut_rule && best_cut_rule_rank.is_none_or(|cur| rank > cur) {
                            best_cut_rule_rank = Some(rank);
                        }
                        let better = match best {
                            None => true,
                            Some((_, cur)) => cand.1.key() > cur.key(),
                        };
                        if better {
                            best = Some(cand);
                        }
                    }
                }
                // Local alternation cuts (`::`) stop sibling backtracking and
                // do not escape past this alternation. When the winning branch
                // is procedural (`terminated`), not `:ratchet`, and does not
                // itself execute `::`, runtime backtracking can reach a sibling
                // rule cut (`:::`) only if no higher-ranked `::` sibling cuts
                // the alternation first.
                if let Some((end, mut s)) = best {
                    let best_cuts_siblings = s.has_cut();
                    if s.terminated && !self.flags.ratchet && !s.cut_alt {
                        let reachable_cut_rule = best_cut_rule_rank
                            .is_some_and(|r| best_cut_alt_rank.is_none_or(|a| r >= a));
                        s.cut_rule |= reachable_cut_rule;
                    }
                    if match_count > 1 && !best_cuts_siblings {
                        s.ambiguous = true;
                    }
                    s.cut_alt = score.cut_alt;
                    s.cut_rule |= score.cut_rule;
                    return Ok(Some((end, s)));
                }
                Ok(None)
            }
            RxNode::ConjOrdered { branches, .. } => {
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
                    self.tick()?;
                    let mb = self.mark();
                    let cand = self.probe_declarative_prefix(b, pos, depth, LtmScore::zero())?;
                    self.rewind(mb);
                    let Some((_, sb)) = cand else {
                        return Ok(None);
                    };
                    s0.cut_alt |= sb.cut_alt;
                    s0.cut_rule |= sb.cut_rule;
                }
                s0.terminated = true;
                Ok(Some((end0, s0)))
            }
            RxNode::ConjLongest { branches, .. } => {
                if branches.is_empty() {
                    return Ok(Some((pos, score)));
                }
                let mut min_end = usize::MAX;
                let mut max_end = 0usize;
                let mut any_terminated = false;
                let mut any_cut_alt = false;
                let mut any_cut_rule = false;
                let mut any_ambiguous = false;
                let mut max_lit_prefix = 0usize;
                let mut max_still_lit_prefix: Option<usize> = None;
                for b in branches {
                    self.tick()?;
                    let mb = self.mark();
                    let cand = self.probe_declarative_prefix(b, pos, depth, LtmScore::zero())?;
                    self.rewind(mb);
                    let Some((end, s)) = cand else {
                        return Ok(None);
                    };
                    min_end = min_end.min(end);
                    max_end = max_end.max(end);
                    any_terminated |= s.terminated;
                    any_cut_alt |= s.cut_alt;
                    any_cut_rule |= s.cut_rule;
                    any_ambiguous |= s.ambiguous;
                    max_lit_prefix = max_lit_prefix.max(s.lit_prefix);
                    if s.still_lit {
                        max_still_lit_prefix = Some(
                            max_still_lit_prefix.map_or(s.lit_prefix, |cur| cur.max(s.lit_prefix)),
                        );
                    }
                }
                let min_decl = min_end.saturating_sub(pos);
                let all_same_end = min_end == max_end;
                let best_lit_inc = max_lit_prefix.min(min_decl);
                let any_full_lit = max_still_lit_prefix.is_some_and(|l| l >= min_decl);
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
                        terminated: score.terminated || any_terminated,
                        cut_alt: score.cut_alt || any_cut_alt,
                        cut_rule: score.cut_rule || any_cut_rule,
                        ambiguous: score.ambiguous || any_ambiguous || !all_same_end,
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
                mode,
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
                let mut had_ambiguous_sep = false;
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
                                    if sep_score.ambiguous
                                        && !sep_score.has_cut()
                                        && *mode == QuantMode::Ratchet
                                    {
                                        // Under `:ratchet`, verify `sep_node` completes
                                        // atomically and commit only to its single highest-
                                        // scoring winning endpoint.
                                        let Some((w_pos, mut w_score)) = self
                                            .probe_atomic_declarative_endpoint(
                                                sep_node, cur_pos, depth, cur_score,
                                            )?
                                        else {
                                            break;
                                        };
                                        if !is_fixed_lit {
                                            w_score.lit_prefix = score.lit_prefix;
                                            w_score.still_lit = false;
                                        }
                                        if w_score.terminated {
                                            if (*trailing_sep && count >= *min) || count < *min {
                                                hit_barrier = true;
                                                Self::merge_barrier_score(&mut best, w_pos, w_score);
                                            } else {
                                                hit_barrier = true;
                                                if let Some((end, mut s)) = best {
                                                    s.terminated = true;
                                                    if w_score.has_cut() {
                                                        s.cut_alt |= w_score.cut_alt;
                                                        s.cut_rule |= w_score.cut_rule;
                                                    }
                                                    best = Some((end, s));
                                                }
                                            }
                                            break;
                                        }
                                        w_score.ambiguous = false;
                                        if *trailing_sep {
                                            trailing_cand = Some((w_pos, w_score));
                                        }
                                        (w_pos, w_score)
                                    } else if sep_score.ambiguous
                                        && !sep_score.has_cut()
                                        && *mode != QuantMode::Ratchet
                                    {
                                        had_ambiguous_sep = true;
                                        let prev_best = best.take();
                                        let (dfs_entries, dfs_hit_cut) = self
                                            .probe_quant_greedy_dfs_root(
                                                body,
                                                Some(sep_node),
                                                *min,
                                                *max,
                                                *trailing_sep,
                                                is_fixed_lit,
                                                score.lit_prefix,
                                                cur_pos,
                                                cur_score,
                                                count,
                                                depth,
                                            )?;
                                        let mut stopped_by_cut = false;
                                        for (end, s) in dfs_entries {
                                            valid_counts += 1;
                                            let hit_cut = s.has_cut();
                                            Self::merge_priority_score(&mut best, end, s);
                                            if hit_cut {
                                                hit_barrier = true;
                                                stopped_by_cut = true;
                                                break;
                                            }
                                        }
                                        if !stopped_by_cut && !dfs_hit_cut {
                                            if let Some((prev_end, prev_score)) = prev_best {
                                                valid_counts += 1;
                                                Self::merge_priority_score(
                                                    &mut best,
                                                    prev_end,
                                                    prev_score,
                                                );
                                            }
                                        } else {
                                            hit_barrier = true;
                                        }
                                        break;
                                    } else if sep_score.terminated {
                                        // Never clear `terminated` or probe `body` past a
                                        // procedural barrier inside `sep`. Credit the barrier
                                        // prefix only when trailing_sep makes it a valid end
                                        // (`*trailing_sep && count >= *min`) or when no prior
                                        // valid match exists yet (`count < *min`). Under
                                        // `:ratchet`, a procedural barrier inside `sep` also
                                        // terminates the quantifier at `best` without probing
                                        // any following atoms.
                                        if (*trailing_sep && count >= *min) || count < *min {
                                            hit_barrier = true;
                                            Self::merge_barrier_score(
                                                &mut best, after_sep, sep_score,
                                            );
                                        } else {
                                            // Record the procedural barrier at `cur_pos` (never
                                            // crediting `after_sep` when `!trailing_sep`) so
                                            // non-ratchet greedy `%` stops probing following atoms
                                            // without dropping valid matching branches.
                                            hit_barrier = true;
                                            let mut term_s = cur_score;
                                            term_s.terminated = true;
                                            if sep_score.has_cut() {
                                                term_s.cut_alt |= sep_score.cut_alt;
                                                term_s.cut_rule |= sep_score.cut_rule;
                                            }
                                            Self::merge_barrier_score(&mut best, cur_pos, term_s);
                                        }
                                        break;
                                    } else {
                                        if *trailing_sep {
                                            trailing_cand = Some((after_sep, sep_score));
                                        }
                                        (after_sep, sep_score)
                                    }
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
                            if body_score.ambiguous && !body_score.has_cut() {
                                if *mode == QuantMode::Ratchet {
                                    let Some((w_pos, mut w_score)) = self
                                        .probe_atomic_declarative_endpoint(
                                            body, iter_pos, depth, iter_score,
                                        )?
                                    else {
                                        if count >= *min {
                                            if let Some((after_sep, sep_score)) = trailing_cand {
                                                valid_counts += 1;
                                                if best.is_none_or(|(_, cur)| {
                                                    sep_score.key() > cur.key()
                                                }) {
                                                    best = Some((after_sep, sep_score));
                                                }
                                            }
                                        }
                                        break;
                                    };
                                    if !is_fixed_lit {
                                        w_score.lit_prefix = score.lit_prefix;
                                        w_score.still_lit = false;
                                    }
                                    count = count.saturating_add(1);
                                    if w_score.terminated {
                                        hit_barrier = true;
                                        Self::merge_barrier_score(&mut best, w_pos, w_score);
                                        break;
                                    }
                                    w_score.ambiguous = false;
                                    if count >= *min {
                                        valid_counts += 1;
                                        if best.is_none_or(|(_, cur)| w_score.key() > cur.key()) {
                                            best = Some((w_pos, w_score));
                                        }
                                    }
                                    if w_pos == cur_pos {
                                        cur_score = w_score;
                                        if count >= *min {
                                            broke_on_zero_progress = true;
                                            break;
                                        }
                                        if sep.is_none() || probed_sep {
                                            count = *min;
                                            valid_counts += 1;
                                            if best.is_none_or(|(_, cur)| w_score.key() > cur.key())
                                            {
                                                best = Some((w_pos, w_score));
                                            }
                                            broke_on_zero_progress = true;
                                            break;
                                        }
                                    } else {
                                        cur_pos = w_pos;
                                        cur_score = w_score;
                                    }
                                    continue;
                                }
                                had_ambiguous_sep = true;
                                let prev_best = best.take();
                                let (dfs_entries, dfs_hit_cut) = self.probe_quant_greedy_dfs_root(
                                    body,
                                    sep.as_deref(),
                                    *min,
                                    *max,
                                    *trailing_sep,
                                    is_fixed_lit,
                                    score.lit_prefix,
                                    cur_pos,
                                    cur_score,
                                    count,
                                    depth,
                                )?;
                                let mut stopped_by_cut = false;
                                for (end, s) in dfs_entries {
                                    valid_counts += 1;
                                    let hit_cut = s.has_cut();
                                    Self::merge_priority_score(&mut best, end, s);
                                    if hit_cut {
                                        hit_barrier = true;
                                        stopped_by_cut = true;
                                        break;
                                    }
                                }
                                if !stopped_by_cut && !dfs_hit_cut {
                                    if let Some((prev_end, prev_score)) = prev_best {
                                        valid_counts += 1;
                                        Self::merge_priority_score(&mut best, prev_end, prev_score);
                                    }
                                } else {
                                    hit_barrier = true;
                                }
                                break;
                            }
                            count = count.saturating_add(1);
                            if body_score.terminated {
                                hit_barrier = true;
                                Self::merge_barrier_score(&mut best, after_body, body_score);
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
                    && !had_ambiguous_sep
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
                            if sep_score.ambiguous
                                && !sep_score.has_cut()
                                && *mode == QuantMode::Ratchet
                            {
                                if let Some((w_pos, mut w_score)) = self
                                    .probe_atomic_declarative_endpoint(
                                        sep_node, cur_pos, depth, cur_score,
                                    )?
                                {
                                    if !is_fixed_lit {
                                        w_score.lit_prefix = score.lit_prefix;
                                        w_score.still_lit = false;
                                    }
                                    if w_score.terminated {
                                        Self::merge_barrier_score(&mut best, w_pos, w_score);
                                    } else {
                                        valid_counts += 1;
                                        if best.is_none_or(|(_, cur)| w_score.key() > cur.key()) {
                                            best = Some((w_pos, w_score));
                                        }
                                    }
                                }
                            } else if sep_score.ambiguous
                                && !sep_score.has_cut()
                                && *mode != QuantMode::Ratchet
                            {
                                let prev_best = best.take();
                                let mut sep_ends = Vec::new();
                                self.probe_declarative_endpoints(
                                    sep_node,
                                    cur_pos,
                                    depth,
                                    LtmScore {
                                        ambiguous: false,
                                        ..cur_score
                                    },
                                    &mut sep_ends,
                                )?;
                                // Visit trailing separator endpoints in exact
                                // `probe_declarative_endpoints` priority order
                                // (falling back to `prev_best` only if no cut
                                // aborted backtracking) without poisoning an
                                // earlier non-terminated winner on equal key.
                                let mut tsep_hit_cut = false;
                                for (e_pos, mut e_score) in sep_ends {
                                    if !is_fixed_lit {
                                        e_score.lit_prefix = score.lit_prefix;
                                        e_score.still_lit = false;
                                    }
                                    e_score.ambiguous = false;
                                    valid_counts += 1;
                                    let hit_cut = e_score.has_cut();
                                    Self::merge_priority_score(&mut best, e_pos, e_score);
                                    if hit_cut {
                                        tsep_hit_cut = true;
                                        break;
                                    }
                                }
                                if !tsep_hit_cut {
                                    if let Some((prev_end, prev_score)) = prev_best {
                                        valid_counts += 1;
                                        Self::merge_priority_score(&mut best, prev_end, prev_score);
                                    }
                                }
                            } else if sep_score.terminated {
                                Self::merge_barrier_score(&mut best, after_sep, sep_score);
                            } else {
                                valid_counts += 1;
                                if best.is_none_or(|(_, cur)| sep_score.key() > cur.key()) {
                                    best = Some((after_sep, sep_score));
                                }
                            }
                        }
                    }
                }
                if valid_counts > 1 || had_ambiguous_sep {
                    if let Some((end, mut s)) = best {
                        if !s.has_cut() {
                            s.ambiguous = true;
                        }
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
                        return res.map(|opt| {
                            opt.map(|(end, mut s)| {
                                s.cut_alt = score.cut_alt;
                                s.cut_rule = score.cut_rule;
                                (end, s)
                            })
                        });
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
                                        cut_alt: score.cut_alt,
                                        cut_rule: score.cut_rule,
                                        ambiguous: score.ambiguous,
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
                res.map(|opt| {
                    opt.map(|(end, mut s)| {
                        s.cut_alt = score.cut_alt;
                        s.cut_rule = score.cut_rule;
                        (end, s)
                    })
                })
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
            if score.stops_seq() {
                return Ok(Some((pos, score)));
            }
            match &items[idx] {
                // Raku S05: cut/commit (`::` / `:::`) and frugal/lazy quantifiers end the declarative prefix.
                RxNode::Commit => {
                    score.terminated = true;
                    score.cut_alt = true;
                    return Ok(Some((pos, score)));
                }
                RxNode::CommitRule => {
                    score.terminated = true;
                    score.cut_rule = true;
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
                    // Deterministic prefix candidates pushed in strictly
                    // monotone greedy iteration order (`O(1)` push, reverse
                    // iteration at tail probing — zero linear scan, zero sort).
                    let mut candidates: Vec<(usize, LtmScore)> = Vec::new();
                    // Bounded (`<= MAX_QUANT_DFS_STATES`) higher-priority
                    // entries from ambiguous DFS, barriers, or post-loop
                    // trailing separators, probed in exact order before
                    // falling back to `candidates.iter().rev()`.
                    let mut dfs_entries: Vec<(usize, LtmScore)> = Vec::new();
                    let mut dfs_hit_cut = false;
                    let mut barrier_best: Option<(usize, LtmScore)> = None;
                    let mut count = 0usize;
                    let mut hit_barrier = false;
                    let mut had_ambiguous_sep = false;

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
                                        if sep_score.ambiguous
                                            && !sep_score.has_cut()
                                            && *mode == QuantMode::Ratchet
                                        {
                                            let Some((w_pos, mut w_score)) = self
                                                .probe_atomic_declarative_endpoint(
                                                    sep_node, cur_pos, depth, cur_score,
                                                )?
                                            else {
                                                break;
                                            };
                                            if !is_fixed_lit {
                                                w_score.lit_prefix = score.lit_prefix;
                                                w_score.still_lit = false;
                                            }
                                            if w_score.terminated {
                                                if (*trailing_sep && count >= *min) || count < *min
                                                {
                                                    hit_barrier = true;
                                                    Self::merge_barrier_score(
                                                        &mut barrier_best,
                                                        w_pos,
                                                        w_score,
                                                    );
                                                } else {
                                                    hit_barrier = true;
                                                    if let Some(&(last_pos, mut last_score)) =
                                                        candidates.last()
                                                    {
                                                        last_score.terminated = true;
                                                        if w_score.has_cut() {
                                                            last_score.cut_alt |= w_score.cut_alt;
                                                            last_score.cut_rule |= w_score.cut_rule;
                                                        }
                                                        Self::merge_barrier_score(
                                                            &mut barrier_best,
                                                            last_pos,
                                                            last_score,
                                                        );
                                                    }
                                                }
                                                break;
                                            }
                                            w_score.ambiguous = false;
                                            if *trailing_sep {
                                                trailing_cand = Some((w_pos, w_score));
                                            }
                                            (w_pos, w_score)
                                        } else if sep_score.ambiguous
                                            && !sep_score.has_cut()
                                            && *mode != QuantMode::Ratchet
                                        {
                                            had_ambiguous_sep = true;
                                            if count >= *min
                                                && candidates
                                                    .last()
                                                    .is_some_and(|&(p, _)| p == cur_pos)
                                            {
                                                candidates.pop();
                                            }
                                            let (entries, hit_cut) = self
                                                .probe_quant_greedy_dfs_root(
                                                    body,
                                                    Some(sep_node),
                                                    *min,
                                                    *max,
                                                    *trailing_sep,
                                                    is_fixed_lit,
                                                    score.lit_prefix,
                                                    cur_pos,
                                                    cur_score,
                                                    count,
                                                    depth,
                                                )?;
                                            dfs_entries = entries;
                                            dfs_hit_cut = hit_cut;
                                            break;
                                        } else if sep_score.terminated {
                                            if (*trailing_sep && count >= *min) || count < *min {
                                                hit_barrier = true;
                                                if *mode == QuantMode::Ratchet {
                                                    Self::merge_barrier_score(
                                                        &mut barrier_best,
                                                        after_sep,
                                                        sep_score,
                                                    );
                                                } else {
                                                    self.charge_alloc(core::mem::size_of::<(
                                                        usize,
                                                        LtmScore,
                                                    )>())?;
                                                    dfs_entries.push((after_sep, sep_score));
                                                    if sep_score.has_cut() {
                                                        dfs_hit_cut = true;
                                                    }
                                                }
                                            } else {
                                                // A procedural barrier inside `sep` at `count >= *min`
                                                // without `trailing_sep` stops advancing past `cur_pos`
                                                // without crediting `after_sep`. Record a barrier entry
                                                // at `cur_pos`, setting `dfs_hit_cut` only when `sep`
                                                // actually cut so non-cut greedy `%` still probes the
                                                // declarative fallback at `cur_pos`.
                                                hit_barrier = true;
                                                if *mode == QuantMode::Ratchet {
                                                    if let Some(&(last_pos, mut last_score)) =
                                                        candidates.last()
                                                    {
                                                        last_score.terminated = true;
                                                        if sep_score.has_cut() {
                                                            last_score.cut_alt |= sep_score.cut_alt;
                                                            last_score.cut_rule |=
                                                                sep_score.cut_rule;
                                                        }
                                                        Self::merge_barrier_score(
                                                            &mut barrier_best,
                                                            last_pos,
                                                            last_score,
                                                        );
                                                    }
                                                } else {
                                                    let mut term_s = cur_score;
                                                    term_s.ambiguous = false;
                                                    term_s.terminated = true;
                                                    if sep_score.has_cut() {
                                                        term_s.cut_alt |= sep_score.cut_alt;
                                                        term_s.cut_rule |= sep_score.cut_rule;
                                                    }
                                                    self.charge_alloc(core::mem::size_of::<(
                                                        usize,
                                                        LtmScore,
                                                    )>())?;
                                                    dfs_entries.push((cur_pos, term_s));
                                                    if sep_score.has_cut() {
                                                        dfs_hit_cut = true;
                                                    }
                                                }
                                            }
                                            break;
                                        } else {
                                            if *trailing_sep {
                                                trailing_cand = Some((after_sep, sep_score));
                                            }
                                            (after_sep, sep_score)
                                        }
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
                                if body_score.ambiguous && !body_score.has_cut() {
                                    if *mode == QuantMode::Ratchet {
                                        let Some((w_pos, mut w_score)) = self
                                            .probe_atomic_declarative_endpoint(
                                                body, iter_pos, depth, iter_score,
                                            )?
                                        else {
                                            if count >= *min {
                                                if let Some((after_sep, sep_score)) = trailing_cand
                                                {
                                                    self.charge_alloc(core::mem::size_of::<(
                                                        usize,
                                                        LtmScore,
                                                    )>())?;
                                                    candidates.push((after_sep, sep_score));
                                                }
                                            }
                                            break;
                                        };
                                        if !is_fixed_lit {
                                            w_score.lit_prefix = score.lit_prefix;
                                            w_score.still_lit = false;
                                        }
                                        count = count.saturating_add(1);
                                        if w_score.terminated {
                                            hit_barrier = true;
                                            Self::merge_barrier_score(
                                                &mut barrier_best,
                                                w_pos,
                                                w_score,
                                            );
                                            break;
                                        }
                                        w_score.ambiguous = false;
                                        if count >= *min {
                                            self.charge_alloc(core::mem::size_of::<(
                                                usize,
                                                LtmScore,
                                            )>())?;
                                            candidates.push((w_pos, w_score));
                                        }
                                        if w_pos == cur_pos {
                                            cur_score = w_score;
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
                                                candidates.push((w_pos, w_score));
                                                broke_on_zero_progress = true;
                                                break;
                                            }
                                        } else {
                                            cur_pos = w_pos;
                                            cur_score = w_score;
                                        }
                                        continue;
                                    }
                                    had_ambiguous_sep = true;
                                    if count >= *min
                                        && candidates.last().is_some_and(|&(p, _)| p == cur_pos)
                                    {
                                        candidates.pop();
                                    }
                                    let (entries, hit_cut) = self.probe_quant_greedy_dfs_root(
                                        body,
                                        sep.as_deref(),
                                        *min,
                                        *max,
                                        *trailing_sep,
                                        is_fixed_lit,
                                        score.lit_prefix,
                                        cur_pos,
                                        cur_score,
                                        count,
                                        depth,
                                    )?;
                                    dfs_entries = entries;
                                    dfs_hit_cut = hit_cut;
                                    break;
                                }
                                let prev_count = count;
                                count = count.saturating_add(1);
                                if body_score.terminated {
                                    hit_barrier = true;
                                    if *mode == QuantMode::Ratchet {
                                        Self::merge_barrier_score(
                                            &mut barrier_best,
                                            after_body,
                                            body_score,
                                        );
                                    } else {
                                        if !body_score.has_cut() && prev_count >= *min {
                                            if let Some((after_sep, sep_score)) = trailing_cand {
                                                self.charge_alloc(core::mem::size_of::<(
                                                    usize,
                                                    LtmScore,
                                                )>())?;
                                                candidates.push((after_sep, sep_score));
                                            }
                                        }
                                        self.charge_alloc(
                                            core::mem::size_of::<(usize, LtmScore)>(),
                                        )?;
                                        dfs_entries.push((after_body, body_score));
                                        if body_score.has_cut() {
                                            dfs_hit_cut = true;
                                        }
                                    }
                                    break;
                                }
                                if *mode != QuantMode::Ratchet && prev_count >= *min {
                                    if let Some((after_sep, sep_score)) = trailing_cand {
                                        self.charge_alloc(
                                            core::mem::size_of::<(usize, LtmScore)>(),
                                        )?;
                                        candidates.push((after_sep, sep_score));
                                    }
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
                                        self.charge_alloc(
                                            core::mem::size_of::<(usize, LtmScore)>(),
                                        )?;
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
                                        self.charge_alloc(
                                            core::mem::size_of::<(usize, LtmScore)>(),
                                        )?;
                                        candidates.push((after_sep, sep_score));
                                    }
                                }
                                break;
                            }
                        }
                    }

                    if !hit_barrier
                        && !had_ambiguous_sep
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
                                if sep_score.ambiguous
                                    && !sep_score.has_cut()
                                    && *mode == QuantMode::Ratchet
                                {
                                    if let Some((w_pos, mut w_score)) = self
                                        .probe_atomic_declarative_endpoint(
                                            sep_node, cur_pos, depth, cur_score,
                                        )?
                                    {
                                        if !is_fixed_lit {
                                            w_score.lit_prefix = score.lit_prefix;
                                            w_score.still_lit = false;
                                        }
                                        if w_score.terminated {
                                            hit_barrier = true;
                                            Self::merge_barrier_score(
                                                &mut barrier_best,
                                                w_pos,
                                                w_score,
                                            );
                                        } else {
                                            w_score.ambiguous = false;
                                            self.charge_alloc(core::mem::size_of::<(
                                                usize,
                                                LtmScore,
                                            )>())?;
                                            candidates.push((w_pos, w_score));
                                        }
                                    }
                                } else if sep_score.ambiguous
                                    && !sep_score.has_cut()
                                    && *mode != QuantMode::Ratchet
                                {
                                    let mut sep_ends = Vec::new();
                                    self.probe_declarative_endpoints(
                                        sep_node,
                                        cur_pos,
                                        depth,
                                        LtmScore {
                                            ambiguous: false,
                                            ..cur_score
                                        },
                                        &mut sep_ends,
                                    )?;
                                    let mut seen_tsep: BTreeMap<(usize, bool, bool, bool), usize> =
                                        BTreeMap::new();
                                    for (e_pos, mut e_score) in sep_ends {
                                        if !is_fixed_lit {
                                            e_score.lit_prefix = score.lit_prefix;
                                            e_score.still_lit = false;
                                        }
                                        e_score.ambiguous = false;
                                        let cut = e_score.has_cut();
                                        self.push_dfs_entry(
                                            &mut dfs_entries,
                                            &mut seen_tsep,
                                            e_pos,
                                            e_score,
                                        )?;
                                        if cut {
                                            dfs_hit_cut = true;
                                            break;
                                        }
                                    }
                                } else if sep_score.terminated {
                                    hit_barrier = true;
                                    if *mode == QuantMode::Ratchet {
                                        Self::merge_barrier_score(
                                            &mut barrier_best,
                                            after_sep,
                                            sep_score,
                                        );
                                    } else {
                                        self.charge_alloc(
                                            core::mem::size_of::<(usize, LtmScore)>(),
                                        )?;
                                        dfs_entries.push((after_sep, sep_score));
                                        if sep_score.has_cut() {
                                            dfs_hit_cut = true;
                                        }
                                    }
                                } else if *mode == QuantMode::Ratchet {
                                    self.charge_alloc(core::mem::size_of::<(usize, LtmScore)>())?;
                                    candidates.push((after_sep, sep_score));
                                } else {
                                    self.charge_alloc(core::mem::size_of::<(usize, LtmScore)>())?;
                                    dfs_entries.push((after_sep, sep_score));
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
                                            Self::merge_barrier_score(&mut best, done.0, done.1);
                                        }
                                    }
                                }
                            }
                            _ => {
                                let mut stopped_by_cut = false;
                                for &(mid, mid_score) in &dfs_entries {
                                    self.tick()?;
                                    let cand_done = if mid_score.terminated {
                                        Some((mid, mid_score))
                                    } else {
                                        self.probe_seq_declarative(
                                            items,
                                            idx + 1,
                                            mid,
                                            depth,
                                            mid_score,
                                        )?
                                    };
                                    if let Some(done) = cand_done {
                                        yields += 1;
                                        Self::merge_priority_score(&mut best, done.0, done.1);
                                        if done.1.has_cut() {
                                            stopped_by_cut = true;
                                            break;
                                        }
                                    }
                                }
                                if !stopped_by_cut && !dfs_hit_cut {
                                    for &(mid, mid_score) in candidates.iter().rev() {
                                        self.tick()?;
                                        let cand_done = if mid_score.terminated {
                                            Some((mid, mid_score))
                                        } else {
                                            self.probe_seq_declarative(
                                                items,
                                                idx + 1,
                                                mid,
                                                depth,
                                                mid_score,
                                            )?
                                        };
                                        if let Some(done) = cand_done {
                                            yields += 1;
                                            Self::merge_priority_score(&mut best, done.0, done.1);
                                            if done.1.has_cut() {
                                                break;
                                            }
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
                            if !s.has_cut() {
                                s.ambiguous = true;
                            }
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

    #[inline]
    fn charge_vec_push<T>(&mut self, v: &Vec<T>) -> Result<(), RegexRuntimeError> {
        let cap = v.capacity();
        if v.len() >= cap {
            let new_cap = if cap == 0 { 4 } else { cap.saturating_mul(2) };
            let delta = new_cap.saturating_sub(cap);
            self.charge_alloc(delta.saturating_mul(core::mem::size_of::<T>()))?;
        }
        Ok(())
    }

    fn push_decl_endpoint(
        &mut self,
        out: &mut Vec<(usize, LtmScore)>,
        end: usize,
        score: LtmScore,
        cap: usize,
    ) -> Result<(), RegexRuntimeError> {
        if let Some(existing) = out.iter_mut().find(|(e, s)| {
            *e == end
                && s.terminated == score.terminated
                && s.cut_alt == score.cut_alt
                && s.cut_rule == score.cut_rule
        }) {
            if score.key() > existing.1.key() {
                existing.1 = score;
            }
            return Ok(());
        }
        if out.len() < cap {
            self.charge_vec_push(out)?;
            out.push((end, score));
        }
        Ok(())
    }

    fn push_dfs_entry(
        &mut self,
        out: &mut Vec<(usize, LtmScore)>,
        out_index: &mut BTreeMap<(usize, bool, bool, bool), usize>,
        end: usize,
        score: LtmScore,
    ) -> Result<(), RegexRuntimeError> {
        self.tick()?;
        let key = (end, score.terminated, score.cut_alt, score.cut_rule);
        if let Some(&idx) = out_index.get(&key) {
            if score.key() > out[idx].1.key() {
                out[idx].1 = score;
            }
            return Ok(());
        }
        if out.len() < MAX_QUANT_DFS_STATES {
            self.charge_vec_push(out)?;
            self.charge_alloc(core::mem::size_of::<((usize, bool, bool, bool), usize)>())?;
            let idx = out.len();
            out.push((end, score));
            out_index.insert(key, idx);
        }
        Ok(())
    }

    /// Resolves `node` atomically (matching `match_node` semantics, which commits
    /// to the single highest-scoring complete endpoint and never backtracks into
    /// `node` after it returns).
    fn probe_atomic_declarative_endpoint(
        &mut self,
        node: &RxNode,
        pos: usize,
        depth: usize,
        score: LtmScore,
    ) -> Result<Option<(usize, LtmScore)>, RegexRuntimeError> {
        let mut sub_ends: Vec<(usize, LtmScore)> = Vec::new();
        self.probe_declarative_endpoints(
            node,
            pos,
            depth,
            LtmScore {
                ambiguous: false,
                ..score
            },
            &mut sub_ends,
        )?;
        // `sub_ends` is emitted in runtime priority order for ties; pick the
        // first endpoint with strictly highest `(decl_len, lit_prefix)` without
        // letting lower-key or later equal-key endpoints poison it.
        let mut best: Option<(usize, LtmScore)> = None;
        for cand in sub_ends {
            if best.is_none_or(|(_, cur)| cand.1.key() > cur.key()) {
                best = Some(cand);
            }
        }
        Ok(best)
    }

    /// Collects bounded declarative `(end_pos, LtmScore)` endpoints for `node`
    /// starting at `(pos, score)` without ever probing past a true procedural
    /// barrier (`terminated == true`).
    fn probe_declarative_endpoints(
        &mut self,
        node: &RxNode,
        pos: usize,
        depth: usize,
        score: LtmScore,
        out: &mut Vec<(usize, LtmScore)>,
    ) -> Result<(), RegexRuntimeError> {
        const MAX_DECL_ENDPOINTS: usize = 64;
        self.tick()?;
        if score.terminated {
            self.push_decl_endpoint(out, pos, score, MAX_DECL_ENDPOINTS)?;
            return Ok(());
        }
        if self.cps_depth >= MAX_CPS_DEPTH {
            return Err(RegexRuntimeError::MaxDepthExceeded);
        }
        match node {
            RxNode::WithFlags { flags, body } => {
                let prev = self.flags;
                self.flags = *flags;
                self.cps_depth += 1;
                let res = self.probe_declarative_endpoints(body, pos, depth, score, out);
                self.cps_depth -= 1;
                self.flags = prev;
                res
            }
            RxNode::PosCapture(_, inner) | RxNode::NamedCapture(_, inner) => {
                self.cps_depth += 1;
                let res = self.probe_declarative_endpoints(inner, pos, depth, score, out);
                self.cps_depth -= 1;
                res
            }
            RxNode::AltLongest(branches) => {
                self.cps_depth += 1;
                let res = (|| {
                    let branch_score = LtmScore {
                        cut_alt: false,
                        cut_rule: false,
                        ..score
                    };
                    let mut local_ends: Vec<(usize, LtmScore)> = Vec::new();
                    for b in branches {
                        self.tick()?;
                        self.probe_declarative_endpoints(
                            b,
                            pos,
                            depth,
                            branch_score,
                            &mut local_ends,
                        )?;
                    }
                    let mut best: Option<(usize, LtmScore)> = None;
                    for &cand in &local_ends {
                        if best.is_none_or(|(_, cur)| cand.1.key() > cur.key()) {
                            best = Some(cand);
                        }
                    }
                    if self.flags.ratchet || best.is_some_and(|(_, s)| s.has_cut()) {
                        if let Some((e, mut s)) = best {
                            s.cut_alt = score.cut_alt;
                            s.cut_rule |= score.cut_rule;
                            self.push_decl_endpoint(out, e, s, MAX_DECL_ENDPOINTS)?;
                        }
                    } else {
                        local_ends.sort_by_key(|a| core::cmp::Reverse(a.1.key()));
                        for (e, mut s) in local_ends {
                            let hit_cut = s.has_cut();
                            s.cut_alt = score.cut_alt;
                            s.cut_rule |= score.cut_rule;
                            self.push_decl_endpoint(out, e, s, MAX_DECL_ENDPOINTS)?;
                            if hit_cut {
                                break;
                            }
                        }
                    }
                    Ok(())
                })();
                self.cps_depth -= 1;
                res
            }
            RxNode::ProtoDispatch => {
                if depth >= self.max_depth {
                    return Err(RegexRuntimeError::MaxDepthExceeded);
                }
                self.cps_depth += 1;
                let res = (|| {
                    let branch_score = LtmScore {
                        cut_alt: false,
                        cut_rule: false,
                        ..score
                    };
                    let mut local_ends: Vec<(usize, LtmScore)> = Vec::new();
                    if let (Some(cg), Some(cur_rid)) = (self.compiled, self.current_rule_id) {
                        let cands = cg.proto_candidates(cur_rid);
                        for &cid in cands {
                            self.tick()?;
                            let crule = cg.rule(cid);
                            if !self.first_set_may_match_at(crule.first_set, pos) {
                                continue;
                            }
                            let prev_flags = self.flags;
                            let prev_rid = self.current_rule_id.replace(cid);
                            self.flags = crule.program.flags;
                            let fwd = self.param_stack.last().cloned().flatten();
                            self.charge_alloc(core::mem::size_of::<
                                Option<alloc::sync::Arc<[alloc::string::String]>>,
                            >())?;
                            self.param_stack.push(fwd);
                            let r = self.probe_atomic_declarative_endpoint(
                                &crule.program.root,
                                pos,
                                depth + 1,
                                branch_score,
                            );
                            self.param_stack.pop();
                            self.flags = prev_flags;
                            self.current_rule_id = prev_rid;
                            if let Some((e, mut s)) = r? {
                                s.cut_alt = false;
                                s.cut_rule = false;
                                self.push_decl_endpoint(
                                    &mut local_ends,
                                    e,
                                    s,
                                    MAX_DECL_ENDPOINTS,
                                )?;
                            }
                        }
                    } else {
                        let cands = self.proto_candidates()?;
                        for &cname in &cands {
                            self.tick()?;
                            let Some(prog) = self.grammar.get(cname).cloned() else {
                                continue;
                            };
                            let prev_flags = self.flags;
                            let prev_rule =
                                core::mem::replace(&mut self.current_rule, cname.to_string());
                            self.flags = prog.flags;
                            let fwd = self.param_stack.last().cloned().flatten();
                            self.charge_alloc(core::mem::size_of::<
                                Option<alloc::sync::Arc<[alloc::string::String]>>,
                            >())?;
                            self.param_stack.push(fwd);
                            let r = self.probe_atomic_declarative_endpoint(
                                &prog.root,
                                pos,
                                depth + 1,
                                branch_score,
                            );
                            self.param_stack.pop();
                            self.flags = prev_flags;
                            self.current_rule = prev_rule;
                            if let Some((e, mut s)) = r? {
                                s.cut_alt = false;
                                s.cut_rule = false;
                                self.push_decl_endpoint(
                                    &mut local_ends,
                                    e,
                                    s,
                                    MAX_DECL_ENDPOINTS,
                                )?;
                            }
                        }
                    }
                    let mut best: Option<(usize, LtmScore)> = None;
                    for &cand in &local_ends {
                        if best.is_none_or(|(_, cur)| cand.1.key() > cur.key()) {
                            best = Some(cand);
                        }
                    }
                    if self.flags.ratchet || best.is_some_and(|(_, s)| s.has_cut()) {
                        if let Some((e, mut s)) = best {
                            s.cut_alt = score.cut_alt;
                            s.cut_rule |= score.cut_rule;
                            self.push_decl_endpoint(out, e, s, MAX_DECL_ENDPOINTS)?;
                        }
                    } else {
                        local_ends.sort_by_key(|a| core::cmp::Reverse(a.1.key()));
                        for (e, mut s) in local_ends {
                            let hit_cut = s.has_cut();
                            s.cut_alt = score.cut_alt;
                            s.cut_rule |= score.cut_rule;
                            self.push_decl_endpoint(out, e, s, MAX_DECL_ENDPOINTS)?;
                            if hit_cut {
                                break;
                            }
                        }
                    }
                    Ok(())
                })();
                self.cps_depth -= 1;
                res
            }
            RxNode::Subrule {
                name,
                zero_width: false,
                args,
                ..
            } => {
                if depth >= self.max_depth {
                    return Err(RegexRuntimeError::MaxDepthExceeded);
                }
                self.cps_depth += 1;
                let res = (|| {
                    if let Some(cg) = self.compiled {
                        if let Some(rid) = cg.rule_id(name) {
                            let crule = cg.rule(rid);
                            if args.is_empty() && !self.first_set_may_match_at(crule.first_set, pos)
                            {
                                return Ok(());
                            }
                            let Some(eval_args) =
                                self.eval_param_frame(SubruleArgs::Eval(args))?
                            else {
                                return Ok(());
                            };
                            let prev_flags = self.flags;
                            let prev_rid = self.current_rule_id.replace(rid);
                            self.flags = crule.program.flags;
                            self.charge_alloc(core::mem::size_of::<
                                Option<alloc::sync::Arc<[alloc::string::String]>>,
                            >())?;
                            self.param_stack.push(eval_args);
                            let r = self.probe_atomic_declarative_endpoint(
                                &crule.program.root,
                                pos,
                                depth + 1,
                                score,
                            );
                            self.param_stack.pop();
                            self.flags = prev_flags;
                            self.current_rule_id = prev_rid;
                            if let Some((end, mut s)) = r? {
                                s.cut_alt = score.cut_alt;
                                s.cut_rule = score.cut_rule;
                                self.push_decl_endpoint(out, end, s, MAX_DECL_ENDPOINTS)?;
                            }
                            return Ok(());
                        }
                    }
                    if let Some(prog) = self.grammar.get(name).cloned() {
                        let Some(eval_args) = self.eval_param_frame(SubruleArgs::Eval(args))?
                        else {
                            return Ok(());
                        };
                        let prev_flags = self.flags;
                        let prev_rule =
                            core::mem::replace(&mut self.current_rule, name.clone());
                        self.flags = prog.flags;
                        self.charge_alloc(core::mem::size_of::<
                            Option<alloc::sync::Arc<[alloc::string::String]>>,
                        >())?;
                        self.param_stack.push(eval_args);
                        let r = self.probe_atomic_declarative_endpoint(
                            &prog.root,
                            pos,
                            depth + 1,
                            score,
                        );
                        self.param_stack.pop();
                        self.flags = prev_flags;
                        self.current_rule = prev_rule;
                        if let Some((end, mut s)) = r? {
                            s.cut_alt = score.cut_alt;
                            s.cut_rule = score.cut_rule;
                            self.push_decl_endpoint(out, end, s, MAX_DECL_ENDPOINTS)?;
                        }
                        return Ok(());
                    }
                    if let Some((end, s)) = self.probe_declarative_prefix(node, pos, depth, score)? {
                        self.push_decl_endpoint(out, end, s, MAX_DECL_ENDPOINTS)?;
                    }
                    Ok(())
                })();
                self.cps_depth -= 1;
                res
            }
            RxNode::Builtin(cls) if *cls != BuiltinClass::Ws => {
                let name = builtin_class_name(*cls);
                if let Some(cg) = self.compiled {
                    if let Some(rid) = cg.rule_id(name) {
                        if depth >= self.max_depth {
                            return Err(RegexRuntimeError::MaxDepthExceeded);
                        }
                        let crule = cg.rule(rid);
                        if !self.first_set_may_match_at(crule.first_set, pos) {
                            return Ok(());
                        }
                        let prev_flags = self.flags;
                        let prev_rid = self.current_rule_id.replace(rid);
                        self.flags = crule.program.flags;
                        self.charge_alloc(core::mem::size_of::<
                            Option<alloc::sync::Arc<[alloc::string::String]>>,
                        >())?;
                        self.param_stack.push(None);
                        self.cps_depth += 1;
                        let r = self.probe_atomic_declarative_endpoint(
                            &crule.program.root,
                            pos,
                            depth + 1,
                            score,
                        );
                        self.cps_depth -= 1;
                        self.param_stack.pop();
                        self.flags = prev_flags;
                        self.current_rule_id = prev_rid;
                        if let Some((end, mut s)) = r? {
                            s.cut_alt = score.cut_alt;
                            s.cut_rule = score.cut_rule;
                            self.push_decl_endpoint(out, end, s, MAX_DECL_ENDPOINTS)?;
                        }
                        return Ok(());
                    }
                }
                if let Some(prog) = self.grammar.get(name).cloned() {
                    if depth >= self.max_depth {
                        return Err(RegexRuntimeError::MaxDepthExceeded);
                    }
                    let prev_flags = self.flags;
                    let prev_rule = core::mem::replace(&mut self.current_rule, name.to_string());
                    self.flags = prog.flags;
                    self.charge_alloc(core::mem::size_of::<
                        Option<alloc::sync::Arc<[alloc::string::String]>>,
                    >())?;
                    self.param_stack.push(None);
                    self.cps_depth += 1;
                    let r = self.probe_atomic_declarative_endpoint(
                        &prog.root,
                        pos,
                        depth + 1,
                        score,
                    );
                    self.cps_depth -= 1;
                    self.param_stack.pop();
                    self.flags = prev_flags;
                    self.current_rule = prev_rule;
                    if let Some((end, mut s)) = r? {
                        s.cut_alt = score.cut_alt;
                        s.cut_rule = score.cut_rule;
                        self.push_decl_endpoint(out, end, s, MAX_DECL_ENDPOINTS)?;
                    }
                    return Ok(());
                }
                if let Some((end, s)) = self.probe_declarative_prefix(node, pos, depth, score)? {
                    self.push_decl_endpoint(out, end, s, MAX_DECL_ENDPOINTS)?;
                }
                Ok(())
            }
            RxNode::ConjLongest { branches, .. } => {
                if branches.is_empty() {
                    self.push_decl_endpoint(out, pos, score, MAX_DECL_ENDPOINTS)?;
                    return Ok(());
                }
                if branches.len() == 1 {
                    self.cps_depth += 1;
                    let res =
                        self.probe_declarative_endpoints(&branches[0], pos, depth, score, out);
                    self.cps_depth -= 1;
                    return res;
                }
                self.cps_depth += 1;
                let res = (|| {
                    // `(end, best_lit_inc, any_full_lit, blocked_before_by_term)`
                    let mut common_non_term: Vec<(usize, usize, bool, bool)> = Vec::new();
                    let mut any_terminated = false;
                    let mut any_cut_alt = false;
                    let mut any_cut_rule = false;
                    let mut min_end = usize::MAX;
                    let mut term_min_end = usize::MAX;
                    let mut max_lit_prefix = 0usize;
                    let mut max_still_lit_prefix: Option<usize> = None;

                    let mut b_ends: Vec<(usize, LtmScore)> = Vec::new();
                    for (bi, b) in branches.iter().enumerate() {
                        self.tick()?;
                        let mb = self.mark();
                        b_ends.clear();
                        let r = self.probe_declarative_endpoints(
                            b,
                            pos,
                            depth,
                            LtmScore::zero(),
                            &mut b_ends,
                        );
                        self.rewind(mb);
                        r?;
                        if b_ends.is_empty() {
                            return Ok(());
                        }
                        let mut branch_best: Option<(usize, LtmScore)> = None;
                        let mut branch_best_term: Option<(usize, LtmScore)> = None;
                        for &(e, s) in &b_ends {
                            if s.terminated {
                                any_terminated = true;
                                any_cut_alt |= s.cut_alt;
                                any_cut_rule |= s.cut_rule;
                                if branch_best_term.is_none_or(|(_, cur)| s.key() > cur.key()) {
                                    branch_best_term = Some((e, s));
                                }
                            }
                            if branch_best.is_none_or(|(_, cur)| s.key() > cur.key()) {
                                branch_best = Some((e, s));
                            }
                        }
                        if let Some((be, bs)) = branch_best {
                            min_end = min_end.min(be);
                            max_lit_prefix = max_lit_prefix.max(bs.lit_prefix);
                            if bs.still_lit {
                                max_still_lit_prefix = Some(
                                    max_still_lit_prefix
                                        .map_or(bs.lit_prefix, |cur| cur.max(bs.lit_prefix)),
                                );
                            }
                        }
                        if let Some((te, _)) = branch_best_term {
                            term_min_end = term_min_end.min(te);
                        }
                        if bi == 0 {
                            let mut saw_term = false;
                            for &(e, s) in &b_ends {
                                if s.terminated {
                                    saw_term = true;
                                    continue;
                                }
                                let decl_inc = e.saturating_sub(pos);
                                let lit_inc = s.lit_prefix.min(decl_inc);
                                let full_lit = s.still_lit && s.lit_prefix >= decl_inc;
                                if let Some(entry) =
                                    common_non_term.iter_mut().find(|(ce, _, _, _)| *ce == e)
                                {
                                    entry.1 = entry.1.max(lit_inc);
                                    entry.2 |= full_lit;
                                } else if common_non_term.len() < MAX_DECL_ENDPOINTS {
                                    self.charge_alloc(core::mem::size_of::<(
                                        usize,
                                        usize,
                                        bool,
                                        bool,
                                    )>())?;
                                    common_non_term.push((e, lit_inc, full_lit, saw_term));
                                }
                            }
                        } else {
                            let mut i = 0usize;
                            while i < common_non_term.len() {
                                self.tick()?;
                                let end = common_non_term[i].0;
                                let decl_inc = end.saturating_sub(pos);
                                let mut found = false;
                                let mut saw_term = false;
                                let mut first_blocked = false;
                                let mut branch_lit_inc = 0usize;
                                let mut branch_full_lit = false;
                                for &(e, s) in &b_ends {
                                    if s.terminated {
                                        saw_term = true;
                                        continue;
                                    }
                                    if e == end {
                                        if !found {
                                            found = true;
                                            first_blocked = saw_term;
                                        }
                                        branch_lit_inc =
                                            branch_lit_inc.max(s.lit_prefix.min(decl_inc));
                                        if s.still_lit && s.lit_prefix >= decl_inc {
                                            branch_full_lit = true;
                                        }
                                    }
                                }
                                if found {
                                    common_non_term[i].1 = common_non_term[i].1.max(branch_lit_inc);
                                    common_non_term[i].2 |= branch_full_lit;
                                    common_non_term[i].3 |= first_blocked;
                                    i += 1;
                                } else {
                                    common_non_term.remove(i);
                                }
                            }
                        }
                    }

                    self.charge_alloc(
                        common_non_term
                            .len()
                            .saturating_mul(core::mem::size_of::<(usize, LtmScore, bool)>()),
                    )?;
                    let mut common_scores: Vec<(usize, LtmScore, bool)> =
                        Vec::with_capacity(common_non_term.len());
                    for (end, best_lit_inc, any_full_lit, blocked_before) in common_non_term {
                        let decl_inc = end.saturating_sub(pos);
                        common_scores.push((
                            end,
                            LtmScore {
                                decl_len: score.decl_len + decl_inc,
                                lit_prefix: if score.still_lit {
                                    score.lit_prefix + best_lit_inc
                                } else {
                                    score.lit_prefix
                                },
                                still_lit: score.still_lit && any_full_lit,
                                terminated: score.terminated,
                                cut_alt: score.cut_alt,
                                cut_rule: score.cut_rule,
                                ambiguous: false,
                            },
                            blocked_before,
                        ));
                    }
                    common_scores.sort_by_key(|a| core::cmp::Reverse(a.1.key()));

                    let barrier: Option<(usize, LtmScore)> = if any_terminated {
                        let barrier_end = min_end.min(term_min_end);
                        let barrier_decl = barrier_end.saturating_sub(pos);
                        let best_lit_inc = max_lit_prefix.min(barrier_decl);
                        let any_full_lit = max_still_lit_prefix.is_some_and(|l| l >= barrier_decl);
                        Some((
                            barrier_end,
                            LtmScore {
                                decl_len: score.decl_len + barrier_decl,
                                lit_prefix: if score.still_lit {
                                    score.lit_prefix + best_lit_inc
                                } else {
                                    score.lit_prefix
                                },
                                still_lit: score.still_lit && any_full_lit,
                                terminated: true,
                                cut_alt: score.cut_alt || any_cut_alt,
                                cut_rule: score.cut_rule || any_cut_rule,
                                ambiguous: false,
                            },
                        ))
                    } else {
                        None
                    };

                    // Emit `common_scores` strictly ahead of the synthetic
                    // barrier whenever they have a higher key or an equal key
                    // with no preceding barrier in any branch, then emit the
                    // barrier, then any remaining lower-priority endpoints
                    // unless the barrier carries a cut.
                    let mut local_ends: Vec<(usize, LtmScore)> = Vec::new();
                    let mut emitted_barrier = false;
                    let mut barrier_stopped = false;
                    for (end, s, blocked_before) in common_scores {
                        if !emitted_barrier {
                            if let Some((be, bs)) = barrier {
                                let barrier_first = match s.key().cmp(&bs.key()) {
                                    core::cmp::Ordering::Greater => false,
                                    core::cmp::Ordering::Equal => blocked_before,
                                    core::cmp::Ordering::Less => true,
                                };
                                if barrier_first {
                                    self.push_decl_endpoint(
                                        &mut local_ends,
                                        be,
                                        bs,
                                        MAX_DECL_ENDPOINTS,
                                    )?;
                                    emitted_barrier = true;
                                    if bs.has_cut() {
                                        barrier_stopped = true;
                                        break;
                                    }
                                }
                            }
                        }
                        self.push_decl_endpoint(&mut local_ends, end, s, MAX_DECL_ENDPOINTS)?;
                    }
                    if !emitted_barrier && !barrier_stopped {
                        if let Some((be, bs)) = barrier {
                            self.push_decl_endpoint(&mut local_ends, be, bs, MAX_DECL_ENDPOINTS)?;
                        }
                    }

                    if self.flags.ratchet {
                        let mut best: Option<(usize, LtmScore)> = None;
                        for &cand in &local_ends {
                            if best.is_none_or(|(_, cur)| cand.1.key() > cur.key()) {
                                best = Some(cand);
                            }
                        }
                        if let Some((e, s)) = best {
                            self.push_decl_endpoint(out, e, s, MAX_DECL_ENDPOINTS)?;
                        }
                    } else {
                        for (e, s) in local_ends {
                            self.push_decl_endpoint(out, e, s, MAX_DECL_ENDPOINTS)?;
                        }
                    }
                    Ok(())
                })();
                self.cps_depth -= 1;
                res
            }
            RxNode::Seq(items) => {
                self.cps_depth += 1;
                let res = (|| {
                    self.charge_alloc(core::mem::size_of::<(usize, LtmScore)>())?;
                    let mut frontier: Vec<(usize, LtmScore)> = alloc::vec![(pos, score)];
                    for item in items {
                        let mut next: Vec<(usize, LtmScore)> = Vec::new();
                        for (fpos, fscore) in frontier {
                            self.tick()?;
                            if fscore.terminated {
                                self.push_decl_endpoint(
                                    &mut next,
                                    fpos,
                                    fscore,
                                    MAX_DECL_ENDPOINTS,
                                )?;
                                if fscore.has_cut() {
                                    break;
                                }
                            } else {
                                let step_score = LtmScore {
                                    ambiguous: false,
                                    ..fscore
                                };
                                let mut item_ends: Vec<(usize, LtmScore)> = Vec::new();
                                self.probe_declarative_endpoints(
                                    item,
                                    fpos,
                                    depth,
                                    step_score,
                                    &mut item_ends,
                                )?;
                                let step_hit_cut = item_ends.iter().any(|(_, s)| s.has_cut());
                                for (e, s) in item_ends {
                                    self.push_decl_endpoint(&mut next, e, s, MAX_DECL_ENDPOINTS)?;
                                }
                                if step_hit_cut {
                                    break;
                                }
                            }
                        }
                        if next.is_empty() {
                            return Ok(());
                        }
                        frontier = next;
                    }
                    for (end, s) in frontier {
                        self.push_decl_endpoint(out, end, s, MAX_DECL_ENDPOINTS)?;
                    }
                    Ok(())
                })();
                self.cps_depth -= 1;
                res
            }
            RxNode::Quant {
                body,
                min,
                max,
                mode: QuantMode::Ratchet,
                sep,
                trailing_sep,
                ..
            } => {
                let is_fixed_lit = matches!(body.as_ref(), RxNode::Literal(_))
                    && sep.is_none()
                    && *max == Some(*min);
                let base_lit_prefix = score.lit_prefix;
                let mut cur_pos = pos;
                let mut cur_score = LtmScore {
                    still_lit: score.still_lit && is_fixed_lit,
                    ambiguous: false,
                    ..score
                };
                let mut count = 0usize;
                let mut terminated_endpoint: Option<(usize, LtmScore)> = None;
                let mut used_trailing_cand = false;
                let mut sep_failed = false;
                self.cps_depth += 1;
                let res = (|| -> Result<(), RegexRuntimeError> {
                    while max.is_none_or(|m| count < m) {
                        self.tick()?;
                        let mut trailing_cand: Option<(usize, LtmScore)> = None;
                        let mut probed_sep = false;
                        let (iter_pos, iter_score) = if count > 0 {
                            if let Some(sep_node) = sep.as_deref() {
                                probed_sep = true;
                                match self.probe_atomic_declarative_endpoint(
                                    sep_node, cur_pos, depth, cur_score,
                                )? {
                                    Some((after_sep, mut s_score)) => {
                                        if !is_fixed_lit {
                                            s_score.lit_prefix = base_lit_prefix;
                                            s_score.still_lit = false;
                                        }
                                        if s_score.terminated {
                                            if (*trailing_sep && count >= *min) || count < *min {
                                                terminated_endpoint = Some((after_sep, s_score));
                                            } else {
                                                let mut term_cur = cur_score;
                                                term_cur.terminated = true;
                                                if s_score.has_cut() {
                                                    term_cur.cut_alt |= s_score.cut_alt;
                                                    term_cur.cut_rule |= s_score.cut_rule;
                                                }
                                                terminated_endpoint = Some((cur_pos, term_cur));
                                            }
                                            break;
                                        }
                                        s_score.ambiguous = false;
                                        if *trailing_sep {
                                            trailing_cand = Some((after_sep, s_score));
                                        }
                                        (after_sep, s_score)
                                    }
                                    None => {
                                        sep_failed = true;
                                        break;
                                    }
                                }
                            } else {
                                (cur_pos, cur_score)
                            }
                        } else {
                            (cur_pos, cur_score)
                        };

                        match self.probe_atomic_declarative_endpoint(
                            body, iter_pos, depth, iter_score,
                        )? {
                            Some((after_body, mut b_score)) => {
                                if !is_fixed_lit {
                                    b_score.lit_prefix = base_lit_prefix;
                                    b_score.still_lit = false;
                                }
                                count = count.saturating_add(1);
                                if b_score.terminated {
                                    terminated_endpoint = Some((after_body, b_score));
                                    break;
                                }
                                b_score.ambiguous = false;
                                let progressed = after_body > cur_pos;
                                cur_pos = after_body;
                                cur_score = b_score;
                                if !progressed {
                                    if count >= *min {
                                        break;
                                    }
                                    if sep.is_none() || probed_sep {
                                        count = *min;
                                        break;
                                    }
                                }
                            }
                            None => {
                                if count >= *min {
                                    if let Some((after_sep, s_score)) = trailing_cand {
                                        cur_pos = after_sep;
                                        cur_score = s_score;
                                        used_trailing_cand = true;
                                    }
                                }
                                break;
                            }
                        }
                    }

                    if let Some((end, s)) = terminated_endpoint {
                        self.push_decl_endpoint(out, end, s, MAX_DECL_ENDPOINTS)?;
                        return Ok(());
                    }
                    if count < *min {
                        return Ok(());
                    }
                    if *trailing_sep && count > 0 && !used_trailing_cand && !sep_failed {
                        if let Some(sep_node) = sep.as_deref() {
                            if let Some((after_sep, mut s_score)) = self
                                .probe_atomic_declarative_endpoint(
                                    sep_node, cur_pos, depth, cur_score,
                                )?
                            {
                                if !is_fixed_lit {
                                    s_score.lit_prefix = base_lit_prefix;
                                    s_score.still_lit = false;
                                }
                                s_score.ambiguous = false;
                                cur_pos = after_sep;
                                cur_score = s_score;
                            }
                        }
                    }
                    self.push_decl_endpoint(out, cur_pos, cur_score, MAX_DECL_ENDPOINTS)?;
                    Ok(())
                })();
                self.cps_depth -= 1;
                res
            }
            RxNode::Quant {
                body,
                min,
                max,
                mode,
                sep,
                trailing_sep,
                ..
            } if *mode == QuantMode::Greedy => {
                let is_fixed_lit = matches!(body.as_ref(), RxNode::Literal(_))
                    && sep.is_none()
                    && *max == Some(*min);
                let base_lit_prefix = score.lit_prefix;
                let start_score = LtmScore {
                    still_lit: score.still_lit && is_fixed_lit,
                    ambiguous: false,
                    ..score
                };
                if *max == Some(0) {
                    if *min == 0 {
                        self.push_decl_endpoint(out, pos, start_score, MAX_DECL_ENDPOINTS)?;
                    }
                    return Ok(());
                }
                if sep.is_none() {
                    let mut cur_pos = pos;
                    let mut cur_score = start_score;
                    let mut count = 0usize;
                    let direct_out = out.is_empty();
                    let mut fast_cands: Vec<(usize, LtmScore)> = Vec::new();
                    let push_fast = |this: &mut Self,
                                     direct_out: bool,
                                     out: &mut Vec<(usize, LtmScore)>,
                                     fast_cands: &mut Vec<(usize, LtmScore)>,
                                     p: usize,
                                     s: LtmScore|
                     -> Result<(), RegexRuntimeError> {
                        if direct_out {
                            this.charge_vec_push(out)?;
                            out.push((p, s));
                        } else {
                            this.charge_vec_push(fast_cands)?;
                            fast_cands.push((p, s));
                        }
                        Ok(())
                    };
                    if *min == 0 {
                        push_fast(self, direct_out, out, &mut fast_cands, pos, start_score)?;
                    }
                    let mut fallback_dfs: Option<(Vec<(usize, LtmScore)>, bool)> = None;
                    let mut term_entry: Option<(usize, LtmScore)> = None;
                    while max.is_none_or(|m| count < m) {
                        self.tick()?;
                        match self.probe_declarative_prefix(body, cur_pos, depth, cur_score)? {
                            Some((after_body, mut b_score)) => {
                                if !is_fixed_lit {
                                    b_score.lit_prefix = base_lit_prefix;
                                    b_score.still_lit = false;
                                }
                                if b_score.ambiguous && !b_score.has_cut() {
                                    let buf = if direct_out { &mut *out } else { &mut fast_cands };
                                    if count >= *min
                                        && buf.last().is_some_and(|&(p, _)| p == cur_pos)
                                    {
                                        buf.pop();
                                    }
                                    fallback_dfs = Some(self.probe_quant_greedy_dfs_root(
                                        body,
                                        None,
                                        *min,
                                        *max,
                                        false,
                                        is_fixed_lit,
                                        base_lit_prefix,
                                        cur_pos,
                                        cur_score,
                                        count,
                                        depth,
                                    )?);
                                    break;
                                }
                                count = count.saturating_add(1);
                                if b_score.terminated {
                                    term_entry = Some((after_body, b_score));
                                    break;
                                }
                                b_score.ambiguous = false;
                                if count >= *min {
                                    push_fast(
                                        self,
                                        direct_out,
                                        out,
                                        &mut fast_cands,
                                        after_body,
                                        b_score,
                                    )?;
                                }
                                if after_body == cur_pos {
                                    if count >= *min {
                                        break;
                                    }
                                    push_fast(
                                        self,
                                        direct_out,
                                        out,
                                        &mut fast_cands,
                                        after_body,
                                        b_score,
                                    )?;
                                    break;
                                }
                                cur_pos = after_body;
                                cur_score = b_score;
                            }
                            None => break,
                        }
                    }
                    if direct_out && fallback_dfs.is_none() && term_entry.is_none() {
                        out.reverse();
                        // Deduplicate while preserving reverse priority order, capped at `MAX_DECL_ENDPOINTS`.
                        let mut write = 0usize;
                        for read in 0..out.len() {
                            let (e, s) = out[read];
                            if let Some(existing) = out[..write].iter_mut().find(|(pe, ps)| {
                                *pe == e
                                    && ps.terminated == s.terminated
                                    && ps.cut_alt == s.cut_alt
                                    && ps.cut_rule == s.cut_rule
                            }) {
                                if s.key() > existing.1.key() {
                                    existing.1 = s;
                                }
                            } else if write < MAX_DECL_ENDPOINTS {
                                out[write] = (e, s);
                                write += 1;
                            }
                        }
                        out.truncate(write);
                        return Ok(());
                    }
                    if direct_out {
                        fast_cands = core::mem::take(out);
                    }
                    let mut stopped_by_cut = false;
                    if let Some((dfs_entries, hit_cut)) = fallback_dfs {
                        for (e, s) in dfs_entries {
                            let cut = s.has_cut();
                            self.push_decl_endpoint(out, e, s, MAX_DECL_ENDPOINTS)?;
                            if cut {
                                stopped_by_cut = true;
                                break;
                            }
                        }
                        if hit_cut {
                            stopped_by_cut = true;
                        }
                    } else if let Some((te, ts)) = term_entry {
                        let cut = ts.has_cut();
                        self.push_decl_endpoint(out, te, ts, MAX_DECL_ENDPOINTS)?;
                        if cut {
                            stopped_by_cut = true;
                        }
                    }
                    if !stopped_by_cut {
                        for (e, s) in fast_cands.into_iter().rev() {
                            self.push_decl_endpoint(out, e, s, MAX_DECL_ENDPOINTS)?;
                        }
                    }
                    return Ok(());
                }
                let (dfs_entries, _) = self.probe_quant_greedy_dfs_root(
                    body,
                    sep.as_deref(),
                    *min,
                    *max,
                    *trailing_sep,
                    is_fixed_lit,
                    base_lit_prefix,
                    pos,
                    start_score,
                    0,
                    depth,
                )?;
                for (e, s) in dfs_entries {
                    let hit_cut = s.has_cut();
                    self.push_decl_endpoint(out, e, s, MAX_DECL_ENDPOINTS)?;
                    if hit_cut {
                        break;
                    }
                }
                Ok(())
            }
            _ => {
                if let Some((end, s)) = self.probe_declarative_prefix(node, pos, depth, score)? {
                    self.push_decl_endpoint(out, end, s, MAX_DECL_ENDPOINTS)?;
                }
                Ok(())
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_quant_finish_dfs(
        &mut self,
        sep: Option<&RxNode>,
        trailing_sep: bool,
        is_fixed_lit: bool,
        base_lit_prefix: usize,
        pos: usize,
        score: LtmScore,
        matched_count: usize,
        depth: usize,
        out_index: &mut BTreeMap<(usize, bool, bool, bool), usize>,
        out: &mut Vec<(usize, LtmScore)>,
    ) -> Result<bool, RegexRuntimeError> {
        let clean_cur = LtmScore {
            ambiguous: false,
            ..score
        };
        if trailing_sep && matched_count > 0 {
            if let Some(sep_node) = sep {
                let mut sep_ends = Vec::new();
                self.probe_declarative_endpoints(sep_node, pos, depth, clean_cur, &mut sep_ends)?;
                for (e_pos, mut e_score) in sep_ends {
                    self.tick()?;
                    if !is_fixed_lit {
                        e_score.lit_prefix = base_lit_prefix;
                        e_score.still_lit = false;
                    }
                    e_score.ambiguous = false;
                    let hit_cut = e_score.has_cut();
                    self.push_dfs_entry(out, out_index, e_pos, e_score)?;
                    if hit_cut {
                        return Ok(true);
                    }
                }
            }
        }
        self.push_dfs_entry(out, out_index, pos, clean_cur)?;
        Ok(false)
    }

    /// Entry point for bounded iterative CPS-DFS probing of a greedy quantifier
    /// (`QuantMode::Greedy`). Returns `(priority_ordered_entries, hit_cut)`
    /// mirroring `match_quant_compound_greedy`'s exact depth-first priority
    /// order using an explicit heap stack (constant Rust call-stack usage per
    /// quantifier iteration, zero flat BFS sorting, zero linear scans).
    #[allow(clippy::too_many_arguments)]
    fn probe_quant_greedy_dfs_root(
        &mut self,
        body: &RxNode,
        sep: Option<&RxNode>,
        min: usize,
        max: Option<usize>,
        trailing_sep: bool,
        is_fixed_lit: bool,
        base_lit_prefix: usize,
        start_pos: usize,
        start_score: LtmScore,
        start_count: usize,
        depth: usize,
    ) -> Result<(Vec<(usize, LtmScore)>, bool), RegexRuntimeError> {
        struct QuantDfsFrame {
            cur_pos: usize,
            cur_score: LtmScore,
            count: usize,
            probed_sep: bool,
            sep_ends: Vec<(usize, LtmScore)>,
            sep_idx: usize,
            body_ends: Vec<(usize, LtmScore)>,
            body_idx: usize,
        }

        if self.cps_depth >= MAX_CPS_DEPTH {
            return Err(RegexRuntimeError::MaxDepthExceeded);
        }
        self.cps_depth += 1;
        let res = (|| -> Result<(Vec<(usize, LtmScore)>, bool), RegexRuntimeError> {
            let mut visited: BTreeSet<(usize, usize)> = BTreeSet::new();
            let mut out_index: BTreeMap<(usize, bool, bool, bool), usize> = BTreeMap::new();
            let mut out: Vec<(usize, LtmScore)> = Vec::new();
            let mut stack: Vec<QuantDfsFrame> = Vec::new();

            macro_rules! try_push_frame {
                ($p:expr, $sc:expr, $cnt:expr) => {{
                    self.tick()?;
                    let count_key = if max.is_some() { $cnt } else { ($cnt).min(min) };
                    let state_key = ($p, count_key);
                    if !visited.contains(&state_key) {
                        if visited.len() >= MAX_QUANT_DFS_STATES
                            || out.len() >= MAX_QUANT_DFS_STATES
                        {
                            if $cnt >= min
                                && self.emit_quant_finish_dfs(
                                    sep,
                                    trailing_sep,
                                    is_fixed_lit,
                                    base_lit_prefix,
                                    $p,
                                    $sc,
                                    $cnt,
                                    depth,
                                    &mut out_index,
                                    &mut out,
                                )?
                            {
                                return Ok((out, true));
                            }
                        } else {
                            self.charge_alloc(core::mem::size_of::<(usize, usize)>())?;
                            visited.insert(state_key);
                            let clean_cur = LtmScore {
                                ambiguous: false,
                                ..$sc
                            };
                            let mut probed_sep = false;
                            let mut sep_ends: Vec<(usize, LtmScore)> = Vec::new();
                            if max.is_none_or(|m| $cnt < m) {
                                probed_sep = $cnt > 0 && sep.is_some();
                                if probed_sep {
                                    if let Some(sep_node) = sep {
                                        self.probe_declarative_endpoints(
                                            sep_node,
                                            $p,
                                            depth,
                                            clean_cur,
                                            &mut sep_ends,
                                        )?;
                                    }
                                } else {
                                    self.charge_alloc(core::mem::size_of::<(usize, LtmScore)>())?;
                                    sep_ends.push(($p, clean_cur));
                                }
                            }
                            self.charge_alloc(core::mem::size_of::<QuantDfsFrame>())?;
                            stack.push(QuantDfsFrame {
                                cur_pos: $p,
                                cur_score: $sc,
                                count: $cnt,
                                probed_sep,
                                sep_ends,
                                sep_idx: 0,
                                body_ends: Vec::new(),
                                body_idx: 0,
                            });
                        }
                    }
                }};
            }

            try_push_frame!(start_pos, start_score, start_count);

            while let Some(top) = stack.last_mut() {
                if top.body_idx < top.body_ends.len() {
                    let (after_body, mut b_score) = top.body_ends[top.body_idx];
                    top.body_idx += 1;
                    let cur_pos = top.cur_pos;
                    let count = top.count;
                    let probed_sep = top.probed_sep;
                    self.tick()?;
                    if !is_fixed_lit {
                        b_score.lit_prefix = base_lit_prefix;
                        b_score.still_lit = false;
                    }
                    let next_count = count.saturating_add(1);
                    if b_score.terminated {
                        let hit_cut = b_score.has_cut();
                        self.push_dfs_entry(&mut out, &mut out_index, after_body, b_score)?;
                        if hit_cut {
                            return Ok((out, true));
                        }
                        continue;
                    }
                    b_score.ambiguous = false;
                    if after_body == cur_pos {
                        if next_count >= min {
                            if self.emit_quant_finish_dfs(
                                sep,
                                trailing_sep,
                                is_fixed_lit,
                                base_lit_prefix,
                                after_body,
                                b_score,
                                next_count,
                                depth,
                                &mut out_index,
                                &mut out,
                            )? {
                                return Ok((out, true));
                            }
                        } else if sep.is_none() || probed_sep {
                            if self.emit_quant_finish_dfs(
                                sep,
                                trailing_sep,
                                is_fixed_lit,
                                base_lit_prefix,
                                after_body,
                                b_score,
                                min,
                                depth,
                                &mut out_index,
                                &mut out,
                            )? {
                                return Ok((out, true));
                            }
                        } else {
                            try_push_frame!(after_body, b_score, next_count);
                        }
                    } else {
                        try_push_frame!(after_body, b_score, next_count);
                    }
                    continue;
                }

                if top.sep_idx < top.sep_ends.len() {
                    let (after_sep, mut s_score) = top.sep_ends[top.sep_idx];
                    top.sep_idx += 1;
                    let cur_pos = top.cur_pos;
                    let cur_score = top.cur_score;
                    let count = top.count;
                    let probed_sep = top.probed_sep;
                    self.tick()?;
                    if probed_sep {
                        if !is_fixed_lit {
                            s_score.lit_prefix = base_lit_prefix;
                            s_score.still_lit = false;
                        }
                        if s_score.terminated {
                            if (trailing_sep && count >= min) || count < min {
                                self.push_dfs_entry(&mut out, &mut out_index, after_sep, s_score)?;
                            } else {
                                let mut term_s = LtmScore {
                                    ambiguous: false,
                                    ..cur_score
                                };
                                term_s.terminated = true;
                                if s_score.has_cut() {
                                    term_s.cut_alt |= s_score.cut_alt;
                                    term_s.cut_rule |= s_score.cut_rule;
                                }
                                self.push_dfs_entry(&mut out, &mut out_index, cur_pos, term_s)?;
                            }
                            if s_score.has_cut() {
                                return Ok((out, true));
                            }
                            continue;
                        }
                    }
                    let probe_s = LtmScore {
                        ambiguous: false,
                        ..s_score
                    };
                    let mut body_ends: Vec<(usize, LtmScore)> = Vec::new();
                    self.probe_declarative_endpoints(
                        body,
                        after_sep,
                        depth,
                        probe_s,
                        &mut body_ends,
                    )?;
                    if let Some(frame) = stack.last_mut() {
                        frame.body_ends = body_ends;
                        frame.body_idx = 0;
                    }
                    continue;
                }

                let done = stack.pop().unwrap();
                if done.count >= min
                    && self.emit_quant_finish_dfs(
                        sep,
                        trailing_sep,
                        is_fixed_lit,
                        base_lit_prefix,
                        done.cur_pos,
                        done.cur_score,
                        done.count,
                        depth,
                        &mut out_index,
                        &mut out,
                    )?
                {
                    return Ok((out, true));
                }
            }

            Ok((out, false))
        })();
        self.cps_depth -= 1;
        res
    }
}
