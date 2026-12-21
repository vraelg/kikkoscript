use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec::Vec,
};
use super::{
    next_unit_end_budgeted, LtmScore, MatchSignal, Matcher, PosEntry, SubruleArgs, MAX_CPS_DEPTH,
};
use crate::regex::{
    ast::{
        builtin_class_name, max_backref_index, sanitize_display_snippet, BuiltinClass, RxNode,
    },
    compiled::CompiledGrammar,
    types::{line_col_at, RegexRuntimeError, RuleId, SpanNode, TraceEvent, TraceEventKind},
};
use crate::unicode::{
    grapheme::{is_flat_ascii, is_guaranteed_grapheme_break, next_grapheme_end_budgeted},
    norm::canon_decomp_1,
};

impl<'a> Matcher<'a> {
    pub(super) fn match_lookbehind(
        &mut self,
        body: &RxNode,
        pos: usize,
        depth: usize,
    ) -> Result<bool, RegexRuntimeError> {
        let rem_depth = self.max_depth.saturating_sub(depth.saturating_add(1));
        if rem_depth == 0 || self.cps_depth + 1 >= MAX_CPS_DEPTH {
            return Err(RegexRuntimeError::MaxDepthExceeded);
        }
        let prefix = &self.input[..pos];
        // Fast path for a literal lookbehind when case-sensitive:
        // exact suffix check under `:a`, or when `lit` is flat ASCII (with no
        // canonical-singleton ASCII targets `;`, `K`, `` ` ``) and the boundary
        // immediately preceding `lit` is a guaranteed UAX #29 grapheme break.
        if !self.flags.ignore_case {
            if let RxNode::Literal(lit) = body {
                if self.flags.ascii {
                    self.tick()?;
                    if self.max_lookbehind_bytes.is_some_and(|cap| lit.len() > cap)
                        || lit.len() > pos
                    {
                        return Ok(false);
                    }
                    let lit_steps = lit.len() / 64;
                    if lit_steps > 0 {
                        if *self.step_budget < lit_steps {
                            *self.step_budget = 0;
                            return Err(RegexRuntimeError::StepBudgetExceeded);
                        }
                        *self.step_budget -= lit_steps;
                    }
                    return Ok(prefix.ends_with(lit.as_str()));
                } else {
                    self.tick()?;
                    if lit.is_empty() {
                        return Ok(true);
                    }
                    if self.max_lookbehind_bytes.is_none_or(|cap| lit.len() <= cap)
                        && lit.len() <= pos
                    {
                        let mut flat_safe_ascii = true;
                        for (chunk_idx, chunk) in lit.as_bytes().chunks(64).enumerate() {
                            if chunk_idx > 0 {
                                self.tick()?;
                            }
                            if !chunk
                                .iter()
                                .all(|&b| b < 0x80 && !matches!(b, b'\r' | b';' | b'K' | b'`'))
                            {
                                flat_safe_ascii = false;
                                break;
                            }
                        }
                        if flat_safe_ascii {
                            let start = pos - lit.len();
                            let suffix_bytes = &prefix.as_bytes()[start..];
                            let lit_bytes = lit.as_bytes();
                            let mut matches_suffix = true;
                            for (chunk_idx, (sc, lc)) in
                                suffix_bytes.chunks(64).zip(lit_bytes.chunks(64)).enumerate()
                            {
                                if chunk_idx > 0 {
                                    self.tick()?;
                                }
                                if sc != lc {
                                    matches_suffix = false;
                                    break;
                                }
                            }
                            if !matches_suffix {
                                return Ok(false);
                            }
                            if start == 0 {
                                return Ok(true);
                            }
                            if let (Some(prev_ch), Some(first_lit_ch)) = (
                                prefix[..start].chars().next_back(),
                                lit.chars().next(),
                            ) {
                                if is_guaranteed_grapheme_break(prev_ch, first_lit_ch) {
                                    return Ok(true);
                                }
                            }
                        }
                    }
                }
            }
        }
        // Scan backwards over valid starting boundaries from `pos` down to
        // `min_start` (UTF-8 scalars under `:a`, UAX #29 grapheme boundaries in
        // default Unicode mode) while preserving full `self.input` for anchors
        // (`$`, `\b`, `\B`, `>>`) and bounding character consumption at `pos`.
        let min_start = self
            .max_lookbehind_bytes
            .map_or(0, |cap| pos.saturating_sub(cap));
        let max_br = max_backref_index(body);
        let body_has_backref = max_br.is_some();
        let mut lb_pos: Vec<PosEntry> = Vec::new();
        if let Some(max_idx) = max_br {
            let cap_slots = max_idx.min(255);
            for slot in 0..=cap_slots {
                if let Some((s, e)) = self.current_backref_span(slot) {
                    lb_pos.push(PosEntry {
                        scope_id: 0,
                        slot: slot as u16,
                        start: s,
                        end: e,
                    });
                }
            }
            if !lb_pos.is_empty() {
                self.charge_alloc(lb_pos.len().saturating_mul(core::mem::size_of::<PosEntry>()))?;
            }
        }
        let needed_pos = lb_pos.len();
        let active_param_frame = self.param_stack.last().cloned().flatten();
        let mut lb_params = if let Some(frame) = active_param_frame {
            alloc::vec![Some(frame)]
        } else {
            Vec::new()
        };

        let mut try_start =
            |eng: &mut Matcher<'a>, start: usize| -> Result<bool, RegexRuntimeError> {
                eng.tick()?;
                let rem_alloc = eng.alloc_budget.saturating_sub(eng.alloc_used);
                let mut sub = Matcher::new(
                    eng.input,
                    eng.grammar,
                    eng.flags,
                    eng.step_budget,
                    rem_depth,
                    rem_alloc,
                    false,
                    &eng.current_rule,
                );
                sub.match_end = pos.min(eng.match_end);
                sub.cps_depth = eng.cps_depth + 1;
                sub.max_lookbehind_bytes = eng.max_lookbehind_bytes;
                sub.track_diagnostics = false;
                sub.slice_ctx = eng.slice_ctx;
                sub.compiled = eng.compiled;
                sub.current_rule_id = eng.current_rule_id;
                sub.param_stack = core::mem::take(&mut lb_params);
                sub.record_pos_in_flat = eng.record_pos_in_flat || body_has_backref;
                sub.pos_trail = core::mem::take(&mut lb_pos);
                sub.suppress_failures = 1;
                let res = sub.match_with_k(body, start, 0, &mut |_, end| {
                    if end == pos {
                        Ok(MatchSignal::Matched(end))
                    } else {
                        Ok(MatchSignal::Fail)
                    }
                });
                let sub_alloc = sub.alloc_used;
                sub.pos_trail.truncate(needed_pos);
                lb_pos = core::mem::take(&mut sub.pos_trail);
                lb_params = core::mem::take(&mut sub.param_stack);
                eng.charge_alloc(sub_alloc)?;
                let sig = res?;
                Ok(matches!(sig, MatchSignal::Matched(e) if e == pos))
            };

        let ascii_fast = if self.flags.ascii {
            true
        } else if pos.saturating_sub(min_start) <= 256 {
            let mut win_start = min_start.saturating_sub(1);
            while win_start > 0 && !prefix.is_char_boundary(win_start) {
                win_start -= 1;
            }
            let win_steps = pos.saturating_sub(win_start) / 64;
            if win_steps > 0 {
                if *self.step_budget < win_steps {
                    *self.step_budget = 0;
                    return Err(RegexRuntimeError::StepBudgetExceeded);
                }
                *self.step_budget -= win_steps;
            }
            is_flat_ascii(&prefix[win_start..pos])
        } else {
            false
        };

        if ascii_fast {
            let starts = core::iter::once(pos).chain(
                prefix
                    .char_indices()
                    .rev()
                    .map(|(idx, _)| idx)
                    .take_while(|&idx| idx >= min_start),
            );
            for start in starts {
                if try_start(self, start)? {
                    return Ok(true);
                }
            }
        } else {
            // Collect UAX #29 grapheme boundaries in `min_start..=pos`, enforcing
            // `max_lookbehind_bytes` on the backward resync window itself, ticking
            // `step_budget` every 64 bytes (including inside single huge Zalgo
            // clusters), and charging `alloc_budget` BEFORE each push.
            let mut resync_floor = self
                .max_lookbehind_bytes
                .map_or(0, |cap| min_start.saturating_sub(cap));
            while resync_floor > 0 && !prefix.is_char_boundary(resync_floor) {
                resync_floor -= 1;
            }
            let mut scan = min_start;
            while scan > 0 && !prefix.is_char_boundary(scan) {
                scan -= 1;
            }
            let mut back_bytes = 0usize;
            if scan > resync_floor {
                let mut next_ch = prefix[scan..].chars().next();
                while scan > resync_floor {
                    let Some(prev_ch) = prefix[..scan].chars().next_back() else {
                        break;
                    };
                    if let Some(cur_ch) = next_ch {
                        if is_guaranteed_grapheme_break(prev_ch, cur_ch) {
                            break;
                        }
                    }
                    let next_scan = scan - prev_ch.len_utf8();
                    if next_scan < resync_floor {
                        break;
                    }
                    back_bytes += prev_ch.len_utf8();
                    if back_bytes >= 64 {
                        let steps = back_bytes / 64;
                        back_bytes %= 64;
                        if *self.step_budget < steps {
                            *self.step_budget = 0;
                            return Err(RegexRuntimeError::StepBudgetExceeded);
                        }
                        *self.step_budget -= steps;
                    }
                    next_ch = Some(prev_ch);
                    scan = next_scan;
                }
            }
            let mut starts: Vec<usize> = Vec::new();
            let mut cur = scan;
            let mut fwd_bytes = 0usize;
            while cur < pos {
                if cur >= min_start {
                    self.charge_alloc(core::mem::size_of::<usize>())?;
                    starts.push(cur);
                }
                match next_grapheme_end_budgeted(prefix, cur, &mut fwd_bytes, self.step_budget)
                    .map_err(|_| RegexRuntimeError::StepBudgetExceeded)?
                {
                    Some(next) => {
                        cur = next;
                    }
                    None => break,
                }
            }
            self.charge_alloc(core::mem::size_of::<usize>())?;
            starts.push(pos);
            for &start in starts.iter().rev() {
                if try_start(self, start)? {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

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
            RxNode::Backref(idx) => {
                let Some(lit) = self.current_backref(*idx) else {
                    self.note_failure_desc(pos, format!("${}", idx));
                    return Ok(MatchSignal::Fail);
                };
                match self.match_literal(lit, pos)? {
                    Some(end) => Ok(MatchSignal::Matched(end)),
                    None => {
                        self.note_failure_desc(
                            pos,
                            format!("'{}'", sanitize_display_snippet(lit)),
                        );
                        Ok(MatchSignal::Fail)
                    }
                }
            }
            RxNode::ParamEq {
                index,
                rhs,
                positive,
            } => {
                if self.eval_param_eq(*index, rhs, *positive)? {
                    Ok(MatchSignal::Matched(pos))
                } else {
                    Ok(MatchSignal::Fail)
                }
            }
            RxNode::AnyChar => {
                // Raku S05: `.` matches any single grapheme cluster (including `\n`, `\r\n`,
                // combining sequences, and emoji ZWJ clusters) in Unicode mode, or one scalar
                // under `:a`.
                let Some(end) = next_unit_end_budgeted(
                    self.input,
                    pos,
                    self.match_end,
                    self.flags.ascii,
                    self.step_budget,
                )?
                else {
                    self.note_failure(pos, node);
                    return Ok(MatchSignal::Fail);
                };
                Ok(MatchSignal::Matched(end))
            }
            RxNode::LogicalNewline => {
                let rest = self.rest_at(pos);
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
                let Some(end) = next_unit_end_budgeted(
                    self.input,
                    pos,
                    self.match_end,
                    self.flags.ascii,
                    self.step_budget,
                )?
                else {
                    self.note_failure(pos, node);
                    return Ok(MatchSignal::Fail);
                };
                let ch = self.input[pos..end].chars().next().unwrap();
                if !BuiltinClass::VSpace.matches_char(ch, false, self.flags.ascii) {
                    Ok(MatchSignal::Matched(end))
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
                if self.check_anchor(*anchor, pos)? {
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
                    return self.match_subrule(
                        bname,
                        false,
                        false,
                        false,
                        SubruleArgs::Eval(&[]),
                        pos,
                        depth,
                    );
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
                let Some(end) = next_unit_end_budgeted(
                    self.input,
                    pos,
                    self.match_end,
                    self.flags.ascii,
                    self.step_budget,
                )?
                else {
                    self.note_failure(pos, node);
                    return Ok(MatchSignal::Fail);
                };
                let raw = self.input[pos..end].chars().next().unwrap();
                let ch = if self.flags.ascii {
                    raw
                } else {
                    canon_decomp_1(raw).unwrap_or(raw)
                };
                if !cls.matches_char(ch, self.flags.ignore_case, self.flags.ascii) {
                    Ok(MatchSignal::Matched(end))
                } else {
                    self.note_failure(pos, node);
                    Ok(MatchSignal::Fail)
                }
            }
            RxNode::Class(set) => {
                let Some(end) = next_unit_end_budgeted(
                    self.input,
                    pos,
                    self.match_end,
                    self.flags.ascii,
                    self.step_budget,
                )?
                else {
                    self.note_failure(pos, node);
                    return Ok(MatchSignal::Fail);
                };
                let matched = if self.flags.ascii {
                    let ch = self.input[pos..end].chars().next().unwrap();
                    set.matches(ch, self.flags.ignore_case, true)
                } else {
                    let g = &self.input[pos..end];
                    let g_nfc = self.grapheme_nfc(g)?;
                    set.matches_grapheme(&g_nfc, self.flags.ignore_case)
                };
                if matched {
                    Ok(MatchSignal::Matched(end))
                } else {
                    self.note_failure(pos, node);
                    Ok(MatchSignal::Fail)
                }
            }
            RxNode::CompositeClass(cc) => {
                let Some(end) = next_unit_end_budgeted(
                    self.input,
                    pos,
                    self.match_end,
                    self.flags.ascii,
                    self.step_budget,
                )?
                else {
                    self.note_failure(pos, node);
                    return Ok(MatchSignal::Fail);
                };
                let matched = if self.flags.ascii {
                    let ch = self.input[pos..end].chars().next().unwrap();
                    cc.matches(ch, self.flags.ignore_case, true)
                } else {
                    let g = &self.input[pos..end];
                    let g_nfc = self.grapheme_nfc(g)?;
                    cc.matches_grapheme(&g_nfc, self.flags.ignore_case)
                };
                if matched {
                    Ok(MatchSignal::Matched(end))
                } else {
                    self.note_failure(pos, node);
                    Ok(MatchSignal::Fail)
                }
            }
            RxNode::Lookahead { positive, body } => {
                let m = self.mark();
                let saved_committed = self.committed_fail.clone();
                let saved_goal = self.goal_fail.clone();
                let saved_end = core::mem::replace(&mut self.match_end, self.input.len());
                if !*positive {
                    self.suppress_failures += 1;
                }
                let res = self.match_node(body, pos, depth);
                self.match_end = saved_end;
                if !*positive {
                    self.suppress_failures -= 1;
                }
                self.rewind(m);
                self.committed_fail = saved_committed;
                self.goal_fail = saved_goal;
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
            RxNode::AltOrdered(_)
            | RxNode::AltLongest(_)
            | RxNode::ConjOrdered { .. }
            | RxNode::ConjLongest { .. }
            | RxNode::Goal { .. } => {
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
            RxNode::PosCapture(slot, inner) => {
                if self.flat_spans && !self.record_pos_in_flat {
                    return self.match_node(inner, pos, depth);
                }
                let m = self.mark();
                let child_scope = self.next_pos_scope;
                self.next_pos_scope = self.next_pos_scope.wrapping_add(1);
                let parent_scope = core::mem::replace(&mut self.active_pos_scope, child_scope);
                let inner_res = self.match_node(inner, pos, depth);
                self.active_pos_scope = parent_scope;
                match inner_res? {
                    MatchSignal::Matched(end) => {
                        self.push_pos(parent_scope, *slot, pos, end)?;
                        Ok(MatchSignal::Matched(end))
                    }
                    other => {
                        self.rewind(m);
                        Ok(other)
                    }
                }
            }
            RxNode::NamedCapture(name, inner) => {
                if self.flat_spans {
                    return self.match_node(inner, pos, depth);
                }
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
            } => self.match_subrule(
                name,
                *silent,
                *zero_width,
                *negated,
                SubruleArgs::Eval(args),
                pos,
                depth,
            ),
        }
    }

    pub(super) fn match_ws(&mut self, pos: usize, depth: usize) -> Result<MatchSignal, RegexRuntimeError> {
        if let Some(cg) = self.compiled {
            if let Some(ws_id) = cg.ws_rule {
                self.suppress_failures += 1;
                let res = self.match_subrule_compiled(
                    cg,
                    ws_id,
                    true,
                    false,
                    false,
                    SubruleArgs::Eval(&[]),
                    pos,
                    depth,
                );
                self.suppress_failures -= 1;
                let sig = res?;
                if !matches!(sig, MatchSignal::Matched(_)) {
                    self.note_failure_desc(pos, "<ws>".to_string());
                }
                return Ok(sig);
            }
        } else if self.grammar.contains_key("ws") {
            self.suppress_failures += 1;
            let res =
                self.match_subrule("ws", true, false, false, SubruleArgs::Eval(&[]), pos, depth);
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
    pub(super) fn match_subrule_compiled(
        &mut self,
        cg: &'a CompiledGrammar,
        rid: RuleId,
        silent: bool,
        zero_width: bool,
        negated: bool,
        args: SubruleArgs<'_>,
        pos: usize,
        depth: usize,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        if depth >= self.max_depth {
            return Err(RegexRuntimeError::MaxDepthExceeded);
        }
        let rule = cg.rule(rid);
        let prog = &rule.program;
        let rule_name = rule.name.as_str();

        let no_args = match args {
            SubruleArgs::Eval(s) => s.is_empty(),
            SubruleArgs::ForwardActiveFrame => self.param_stack.last().is_none_or(Option::is_none),
        };
        // Fast-reject non-zero-width, non-negated rule calls whose FirstSet cannot start at `pos`.
        if !zero_width
            && !negated
            && !self.track_diagnostics
            && !self.record_trace
            && no_args
            && !self.first_set_may_match_at(rule.first_set, pos)
        {
            return Ok(MatchSignal::Fail);
        }

        let Some(eval_args) = self.eval_param_frame(args)? else {
            return Ok(if negated {
                MatchSignal::Matched(pos)
            } else {
                MatchSignal::Fail
            });
        };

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
        let prev_rule_id = self.current_rule_id.replace(rid);
        let track_diag = self.track_diagnostics;
        let need_rule_str = track_diag || self.record_trace;
        let prev_rule = if need_rule_str {
            core::mem::replace(&mut self.current_rule, rule_name.to_string())
        } else {
            String::new()
        };
        let outer_furthest_pos = self.furthest_pos;
        let outer_furthest_rule = if track_diag {
            core::mem::take(&mut self.furthest_rule)
        } else {
            String::new()
        };
        let outer_furthest_expected = if track_diag {
            core::mem::take(&mut self.furthest_expected)
        } else {
            Vec::new()
        };
        let saved_committed = if track_diag && zero_width {
            Some(self.committed_fail.clone())
        } else {
            None
        };
        let saved_goal = if track_diag && zero_width {
            Some(self.goal_fail.clone())
        } else {
            None
        };
        let prev_goal_seq = self.goal_fail_seq;
        if track_diag {
            self.furthest_pos = pos;
            self.furthest_rule = rule_name.to_string();
        }
        self.flags = prog.flags;
        let prev_pos_base = core::mem::replace(&mut self.pos_base, sub_mark.pos_len);
        let prev_pos_scope = core::mem::replace(&mut self.active_pos_scope, 0);
        let prev_next_pos_scope = core::mem::replace(&mut self.next_pos_scope, 1);
        let prev_record_pos = core::mem::replace(&mut self.record_pos_in_flat, prog.has_backrefs);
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
        self.pos_base = prev_pos_base;
        self.active_pos_scope = prev_pos_scope;
        self.next_pos_scope = prev_next_pos_scope;
        self.record_pos_in_flat = prev_record_pos;
        self.flags = prev_flags;
        self.cap_start_override = prev_cap_start;
        self.cap_end_override = prev_cap_end;
        self.current_rule_id = prev_rule_id;
        if need_rule_str {
            self.current_rule = prev_rule;
        }

        let (sub_furthest_pos, sub_furthest_rule, sub_furthest_expected) = if track_diag {
            let sfp = self.furthest_pos;
            let sfr = core::mem::replace(&mut self.furthest_rule, outer_furthest_rule);
            let sfe = core::mem::replace(&mut self.furthest_expected, outer_furthest_expected);
            self.furthest_pos = outer_furthest_pos;
            if let Some(prev_cf) = saved_committed {
                self.committed_fail = prev_cf;
            }
            if let Some(prev_gf) = saved_goal {
                self.goal_fail = prev_gf;
            }
            (sfp, sfr, sfe)
        } else {
            (pos, String::new(), Vec::new())
        };

        let sig = sub_res?;

        if zero_width {
            self.rewind(sub_mark);
            let matched = matches!(sig, MatchSignal::Matched(_));
            return if matched != negated {
                Ok(MatchSignal::Matched(pos))
            } else {
                if !negated && track_diag && self.suppress_failures == 0 {
                    self.note_failure_desc(pos, format!("<{}>", rule_name));
                }
                Ok(MatchSignal::Fail)
            };
        }

        if track_diag && self.suppress_failures == 0 {
            let should_merge = match sig {
                MatchSignal::Matched(end) => {
                    sub_furthest_pos > end && !sub_furthest_expected.is_empty()
                }
                MatchSignal::Fail
                | MatchSignal::CutAlt
                | MatchSignal::CutRule
                | MatchSignal::RatchetAbort => !sub_furthest_expected.is_empty(),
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
                if self.flat_spans {
                    self.pos_trail.truncate(sub_mark.pos_len);
                    self.push_highlight_span(rid, depth + 1, node_start, node_end)?;
                    return Ok(MatchSignal::Matched(end));
                }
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
                    self.push_trace_from_map(
                        TraceEventKind::Match,
                        rule_name,
                        depth + 1,
                        node_start,
                        node_end,
                        (node_start, node_end),
                        &sub_caps,
                    )?;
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
            MatchSignal::Fail
            | MatchSignal::CutAlt
            | MatchSignal::CutRule
            | MatchSignal::RatchetAbort => {
                self.rewind(sub_mark);
                if self.record_trace && !silent {
                    let goal_detail = if self.goal_fail_seq != prev_goal_seq {
                        self.goal_fail.as_ref().and_then(|gf| {
                            if gf.rule == rule_name && gf.offset >= sub_furthest_pos.max(pos) {
                                let (ol, oc) = line_col_at(self.input, gf.open_offset);
                                Some((
                                    gf.offset,
                                    format!(
                                        "expected closing {} (to match {} at line {}:{})",
                                        gf.goal_desc, gf.open_desc, ol, oc
                                    ),
                                ))
                            } else {
                                None
                            }
                        })
                    } else {
                        None
                    };
                    let (fail_end, detail) = if let Some((goff, gmsg)) = goal_detail {
                        (goff, gmsg)
                    } else if sub_furthest_expected.is_empty() {
                        (sub_furthest_pos.max(pos), String::new())
                    } else {
                        (
                            sub_furthest_pos.max(pos),
                            format!("expected {}", sub_furthest_expected.join(" or ")),
                        )
                    };
                    self.push_trace(TraceEvent {
                        kind: TraceEventKind::Fail,
                        rule: rule_name.to_string(),
                        depth: depth + 1,
                        offset: pos,
                        end: fail_end,
                        detail,
                        captures: BTreeMap::new(),
                    })?;
                }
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
        args: SubruleArgs<'_>,
        pos: usize,
        depth: usize,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        if let Some(cg) = self.compiled {
            if let Some(rid) = cg.rule_id(rule_name) {
                return self.match_subrule_compiled(
                    cg, rid, silent, zero_width, negated, args, pos, depth,
                );
            }
        }
        if depth >= self.max_depth {
            return Err(RegexRuntimeError::MaxDepthExceeded);
        }
        let Some(prog) = self.grammar.get(rule_name).cloned() else {
            // Allow `<.ident>` / `<.digit>` silent calls to fall back to builtins when not overridden.
            if matches!(args, SubruleArgs::Eval([])) {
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

        let Some(eval_args) = self.eval_param_frame(args)? else {
            return Ok(if negated {
                MatchSignal::Matched(pos)
            } else {
                MatchSignal::Fail
            });
        };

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
        let track_diag = self.track_diagnostics;
        let outer_furthest_pos = self.furthest_pos;
        let outer_furthest_rule = if track_diag {
            core::mem::take(&mut self.furthest_rule)
        } else {
            String::new()
        };
        let outer_furthest_expected = if track_diag {
            core::mem::take(&mut self.furthest_expected)
        } else {
            Vec::new()
        };
        let saved_committed = if track_diag && zero_width {
            Some(self.committed_fail.clone())
        } else {
            None
        };
        let saved_goal = if track_diag && zero_width {
            Some(self.goal_fail.clone())
        } else {
            None
        };
        let prev_goal_seq = self.goal_fail_seq;
        if track_diag {
            self.furthest_pos = pos;
            self.furthest_rule = rule_name.to_string();
        }
        self.flags = prog.flags;
        let prev_pos_base = core::mem::replace(&mut self.pos_base, sub_mark.pos_len);
        let prev_pos_scope = core::mem::replace(&mut self.active_pos_scope, 0);
        let prev_next_pos_scope = core::mem::replace(&mut self.next_pos_scope, 1);
        let prev_record_pos = core::mem::replace(&mut self.record_pos_in_flat, prog.has_backrefs);
        // Always push a parameter frame (even empty) so named parameters are strictly lexically scoped.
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
        self.pos_base = prev_pos_base;
        self.active_pos_scope = prev_pos_scope;
        self.next_pos_scope = prev_next_pos_scope;
        self.record_pos_in_flat = prev_record_pos;
        self.flags = prev_flags;
        self.cap_start_override = prev_cap_start;
        self.cap_end_override = prev_cap_end;
        self.current_rule = prev_rule;

        let (sub_furthest_pos, sub_furthest_rule, sub_furthest_expected) = if track_diag {
            let sfp = self.furthest_pos;
            let sfr = core::mem::replace(&mut self.furthest_rule, outer_furthest_rule);
            let sfe = core::mem::replace(&mut self.furthest_expected, outer_furthest_expected);
            self.furthest_pos = outer_furthest_pos;
            if let Some(prev_cf) = saved_committed {
                self.committed_fail = prev_cf;
            }
            if let Some(prev_gf) = saved_goal {
                self.goal_fail = prev_gf;
            }
            (sfp, sfr, sfe)
        } else {
            (pos, String::new(), Vec::new())
        };

        let sig = sub_res?;

        if zero_width {
            self.rewind(sub_mark);
            let matched = matches!(sig, MatchSignal::Matched(_));
            return if matched != negated {
                Ok(MatchSignal::Matched(pos))
            } else {
                if !negated && track_diag && self.suppress_failures == 0 {
                    self.note_failure_desc(pos, format!("<{}>", rule_name));
                }
                Ok(MatchSignal::Fail)
            };
        }

        // Merge subrule high-water mark into the enclosing matcher:
        // - On failure: always merge non-empty expectations (or fall back to `<rule>`).
        // - On success: only merge if an inner branch reached strictly past `end`
        //   (never pollute `end` with `*`/`+` termination probes from `<ident>`).
        if track_diag && self.suppress_failures == 0 {
            let should_merge = match sig {
                MatchSignal::Matched(end) => {
                    sub_furthest_pos > end && !sub_furthest_expected.is_empty()
                }
                MatchSignal::Fail
                | MatchSignal::CutAlt
                | MatchSignal::CutRule
                | MatchSignal::RatchetAbort => !sub_furthest_expected.is_empty(),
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
                if self.flat_spans {
                    self.pos_trail.truncate(sub_mark.pos_len);
                    if let Some(&rid) = self.rule_id_lookup.and_then(|m| m.get(rule_name)) {
                        self.push_highlight_span(rid, depth + 1, node_start, node_end)?;
                    }
                    return Ok(MatchSignal::Matched(end));
                }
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
                    self.push_trace_from_map(
                        TraceEventKind::Match,
                        rule_name,
                        depth + 1,
                        node_start,
                        node_end,
                        (node_start, node_end),
                        &sub_caps,
                    )?;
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
            MatchSignal::Fail
            | MatchSignal::CutAlt
            | MatchSignal::CutRule
            | MatchSignal::RatchetAbort => {
                self.rewind(sub_mark);
                if self.record_trace && !silent {
                    let goal_detail = if self.goal_fail_seq != prev_goal_seq {
                        self.goal_fail.as_ref().and_then(|gf| {
                            if gf.rule == rule_name && gf.offset >= sub_furthest_pos.max(pos) {
                                let (ol, oc) = line_col_at(self.input, gf.open_offset);
                                Some((
                                    gf.offset,
                                    format!(
                                        "expected closing {} (to match {} at line {}:{})",
                                        gf.goal_desc, gf.open_desc, ol, oc
                                    ),
                                ))
                            } else {
                                None
                            }
                        })
                    } else {
                        None
                    };
                    let (fail_end, detail) = if let Some((goff, gmsg)) = goal_detail {
                        (goff, gmsg)
                    } else if sub_furthest_expected.is_empty() {
                        (sub_furthest_pos.max(pos), String::new())
                    } else {
                        (
                            sub_furthest_pos.max(pos),
                            format!("expected {}", sub_furthest_expected.join(" or ")),
                        )
                    };
                    self.push_trace(TraceEvent {
                        kind: TraceEventKind::Fail,
                        rule: rule_name.to_string(),
                        depth: depth + 1,
                        offset: pos,
                        end: fail_end,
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
            RxNode::PosCapture(slot, inner) => {
                if self.flat_spans && !self.record_pos_in_flat {
                    return self.match_with_k(inner, pos, depth, k);
                }
                let slot = *slot;
                let start = pos;
                let m = self.mark();
                let child_scope = self.next_pos_scope;
                self.next_pos_scope = self.next_pos_scope.wrapping_add(1);
                let parent_scope = core::mem::replace(&mut self.active_pos_scope, child_scope);
                let res = self.match_with_k(inner, pos, depth, &mut |eng, mid| {
                    let cap_mark = eng.mark();
                    eng.active_pos_scope = parent_scope;
                    eng.push_pos(parent_scope, slot, start, mid)?;
                    let r = k(eng, mid)?;
                    if !matches!(r, MatchSignal::Matched(_)) {
                        eng.rewind(cap_mark);
                        eng.active_pos_scope = child_scope;
                    }
                    Ok(r)
                });
                self.active_pos_scope = parent_scope;
                let res = res?;
                if !matches!(res, MatchSignal::Matched(_)) {
                    self.rewind(m);
                }
                Ok(res)
            }
            RxNode::NamedCapture(name, inner) => {
                if self.flat_spans {
                    return self.match_with_k(inner, pos, depth, k);
                }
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
            RxNode::ProtoDispatch => self.match_proto_dispatch_with_k(pos, depth, k),
            RxNode::AltOrdered(branches) => {
                self.match_alt_ordered_with_k(branches, pos, depth, k)
            }
            RxNode::AltLongest(branches) => {
                self.match_alt_longest_with_k(branches, pos, depth, k)
            }
            RxNode::ConjOrdered {
                branches,
                pure_span_preds,
            } => self.match_conj_ordered_with_k(branches, pure_span_preds, pos, depth, k),
            RxNode::ConjLongest {
                branches,
                pure_span_preds,
                fallback_driver_idx,
            } => self.match_conj_longest_with_k(
                branches,
                pure_span_preds,
                *fallback_driver_idx,
                pos,
                depth,
                k,
            ),
            RxNode::Goal {
                open,
                goal,
                inner,
                sigspace,
                ..
            } => self.match_goal_with_k(open, goal, inner, *sigspace, pos, depth, k),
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

    #[allow(clippy::too_many_arguments)]
    fn match_conj_exact(
        &mut self,
        branches: &[RxNode],
        pure_span_preds: &[bool],
        mut idx: usize,
        base_idx: usize,
        start_pos: usize,
        target_end: usize,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, usize) -> Result<MatchSignal, RegexRuntimeError>,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        // Fast iterative path for pure span-predicate conjuncts using
        // compile-time precomputed flags: O(1) Rust stack and zero AST walk
        // even across thousands of branches (e.g. 8,193-branch `ConjLongest`).
        while idx < branches.len()
            && !self.record_trace
            && pure_span_preds.get(idx).copied().unwrap_or(false)
        {
            self.tick()?;
            let m = self.mark();
            let sig = self.match_with_k(&branches[idx], start_pos, depth, &mut |_eng, mid| {
                if mid == target_end {
                    Ok(MatchSignal::Matched(mid))
                } else {
                    Ok(MatchSignal::Fail)
                }
            })?;
            self.rewind(m);
            match sig {
                MatchSignal::Matched(_) => idx += 1,
                other => return Ok(other),
            }
        }
        if idx >= branches.len() {
            return k(self, target_end);
        }
        if self.cps_depth + 2 >= MAX_CPS_DEPTH {
            return Err(RegexRuntimeError::MaxDepthExceeded);
        }
        let m = self.mark();
        let mut hit_target = false;
        let mut downstream_override: Option<MatchSignal> = None;
        let orig_suppress = self.suppress_failures;
        self.cps_depth += 1;
        let res = self.match_with_k(&branches[idx], start_pos, depth, &mut |eng, mid| {
            if downstream_override.is_some() {
                return Ok(MatchSignal::CutRule);
            }
            if mid != target_end {
                return Ok(MatchSignal::Fail);
            }
            hit_target = true;
            let sig = eng.match_conj_exact(
                branches,
                pure_span_preds,
                idx + 1,
                base_idx,
                start_pos,
                target_end,
                depth,
                k,
            )?;
            match sig {
                MatchSignal::Matched(end) => Ok(MatchSignal::Matched(end)),
                cut @ (MatchSignal::CutAlt | MatchSignal::CutRule) => {
                    // Tunnel downstream `::` / `:::` cuts past `branches[idx]` so an
                    // internal alternation inside a sibling conjunct can never swallow
                    // a `CutAlt` emitted by `branches[idx + 1..]` or `k`. Leave
                    // `RatchetAbort` untouched so any `::` / `:::` inside `branches[idx]`
                    // can upgrade it to a cut and record `committed_fail`.
                    downstream_override = Some(cut);
                    eng.suppress_failures = orig_suppress + 1;
                    Ok(MatchSignal::CutRule)
                }
                other @ (MatchSignal::Fail | MatchSignal::RatchetAbort) => Ok(other),
            }
        });
        self.cps_depth -= 1;
        self.suppress_failures = orig_suppress;
        let sig = res?;
        if let Some(ov) = downstream_override {
            self.rewind(m);
            return Ok(ov);
        }
        if !matches!(sig, MatchSignal::Matched(_)) {
            if self.record_trace && !hit_target && matches!(sig, MatchSignal::Fail) {
                self.push_trace_from_trail(
                    TraceEventKind::Backtrack,
                    "<conj>",
                    depth,
                    start_pos,
                    target_end,
                    format!(
                        "branch #{} rejected span [{}..{}]",
                        base_idx + idx,
                        start_pos,
                        target_end
                    ),
                )?;
            }
            self.rewind(m);
        }
        Ok(sig)
    }

    fn match_conj_ordered_with_k(
        &mut self,
        branches: &[RxNode],
        pure_span_preds: &[bool],
        pos: usize,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, usize) -> Result<MatchSignal, RegexRuntimeError>,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        if branches.is_empty() {
            return k(self, pos);
        }
        if branches.len() == 1 {
            return self.match_with_k(&branches[0], pos, depth, k);
        }
        if self.record_trace {
            self.push_trace_from_trail(
                TraceEventKind::Conj,
                "<conj>",
                depth,
                pos,
                pos,
                format!("&& ordered ({} branches)", branches.len()),
            )?;
        }
        let m = self.mark();
        let saved_committed = self.committed_fail.clone();
        let saved_goal = self.goal_fail.clone();
        let orig_suppress = self.suppress_failures;
        let mut own_ratchet_abort = false;
        let mut downstream_override: Option<MatchSignal> = None;
        let tail_pure = pure_span_preds.get(1..).unwrap_or(&[]);
        let res = self.match_with_k(&branches[0], pos, depth, &mut |eng, target_end| {
            if downstream_override.is_some() {
                return Ok(MatchSignal::CutRule);
            }
            let sig = eng.match_conj_exact(
                &branches[1..],
                tail_pure,
                0,
                1,
                pos,
                target_end,
                depth,
                &mut |eng2, end| {
                    if eng2
                        .committed_fail
                        .as_ref()
                        .is_some_and(|(p, _, _)| *p < end)
                    {
                        eng2.committed_fail = saved_committed.clone();
                    }
                    if eng2.goal_fail.as_ref().is_some_and(|gf| gf.offset <= end) {
                        eng2.goal_fail = saved_goal.clone();
                    }
                    let r = k(eng2, end)?;
                    if matches!(r, MatchSignal::Fail) && eng2.flags.ratchet {
                        own_ratchet_abort = true;
                        return Ok(MatchSignal::RatchetAbort);
                    }
                    Ok(r)
                },
            )?;
            match sig {
                MatchSignal::Matched(end) => Ok(MatchSignal::Matched(end)),
                cut @ (MatchSignal::CutAlt | MatchSignal::CutRule) => {
                    downstream_override = Some(cut);
                    eng.suppress_failures = orig_suppress + 1;
                    Ok(MatchSignal::CutRule)
                }
                other @ (MatchSignal::Fail | MatchSignal::RatchetAbort) => Ok(other),
            }
        });
        self.suppress_failures = orig_suppress;
        let sig = res?;
        if let Some(ov) = downstream_override {
            self.rewind(m);
            return Ok(ov);
        }
        if !matches!(sig, MatchSignal::Matched(_)) {
            self.rewind(m);
        }
        Ok(if own_ratchet_abort && sig == MatchSignal::RatchetAbort {
            MatchSignal::Fail
        } else {
            sig
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn match_conj_longest_with_k(
        &mut self,
        branches: &[RxNode],
        pure_span_preds: &[bool],
        fallback_driver_idx: usize,
        pos: usize,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, usize) -> Result<MatchSignal, RegexRuntimeError>,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        if branches.is_empty() {
            return k(self, pos);
        }
        if branches.len() == 1 {
            return self.match_with_k(&branches[0], pos, depth, k);
        }

        // Probe every branch's declarative prefix without emitting speculative trace events.
        // If any branch cannot start at `pos`, fail fast while preserving probe expectations.
        let orig_trace = self.record_trace;
        let saved_furthest_pos = self.furthest_pos;
        let saved_furthest_rule = self.furthest_rule.clone();
        let saved_furthest_expected = self.furthest_expected.clone();
        let saved_committed = self.committed_fail.clone();
        let saved_goal = self.goal_fail.clone();
        self.record_trace = false;

        let mut best_driver: Option<(usize, usize, usize)> = None;
        let probe_res: Result<bool, RegexRuntimeError> = (|| {
            for (bi, b) in branches.iter().enumerate() {
                self.tick()?;
                let pm = self.mark();
                let cand = self.probe_declarative_prefix(b, pos, depth, LtmScore::zero())?;
                self.rewind(pm);
                let Some((_, score)) = cand else {
                    return Ok(false);
                };
                if !score.terminated {
                    let is_better = match best_driver {
                        None => true,
                        Some((best_i, best_decl, best_lit)) => {
                            score
                                .decl_len
                                .cmp(&best_decl)
                                .then_with(|| best_lit.cmp(&score.lit_prefix))
                                .then_with(|| bi.cmp(&best_i))
                                == core::cmp::Ordering::Less
                        }
                    };
                    if is_better {
                        best_driver = Some((bi, score.decl_len, score.lit_prefix));
                    }
                }
            }
            Ok(true)
        })();

        self.record_trace = orig_trace;
        if !probe_res? {
            self.committed_fail = saved_committed;
            self.goal_fail = saved_goal;
            return Ok(MatchSignal::Fail);
        }

        self.furthest_pos = saved_furthest_pos;
        self.furthest_rule = saved_furthest_rule;
        self.furthest_expected = saved_furthest_expected;
        self.committed_fail = saved_committed.clone();
        self.goal_fail = saved_goal.clone();

        // Pick the tightest non-terminated declarative driver branch (smallest
        // decl_len, then highest lit_prefix, then leftmost). When all branches
        // were terminated, use the compile-time precomputed `fallback_driver_idx`
        // (first greedy branch, or 0) in O(1) with zero AST walk.
        let driver_idx = best_driver
            .map(|(i, _, _)| i)
            .unwrap_or(fallback_driver_idx.min(branches.len() - 1));

        if self.record_trace {
            self.push_trace_from_trail(
                TraceEventKind::Conj,
                "<conj>",
                depth,
                pos,
                pos,
                format!("& ltm ({} branches, driver #{})", branches.len(), driver_idx),
            )?;
        }

        let m = self.mark();
        if driver_idx == 0 {
            let orig_suppress = self.suppress_failures;
            let mut own_ratchet_abort = false;
            let mut downstream_override: Option<MatchSignal> = None;
            let tail_pure = pure_span_preds.get(1..).unwrap_or(&[]);
            let res = self.match_with_k(&branches[0], pos, depth, &mut |eng, target_end| {
                if downstream_override.is_some() {
                    return Ok(MatchSignal::CutRule);
                }
                let sig = eng.match_conj_exact(
                    &branches[1..],
                    tail_pure,
                    0,
                    1,
                    pos,
                    target_end,
                    depth,
                    &mut |eng2, end| {
                        if eng2
                            .committed_fail
                            .as_ref()
                            .is_some_and(|(p, _, _)| *p < end)
                        {
                            eng2.committed_fail = saved_committed.clone();
                        }
                        if eng2.goal_fail.as_ref().is_some_and(|gf| gf.offset <= end) {
                            eng2.goal_fail = saved_goal.clone();
                        }
                        let r = k(eng2, end)?;
                        if matches!(r, MatchSignal::Fail) && eng2.flags.ratchet {
                            own_ratchet_abort = true;
                            return Ok(MatchSignal::RatchetAbort);
                        }
                        Ok(r)
                    },
                )?;
                match sig {
                    MatchSignal::Matched(end) => Ok(MatchSignal::Matched(end)),
                    cut @ (MatchSignal::CutAlt | MatchSignal::CutRule) => {
                        downstream_override = Some(cut);
                        eng.suppress_failures = orig_suppress + 1;
                        Ok(MatchSignal::CutRule)
                    }
                    other @ (MatchSignal::Fail | MatchSignal::RatchetAbort) => Ok(other),
                }
            });
            self.suppress_failures = orig_suppress;
            let sig = res?;
            if let Some(ov) = downstream_override {
                self.rewind(m);
                return Ok(ov);
            }
            if !matches!(sig, MatchSignal::Matched(_)) {
                self.rewind(m);
            }
            return Ok(if own_ratchet_abort && sig == MatchSignal::RatchetAbort {
                MatchSignal::Fail
            } else {
                sig
            });
        }

        // Non-zero driver: generate candidate `target_end`s from `branches[driver_idx]`
        // (preserving failure diagnostics if the driver itself fails), then evaluate
        // all `branches[0..n]` strictly left-to-right on a clean trail so captures
        // and trace order are exact.
        let orig_suppress = self.suppress_failures;
        let pre_driver_furthest = if orig_trace {
            Some((
                self.furthest_pos,
                self.furthest_rule.clone(),
                self.furthest_expected.clone(),
            ))
        } else {
            None
        };
        let mut seen_ends: BTreeSet<usize> = BTreeSet::new();
        let mut exact_override: Option<MatchSignal> = None;

        self.record_trace = false;
        let driver_res =
            self.match_with_k(&branches[driver_idx], pos, depth, &mut |eng, target_end| {
                if exact_override.is_some() {
                    return Ok(MatchSignal::CutRule);
                }
                if !seen_ends.insert(target_end) {
                    return Ok(MatchSignal::Fail);
                }
                eng.charge_alloc(core::mem::size_of::<usize>() * 2)?;

                let saved_caps = eng.cap_trail.split_off(m.cap_len);
                let saved_pos = eng.pos_trail.split_off(m.pos_len);
                let saved_children = eng.child_trail.split_off(m.child_len);
                let saved_spans = eng.span_trail.split_off(m.span_len);
                let saved_cs =
                    core::mem::replace(&mut eng.cap_start_override, m.cap_start_override);
                let saved_ce = core::mem::replace(&mut eng.cap_end_override, m.cap_end_override);

                eng.record_trace = orig_trace;
                let mut own_ratchet_abort = false;
                let exact_res = eng.match_conj_exact(
                    branches,
                    pure_span_preds,
                    0,
                    0,
                    pos,
                    target_end,
                    depth,
                    &mut |eng2, end| {
                        if eng2
                            .committed_fail
                            .as_ref()
                            .is_some_and(|(p, _, _)| *p < end)
                        {
                            eng2.committed_fail = saved_committed.clone();
                        }
                        if eng2.goal_fail.as_ref().is_some_and(|gf| gf.offset <= end) {
                            eng2.goal_fail = saved_goal.clone();
                        }
                        let r = k(eng2, end)?;
                        if matches!(r, MatchSignal::Fail) && eng2.flags.ratchet {
                            own_ratchet_abort = true;
                            return Ok(MatchSignal::RatchetAbort);
                        }
                        Ok(r)
                    },
                );
                eng.record_trace = false;

                let sig = exact_res?;
                match sig {
                    MatchSignal::Matched(final_end) => Ok(MatchSignal::Matched(final_end)),
                    MatchSignal::RatchetAbort => {
                        exact_override = Some(if own_ratchet_abort {
                            MatchSignal::Fail
                        } else {
                            MatchSignal::RatchetAbort
                        });
                        // Unwind the driver generator with `CutRule` (never downgraded by
                        // `::` or `Alt*`) and suppress diagnostics so `branches[driver_idx]`
                        // cannot double-record cuts already evaluated.
                        eng.suppress_failures = orig_suppress + 1;
                        Ok(MatchSignal::CutRule)
                    }
                    cut @ (MatchSignal::CutAlt | MatchSignal::CutRule) => {
                        exact_override = Some(cut);
                        eng.suppress_failures = orig_suppress + 1;
                        Ok(MatchSignal::CutRule)
                    }
                    MatchSignal::Fail => {
                        eng.rewind(m);
                        eng.cap_trail.extend(saved_caps);
                        eng.pos_trail.extend(saved_pos);
                        eng.child_trail.extend(saved_children);
                        eng.span_trail.extend(saved_spans);
                        eng.cap_start_override = saved_cs;
                        eng.cap_end_override = saved_ce;
                        Ok(MatchSignal::Fail)
                    }
                }
            });
        self.record_trace = orig_trace;
        self.suppress_failures = orig_suppress;

        let driver_sig = driver_res?;
        if let Some(ov) = exact_override {
            self.rewind(m);
            return Ok(ov);
        }
        if matches!(driver_sig, MatchSignal::Matched(_)) {
            return Ok(driver_sig);
        }
        self.rewind(m);
        // If the driver failed without yielding any candidate span while tracing
        // is enabled, replay it once with tracing active from the pre-driver
        // diagnostic state (then restore post-driver diagnostics) so subrule
        // `Fail` / `Goal` / `Cut` trace events carry complete `end` and `detail`.
        if orig_trace && seen_ends.is_empty() {
            let post_furthest_pos = self.furthest_pos;
            let post_furthest_rule = self.furthest_rule.clone();
            let post_furthest_expected = self.furthest_expected.clone();
            let post_committed = self.committed_fail.clone();
            let post_goal = self.goal_fail.clone();
            let post_goal_seq = self.goal_fail_seq;
            if let Some((pre_pos, pre_rule, pre_exp)) = pre_driver_furthest {
                self.furthest_pos = pre_pos;
                self.furthest_rule = pre_rule;
                self.furthest_expected = pre_exp;
            }
            self.committed_fail = saved_committed;
            self.goal_fail = saved_goal;
            let replay_res = self.match_with_k(&branches[driver_idx], pos, depth, &mut |_, _| {
                Ok(MatchSignal::Fail)
            });
            self.furthest_pos = post_furthest_pos;
            self.furthest_rule = post_furthest_rule;
            self.furthest_expected = post_furthest_expected;
            self.committed_fail = post_committed;
            self.goal_fail = post_goal;
            self.goal_fail_seq = post_goal_seq;
            self.rewind(m);
            let _ = replay_res?;
        }
        Ok(driver_sig)
    }

    #[allow(clippy::too_many_arguments)]
    fn match_goal_with_k(
        &mut self,
        open: &RxNode,
        goal: &RxNode,
        inner: &RxNode,
        sigspace: bool,
        pos: usize,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, usize) -> Result<MatchSignal, RegexRuntimeError>,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        let start_mark = self.mark();
        let saved_goal = self.goal_fail.clone();
        let open_pos = pos;
        let sig = self.match_with_k(open, pos, depth, &mut |eng, after_open| {
            let goal_desc = eng.describe_goal_node(goal);
            let open_desc = eng.describe_open_node(open, open_pos, after_open);
            if eng.record_trace {
                let cur_rule = eng.current_rule.clone();
                eng.push_trace_from_trail(
                    TraceEventKind::Goal,
                    &cur_rule,
                    depth,
                    open_pos,
                    after_open,
                    format!("open {} expecting {}", open_desc, goal_desc),
                )?;
            }
            let after_open_ws = if sigspace {
                match eng.match_ws(after_open, depth)? {
                    MatchSignal::Matched(p) => p,
                    other => return Ok(other),
                }
            } else {
                after_open
            };

            let mut goal_ever_matched = false;
            let mut deepest_goal_miss: Option<usize> = None;

            let inner_sig =
                eng.match_with_k(inner, after_open_ws, depth, &mut |eng2, after_inner| {
                    let before_goal = if sigspace {
                        match eng2.match_ws(after_inner, depth)? {
                            MatchSignal::Matched(p) => p,
                            other => return Ok(other),
                        }
                    } else {
                        after_inner
                    };

                    let mut matched_this_goal = false;
                    let g_sig =
                        eng2.match_with_k(goal, before_goal, depth, &mut |eng3, after_goal| {
                            matched_this_goal = true;
                            goal_ever_matched = true;
                            if eng3.goal_fail.as_ref().is_some_and(|gf| gf.offset <= after_goal) {
                                eng3.goal_fail = saved_goal.clone();
                            }
                            if eng3.record_trace {
                                let cur_rule = eng3.current_rule.clone();
                                eng3.push_trace_from_trail(
                                    TraceEventKind::Goal,
                                    &cur_rule,
                                    depth,
                                    before_goal,
                                    after_goal,
                                    format!("matched closing {}", goal_desc),
                                )?;
                            }
                            k(eng3, after_goal)
                        })?;
                    if !matched_this_goal && matches!(g_sig, MatchSignal::Fail) {
                        deepest_goal_miss = Some(
                            deepest_goal_miss.map_or(before_goal, |prev| prev.max(before_goal)),
                        );
                    }
                    Ok(g_sig)
                })?;

            if !matches!(inner_sig, MatchSignal::Matched(_)) && !goal_ever_matched {
                if let Some(miss_pos) = deepest_goal_miss {
                    let cur_rule = eng.current_rule.clone();
                    eng.record_goal_fail(
                        miss_pos,
                        cur_rule.clone(),
                        goal_desc.clone(),
                        open_desc.clone(),
                        open_pos,
                    );
                    eng.note_failure_desc(miss_pos, goal_desc.clone());
                    if eng.record_trace {
                        let (ol, oc) = line_col_at(eng.input, open_pos);
                        eng.push_trace_from_trail(
                            TraceEventKind::Goal,
                            &cur_rule,
                            depth,
                            miss_pos,
                            miss_pos,
                            format!(
                                "missing closing {} (to match {} at line {}:{})",
                                goal_desc, open_desc, ol, oc
                            ),
                        )?;
                    }
                }
            }
            Ok(inner_sig)
        })?;
        if !matches!(sig, MatchSignal::Matched(_)) {
            self.rewind(start_mark);
        }
        Ok(sig)
    }

    #[inline(never)]
    fn match_proto_dispatch_with_k(
        &mut self,
        pos: usize,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, usize) -> Result<MatchSignal, RegexRuntimeError>,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        if let (Some(cg), Some(cur_rid)) = (self.compiled, self.current_rule_id) {
            let cands = cg.proto_candidates(cur_rid);
            if cands.is_empty() {
                return Ok(MatchSignal::Fail);
            }
            let mut survivor_count = 0usize;
            let mut single_cid = cands[0];
            for (ci, &cid) in cands.iter().enumerate() {
                if ci & 63 == 0 {
                    self.tick()?;
                }
                if self.first_set_may_match_at(cg.rule(cid).first_set, pos) {
                    single_cid = cid;
                    survivor_count += 1;
                }
            }
            if survivor_count == 0 && !self.track_diagnostics {
                return Ok(MatchSignal::Fail);
            }
            if survivor_count == 1 && !self.record_trace {
                let m = self.mark();
                let saved_committed = if self.track_diagnostics {
                    self.committed_fail.clone()
                } else {
                    None
                };
                let saved_goal = if self.track_diagnostics {
                    self.goal_fail.clone()
                } else {
                    None
                };
                let sig = self.match_subrule_compiled(
                    cg,
                    single_cid,
                    false,
                    false,
                    false,
                    SubruleArgs::ForwardActiveFrame,
                    pos,
                    depth,
                )?;
                match sig {
                    MatchSignal::Matched(mid) => {
                        if self.track_diagnostics {
                            if self
                                .committed_fail
                                .as_ref()
                                .is_some_and(|(p, _, _)| *p < mid)
                            {
                                self.committed_fail = saved_committed;
                            }
                            if self.goal_fail.as_ref().is_some_and(|gf| gf.offset <= mid) {
                                self.goal_fail = saved_goal;
                            }
                        }
                        let r = k(self, mid)?;
                        if matches!(r, MatchSignal::Matched(_)) {
                            return Ok(r);
                        }
                        self.rewind(m);
                        return Ok(match r {
                            MatchSignal::CutAlt
                            | MatchSignal::CutRule
                            | MatchSignal::RatchetAbort => r,
                            _ => MatchSignal::Fail,
                        });
                    }
                    MatchSignal::CutAlt => {
                        self.rewind(m);
                        return Ok(MatchSignal::Fail);
                    }
                    MatchSignal::CutRule => {
                        self.rewind(m);
                        return Ok(MatchSignal::CutRule);
                    }
                    MatchSignal::RatchetAbort => {
                        self.rewind(m);
                        return Ok(MatchSignal::RatchetAbort);
                    }
                    MatchSignal::Fail => {
                        self.rewind(m);
                        if !self.track_diagnostics {
                            return Ok(MatchSignal::Fail);
                        }
                    }
                }
            }

            // Multi-survivor or diagnostic fallback: probe only FirstSet survivors
            // (or all candidates if survivor_count == 0 and diagnostics are requested).
            let prev_trace = self.record_trace;
            let track_diag = self.track_diagnostics;
            let saved_furthest_pos = self.furthest_pos;
            let saved_furthest_rule = if track_diag {
                self.furthest_rule.clone()
            } else {
                String::new()
            };
            let saved_furthest_expected = if track_diag {
                self.furthest_expected.clone()
            } else {
                Vec::new()
            };
            let saved_committed = if track_diag {
                self.committed_fail.clone()
            } else {
                None
            };
            let saved_goal = if track_diag {
                self.goal_fail.clone()
            } else {
                None
            };
            self.record_trace = false;

            let filter_by_first = survivor_count > 0;
            let ranked_cap = if filter_by_first {
                survivor_count
            } else {
                cands.len()
            };
            self.charge_alloc(
                ranked_cap.saturating_mul(core::mem::size_of::<(usize, usize, usize)>()),
            )?;
            let mut ranked: Vec<(usize, usize, usize)> = Vec::with_capacity(ranked_cap);
            let probe_res: Result<(), RegexRuntimeError> = (|| {
                for (ci, &cid) in cands.iter().enumerate() {
                    if ci & 63 == 0 {
                        self.tick()?;
                    }
                    let crule = cg.rule(cid);
                    if filter_by_first && !self.first_set_may_match_at(crule.first_set, pos) {
                        continue;
                    }
                    let pm = self.mark();
                    let prev_flags = self.flags;
                    let prev_rid = self.current_rule_id.replace(cid);
                    let prev_rule = if track_diag {
                        core::mem::replace(&mut self.current_rule, crule.name.clone())
                    } else {
                        String::new()
                    };
                    self.flags = crule.program.flags;
                    let fwd = self.param_stack.last().cloned().flatten();
                    self.param_stack.push(fwd);
                    let probed = self.probe_declarative_prefix(
                        &crule.program.root,
                        pos,
                        depth + 1,
                        LtmScore::zero(),
                    );
                    self.param_stack.pop();
                    self.flags = prev_flags;
                    self.current_rule_id = prev_rid;
                    if track_diag {
                        self.current_rule = prev_rule;
                    }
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
                if track_diag {
                    self.committed_fail = saved_committed;
                    self.goal_fail = saved_goal;
                }
                return Ok(MatchSignal::Fail);
            }
            if track_diag {
                self.furthest_pos = saved_furthest_pos;
                self.furthest_rule = saved_furthest_rule;
                self.furthest_expected = saved_furthest_expected;
                self.committed_fail = saved_committed.clone();
                self.goal_fail = saved_goal.clone();
            }
            ranked.sort_by(|a, b| {
                b.0.cmp(&a.0)
                    .then_with(|| b.1.cmp(&a.1))
                    .then_with(|| a.2.cmp(&b.2))
            });

            let m = self.mark();
            for &(_, _, ci) in &ranked {
                let cid = cands[ci];
                let sig = self.match_subrule_compiled(
                    cg,
                    cid,
                    false,
                    false,
                    false,
                    SubruleArgs::ForwardActiveFrame,
                    pos,
                    depth,
                )?;
                match sig {
                    MatchSignal::Matched(mid) => {
                        if track_diag {
                            if self
                                .committed_fail
                                .as_ref()
                                .is_some_and(|(p, _, _)| *p < mid)
                            {
                                self.committed_fail = saved_committed.clone();
                            }
                            if self.goal_fail.as_ref().is_some_and(|gf| gf.offset <= mid) {
                                self.goal_fail = saved_goal.clone();
                            }
                        }
                        let r = k(self, mid)?;
                        if matches!(r, MatchSignal::Matched(_)) {
                            return Ok(r);
                        }
                        self.rewind(m);
                        if matches!(
                            r,
                            MatchSignal::CutAlt
                                | MatchSignal::CutRule
                                | MatchSignal::RatchetAbort
                        ) {
                            return Ok(r);
                        }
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
                    MatchSignal::RatchetAbort => {
                        self.rewind(m);
                        return Ok(MatchSignal::RatchetAbort);
                    }
                    MatchSignal::Fail => {
                        self.rewind(m);
                    }
                }
            }
            return Ok(MatchSignal::Fail);
        }

        let cands = self.proto_candidates()?;
        if cands.is_empty() {
            return Ok(MatchSignal::Fail);
        }
        let prev_trace = self.record_trace;
        let track_diag = self.track_diagnostics;
        let saved_furthest_pos = self.furthest_pos;
        let saved_furthest_rule = if track_diag {
            self.furthest_rule.clone()
        } else {
            String::new()
        };
        let saved_furthest_expected = if track_diag {
            self.furthest_expected.clone()
        } else {
            Vec::new()
        };
        let saved_committed = if track_diag {
            self.committed_fail.clone()
        } else {
            None
        };
        let saved_goal = if track_diag {
            self.goal_fail.clone()
        } else {
            None
        };
        self.record_trace = false;

        self.charge_alloc(
            cands
                .len()
                .saturating_mul(core::mem::size_of::<(usize, usize, usize)>()),
        )?;
        let mut ranked: Vec<(usize, usize, usize)> = Vec::with_capacity(cands.len());
        let probe_res: Result<(), RegexRuntimeError> = (|| {
            for (ci, &cname) in cands.iter().enumerate() {
                if ci & 63 == 0 {
                    self.tick()?;
                }
                let Some(prog) = self.grammar.get(cname).cloned() else {
                    continue;
                };
                let pm = self.mark();
                let prev_flags = self.flags;
                let prev_rule = core::mem::replace(&mut self.current_rule, cname.to_string());
                self.flags = prog.flags;
                let fwd = self.param_stack.last().cloned().flatten();
                self.param_stack.push(fwd);
                let probed =
                    self.probe_declarative_prefix(&prog.root, pos, depth + 1, LtmScore::zero());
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
            self.goal_fail = saved_goal;
            return Ok(MatchSignal::Fail);
        }
        self.furthest_pos = saved_furthest_pos;
        self.furthest_rule = saved_furthest_rule;
        self.furthest_expected = saved_furthest_expected;
        self.committed_fail = saved_committed.clone();
        self.goal_fail = saved_goal.clone();

        ranked.sort_by(|a, b| {
            b.0.cmp(&a.0)
                .then_with(|| b.1.cmp(&a.1))
                .then_with(|| a.2.cmp(&b.2))
        });

        let m = self.mark();
        for &(_, _, ci) in &ranked {
            let cname = cands[ci];
            let sig = self.match_subrule(
                cname,
                false,
                false,
                false,
                SubruleArgs::ForwardActiveFrame,
                pos,
                depth,
            )?;
            match sig {
                MatchSignal::Matched(mid) => {
                    if self
                        .committed_fail
                        .as_ref()
                        .is_some_and(|(p, _, _)| *p < mid)
                    {
                        self.committed_fail = saved_committed.clone();
                    }
                    if self.goal_fail.as_ref().is_some_and(|gf| gf.offset <= mid) {
                        self.goal_fail = saved_goal.clone();
                    }
                    let r = k(self, mid)?;
                    if matches!(r, MatchSignal::Matched(_)) {
                        return Ok(r);
                    }
                    self.rewind(m);
                    if matches!(
                        r,
                        MatchSignal::CutAlt
                            | MatchSignal::CutRule
                            | MatchSignal::RatchetAbort
                    ) {
                        return Ok(r);
                    }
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
                MatchSignal::RatchetAbort => {
                    self.rewind(m);
                    return Ok(MatchSignal::RatchetAbort);
                }
                MatchSignal::Fail => {
                    self.rewind(m);
                }
            }
        }
        Ok(MatchSignal::Fail)
    }

    #[inline(never)]
    fn match_alt_ordered_with_k(
        &mut self,
        branches: &[RxNode],
        pos: usize,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, usize) -> Result<MatchSignal, RegexRuntimeError>,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        let m = self.mark();
        let saved_committed = self.committed_fail.clone();
        let saved_goal = self.goal_fail.clone();
        for b in branches {
            let mut body_matched = false;
            let mut k_cut_alt = false;
            let sig = self.match_with_k(b, pos, depth, &mut |eng, mid| {
                body_matched = true;
                // Branch body succeeded; any earlier abandoned inner cut or goal failure is superseded.
                if eng.committed_fail.as_ref().is_some_and(|(p, _, _)| *p < mid) {
                    eng.committed_fail = saved_committed.clone();
                }
                if eng.goal_fail.as_ref().is_some_and(|gf| gf.offset <= mid) {
                    eng.goal_fail = saved_goal.clone();
                }
                let r = k(eng, mid)?;
                k_cut_alt = matches!(r, MatchSignal::CutAlt);
                Ok(r)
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
                    return Ok(if k_cut_alt {
                        MatchSignal::CutAlt
                    } else {
                        MatchSignal::Fail
                    });
                }
                MatchSignal::CutRule => {
                    self.rewind(m);
                    return Ok(MatchSignal::CutRule);
                }
                MatchSignal::RatchetAbort => {
                    self.rewind(m);
                    return Ok(MatchSignal::RatchetAbort);
                }
            }
        }
        Ok(MatchSignal::Fail)
    }

    #[inline(never)]
    fn match_alt_longest_with_k(
        &mut self,
        branches: &[RxNode],
        pos: usize,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, usize) -> Result<MatchSignal, RegexRuntimeError>,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        // Fast FirstSet pruning when executing against a pre-indexed `CompiledGrammar`.
        let compiled_bsets = self
            .compiled
            .zip(self.current_rule_id)
            .and_then(|(cg, rid)| cg.alt_branch_first_sets(rid, branches))
            .filter(|bs| bs.len() == branches.len());
        let mut filter_bsets: Option<&[crate::regex::compiled::FirstSet]> = None;
        let mut filter_survivors = 0usize;
        if let Some(bsets) = compiled_bsets {
            let mut survivor_count = 0usize;
            let mut single_bi = 0usize;
            for (bi, fs) in bsets.iter().enumerate() {
                if bi & 63 == 0 {
                    self.tick()?;
                }
                if self.first_set_may_match_at(*fs, pos) {
                    single_bi = bi;
                    survivor_count += 1;
                }
            }
            if survivor_count == 0 && !self.track_diagnostics {
                return Ok(MatchSignal::Fail);
            }
            if survivor_count == 1 && !self.record_trace {
                let m = self.mark();
                let saved_committed = if self.track_diagnostics {
                    self.committed_fail.clone()
                } else {
                    None
                };
                let saved_goal = if self.track_diagnostics {
                    self.goal_fail.clone()
                } else {
                    None
                };
                let mut k_cut_alt = false;
                let sig = self.match_with_k(&branches[single_bi], pos, depth, &mut |eng, mid| {
                    if eng.track_diagnostics {
                        if eng
                            .committed_fail
                            .as_ref()
                            .is_some_and(|(p, _, _)| *p < mid)
                        {
                            eng.committed_fail = saved_committed.clone();
                        }
                        if eng.goal_fail.as_ref().is_some_and(|gf| gf.offset <= mid) {
                            eng.goal_fail = saved_goal.clone();
                        }
                    }
                    let r = k(eng, mid)?;
                    k_cut_alt = matches!(r, MatchSignal::CutAlt);
                    Ok(r)
                })?;
                match sig {
                    MatchSignal::Matched(end) => return Ok(MatchSignal::Matched(end)),
                    MatchSignal::CutAlt => {
                        self.rewind(m);
                        return Ok(if k_cut_alt {
                            MatchSignal::CutAlt
                        } else {
                            MatchSignal::Fail
                        });
                    }
                    MatchSignal::CutRule => {
                        self.rewind(m);
                        return Ok(MatchSignal::CutRule);
                    }
                    MatchSignal::RatchetAbort => {
                        self.rewind(m);
                        return Ok(MatchSignal::RatchetAbort);
                    }
                    MatchSignal::Fail => {
                        self.rewind(m);
                        if !self.track_diagnostics {
                            return Ok(MatchSignal::Fail);
                        }
                    }
                }
            }
            if survivor_count > 0 {
                filter_bsets = Some(bsets);
                filter_survivors = survivor_count;
            }
        }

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
        let track_diag = self.track_diagnostics;
        let saved_furthest_pos = self.furthest_pos;
        let saved_furthest_rule = if track_diag {
            self.furthest_rule.clone()
        } else {
            String::new()
        };
        let saved_furthest_expected = if track_diag {
            self.furthest_expected.clone()
        } else {
            Vec::new()
        };
        let saved_committed = if track_diag {
            self.committed_fail.clone()
        } else {
            None
        };
        let saved_goal = if track_diag {
            self.goal_fail.clone()
        } else {
            None
        };
        self.record_trace = false;

        let ranked_cap = if filter_bsets.is_some() {
            filter_survivors
        } else {
            branches.len()
        };
        self.charge_alloc(
            ranked_cap.saturating_mul(core::mem::size_of::<(usize, usize, usize)>()),
        )?;
        let mut ranked: Vec<(usize, usize, usize)> = Vec::with_capacity(ranked_cap);
        let probe_res: Result<(), RegexRuntimeError> = (|| {
            for (bi, b) in branches.iter().enumerate() {
                if bi & 63 == 0 {
                    self.tick()?;
                }
                if let Some(bsets) = filter_bsets {
                    if !self.first_set_may_match_at(bsets[bi], pos) {
                        continue;
                    }
                }
                let pm = self.mark();
                let probed = self.probe_declarative_prefix(b, pos, depth, LtmScore::zero())?;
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
            self.goal_fail = saved_goal;
            return Ok(MatchSignal::Fail);
        }

        // At least one branch matched its declarative prefix; restore
        // pre-probe failure state so real execution records clean errors.
        self.furthest_pos = saved_furthest_pos;
        self.furthest_rule = saved_furthest_rule;
        self.furthest_expected = saved_furthest_expected;
        self.committed_fail = saved_committed.clone();
        self.goal_fail = saved_goal.clone();

        ranked.sort_by(|a, b| {
            b.0.cmp(&a.0)
                .then_with(|| b.1.cmp(&a.1))
                .then_with(|| a.2.cmp(&b.2))
        });

        if self.record_trace && ranked.len() > 1 {
            let (w_decl, w_lit, w_idx) = ranked[0];
            self.push_trace_from_trail(
                TraceEventKind::Ltm,
                "<ltm>",
                depth,
                pos,
                pos + w_decl,
                format!(
                    "branch #{} won (decl={}, lit={}) over {} alt(s)",
                    w_idx,
                    w_decl,
                    w_lit,
                    ranked.len() - 1
                ),
            )?;
        }

        let m = self.mark();
        for (rank_pos, &(_, _, bi)) in ranked.iter().enumerate() {
            if rank_pos > 0 && self.record_trace {
                self.push_trace_from_trail(
                    TraceEventKind::Backtrack,
                    "<ltm>",
                    depth,
                    pos,
                    pos,
                    format!("try branch #{}", bi),
                )?;
            }
            let mut body_matched = false;
            let mut k_cut_alt = false;
            let sig = self.match_with_k(&branches[bi], pos, depth, &mut |eng, mid| {
                body_matched = true;
                if eng.committed_fail.as_ref().is_some_and(|(p, _, _)| *p < mid) {
                    eng.committed_fail = saved_committed.clone();
                }
                if eng.goal_fail.as_ref().is_some_and(|gf| gf.offset <= mid) {
                    eng.goal_fail = saved_goal.clone();
                }
                let r = k(eng, mid)?;
                k_cut_alt = matches!(r, MatchSignal::CutAlt);
                Ok(r)
            })?;
            match sig {
                MatchSignal::Matched(end) => return Ok(MatchSignal::Matched(end)),
                MatchSignal::CutAlt => {
                    self.rewind(m);
                    return Ok(if k_cut_alt {
                        MatchSignal::CutAlt
                    } else {
                        MatchSignal::Fail
                    });
                }
                MatchSignal::CutRule => {
                    self.rewind(m);
                    return Ok(MatchSignal::CutRule);
                }
                MatchSignal::RatchetAbort => {
                    self.rewind(m);
                    return Ok(MatchSignal::RatchetAbort);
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

}
