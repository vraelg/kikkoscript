use alloc::{
    format,
    string::String,
    vec,
    vec::Vec,
};
use super::{Mark, MatchSignal, Matcher, MAX_CPS_DEPTH};
use crate::regex::{
    ast::{node_has_internal_backtracking, QuantMode, RxNode},
    types::{RegexRuntimeError, TraceEventKind},
};

impl<'a> Matcher<'a> {

    pub(super) fn match_seq_with_k(
        &mut self,
        items: &[RxNode],
        start_idx: usize,
        start_pos: usize,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, usize) -> Result<MatchSignal, RegexRuntimeError>,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        // Iterate linearly over deterministic items AND `::`/`:::` cuts with O(1)
        // Rust stack so arbitrarily long flat `Seq`s never stack-overflow.
        let mut idx = start_idx;
        let mut pos = start_pos;
        let prefix_mark = self.mark();
        // Stack of active cuts: (is_rule_cut, cut_pos, saved_pos, saved_rule, saved_expected).
        // Empty Vec allocates nothing on the hot path.
        let mut commits: Vec<(bool, usize, usize, String, Vec<String>)> = Vec::new();
        let mut sig = MatchSignal::Matched(pos);
        let mut finished_loop = true;

        while idx < items.len() {
            match &items[idx] {
                RxNode::Commit | RxNode::CommitRule => {
                    self.tick()?;
                    let is_rule_cut = matches!(items[idx], RxNode::CommitRule);
                    if let Some(last) = commits.last_mut() {
                        if last.1 == pos {
                            // Consecutive cuts at the exact same position collapse cleanly
                            // (rule cut dominates alt cut) without growing `commits`.
                            last.0 |= is_rule_cut;
                            idx += 1;
                            continue;
                        }
                    }
                    if self.record_trace {
                        self.push_trace_from_trail(
                            TraceEventKind::Cut,
                            "<cut>",
                            depth,
                            pos,
                            pos,
                            if is_rule_cut {
                                "::: rule commit".into()
                            } else {
                                ":: alt commit".into()
                            },
                        )?;
                    }
                    self.charge_alloc(64)?;
                    let saved_pos = self.furthest_pos;
                    let saved_rule = core::mem::take(&mut self.furthest_rule);
                    let saved_expected = core::mem::take(&mut self.furthest_expected);
                    commits.push((is_rule_cut, pos, saved_pos, saved_rule, saved_expected));
                    self.furthest_pos = pos;
                    self.furthest_rule = self.current_rule.clone();
                    idx += 1;
                }
                item if !node_has_internal_backtracking(item, self.flags) => {
                    match self.match_node(item, pos, depth)? {
                        MatchSignal::Matched(next_pos) => {
                            pos = next_pos;
                            idx += 1;
                        }
                        other => {
                            sig = other;
                            finished_loop = false;
                            break;
                        }
                    }
                }
                item => {
                    sig = self.match_with_k(item, pos, depth, &mut |eng, mid| {
                        eng.match_seq_with_k(items, idx + 1, mid, depth, k)
                    })?;
                    finished_loop = false;
                    break;
                }
            }
        }

        if finished_loop {
            sig = k(self, pos)?;
        }

        while let Some((is_rule_cut, _cut_pos, saved_pos, saved_rule, saved_expected)) = commits.pop() {
            let post_pos = self.furthest_pos;
            let post_rule = core::mem::replace(&mut self.furthest_rule, saved_rule);
            let post_expected = core::mem::replace(&mut self.furthest_expected, saved_expected);
            self.furthest_pos = saved_pos;
            if post_pos > self.furthest_pos && !post_expected.is_empty() {
                self.furthest_pos = post_pos;
                self.furthest_rule = post_rule.clone();
                self.furthest_expected = post_expected.clone();
            } else if !is_rule_cut && post_pos == self.furthest_pos {
                for item in &post_expected {
                    if self.furthest_expected.len() < 12 && !self.furthest_expected.contains(item) {
                        self.furthest_expected.push(item.clone());
                    }
                }
            }
            if is_rule_cut {
                if matches!(
                    sig,
                    MatchSignal::Fail | MatchSignal::CutAlt | MatchSignal::RatchetAbort
                ) {
                    self.record_committed_cand(post_pos, post_rule, post_expected);
                    sig = MatchSignal::CutRule;
                }
            } else if matches!(sig, MatchSignal::Fail | MatchSignal::RatchetAbort) {
                self.record_committed_cand(post_pos, post_rule, post_expected);
                sig = MatchSignal::CutAlt;
            }
        }

        if !matches!(sig, MatchSignal::Matched(_)) {
            self.rewind(prefix_mark);
        }
        Ok(sig)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn match_quant_with_k(
        &mut self,
        body: &RxNode,
        min: usize,
        max: Option<usize>,
        mode: QuantMode,
        sep: Option<&RxNode>,
        trailing_sep: bool,
        body_backtracks: bool,
        sep_backtracks: bool,
        pos: usize,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, usize) -> Result<MatchSignal, RegexRuntimeError>,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        // Ultra-fast iterative Ratchet path: zero `Vec`, O(1) `Mark` rewind, O(N) time, O(1) stack.
        if mode == QuantMode::Ratchet {
            let mut cur_pos = pos;
            let mut count = 0usize;
            loop {
                if max.is_some_and(|m| count >= m) {
                    break;
                }
                let iter_mark = self.mark();
                let step_pos = if count > 0 {
                    if let Some(sep_node) = sep {
                        match self.match_node(sep_node, cur_pos, depth)? {
                            MatchSignal::Matched(after_sep) => after_sep,
                            MatchSignal::Fail => {
                                self.rewind(iter_mark);
                                break;
                            }
                            cut @ (MatchSignal::CutAlt
                            | MatchSignal::CutRule
                            | MatchSignal::RatchetAbort) => {
                                self.rewind(iter_mark);
                                return Ok(cut);
                            }
                        }
                    } else {
                        cur_pos
                    }
                } else {
                    cur_pos
                };
                match self.match_node(body, step_pos, depth)? {
                    MatchSignal::Matched(next_pos) => {
                        count += 1;
                        let progressed = next_pos > cur_pos;
                        cur_pos = next_pos;
                        if !progressed && count >= min {
                            break;
                        }
                    }
                    MatchSignal::Fail => {
                        self.rewind(iter_mark);
                        break;
                    }
                    cut @ (MatchSignal::CutAlt
                    | MatchSignal::CutRule
                    | MatchSignal::RatchetAbort) => {
                        self.rewind(iter_mark);
                        return Ok(cut);
                    }
                }
            }
            if count < min {
                return Ok(MatchSignal::Fail);
            }
            // Under `:ratchet`, commit to an optional trailing separator (`%%`)
            // once matched rather than backtracking it on `k` failure, matching
            // `node_has_internal_backtracking` and Raku `:ratchet` semantics.
            if trailing_sep && count > 0 {
                if let Some(sep_node) = sep {
                    let m = self.mark();
                    match self.match_node(sep_node, cur_pos, depth)? {
                        MatchSignal::Matched(after_sep) => cur_pos = after_sep,
                        MatchSignal::Fail => self.rewind(m),
                        cut => {
                            self.rewind(m);
                            return Ok(cut);
                        }
                    }
                }
            }
            return k(self, cur_pos);
        }

        // Fast iterative path for Greedy & Lazy whenever `body` and `sep` do not
        // backtrack internally (precomputed at compile time; zero AST walking).
        if !body_backtracks && !sep_backtracks {
            if mode == QuantMode::Lazy {
                let mut cur_pos = pos;
                let mut count = 0usize;
                loop {
                    if count >= min {
                        let m = self.mark();
                        match self.match_quant_finish_k(
                            cur_pos,
                            count,
                            sep,
                            trailing_sep,
                            depth,
                            k,
                        )? {
                            MatchSignal::Matched(end) => return Ok(MatchSignal::Matched(end)),
                            MatchSignal::Fail => self.rewind(m),
                            cut => {
                                self.rewind(m);
                                return Ok(cut);
                            }
                        }
                    }
                    if max.is_some_and(|m| count >= m) {
                        return Ok(MatchSignal::Fail);
                    }
                    let iter_mark = self.mark();
                    let step_pos = if count > 0 {
                        if let Some(sep_node) = sep {
                            match self.match_node(sep_node, cur_pos, depth)? {
                                MatchSignal::Matched(after_sep) => after_sep,
                                other => {
                                    self.rewind(iter_mark);
                                    return Ok(other);
                                }
                            }
                        } else {
                            cur_pos
                        }
                    } else {
                        cur_pos
                    };
                    match self.match_node(body, step_pos, depth)? {
                        MatchSignal::Matched(next_pos) => {
                            count += 1;
                            let progressed = next_pos > cur_pos;
                            cur_pos = next_pos;
                            if !progressed && count >= min {
                                return self.match_quant_finish_k(
                                    cur_pos,
                                    count,
                                    sep,
                                    trailing_sep,
                                    depth,
                                    k,
                                );
                            }
                        }
                        other => {
                            self.rewind(iter_mark);
                            return Ok(other);
                        }
                    }
                }
            }

            // Greedy iterative loop recording O(1) 24-byte `Mark` checkpoints (bounded by alloc_budget).
            let mut checkpoints: Vec<(usize, Mark)> = vec![(pos, self.mark())];
            self.charge_alloc(core::mem::size_of::<(usize, Mark)>())?;
            let mut count = 0usize;
            loop {
                if max.is_some_and(|m| count >= m) {
                    break;
                }
                let (cur_pos, _) = *checkpoints.last().unwrap();
                let iter_mark = self.mark();
                let step_pos = if count > 0 {
                    if let Some(sep_node) = sep {
                        match self.match_node(sep_node, cur_pos, depth)? {
                            MatchSignal::Matched(after_sep) => after_sep,
                            MatchSignal::Fail => {
                                self.rewind(iter_mark);
                                break;
                            }
                            cut => {
                                self.rewind(iter_mark);
                                return Ok(cut);
                            }
                        }
                    } else {
                        cur_pos
                    }
                } else {
                    cur_pos
                };
                match self.match_node(body, step_pos, depth)? {
                    MatchSignal::Matched(next_pos) => {
                        count += 1;
                        let progressed = next_pos > cur_pos;
                        self.charge_alloc(core::mem::size_of::<(usize, Mark)>())?;
                        checkpoints.push((next_pos, self.mark()));
                        if !progressed && count >= min {
                            break;
                        }
                    }
                    MatchSignal::Fail => {
                        self.rewind(iter_mark);
                        break;
                    }
                    cut => {
                        self.rewind(iter_mark);
                        return Ok(cut);
                    }
                }
            }
            if count < min {
                return Ok(MatchSignal::Fail);
            }
            for idx in (min..checkpoints.len()).rev() {
                let (cp_pos, cp_mark) = checkpoints[idx];
                self.rewind(cp_mark);
                if idx < checkpoints.len() - 1 && self.record_trace {
                    self.push_trace_from_trail(
                        TraceEventKind::Backtrack,
                        "<quant>",
                        depth,
                        cp_pos,
                        cp_pos,
                        format!("count={}", idx),
                    )?;
                }
                match self.match_quant_finish_k(cp_pos, idx, sep, trailing_sep, depth, k)? {
                    MatchSignal::Matched(end) => return Ok(MatchSignal::Matched(end)),
                    MatchSignal::Fail => {}
                    cut => return Ok(cut),
                }
            }
            return Ok(MatchSignal::Fail);
        }

        // General CPS quantifier for inline backtracking compound bodies
        // (e.g. `['ab' | 'a']+ 'b'`), rewinding via O(1) `Mark`.
        match mode {
            QuantMode::Lazy => self.match_quant_compound_lazy(
                body,
                0,
                min,
                max,
                sep,
                trailing_sep,
                pos,
                depth,
                k,
            ),
            QuantMode::Greedy => self.match_quant_compound_greedy(
                body,
                0,
                min,
                max,
                sep,
                trailing_sep,
                pos,
                depth,
                k,
            ),
            QuantMode::Ratchet => unreachable!(),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn match_quant_compound_lazy(
        &mut self,
        body: &RxNode,
        count: usize,
        min: usize,
        max: Option<usize>,
        sep: Option<&RxNode>,
        trailing_sep: bool,
        pos: usize,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, usize) -> Result<MatchSignal, RegexRuntimeError>,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        self.tick()?;
        if count >= min {
            let m = self.mark();
            match self.match_quant_finish_k(pos, count, sep, trailing_sep, depth, k)? {
                MatchSignal::Matched(end) => return Ok(MatchSignal::Matched(end)),
                MatchSignal::Fail => self.rewind(m),
                cut => {
                    self.rewind(m);
                    return Ok(cut);
                }
            }
        }
        if max.is_some_and(|m| count >= m) {
            return Ok(MatchSignal::Fail);
        }
        if self.cps_depth >= MAX_CPS_DEPTH {
            return Err(RegexRuntimeError::MaxDepthExceeded);
        }
        let prev_pos = pos;
        if count > 0 {
            if let Some(sep_node) = sep {
                return self.match_with_k(sep_node, pos, depth, &mut |eng, after_sep| {
                    eng.match_with_k(body, after_sep, depth, &mut |eng2, next| {
                        if next == prev_pos && count + 1 >= min {
                            return eng2.match_quant_finish_k(
                                next,
                                count + 1,
                                sep,
                                trailing_sep,
                                depth,
                                k,
                            );
                        }
                        eng2.match_quant_compound_lazy(
                            body,
                            count + 1,
                            min,
                            max,
                            sep,
                            trailing_sep,
                            next,
                            depth,
                            k,
                        )
                    })
                });
            }
        }
        self.match_with_k(body, pos, depth, &mut |eng, next| {
            if next == prev_pos && count + 1 >= min {
                return eng.match_quant_finish_k(next, count + 1, sep, trailing_sep, depth, k);
            }
            eng.match_quant_compound_lazy(
                body,
                count + 1,
                min,
                max,
                sep,
                trailing_sep,
                next,
                depth,
                k,
            )
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn match_quant_compound_greedy(
        &mut self,
        body: &RxNode,
        count: usize,
        min: usize,
        max: Option<usize>,
        sep: Option<&RxNode>,
        trailing_sep: bool,
        pos: usize,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, usize) -> Result<MatchSignal, RegexRuntimeError>,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        self.tick()?;
        if max.is_none_or(|m| count < m) {
            if self.cps_depth >= MAX_CPS_DEPTH {
                return Err(RegexRuntimeError::MaxDepthExceeded);
            }
            let prev_pos = pos;
            let m = self.mark();
            let mut body_succeeded = false;
            let mut k_cut_alt = false;
            let extended = if count > 0 {
                if let Some(sep_node) = sep {
                    self.match_with_k(sep_node, pos, depth, &mut |eng, after_sep| {
                        eng.match_with_k(body, after_sep, depth, &mut |eng2, next| {
                            body_succeeded = true;
                            let r = if next == prev_pos && count + 1 >= min {
                                eng2.match_quant_finish_k(
                                    next,
                                    count + 1,
                                    sep,
                                    trailing_sep,
                                    depth,
                                    k,
                                )?
                            } else {
                                eng2.match_quant_compound_greedy(
                                    body,
                                    count + 1,
                                    min,
                                    max,
                                    sep,
                                    trailing_sep,
                                    next,
                                    depth,
                                    k,
                                )?
                            };
                            k_cut_alt = matches!(r, MatchSignal::CutAlt);
                            Ok(r)
                        })
                    })?
                } else {
                    self.match_with_k(body, pos, depth, &mut |eng, next| {
                        body_succeeded = true;
                        let r = if next == prev_pos && count + 1 >= min {
                            eng.match_quant_finish_k(
                                next,
                                count + 1,
                                sep,
                                trailing_sep,
                                depth,
                                k,
                            )?
                        } else {
                            eng.match_quant_compound_greedy(
                                body,
                                count + 1,
                                min,
                                max,
                                sep,
                                trailing_sep,
                                next,
                                depth,
                                k,
                            )?
                        };
                        k_cut_alt = matches!(r, MatchSignal::CutAlt);
                        Ok(r)
                    })?
                }
            } else {
                self.match_with_k(body, pos, depth, &mut |eng, next| {
                    body_succeeded = true;
                    let r = if next == prev_pos && count + 1 >= min {
                        eng.match_quant_finish_k(
                            next,
                            count + 1,
                            sep,
                            trailing_sep,
                            depth,
                            k,
                        )?
                    } else {
                        eng.match_quant_compound_greedy(
                            body,
                            count + 1,
                            min,
                            max,
                            sep,
                            trailing_sep,
                            next,
                            depth,
                            k,
                        )?
                    };
                    k_cut_alt = matches!(r, MatchSignal::CutAlt);
                    Ok(r)
                })?
            };
            match extended {
                MatchSignal::Matched(end) => return Ok(MatchSignal::Matched(end)),
                MatchSignal::CutRule => {
                    self.rewind(m);
                    return Ok(MatchSignal::CutRule);
                }
                MatchSignal::RatchetAbort => {
                    self.rewind(m);
                    return Ok(MatchSignal::RatchetAbort);
                }
                MatchSignal::CutAlt => {
                    self.rewind(m);
                    if !body_succeeded || k_cut_alt {
                        return Ok(MatchSignal::CutAlt);
                    }
                }
                MatchSignal::Fail => self.rewind(m),
            }
        }
        if count >= min {
            return self.match_quant_finish_k(pos, count, sep, trailing_sep, depth, k);
        }
        Ok(MatchSignal::Fail)
    }

    pub(super) fn match_quant_finish_k(
        &mut self,
        pos: usize,
        matched_count: usize,
        sep: Option<&RxNode>,
        trailing_sep: bool,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, usize) -> Result<MatchSignal, RegexRuntimeError>,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        if trailing_sep && matched_count > 0 {
            if let Some(sep_node) = sep {
                let m = self.mark();
                match self.match_with_k(sep_node, pos, depth, k)? {
                    MatchSignal::Matched(end) => return Ok(MatchSignal::Matched(end)),
                    MatchSignal::Fail => self.rewind(m),
                    cut => {
                        self.rewind(m);
                        return Ok(cut);
                    }
                }
            }
        }
        k(self, pos)
    }
}
