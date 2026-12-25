use alloc::{
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    string::ToString,
    vec,
    vec::Vec,
};
use core::cmp::{Ordering, Reverse};

use super::{
    atoms::{collect_repeat_atom_offsets, first_set_may_match_at, scan_repeat_atom, RepeatScanResult},
    exec::{
        vec_push_delta_bytes, AtomicLitKind, AtomicOutcome, CallArgs, Mark, Vm,
        CALL_FLAG_WS_WRAPPER, MAX_SUB_VM_DEPTH,
    },
    ir::{
        BytecodeModule, LtmScore, MatchSignal, Op, Pc, QuantSpec, VmRuleArg, CALL_FLAG_SILENT,
        CALL_FLAG_ZERO_WIDTH,
    },
};
use crate::regex::{
    ast::{QuantMode, RegexFlags},
    types::{RegexRuntimeError, RuleId},
};

const MAX_QUANT_DFS_STATES: usize = 64;
const MAX_DECL_ENDPOINTS: usize = 64;

#[inline]
fn is_ltm_stop_op(op: Op) -> bool {
    matches!(op, Op::Return | Op::AltBranchEnd { .. } | Op::PosCapEnd(_) | Op::NamedCapEnd(_) | Op::PopFlags | Op::LtmGroupEnd)
}

#[inline]
fn next_item_pc(module: &BytecodeModule, op: Op, pc: Pc) -> Pc {
    match op {
        Op::PosCapBegin { end_pc, .. }
        | Op::NamedCapBegin { end_pc, .. }
        | Op::PushFlags { end_pc, .. }
        | Op::LtmGroupBegin { end_pc } => end_pc + 1,
        Op::AltOrdered { join, .. } | Op::AltLongest { join, .. } | Op::ProtoDispatch { join } => join,
        Op::ConjOrdered(id) | Op::ConjLongest(id) => module.conj_tables[id as usize].join_pc,
        Op::Goal(id) => module.goal_meta[id as usize].join_pc,
        Op::QuantRatchet(id) | Op::QuantSimple(id) | Op::QuantCompound(id) => module.quants[id as usize].join_pc,
        Op::Lookahead { join_pc, .. } => join_pc,
        Op::Lookbehind(id) => module.lookbehinds[id as usize].join_pc,
        _ => pc + 1,
    }
}

#[inline]
fn reset_quant_lit(q: QuantSpec, score: &mut LtmScore, base_lit_prefix: usize) {
    if !q.body_is_fixed_lit { score.lit_prefix = base_lit_prefix; score.still_lit = false; }
}

#[inline]
fn best_endpoint(ends: &[(usize, LtmScore)]) -> Option<(usize, LtmScore)> {
    ends.iter().copied().fold(None, |best, cand| if best.is_none_or(|(_, cur)| cand.1.key() > cur.key()) { Some(cand) } else { best })
}

fn merge_barrier_score(slot: &mut Option<(usize, LtmScore)>, end: usize, mut score: LtmScore) {
    match slot {
        None => *slot = Some((end, score)),
        Some((cur_end, cur)) => match score.key().cmp(&cur.key()) {
            Ordering::Greater => {
                score.cut_alt |= cur.cut_alt; score.cut_rule |= cur.cut_rule; score.terminated |= score.has_cut();
                *cur_end = end; *cur = score;
            }
            Ordering::Equal => { cur.terminated |= score.terminated; cur.cut_alt |= score.cut_alt; cur.cut_rule |= score.cut_rule; }
            Ordering::Less if score.has_cut() => { cur.terminated = true; cur.cut_alt |= score.cut_alt; cur.cut_rule |= score.cut_rule; }
            Ordering::Less => {}
        },
    }
}

fn merge_priority_score(slot: &mut Option<(usize, LtmScore)>, end: usize, score: LtmScore) {
    match slot {
        None => *slot = Some((end, score)),
        Some((cur_end, cur)) => match score.key().cmp(&cur.key()) {
            Ordering::Greater => { *cur_end = end; *cur = score; }
            Ordering::Equal | Ordering::Less if cur.terminated && score.has_cut() => { cur.cut_alt |= score.cut_alt; cur.cut_rule |= score.cut_rule; }
            _ => {}
        },
    }
}

#[inline]
fn inherit_cut_flags(dst: &mut LtmScore, src: LtmScore) {
    dst.terminated = true;
    if src.has_cut() { dst.cut_alt |= src.cut_alt; dst.cut_rule |= src.cut_rule; }
}

#[derive(Clone, Copy)]
struct ProbePos { pos: usize, depth: usize, score: LtmScore }

#[inline]
fn build_conj_score(base: LtmScore, delta: usize, lit_inc: usize, any_full_lit: bool) -> LtmScore {
    LtmScore {
        decl_len: base.decl_len + delta,
        lit_prefix: if base.still_lit { base.lit_prefix + lit_inc } else { base.lit_prefix },
        still_lit: base.still_lit && any_full_lit,
        ..base
    }
}

#[inline]
fn apply_fast_atom_score(q: QuantSpec, mut score: LtmScore, consumed: usize) -> LtmScore {
    score.decl_len += consumed;
    if q.body_is_fixed_lit { if score.still_lit { score.lit_prefix += consumed; } } else { score.still_lit = false; }
    score
}

enum ProbeRet { Prefix(Option<(usize, LtmScore)>), Endpoints(Vec<(usize, LtmScore)>), QuantDfs(Vec<(usize, LtmScore)>, bool) }

enum ProbeTask {
    Seq { pc: Pc, pos: usize, depth: usize, score: LtmScore, single_op: bool },
    Endpoints { pc: Pc, pos: usize, depth: usize, score: LtmScore, whole_seq: bool },
    QuantDfsStart { qid: u32, base_lit_prefix: usize, at: ProbePos, start_count: usize },
    SubLookahead { positive: bool, body_pc: Pc, join_pc: Pc, at: ProbePos, single_op: bool },
    SubLookbehind { lb_id: u32, pos: usize, depth: usize, score: LtmScore, single_op: bool },
    SubRule { rid: RuleId, call_flags: u8, args_spec: Option<(u32, u16)>, next_pc: Pc, at: ProbePos, single_op: bool },
    Deliver(ProbeRet),
}

impl ProbeTask {
    #[inline] fn seq(pc: Pc, pos: usize, depth: usize, score: LtmScore) -> Self { ProbeTask::Seq { pc, pos, depth, score, single_op: false } }
    #[inline] fn ends(pc: Pc, pos: usize, depth: usize, score: LtmScore, whole_seq: bool) -> Self { ProbeTask::Endpoints { pc, pos, depth, score, whole_seq } }
    #[inline] fn prefix(v: Option<(usize, LtmScore)>) -> Self { ProbeTask::Deliver(ProbeRet::Prefix(v)) }
    #[inline] fn end_list(v: Vec<(usize, LtmScore)>) -> Self { ProbeTask::Deliver(ProbeRet::Endpoints(v)) }
}

#[derive(Clone, Copy, PartialEq, Eq)] enum RestoreRuleMode { Prefix, AtomicPrefix, AtomicEndpoints }
struct AltOrderedProbeState { table_id: u32, next_bi: u32, mask: Option<u64>, pos: usize, depth: usize, score: LtmScore }

#[derive(Default)]
struct AltLongestPrefixState {
    table_id: u32, pos: usize, depth: usize, score: LtmScore, branch_score: LtmScore,
    next_bi: u32, mask: Option<u64>, filter_vec: bool, cur_bi: usize,
    best: Option<(usize, LtmScore)>, match_count: usize,
    best_cut_alt_rank: Option<((usize, usize), Reverse<usize>)>,
    best_cut_rule_rank: Option<((usize, usize), Reverse<usize>)>,
}

struct ProtoPrefixState { owner_rid: RuleId, pos: usize, depth: usize, score: LtmScore, branch_score: LtmScore, next_ci: u32, mask: Option<u64>, best: Option<(usize, LtmScore)>, match_count: usize }
struct ConjOrderedProbeState { table_id: u32, next_bi: u32, pos: usize, depth: usize, mark: Mark, first_res: Option<(usize, LtmScore)> }
struct ConjLongestPrefixState { table_id: u32, next_bi: u32, pos: usize, depth: usize, score: LtmScore, mark: Mark, min_end: usize, max_end: usize, any_terminated: bool, any_cut_alt: bool, any_cut_rule: bool, any_ambiguous: bool, max_lit_prefix: usize, max_still_lit_prefix: Option<usize> }
struct AltLongestEndpointsState { table_id: u32, pos: usize, depth: usize, score: LtmScore, branch_score: LtmScore, next_bi: u32, local_ends: Vec<(usize, LtmScore)> }
struct ProtoEndpointsState { owner_rid: RuleId, pos: usize, depth: usize, score: LtmScore, branch_score: LtmScore, next_ci: u32, mask: Option<u64>, local_ends: Vec<(usize, LtmScore)> }
#[derive(Clone, Copy, PartialEq, Eq, Default)] enum QuantPrefixPhase { #[default] Body, Sep, Dfs, PostTrailSep, PostTrailSepEnds, TailDfs, TailCand }

#[derive(Default)]
struct QuantPrefixState {
    qid: u32, has_tail: bool, tail_pc: Pc, depth: usize, base_score: LtmScore,
    cur_pos: usize, cur_score: LtmScore, count: usize, iter_pos: usize, iter_score: LtmScore,
    probed_sep: bool, from_atomic: bool, trailing_cand: Option<(usize, LtmScore)>,
    best: Option<(usize, LtmScore)>, barrier_best: Option<(usize, LtmScore)>,
    valid_counts: usize, hit_barrier: bool, had_ambiguous_sep: bool, broke_on_zero_progress: bool,
    candidates: Vec<(usize, LtmScore)>, dfs_entries: Vec<(usize, LtmScore)>,
    dfs_hit_cut: bool, tail_idx: usize, tail_yields: usize, phase: QuantPrefixPhase,
}

impl QuantPrefixState {
    fn reset(&mut self, qid: u32, q: QuantSpec, has_tail: bool, depth: usize, base_score: LtmScore, pos: usize) {
        let cur_score = LtmScore { still_lit: base_score.still_lit && q.body_is_fixed_lit, ..base_score };
        let (mut candidates, mut dfs_entries) = (core::mem::take(&mut self.candidates), core::mem::take(&mut self.dfs_entries));
        candidates.clear(); dfs_entries.clear();
        *self = QuantPrefixState { qid, has_tail, tail_pc: q.join_pc, depth, base_score, cur_pos: pos, cur_score, iter_pos: pos, iter_score: cur_score, candidates, dfs_entries, ..Default::default() };
    }
}

struct ConjEndsState { table_id: u32, next_bi: u32, pos: usize, depth: usize, score: LtmScore, mark: Mark, common_non_term: Vec<(usize, usize, bool, bool)>, any_terminated: bool, any_cut_alt: bool, any_cut_rule: bool, min_end: usize, term_min_end: usize, max_lit_prefix: usize, max_still_lit_prefix: Option<usize> }
struct EndpointsSeqState { item_pc: Pc, next_pc: Pc, depth: usize, frontier: Vec<(usize, LtmScore)>, f_idx: usize, next: Vec<(usize, LtmScore)> }
#[derive(Clone, Copy, PartialEq, Eq, Default)] enum QuantRatchetEndsPhase { #[default] Body, Sep, PostTrailSep }
#[derive(Default)] struct QuantRatchetEndsState { qid: u32, depth: usize, base_lit_prefix: usize, cur_pos: usize, cur_score: LtmScore, count: usize, probed_sep: bool, trailing_cand: Option<(usize, LtmScore)>, terminated_endpoint: Option<(usize, LtmScore)>, used_trailing_cand: bool, sep_failed: bool, phase: QuantRatchetEndsPhase }
#[derive(Clone, Copy, PartialEq, Eq, Default)] enum QuantGreedyEndsPhase { #[default] Body, Dfs }
#[derive(Default)] struct QuantGreedyEndsState { qid: u32, depth: usize, base_lit_prefix: usize, cur_pos: usize, cur_score: LtmScore, count: usize, fast_cands: Vec<(usize, LtmScore)>, term_entry: Option<(usize, LtmScore)>, phase: QuantGreedyEndsPhase }

impl QuantGreedyEndsState {
    fn reset(&mut self, qid: u32, depth: usize, base_lit_prefix: usize, pos: usize, cur_score: LtmScore, phase: QuantGreedyEndsPhase) {
        let mut fast_cands = core::mem::take(&mut self.fast_cands);
        fast_cands.clear();
        *self = QuantGreedyEndsState { qid, depth, base_lit_prefix, cur_pos: pos, cur_score, fast_cands, phase, ..Default::default() };
    }
}

struct QuantDfsFrame { cur_pos: usize, cur_score: LtmScore, count: usize, probed_sep: bool, sep_ends: Vec<(usize, LtmScore)>, sep_idx: usize, body_ends: Vec<(usize, LtmScore)>, body_idx: usize }
#[derive(Clone, Copy, PartialEq, Eq)] enum QuantDfsWait { InitSep { pos: usize, score: LtmScore, count: usize }, BodyEnds, FinishSep { pos: usize, clean_cur: LtmScore } }
#[derive(Default)] struct QuantDfsState { qid: u32, base_lit_prefix: usize, depth: usize, visited: BTreeSet<(usize, usize)>, out_index: BTreeMap<(usize, bool, bool, bool), usize>, out: Vec<(usize, LtmScore)>, dfs_stack: Vec<QuantDfsFrame>, wait: Option<QuantDfsWait> }

enum ProbeFrame {
    SeqCont { next_pc: Pc, depth: usize },
    RestoreFlags { prev_flags: RegexFlags },
    RestoreRule { prev_flags: RegexFlags, prev_rid: RuleId, prev_pos_base: u32, prev_cap_base: u32, pushed_param: bool, saved_cut_alt: bool, saved_cut_rule: bool, mode: RestoreRuleMode },
    AtomicPick, PrefixToEndpoints, GoalPrefix,
    AltOrdered(Box<AltOrderedProbeState>), AltLongestPrefix(Box<AltLongestPrefixState>),
    ProtoPrefix(Box<ProtoPrefixState>), ConjOrdered(Box<ConjOrderedProbeState>),
    ConjLongestPrefix(Box<ConjLongestPrefixState>), QuantPrefix(Box<QuantPrefixState>),
    AltLongestEndpoints(Box<AltLongestEndpointsState>), ProtoEndpoints(Box<ProtoEndpointsState>),
    ConjLongestEndpoints(Box<ConjEndsState>), EndpointsSeq(Box<EndpointsSeqState>),
    QuantRatchetEndpoints(Box<QuantRatchetEndsState>), QuantGreedyEndpoints(Box<QuantGreedyEndsState>),
    QuantDfs(Box<QuantDfsState>),
}

const _: () = assert!(core::mem::size_of::<ProbeFrame>() <= 64);

#[cfg(test)]
pub(super) const PROBE_FRAME_SIZE: usize = core::mem::size_of::<ProbeFrame>();

/// Reusable LTM scratch buffers owned by [`Vm`] to avoid per-branch heap churn
/// across large `AltLongest`, `ProtoDispatch`, and `ConjLongest` tables.
#[derive(Default)]
pub(super) struct LtmScratch {
    stack: Vec<ProbeFrame>,
    ends_pool: Vec<Vec<(usize, LtmScore)>>,
    #[allow(clippy::vec_box)] greedy_pool: Vec<Box<QuantGreedyEndsState>>,
    #[allow(clippy::vec_box)] quant_prefix_pool: Vec<Box<QuantPrefixState>>,
}

impl LtmScratch {
    /// Clears scratch state and shrinks or drops oversized buffers so a single
    /// pathological line cannot pin unbounded memory across subsequent lines.
    pub(super) fn trim_for_reuse(&mut self, max_flat_bytes: usize, max_pool_item_bytes: usize) {
        self.stack.clear();
        let stack_elem = core::mem::size_of::<ProbeFrame>();
        if stack_elem > 0 && self.stack.capacity().saturating_mul(stack_elem) > max_flat_bytes {
            self.stack.shrink_to(max_flat_bytes / stack_elem);
        }
        let end_elem = core::mem::size_of::<(usize, LtmScore)>();
        self.ends_pool.retain_mut(|v| {
            v.clear();
            v.capacity().saturating_mul(end_elem) <= max_pool_item_bytes
        });
        self.greedy_pool.retain_mut(|st| {
            st.fast_cands.clear();
            st.fast_cands.capacity().saturating_mul(end_elem) <= max_pool_item_bytes
        });
        self.quant_prefix_pool.retain_mut(|st| {
            st.candidates.clear();
            st.dfs_entries.clear();
            st.candidates
                .capacity()
                .saturating_add(st.dfs_entries.capacity())
                .saturating_mul(end_elem)
                <= max_pool_item_bytes
        });
    }

    pub(super) fn retained_capacity_bytes(&self) -> usize {
        let end_elem = core::mem::size_of::<(usize, LtmScore)>();
        let mut total = self.stack.capacity().saturating_mul(core::mem::size_of::<ProbeFrame>());
        for v in &self.ends_pool {
            total = total.saturating_add(v.capacity().saturating_mul(end_elem));
        }
        for st in &self.greedy_pool {
            total = total
                .saturating_add(core::mem::size_of::<QuantGreedyEndsState>())
                .saturating_add(st.fast_cands.capacity().saturating_mul(end_elem));
        }
        for st in &self.quant_prefix_pool {
            total = total
                .saturating_add(core::mem::size_of::<QuantPrefixState>())
                .saturating_add(
                    st.candidates
                        .capacity()
                        .saturating_add(st.dfs_entries.capacity())
                        .saturating_mul(end_elem),
                );
        }
        total
    }
}

impl<'a> Vm<'a> {
    fn push_decl_endpoint(&mut self, out: &mut Vec<(usize, LtmScore)>, end: usize, score: LtmScore) -> Result<(), RegexRuntimeError> {
        if let Some(ex) = out.iter_mut().find(|(e, s)| *e == end && s.terminated == score.terminated && s.cut_alt == score.cut_alt && s.cut_rule == score.cut_rule) {
            if score.key() > ex.1.key() { ex.1 = score; }
            return Ok(());
        }
        if out.len() < MAX_DECL_ENDPOINTS { self.charge_vec_push(out)?; out.push((end, score)); }
        Ok(())
    }

    #[inline]
    fn single_end(&mut self, pos: usize, score: LtmScore) -> Result<ProbeTask, RegexRuntimeError> {
        let mut out = Vec::new();
        self.push_decl_endpoint(&mut out, pos, score)?;
        Ok(ProbeTask::end_list(out))
    }

    fn push_dfs_entry(&mut self, out: &mut Vec<(usize, LtmScore)>, out_index: &mut BTreeMap<(usize, bool, bool, bool), usize>, end: usize, score: LtmScore) -> Result<(), RegexRuntimeError> {
        self.tick()?;
        let key = (end, score.terminated, score.cut_alt, score.cut_rule);
        if let Some(&idx) = out_index.get(&key) {
            if score.key() > out[idx].1.key() { out[idx].1 = score; }
            return Ok(());
        }
        if out.len() < MAX_QUANT_DFS_STATES {
            self.charge_vec_push(out)?;
            self.charge_alloc(core::mem::size_of::<((usize, bool, bool, bool), usize)>())?;
            out_index.insert(key, out.len());
            out.push((end, score));
        }
        Ok(())
    }

    fn cleanup_probe_stack(&mut self, stack: &mut Vec<ProbeFrame>) {
        while let Some(frame) = stack.pop() {
            match frame {
                ProbeFrame::RestoreFlags { prev_flags } => self.flags = prev_flags,
                ProbeFrame::RestoreRule { prev_flags, prev_rid, prev_pos_base, prev_cap_base, pushed_param, .. } => {
                    if pushed_param { self.s.param_stack.pop(); }
                    self.flags = prev_flags; self.current_rule_id = prev_rid;
                    self.pos_base = prev_pos_base as usize; self.cap_base = prev_cap_base as usize;
                }
                ProbeFrame::ConjOrdered(st) => self.rewind(st.mark),
                ProbeFrame::ConjLongestPrefix(st) => self.rewind(st.mark),
                ProbeFrame::ConjLongestEndpoints(st) => self.rewind(st.mark),
                _ => {}
            }
        }
    }

    #[inline] fn push_probe_frame(&mut self, stack: &mut Vec<ProbeFrame>, frame: ProbeFrame) -> Result<(), RegexRuntimeError> {
        self.charge_vec_push(stack)?; stack.push(frame); Ok(())
    }

    #[inline] fn push_seq_cont(&mut self, stack: &mut Vec<ProbeFrame>, single_op: bool, next_pc: Pc, depth: usize) -> Result<(), RegexRuntimeError> {
        if !single_op && !is_ltm_stop_op(self.module.ops[next_pc as usize]) { self.push_probe_frame(stack, ProbeFrame::SeqCont { next_pc, depth })?; }
        Ok(())
    }

    #[allow(clippy::vec_box)]
    fn take_quant_prefix(&mut self, pool: &mut Vec<Box<QuantPrefixState>>, qid: u32, has_tail: bool, depth: usize, base_score: LtmScore, pos: usize) -> Result<Box<QuantPrefixState>, RegexRuntimeError> {
        let mut b = match pool.pop() { Some(r) => r, None => { self.charge_alloc(core::mem::size_of::<QuantPrefixState>())?; Box::default() } };
        b.reset(qid, self.module.quants[qid as usize], has_tail, depth, base_score, pos);
        Ok(b)
    }

    #[allow(clippy::vec_box)]
    fn take_quant_greedy_ends(&mut self, pool: &mut Vec<Box<QuantGreedyEndsState>>, qid: u32, depth: usize, base_lit_prefix: usize, pos: usize, cur_score: LtmScore) -> Result<Box<QuantGreedyEndsState>, RegexRuntimeError> {
        let mut b = match pool.pop() { Some(r) => r, None => { self.charge_alloc(core::mem::size_of::<QuantGreedyEndsState>())?; Box::default() } };
        let phase = if self.module.quants[qid as usize].sep_pc.is_none() { QuantGreedyEndsPhase::Body } else { QuantGreedyEndsPhase::Dfs };
        b.reset(qid, depth, base_lit_prefix, pos, cur_score, phase);
        Ok(b)
    }

    #[allow(clippy::vec_box)]
    fn finish_or_push_quant_prefix(&mut self, stack: &mut Vec<ProbeFrame>, pool: &mut Vec<Box<QuantPrefixState>>, mut st: Box<QuantPrefixState>, task: &ProbeTask) -> Result<(), RegexRuntimeError> {
        if !matches!(task, ProbeTask::Deliver(_)) {
            if matches!(stack.last(), Some(ProbeFrame::AtomicPick)) {
                let pick = stack.pop().unwrap();
                self.push_probe_frame(stack, ProbeFrame::QuantPrefix(st))?;
                self.push_probe_frame(stack, pick)?;
            } else {
                self.push_probe_frame(stack, ProbeFrame::QuantPrefix(st))?;
            }
        } else if pool.len() < 8 {
            st.candidates.clear(); st.dfs_entries.clear(); pool.push(st);
        }
        Ok(())
    }

    #[inline]
    fn scan_fast_atom_ltm(&mut self, q: QuantSpec, pos: usize) -> Result<RepeatScanResult, RegexRuntimeError> {
        let atom = q.fast_atom.unwrap();
        let scan = scan_repeat_atom(self.module, self.atom_ctx(), atom, pos, q.max, &mut self.step_budget)?;
        if self.diag_enabled && scan.stopped_by_mismatch { self.note_failure_op(scan.end_pos, atom.to_op())?; }
        Ok(scan)
    }

    fn enter_probe_rule(
        &mut self, stack: &mut Vec<ProbeFrame>, rid: RuleId, param_frame: Option<alloc::sync::Arc<[alloc::string::String]>>,
        saved_cuts: (bool, bool), mode: RestoreRuleMode, at: ProbePos,
    ) -> Result<ProbeTask, RegexRuntimeError> {
        let delta = vec_push_delta_bytes(&self.s.param_stack).saturating_add(vec_push_delta_bytes(stack));
        if delta > 0 { self.charge_alloc(delta)?; }
        let crule = self.module.rule(rid);
        let prev_flags = core::mem::replace(&mut self.flags, crule.flags);
        let prev_rid = core::mem::replace(&mut self.current_rule_id, rid);
        let prev_pos_base = core::mem::replace(&mut self.pos_base, self.s.pos_trail.len()) as u32;
        let prev_cap_base = core::mem::replace(&mut self.cap_base, self.s.cap_trail.len()) as u32;
        self.s.param_stack.push(param_frame);
        stack.push(ProbeFrame::RestoreRule { prev_flags, prev_rid, prev_pos_base, prev_cap_base, pushed_param: true, saved_cut_alt: saved_cuts.0, saved_cut_rule: saved_cuts.1, mode });
        Ok(match mode {
            RestoreRuleMode::Prefix => ProbeTask::seq(crule.entry_pc, at.pos, at.depth + 1, at.score),
            RestoreRuleMode::AtomicPrefix | RestoreRuleMode::AtomicEndpoints => ProbeTask::ends(crule.entry_pc, at.pos, at.depth + 1, LtmScore { ambiguous: false, ..at.score }, true),
        })
    }

    fn try_enter_probe_rule(
        &mut self, stack: &mut Vec<ProbeFrame>, rid: RuleId, args: &[VmRuleArg], at: ProbePos,
        mode: RestoreRuleMode, cont: Option<(Pc, bool)>,
    ) -> Result<Option<ProbeTask>, RegexRuntimeError> {
        if at.depth >= self.max_depth { return Err(RegexRuntimeError::MaxDepthExceeded); }
        let crule = self.module.rule(rid);
        if !self.diag_enabled && self.module.use_first_sets && args.is_empty() && !first_set_may_match_at(self.input, self.match_end, crule.first_set, at.pos) { return Ok(None); }
        let eval_args = if args.is_empty() { None } else { let Some(ea) = self.eval_param_frame(CallArgs::Explicit(args))? else { return Ok(None) }; ea };
        if let Some((npc, single_op)) = cont { self.push_seq_cont(stack, single_op, npc, at.depth)?; }
        Ok(Some(self.enter_probe_rule(stack, rid, eval_args, (at.score.cut_alt, at.score.cut_rule), mode, at)?))
    }

    fn next_alt_longest_branch(&mut self, table_id: u32, pos: usize, next_bi: &mut u32, mask: &mut Option<u64>, filter_vec: bool) -> Result<Option<usize>, RegexRuntimeError> {
        if let Some(m) = mask.as_mut() {
            if *m == 0 { return Ok(None); }
            let bi = m.trailing_zeros() as usize; *m &= *m - 1;
            return Ok(Some(bi));
        }
        let branch_len = self.module.alt_tables[table_id as usize].branches.len();
        while (*next_bi as usize) < branch_len {
            let bi = *next_bi as usize; *next_bi += 1;
            if filter_vec {
                if bi & 63 == 0 { self.tick()?; }
                if !first_set_may_match_at(self.input, self.match_end, self.module.alt_tables[table_id as usize].first_sets[bi], pos) { continue; }
            }
            return Ok(Some(bi));
        }
        Ok(None)
    }

    fn first_proto_cand(&mut self, owner_rid: RuleId, pos: usize) -> Result<(Option<RuleId>, u32, Option<u64>), RegexRuntimeError> {
        let cands = self.module.proto_candidates(owner_rid);
        if cands.is_empty() { return Ok((None, 0, None)); }
        if !self.module.use_first_sets || self.diag_enabled { return Ok((Some(cands[0]), 1, None)); }
        if let Some(d64) = self.module.rule(owner_rid).proto_dispatch.as_deref() {
            let m = d64.survivors_mask(&self.input.as_bytes()[..self.match_end], pos);
            return Ok(if m == 0 { (None, 0, Some(0)) } else { (Some(cands[m.trailing_zeros() as usize]), 0, Some(m & (m - 1))) });
        }
        let (mut next_ci, mut mask) = (0u32, None);
        let first = self.next_proto_cand(owner_rid, pos, &mut next_ci, &mut mask, false)?;
        Ok((first, next_ci, mask))
    }

    fn next_proto_cand(&mut self, owner_rid: RuleId, pos: usize, next_ci: &mut u32, mask: &mut Option<u64>, tick_every: bool) -> Result<Option<RuleId>, RegexRuntimeError> {
        if let Some(m) = mask.as_mut() {
            if *m == 0 { return Ok(None); }
            let ci = m.trailing_zeros() as usize; *m &= *m - 1;
            return Ok(Some(self.module.proto_candidates(owner_rid)[ci]));
        }
        let n = self.module.proto_candidates(owner_rid).len();
        while (*next_ci as usize) < n {
            let ci = *next_ci as usize; *next_ci += 1;
            if tick_every || (ci & 63 == 0) { self.tick()?; }
            let cid = self.module.proto_candidates(owner_rid)[ci];
            if !self.module.use_first_sets || self.diag_enabled || first_set_may_match_at(self.input, self.match_end, self.module.rule(cid).first_set, pos) { return Ok(Some(cid)); }
        }
        Ok(None)
    }

    fn finalize_alt_endpoints(&mut self, mut local_ends: Vec<(usize, LtmScore)>, score: LtmScore) -> Result<Vec<(usize, LtmScore)>, RegexRuntimeError> {
        let mut out = Vec::new();
        let best = best_endpoint(&local_ends);
        if self.flags.ratchet || best.is_some_and(|(_, s)| s.has_cut()) {
            if let Some((e, mut s)) = best { s.cut_alt = score.cut_alt; s.cut_rule |= score.cut_rule; self.push_decl_endpoint(&mut out, e, s)?; }
        } else {
            local_ends.sort_by_key(|a| Reverse(a.1.key()));
            for (e, mut s) in local_ends {
                let hit_cut = s.has_cut();
                s.cut_alt = score.cut_alt; s.cut_rule |= score.cut_rule;
                self.push_decl_endpoint(&mut out, e, s)?;
                if hit_cut { break; }
            }
        }
        Ok(out)
    }

    /// Probes the Raku S05 declarative prefix of bytecode starting at `start_pc`
    /// using an explicit heap stack (zero Rust recursion across bytecode constructs).
    pub(super) fn probe_declarative_prefix(&mut self, start_pc: Pc, start_pos: usize, start_depth: usize, start_score: LtmScore) -> Result<Option<(usize, LtmScore)>, RegexRuntimeError> {
        let mut scratch = core::mem::take(&mut self.s.ltm_scratch);
        scratch.stack.clear();
        let res = self.run_probe_machine(&mut scratch, ProbeTask::seq(start_pc, start_pos, start_depth, start_score));
        if res.is_err() { self.cleanup_probe_stack(&mut scratch.stack); }
        scratch.stack.clear();
        self.s.ltm_scratch = scratch;
        match res? { ProbeRet::Prefix(val) => Ok(val), _ => unreachable!("root probe task must return Prefix") }
    }

    #[inline]
    fn record_quant_cand(&mut self, st: &mut QuantPrefixState, end: usize, score: LtmScore) -> Result<(), RegexRuntimeError> {
        if st.has_tail { self.charge_vec_push(&st.candidates)?; st.candidates.push((end, score)); }
        else { st.valid_counts += 1; if st.best.is_none_or(|(_, cur)| score.key() > cur.key()) { st.best = Some((end, score)); } }
        Ok(())
    }

    #[inline]
    fn push_quant_dfs_term(&mut self, st: &mut QuantPrefixState, end: usize, score: LtmScore) -> Result<(), RegexRuntimeError> {
        self.charge_vec_push(&st.dfs_entries)?; st.dfs_entries.push((end, score)); st.dfs_hit_cut |= score.has_cut(); Ok(())
    }

    #[inline]
    fn record_quant_terminated(&mut self, st: &mut QuantPrefixState, q: QuantSpec, end: usize, score: LtmScore) -> Result<(), RegexRuntimeError> {
        if !st.has_tail { merge_barrier_score(&mut st.best, end, score); }
        else if q.mode == QuantMode::Ratchet { merge_barrier_score(&mut st.barrier_best, end, score); }
        else { self.push_quant_dfs_term(st, end, score)?; }
        Ok(())
    }

    fn merge_quant_entries_no_tail(&mut self, st: &mut QuantPrefixState, entries: Vec<(usize, LtmScore)>, reset_q: Option<QuantSpec>, extra_cut: bool) -> bool {
        let prev_best = st.best.take();
        let mut stopped = false;
        for (end, mut s) in entries {
            if let Some(q) = reset_q { reset_quant_lit(q, &mut s, st.base_score.lit_prefix); s.ambiguous = false; }
            st.valid_counts += 1;
            let cut = s.has_cut();
            merge_priority_score(&mut st.best, end, s);
            if cut { stopped = true; break; }
        }
        if !stopped && !extra_cut {
            if let Some((pe, ps)) = prev_best { st.valid_counts += 1; merge_priority_score(&mut st.best, pe, ps); }
        }
        stopped || extra_cut
    }

    fn enter_quant_ambig_fallback(&mut self, stack: &mut Vec<ProbeFrame>, st: &mut QuantPrefixState, q: QuantSpec, atomic_pc: Pc, atomic_pos: usize, atomic_score: LtmScore) -> Result<ProbeTask, RegexRuntimeError> {
        if q.mode == QuantMode::Ratchet {
            st.from_atomic = true;
            self.push_probe_frame(stack, ProbeFrame::AtomicPick)?;
            return Ok(ProbeTask::ends(atomic_pc, atomic_pos, st.depth, LtmScore { ambiguous: false, ..atomic_score }, true));
        }
        st.had_ambiguous_sep = true;
        if st.has_tail && st.count >= q.min && st.candidates.last().is_some_and(|&(p, _)| p == st.cur_pos) { st.candidates.pop(); }
        st.phase = QuantPrefixPhase::Dfs;
        Ok(ProbeTask::QuantDfsStart { qid: st.qid, base_lit_prefix: st.base_score.lit_prefix, at: ProbePos { pos: st.cur_pos, depth: st.depth, score: st.cur_score }, start_count: st.count })
    }

    fn advance_quant_dfs(&mut self, st: &mut QuantDfsState) -> Result<Option<ProbeTask>, RegexRuntimeError> {
        let q = self.module.quants[st.qid as usize];
        loop {
            let Some(top) = st.dfs_stack.last_mut() else { return Ok(None) };
            if top.body_idx < top.body_ends.len() {
                let (after_body, mut b_score) = top.body_ends[top.body_idx];
                top.body_idx += 1;
                let (cur_pos, count, probed_sep) = (top.cur_pos, top.count, top.probed_sep);
                self.tick()?;
                reset_quant_lit(q, &mut b_score, st.base_lit_prefix);
                let next_count = count.saturating_add(1);
                if b_score.terminated {
                    let hit_cut = b_score.has_cut();
                    self.push_dfs_entry(&mut st.out, &mut st.out_index, after_body, b_score)?;
                    if hit_cut { return Ok(Some(ProbeTask::Deliver(ProbeRet::QuantDfs(core::mem::take(&mut st.out), true)))); }
                    continue;
                }
                b_score.ambiguous = false;
                let next_task = if after_body == cur_pos && next_count >= q.min {
                    self.start_quant_dfs_finish(st, after_body, b_score, next_count)?
                } else if after_body == cur_pos && (q.sep_pc.is_none() || probed_sep) {
                    self.start_quant_dfs_finish(st, after_body, b_score, q.min)?
                } else {
                    self.try_push_quant_dfs_frame(st, after_body, b_score, next_count)?
                };
                if next_task.is_some() { return Ok(next_task); }
                continue;
            }
            if top.sep_idx < top.sep_ends.len() {
                let (after_sep, mut s_score) = top.sep_ends[top.sep_idx];
                top.sep_idx += 1;
                let (cur_pos, cur_score, count, probed_sep) = (top.cur_pos, top.cur_score, top.count, top.probed_sep);
                self.tick()?;
                if probed_sep {
                    reset_quant_lit(q, &mut s_score, st.base_lit_prefix);
                    if s_score.terminated {
                        let (ep, es) = if (q.trailing_sep && count >= q.min) || count < q.min { (after_sep, s_score) } else {
                            let mut term_s = LtmScore { ambiguous: false, ..cur_score };
                            inherit_cut_flags(&mut term_s, s_score);
                            (cur_pos, term_s)
                        };
                        self.push_dfs_entry(&mut st.out, &mut st.out_index, ep, es)?;
                        if s_score.has_cut() { return Ok(Some(ProbeTask::Deliver(ProbeRet::QuantDfs(core::mem::take(&mut st.out), true)))); }
                        continue;
                    }
                }
                st.wait = Some(QuantDfsWait::BodyEnds);
                return Ok(Some(ProbeTask::ends(q.body_pc, after_sep, st.depth, LtmScore { ambiguous: false, ..s_score }, true)));
            }
            let done = st.dfs_stack.pop().unwrap();
            if done.count >= q.min {
                if let Some(task) = self.start_quant_dfs_finish(st, done.cur_pos, done.cur_score, done.count)? { return Ok(Some(task)); }
            }
        }
    }

    fn try_push_quant_dfs_frame(&mut self, st: &mut QuantDfsState, p: usize, sc: LtmScore, cnt: usize) -> Result<Option<ProbeTask>, RegexRuntimeError> {
        self.tick()?;
        let q = self.module.quants[st.qid as usize];
        let state_key = (p, if q.max.is_some() { cnt } else { cnt.min(q.min) });
        if st.visited.contains(&state_key) { return Ok(None); }
        if st.visited.len() >= MAX_QUANT_DFS_STATES || st.out.len() >= MAX_QUANT_DFS_STATES {
            return if cnt >= q.min { self.start_quant_dfs_finish(st, p, sc, cnt) } else { Ok(None) };
        }
        self.charge_alloc(core::mem::size_of::<(usize, usize)>())?;
        st.visited.insert(state_key);
        let clean_cur = LtmScore { ambiguous: false, ..sc };
        let sep_ends = if q.max.is_none_or(|m| cnt < m) {
            if cnt > 0 {
                if let Some(sep_pc) = q.sep_pc {
                    st.wait = Some(QuantDfsWait::InitSep { pos: p, score: sc, count: cnt });
                    return Ok(Some(ProbeTask::ends(sep_pc, p, st.depth, clean_cur, true)));
                }
            }
            self.charge_alloc(core::mem::size_of::<(usize, LtmScore)>())?;
            vec![(p, clean_cur)]
        } else { Vec::new() };
        self.charge_vec_push(&st.dfs_stack)?;
        st.dfs_stack.push(QuantDfsFrame { cur_pos: p, cur_score: sc, count: cnt, probed_sep: false, sep_ends, sep_idx: 0, body_ends: Vec::new(), body_idx: 0 });
        Ok(None)
    }

    fn start_quant_dfs_finish(&mut self, st: &mut QuantDfsState, pos: usize, score: LtmScore, matched_count: usize) -> Result<Option<ProbeTask>, RegexRuntimeError> {
        let q = self.module.quants[st.qid as usize];
        let clean_cur = LtmScore { ambiguous: false, ..score };
        if q.trailing_sep && matched_count > 0 {
            if let Some(sep_pc) = q.sep_pc {
                st.wait = Some(QuantDfsWait::FinishSep { pos, clean_cur });
                return Ok(Some(ProbeTask::ends(sep_pc, pos, st.depth, clean_cur, true)));
            }
        }
        self.push_dfs_entry(&mut st.out, &mut st.out_index, pos, clean_cur)?;
        Ok(None)
    }

    #[allow(clippy::vec_box)]
    fn enter_quant_prefix_fast_atom(
        &mut self, stack: &mut Vec<ProbeFrame>, pool: &mut Vec<Box<QuantPrefixState>>,
        qid: u32, at: ProbePos, has_tail: bool,
    ) -> Result<Option<(usize, LtmScore)>, RegexRuntimeError> {
        let q = self.module.quants[qid as usize];
        let (pos, depth, score) = (at.pos, at.depth, at.score);
        let scan = self.scan_fast_atom_ltm(q, pos)?;
        if scan.count < q.min { return Ok(None); }
        let mut end_score = apply_fast_atom_score(q, score, scan.end_pos - pos);
        if !has_tail {
            if scan.count > q.min && !end_score.has_cut() { end_score.ambiguous = true; }
            return Ok(Some((scan.end_pos, end_score)));
        }
        if scan.count == q.min { return Ok(Some((scan.end_pos, end_score))); }
        let mut st = self.take_quant_prefix(pool, qid, true, depth, score, pos)?;
        if scan.all_single_byte {
            for k in q.min..=scan.count {
                if (k - q.min) & 63 == 0 { self.tick()?; }
                self.charge_vec_push(&st.candidates)?;
                st.candidates.push((pos + k, LtmScore { decl_len: score.decl_len + k, still_lit: false, ..score }));
            }
        } else {
            let offsets = collect_repeat_atom_offsets(self.module, self.atom_ctx(), q.fast_atom.unwrap(), pos, scan.count, &mut self.step_budget, &mut self.alloc_used)?;
            for &p in &offsets[q.min..=scan.count] {
                self.charge_vec_push(&st.candidates)?;
                st.candidates.push((p, LtmScore { decl_len: score.decl_len + (p - pos), still_lit: false, ..score }));
            }
        }
        st.phase = QuantPrefixPhase::TailCand; st.tail_idx = st.candidates.len();
        self.push_probe_frame(stack, ProbeFrame::QuantPrefix(st))?;
        Ok(Some((usize::MAX, end_score)))
    }

    fn probe_fast_atom_greedy_ends(&mut self, q: QuantSpec, pos: usize, start_score: LtmScore, pool_ends: &mut Vec<Vec<(usize, LtmScore)>>) -> Result<Vec<(usize, LtmScore)>, RegexRuntimeError> {
        let scan = self.scan_fast_atom_ltm(q, pos)?;
        let mut out = pool_ends.pop().unwrap_or_default();
        out.clear();
        if scan.count < q.min { return Ok(out); }
        let lo = q.min.max(scan.count.saturating_sub(MAX_DECL_ENDPOINTS - 1));
        if scan.all_single_byte {
            for k in (lo..=scan.count).rev() { self.push_decl_endpoint(&mut out, pos + k, apply_fast_atom_score(q, start_score, k))?; }
        } else {
            let offsets = collect_repeat_atom_offsets(self.module, self.atom_ctx(), q.fast_atom.unwrap(), pos, scan.count, &mut self.step_budget, &mut self.alloc_used)?;
            for &p in offsets[lo..=scan.count].iter().rev() { self.push_decl_endpoint(&mut out, p, apply_fast_atom_score(q, start_score, p - pos))?; }
        }
        Ok(out)
    }

    #[inline(never)]
    fn exec_probe_sub_lookahead(
        &mut self, positive: bool, body_pc: Pc, join_pc: Pc, at: ProbePos, single_op: bool,
    ) -> Result<ProbeTask, RegexRuntimeError> {
        if self.sub_vm_depth >= MAX_SUB_VM_DEPTH { return Err(RegexRuntimeError::MaxDepthExceeded); }
        let m = self.mark();
        let (saved_cf, saved_gf) = if self.diag_enabled { (self.committed_fail.clone(), self.goal_fail.clone()) } else { (None, None) };
        let (saved_end, saved_rd) = (core::mem::replace(&mut self.match_end, self.input.len()), core::mem::replace(&mut self.rule_depth, at.depth));
        self.suppress_failures += 1; self.sub_vm_depth += 1;
        let res = self.run_sub_region_dynamic(body_pc, at.pos, None);
        self.sub_vm_depth -= 1; self.suppress_failures -= 1; self.rule_depth = saved_rd; self.match_end = saved_end; self.rewind(m);
        if self.diag_enabled { self.committed_fail = saved_cf; self.goal_fail = saved_gf; }
        if matches!(res?, MatchSignal::Matched(_)) != positive { return Ok(ProbeTask::prefix(None)); }
        if single_op { return Ok(ProbeTask::prefix(Some((at.pos, at.score)))); }
        Ok(ProbeTask::seq(join_pc, at.pos, at.depth, at.score))
    }

    #[inline(never)]
    fn exec_probe_sub_lookbehind(
        &mut self, lb_id: u32, pos: usize, depth: usize, score: LtmScore, single_op: bool,
    ) -> Result<ProbeTask, RegexRuntimeError> {
        let meta = self.module.lookbehinds[lb_id as usize];
        let saved_rd = core::mem::replace(&mut self.rule_depth, depth);
        let res = self.match_lookbehind(lb_id, pos);
        self.rule_depth = saved_rd;
        if res? != meta.positive { return Ok(ProbeTask::prefix(None)); }
        if single_op { return Ok(ProbeTask::prefix(Some((pos, score)))); }
        Ok(ProbeTask::seq(meta.join_pc, pos, depth, score))
    }

    #[inline(never)]
    fn exec_probe_sub_rule(
        &mut self, rid: RuleId, call_flags: u8, args_spec: Option<(u32, u16)>,
        next_pc: Pc, mut at: ProbePos, single_op: bool,
    ) -> Result<ProbeTask, RegexRuntimeError> {
        let args = match args_spec { Some((s, l)) => self.module.rule_args_slice(s, l), None => &[] };
        let (m, saved_rd) = (self.mark(), core::mem::replace(&mut self.rule_depth, at.depth));
        let res = self.run_subrule_from_ltm(rid, call_flags, args, at.pos);
        self.rule_depth = saved_rd; self.rewind(m);
        let MatchSignal::Matched(end) = res? else { return Ok(ProbeTask::prefix(None)) };
        let next_pos = if args_spec.is_none() {
            at.score.decl_len += end - at.pos; at.score.still_lit = false; end
        } else {
            at.pos
        };
        if single_op { return Ok(ProbeTask::prefix(Some((next_pos, at.score)))); }
        Ok(ProbeTask::seq(next_pc, next_pos, at.depth, at.score))
    }

    #[inline]
    fn start_quant_dfs(
        &mut self, stack: &mut Vec<ProbeFrame>, qid: u32, base_lit_prefix: usize,
        at: ProbePos, start_count: usize,
    ) -> Result<ProbeTask, RegexRuntimeError> {
        self.charge_alloc(core::mem::size_of::<QuantDfsState>())?;
        let mut st = Box::new(QuantDfsState { qid, base_lit_prefix, depth: at.depth, ..Default::default() });
        let next = match self.try_push_quant_dfs_frame(&mut st, at.pos, at.score, start_count)? {
            Some(t) => Some(t),
            None => self.advance_quant_dfs(&mut st)?,
        };
        Ok(match next {
            Some(t) if matches!(t, ProbeTask::Deliver(_)) => t,
            Some(t) => { self.push_probe_frame(stack, ProbeFrame::QuantDfs(st))?; t }
            None => ProbeTask::Deliver(ProbeRet::QuantDfs(st.out, false)),
        })
    }

    fn run_probe_machine(&mut self, scratch: &mut LtmScratch, mut task: ProbeTask) -> Result<ProbeRet, RegexRuntimeError> {
        loop {
            task = match task {
                ProbeTask::Seq { pc, pos, depth, score, single_op } => self.step_probe_seq(scratch, pc, pos, depth, score, single_op)?,
                ProbeTask::Endpoints { pc, pos, depth, score, whole_seq } => self.step_probe_endpoints(scratch, pc, pos, depth, score, whole_seq)?,
                ProbeTask::QuantDfsStart { qid, base_lit_prefix, at, start_count } => {
                    self.start_quant_dfs(&mut scratch.stack, qid, base_lit_prefix, at, start_count)?
                }
                ProbeTask::SubLookahead { positive, body_pc, join_pc, at, single_op } => {
                    self.exec_probe_sub_lookahead(positive, body_pc, join_pc, at, single_op)?
                }
                ProbeTask::SubLookbehind { lb_id, pos, depth, score, single_op } => {
                    self.exec_probe_sub_lookbehind(lb_id, pos, depth, score, single_op)?
                }
                ProbeTask::SubRule { rid, call_flags, args_spec, next_pc, at, single_op } => {
                    self.exec_probe_sub_rule(rid, call_flags, args_spec, next_pc, at, single_op)?
                }
                ProbeTask::Deliver(ret) => match self.deliver_probe_ret(scratch, ret)? {
                    Ok(next) => next,
                    Err(done) => return Ok(done),
                },
            };
        }
    }

    fn step_probe_seq(&mut self, scratch: &mut LtmScratch, mut pc: Pc, mut pos: usize, depth: usize, mut score: LtmScore, single_op: bool) -> Result<ProbeTask, RegexRuntimeError> {
        let stack = &mut scratch.stack;
        loop {
            self.tick()?;
            let op = self.module.ops[pc as usize];
            if is_ltm_stop_op(op) || score.stops_seq() { return Ok(ProbeTask::prefix(Some((pos, score)))); }
            match op {
                Op::CaptureStart | Op::CaptureEnd => { if single_op { return Ok(ProbeTask::prefix(Some((pos, score)))); } pc += 1; }
                Op::Commit | Op::BareCommit => { score.terminated = true; score.cut_alt = true; return Ok(ProbeTask::prefix(Some((pos, score)))); }
                Op::CommitRule | Op::BareCommitRule => { score.terminated = true; score.cut_rule = true; return Ok(ProbeTask::prefix(Some((pos, score)))); }
                Op::LitAsciiByte(_) | Op::Lit(_) | Op::AnyChar | Op::LogicalNewline | Op::NotNewline
                | Op::Anchor(_) | Op::CharBuiltin(_) | Op::NegBuiltin(_) | Op::BuiltinOrRule { override_rid: None, .. }
                | Op::SigSpace { ws_rid: None } | Op::Class(_) | Op::CompositeClass(_) | Op::MatchParam(_)
                | Op::Backref(_) | Op::NamedBackref(_) | Op::ParamEq { .. } | Op::CallBuiltinSubrule { .. } => {
                    let out = if self.diag_enabled { self.exec_atomic_op::<true, true>(op, pos)? } else { self.exec_atomic_op::<true, false>(op, pos)? };
                    match out {
                        AtomicOutcome::Matched { end, lit_kind } => {
                            let consumed = end - pos;
                            match lit_kind {
                                AtomicLitKind::ZeroWidth => {}
                                AtomicLitKind::Literal => { score.decl_len += consumed; if score.still_lit { score.lit_prefix += consumed; } }
                                AtomicLitKind::NonLiteral => { score.decl_len += consumed; score.still_lit = false; }
                            }
                            pos = end;
                            if single_op { return Ok(ProbeTask::prefix(Some((pos, score)))); }
                            pc += 1;
                        }
                        AtomicOutcome::UnsetBackref => { score.terminated = true; return Ok(ProbeTask::prefix(Some((pos, score)))); }
                        AtomicOutcome::Fail => return Ok(ProbeTask::prefix(None)),
                    }
                }
                Op::RepeatRatchetAtom(qid) => {
                    let q = self.module.quants[qid as usize];
                    let has_tail = !single_op && !is_ltm_stop_op(self.module.ops[q.join_pc as usize]);
                    if q.max == Some(0) {
                        if q.min > 0 { return Ok(ProbeTask::prefix(None)); }
                        if !q.body_is_fixed_lit { score.still_lit = false; }
                    } else {
                        let scan = self.scan_fast_atom_ltm(q, pos)?;
                        if scan.count < q.min { return Ok(ProbeTask::prefix(None)); }
                        score = apply_fast_atom_score(q, score, scan.end_pos - pos);
                        if !has_tail && scan.count > q.min && !score.has_cut() {
                            score.ambiguous = true;
                        }
                        pos = scan.end_pos;
                    }
                    if !has_tail { return Ok(ProbeTask::prefix(Some((pos, score)))); }
                    pc = q.join_pc;
                }
                Op::Lookahead { positive, has_named_br, body_pc, join_pc } => {
                    if has_named_br {
                        score.terminated = true;
                        return Ok(ProbeTask::prefix(Some((pos, score))));
                    }
                    return Ok(ProbeTask::SubLookahead { positive, body_pc, join_pc, at: ProbePos { pos, depth, score }, single_op });
                }
                Op::Lookbehind(lb_id) => {
                    if self.module.lookbehinds[lb_id as usize].has_named_br {
                        score.terminated = true;
                        return Ok(ProbeTask::prefix(Some((pos, score))));
                    }
                    return Ok(ProbeTask::SubLookbehind { lb_id, pos, depth, score, single_op });
                }
                Op::SigSpace { ws_rid: Some(rid) } => {
                    return Ok(ProbeTask::SubRule {
                        rid, call_flags: CALL_FLAG_SILENT | CALL_FLAG_WS_WRAPPER, args_spec: None,
                        next_pc: pc + 1, at: ProbePos { pos, depth, score }, single_op,
                    });
                }
                Op::BuiltinOrRule { override_rid: Some(rid), .. } => {
                    return Ok(self.try_enter_probe_rule(stack, rid, &[], ProbePos { pos, depth, score }, RestoreRuleMode::Prefix, Some((pc + 1, single_op)))?.unwrap_or_else(|| ProbeTask::prefix(None)));
                }
                Op::PosCapBegin { end_pc, .. } | Op::NamedCapBegin { end_pc, .. } | Op::LtmGroupBegin { end_pc } => {
                    self.push_seq_cont(stack, single_op, end_pc + 1, depth)?;
                    return Ok(ProbeTask::seq(pc + 1, pos, depth, score));
                }
                Op::PushFlags { flags: new_flags, end_pc } => {
                    self.push_seq_cont(stack, single_op, end_pc + 1, depth)?;
                    self.charge_vec_push(stack)?;
                    let prev_flags = core::mem::replace(&mut self.flags, new_flags);
                    stack.push(ProbeFrame::RestoreFlags { prev_flags });
                    return Ok(ProbeTask::seq(pc + 1, pos, depth, score));
                }
                Op::AltOrdered { table_id, join } => {
                    let tbl = &self.module.alt_tables[table_id as usize];
                    if tbl.branches.is_empty() { return Ok(ProbeTask::prefix(None)); }
                    let (first_bi, next_bi, mask) = if !self.diag_enabled && self.module.use_first_sets && !tbl.has_cut {
                        if let Some(d64) = tbl.dispatch.as_deref() {
                            let m = d64.survivors_mask(&self.input.as_bytes()[..self.match_end], pos);
                            if m == 0 {
                                return Ok(ProbeTask::prefix(None));
                            }
                            let bi = m.trailing_zeros() as usize;
                            (bi, 0u32, Some(m & (m - 1)))
                        } else {
                            (0usize, 1u32, None)
                        }
                    } else {
                        (0usize, 1u32, None)
                    };
                    let first_pc = tbl.branches[first_bi];
                    self.push_seq_cont(stack, single_op, join, depth)?;
                    self.charge_alloc(core::mem::size_of::<AltOrderedProbeState>())?;
                    self.push_probe_frame(stack, ProbeFrame::AltOrdered(Box::new(AltOrderedProbeState { table_id, next_bi, mask, pos, depth, score })))?;
                    return Ok(ProbeTask::seq(first_pc, pos, depth, score));
                }
                Op::AltLongest { table_id, join } => {
                    let tbl = &self.module.alt_tables[table_id as usize];
                    if tbl.branches.is_empty() { return Ok(ProbeTask::prefix(None)); }
                    let branch_score = LtmScore { cut_alt: false, cut_rule: false, ..score };
                    let (mut next_bi, mut mask, mut filter_vec) = (0u32, None, false);
                    let first_bi = if !self.diag_enabled && self.module.use_first_sets && !tbl.first_sets.is_empty() {
                        if let Some(d64) = tbl.dispatch.as_deref() {
                            let m = d64.survivors_mask(&self.input.as_bytes()[..self.match_end], pos);
                            if m == 0 {
                                return Ok(ProbeTask::prefix(None));
                            }
                            mask = Some(m);
                            self.next_alt_longest_branch(table_id, pos, &mut next_bi, &mut mask, false)?
                        } else {
                            filter_vec = true;
                            self.next_alt_longest_branch(table_id, pos, &mut next_bi, &mut mask, true)?
                        }
                    } else { next_bi = 1; Some(0) };
                    let Some(cur_bi) = first_bi else { return Ok(ProbeTask::prefix(None)) };
                    self.push_seq_cont(stack, single_op, join, depth)?;
                    let first_pc = self.module.alt_tables[table_id as usize].branches[cur_bi];
                    self.charge_alloc(core::mem::size_of::<AltLongestPrefixState>())?;
                    self.push_probe_frame(stack, ProbeFrame::AltLongestPrefix(Box::new(AltLongestPrefixState {
                        table_id, pos, depth, score, branch_score, next_bi, mask, filter_vec, cur_bi, ..Default::default()
                    })))?;
                    return Ok(ProbeTask::seq(first_pc, pos, depth, branch_score));
                }
                Op::ProtoDispatch { join } => {
                    if depth >= self.max_depth { return Err(RegexRuntimeError::MaxDepthExceeded); }
                    let owner_rid = self.current_rule_id;
                    let (Some(cid), next_ci, mask) = self.first_proto_cand(owner_rid, pos)? else { return Ok(ProbeTask::prefix(None)); };
                    self.push_seq_cont(stack, single_op, join, depth)?;
                    let branch_score = LtmScore { cut_alt: false, cut_rule: false, ..score };
                    self.charge_alloc(core::mem::size_of::<ProtoPrefixState>())?;
                    self.push_probe_frame(stack, ProbeFrame::ProtoPrefix(Box::new(ProtoPrefixState {
                        owner_rid, pos, depth, score, branch_score, next_ci, mask, best: None, match_count: 0,
                    })))?;
                    let fwd = self.s.param_stack.last().cloned().flatten();
                    return self.enter_probe_rule(stack, cid, fwd, (false, false), RestoreRuleMode::Prefix, ProbePos { pos, depth, score: branch_score });
                }
                Op::ConjOrdered(table_id) | Op::ConjLongest(table_id) => {
                    let tbl = &self.module.conj_tables[table_id as usize];
                    let Some(&first_pc) = tbl.branches.first() else {
                        if single_op { return Ok(ProbeTask::prefix(Some((pos, score)))); }
                        pc = tbl.join_pc; continue;
                    };
                    self.push_seq_cont(stack, single_op, tbl.join_pc, depth)?;
                    return if matches!(op, Op::ConjLongest(_)) {
                        self.charge_alloc(core::mem::size_of::<ConjLongestPrefixState>())?;
                        self.push_probe_frame(stack, ProbeFrame::ConjLongestPrefix(Box::new(ConjLongestPrefixState {
                            table_id, next_bi: 1, pos, depth, score, mark: self.mark(),
                            min_end: usize::MAX, max_end: 0, any_terminated: false, any_cut_alt: false,
                            any_cut_rule: false, any_ambiguous: false, max_lit_prefix: 0, max_still_lit_prefix: None,
                        })))?;
                        Ok(ProbeTask::seq(first_pc, pos, depth, LtmScore::zero()))
                    } else {
                        self.charge_alloc(core::mem::size_of::<ConjOrderedProbeState>())?;
                        self.push_probe_frame(stack, ProbeFrame::ConjOrdered(Box::new(ConjOrderedProbeState {
                            table_id, next_bi: 1, pos, depth, mark: self.mark(), first_res: None,
                        })))?;
                        Ok(ProbeTask::seq(first_pc, pos, depth, score))
                    };
                }
                Op::Goal(goal_id) => {
                    let meta = &self.module.goal_meta[goal_id as usize];
                    self.push_seq_cont(stack, single_op, meta.join_pc, depth)?;
                    self.push_probe_frame(stack, ProbeFrame::GoalPrefix)?;
                    return Ok(ProbeTask::seq(meta.open_pc, pos, depth, score));
                }
                Op::QuantRatchet(qid) | Op::QuantSimple(qid) | Op::QuantCompound(qid) => {
                    let q = self.module.quants[qid as usize];
                    if q.mode == QuantMode::Lazy { score.terminated = true; return Ok(ProbeTask::prefix(Some((pos, score)))); }
                    let has_tail = !single_op && !is_ltm_stop_op(self.module.ops[q.join_pc as usize]);
                    if q.fast_atom.is_some() {
                        if q.max == Some(0) {
                            if q.min > 0 { return Ok(ProbeTask::prefix(None)); }
                            if !q.body_is_fixed_lit { score.still_lit = false; }
                            if !has_tail { return Ok(ProbeTask::prefix(Some((pos, score)))); }
                            pc = q.join_pc; continue;
                        }
                        match self.enter_quant_prefix_fast_atom(stack, &mut scratch.quant_prefix_pool, qid, ProbePos { pos, depth, score }, has_tail)? {
                            None => return Ok(ProbeTask::prefix(None)),
                            Some((usize::MAX, _)) => {
                                let Some(ProbeFrame::QuantPrefix(mut st)) = stack.pop() else { unreachable!() };
                                let t = self.advance_quant_prefix_tail(&mut st)?;
                                self.finish_or_push_quant_prefix(stack, &mut scratch.quant_prefix_pool, st, &t)?;
                                return Ok(t);
                            }
                            Some((end_p, end_s)) => {
                                if !has_tail { return Ok(ProbeTask::prefix(Some((end_p, end_s)))); }
                                pos = end_p; score = end_s; pc = q.join_pc; continue;
                            }
                        }
                    }
                    let mut st = self.take_quant_prefix(&mut scratch.quant_prefix_pool, qid, has_tail, depth, score, pos)?;
                    if q.min == 0 { let cs = st.cur_score; self.record_quant_cand(&mut st, pos, cs)?; }
                    let t = self.step_quant_prefix_loop(&mut st)?;
                    self.finish_or_push_quant_prefix(stack, &mut scratch.quant_prefix_pool, st, &t)?;
                    return Ok(t);
                }
                Op::CallRule { rid, flags, args_start, args_len } => {
                    if (flags & CALL_FLAG_ZERO_WIDTH) != 0 {
                        return Ok(ProbeTask::SubRule {
                            rid, call_flags: flags | CALL_FLAG_SILENT, args_spec: Some((args_start, args_len)),
                            next_pc: pc + 1, at: ProbePos { pos, depth, score }, single_op,
                        });
                    }
                    let args = self.module.rule_args_slice(args_start, args_len);
                    return Ok(self.try_enter_probe_rule(stack, rid, args, ProbePos { pos, depth, score }, RestoreRuleMode::Prefix, Some((pc + 1, single_op)))?.unwrap_or_else(|| ProbeTask::prefix(None)));
                }
                Op::CallMissingRule(name_id) => return Err(RegexRuntimeError::MissingRule(self.module.str_at(name_id).to_string())),
                _ => unreachable!(),
            }
        }
    }

    fn step_probe_endpoints(&mut self, scratch: &mut LtmScratch, pc: Pc, pos: usize, depth: usize, score: LtmScore, whole_seq: bool) -> Result<ProbeTask, RegexRuntimeError> {
        self.tick()?;
        let op = self.module.ops[pc as usize];
        if score.terminated || is_ltm_stop_op(op) { return self.single_end(pos, score); }
        let stack = &mut scratch.stack;
        if whole_seq {
            let next_pc = next_item_pc(self.module, op, pc);
            if !is_ltm_stop_op(self.module.ops[next_pc as usize]) {
                self.charge_alloc(core::mem::size_of::<(usize, LtmScore)>().saturating_add(core::mem::size_of::<EndpointsSeqState>()))?;
                let st = Box::new(EndpointsSeqState { item_pc: pc, next_pc, depth, frontier: vec![(pos, score)], f_idx: 0, next: Vec::new() });
                return self.advance_endpoints_seq(stack, st);
            }
        }
        match op {
            Op::PushFlags { flags: new_flags, .. } => {
                self.charge_vec_push(stack)?;
                let prev_flags = core::mem::replace(&mut self.flags, new_flags);
                stack.push(ProbeFrame::RestoreFlags { prev_flags });
                Ok(ProbeTask::ends(pc + 1, pos, depth, score, true))
            }
            Op::PosCapBegin { .. } | Op::NamedCapBegin { .. } | Op::LtmGroupBegin { .. } => Ok(ProbeTask::ends(pc + 1, pos, depth, score, true)),
            Op::AltLongest { table_id, .. } => {
                let Some(&first_pc) = self.module.alt_tables[table_id as usize].branches.first() else { return Ok(ProbeTask::end_list(Vec::new())); };
                let branch_score = LtmScore { cut_alt: false, cut_rule: false, ..score };
                self.charge_alloc(core::mem::size_of::<AltLongestEndpointsState>())?;
                self.push_probe_frame(stack, ProbeFrame::AltLongestEndpoints(Box::new(AltLongestEndpointsState {
                    table_id, pos, depth, score, branch_score, next_bi: 1, local_ends: Vec::new(),
                })))?;
                Ok(ProbeTask::ends(first_pc, pos, depth, branch_score, true))
            }
            Op::ProtoDispatch { .. } => {
                if depth >= self.max_depth { return Err(RegexRuntimeError::MaxDepthExceeded); }
                let owner_rid = self.current_rule_id;
                let (Some(cid), next_ci, mask) = self.first_proto_cand(owner_rid, pos)? else { return Ok(ProbeTask::end_list(Vec::new())); };
                let branch_score = LtmScore { cut_alt: false, cut_rule: false, ..score };
                self.charge_alloc(core::mem::size_of::<ProtoEndpointsState>())?;
                self.push_probe_frame(stack, ProbeFrame::ProtoEndpoints(Box::new(ProtoEndpointsState {
                    owner_rid, pos, depth, score, branch_score, next_ci, mask, local_ends: Vec::new(),
                })))?;
                let fwd = self.s.param_stack.last().cloned().flatten();
                self.enter_probe_rule(stack, cid, fwd, (false, false), RestoreRuleMode::AtomicPrefix, ProbePos { pos, depth, score: branch_score })
            }
            Op::CallRule { rid, flags, args_start, args_len } if (flags & CALL_FLAG_ZERO_WIDTH) == 0 => {
                let args = self.module.rule_args_slice(args_start, args_len);
                Ok(self.try_enter_probe_rule(stack, rid, args, ProbePos { pos, depth, score }, RestoreRuleMode::AtomicEndpoints, None)?.unwrap_or_else(|| ProbeTask::end_list(Vec::new())))
            }
            Op::BuiltinOrRule { override_rid: Some(rid), .. } => {
                Ok(self.try_enter_probe_rule(stack, rid, &[], ProbePos { pos, depth, score }, RestoreRuleMode::AtomicEndpoints, None)?.unwrap_or_else(|| ProbeTask::end_list(Vec::new())))
            }
            Op::ConjLongest(table_id) => {
                let tbl = &self.module.conj_tables[table_id as usize];
                match tbl.branches.len() {
                    0 => self.single_end(pos, score),
                    1 => Ok(ProbeTask::ends(tbl.branches[0], pos, depth, score, true)),
                    _ => {
                        let first_pc = tbl.branches[0];
                        self.charge_alloc(core::mem::size_of::<ConjEndsState>())?;
                        self.push_probe_frame(stack, ProbeFrame::ConjLongestEndpoints(Box::new(ConjEndsState {
                            table_id, next_bi: 1, pos, depth, score, mark: self.mark(),
                            common_non_term: Vec::new(), any_terminated: false, any_cut_alt: false, any_cut_rule: false,
                            min_end: usize::MAX, term_min_end: usize::MAX, max_lit_prefix: 0, max_still_lit_prefix: None,
                        })))?;
                        Ok(ProbeTask::ends(first_pc, pos, depth, LtmScore::zero(), true))
                    }
                }
            }
            Op::RepeatRatchetAtom(qid) => {
                let q = self.module.quants[qid as usize];
                let mut cur_score = LtmScore { still_lit: score.still_lit && q.body_is_fixed_lit, ambiguous: false, ..score };
                if q.max == Some(0) {
                    return if q.min == 0 { self.single_end(pos, cur_score) } else { Ok(ProbeTask::end_list(Vec::new())) };
                }
                let scan = self.scan_fast_atom_ltm(q, pos)?;
                if scan.count < q.min { return Ok(ProbeTask::end_list(Vec::new())); }
                cur_score = apply_fast_atom_score(q, cur_score, scan.end_pos - pos);
                self.single_end(scan.end_pos, cur_score)
            }
            Op::QuantRatchet(qid) => {
                let q = self.module.quants[qid as usize];
                let cur_score = LtmScore { still_lit: score.still_lit && q.body_is_fixed_lit, ambiguous: false, ..score };
                self.charge_alloc(core::mem::size_of::<QuantRatchetEndsState>())?;
                let mut st = Box::new(QuantRatchetEndsState { qid, depth, base_lit_prefix: score.lit_prefix, cur_pos: pos, cur_score, ..Default::default() });
                let t = self.step_quant_ratchet_ends(stack, &mut st)?;
                if !matches!(t, ProbeTask::Deliver(_)) {
                    let pick = stack.pop().unwrap();
                    self.push_probe_frame(stack, ProbeFrame::QuantRatchetEndpoints(st))?;
                    self.push_probe_frame(stack, pick)?;
                }
                Ok(t)
            }
            Op::QuantSimple(qid) | Op::QuantCompound(qid) if self.module.quants[qid as usize].mode == QuantMode::Greedy => {
                let q = self.module.quants[qid as usize];
                let start_score = LtmScore { still_lit: score.still_lit && q.body_is_fixed_lit, ambiguous: false, ..score };
                if q.max == Some(0) { return if q.min == 0 { self.single_end(pos, start_score) } else { Ok(ProbeTask::end_list(Vec::new())) }; }
                if q.fast_atom.is_some() { return Ok(ProbeTask::end_list(self.probe_fast_atom_greedy_ends(q, pos, start_score, &mut scratch.ends_pool)?)); }
                let mut st = self.take_quant_greedy_ends(&mut scratch.greedy_pool, qid, depth, score.lit_prefix, pos, start_score)?;
                if q.sep_pc.is_none() && q.min == 0 { self.charge_vec_push(&st.fast_cands)?; st.fast_cands.push((pos, start_score)); }
                self.push_probe_frame(stack, ProbeFrame::QuantGreedyEndpoints(st))?;
                Ok(if q.sep_pc.is_none() {
                    ProbeTask::seq(q.body_pc, pos, depth, start_score)
                } else {
                    ProbeTask::QuantDfsStart { qid, base_lit_prefix: score.lit_prefix, at: ProbePos { pos, depth, score: start_score }, start_count: 0 }
                })
            }
            _ => {
                self.push_probe_frame(stack, ProbeFrame::PrefixToEndpoints)?;
                Ok(ProbeTask::Seq { pc, pos, depth, score, single_op: true })
            }
        }
    }

    fn deliver_probe_ret(&mut self, scratch: &mut LtmScratch, ret: ProbeRet) -> Result<Result<ProbeTask, ProbeRet>, RegexRuntimeError> {
        let stack = &mut scratch.stack;
        match stack.last_mut() {
            None => return Ok(Err(ret)),
            Some(ProbeFrame::AltOrdered(st)) => {
                let ProbeRet::Prefix(opt) = ret else { unreachable!() };
                if let Some((end, mut cand)) = opt {
                    cand.terminated = true; cand.cut_alt = st.score.cut_alt;
                    stack.pop(); return Ok(Ok(ProbeTask::prefix(Some((end, cand)))));
                }
                let branches = &self.module.alt_tables[st.table_id as usize].branches;
                if let Some(m) = st.mask.as_mut() {
                    if *m != 0 {
                        let bi = m.trailing_zeros() as usize;
                        *m &= *m - 1;
                        return Ok(Ok(ProbeTask::seq(branches[bi], st.pos, st.depth, st.score)));
                    }
                    stack.pop(); return Ok(Ok(ProbeTask::prefix(None)));
                }
                if (st.next_bi as usize) < branches.len() {
                    let npc = branches[st.next_bi as usize]; st.next_bi += 1;
                    return Ok(Ok(ProbeTask::seq(npc, st.pos, st.depth, st.score)));
                }
                stack.pop(); return Ok(Ok(ProbeTask::prefix(None)));
            }
            Some(ProbeFrame::AltLongestPrefix(st)) => {
                let ProbeRet::Prefix(opt) = ret else { unreachable!() };
                if let Some(cand) = opt {
                    st.match_count += 1;
                    let rank = (cand.1.key(), Reverse(st.cur_bi));
                    if cand.1.cut_alt && st.best_cut_alt_rank.is_none_or(|c| rank > c) { st.best_cut_alt_rank = Some(rank); }
                    if cand.1.cut_rule && st.best_cut_rule_rank.is_none_or(|c| rank > c) { st.best_cut_rule_rank = Some(rank); }
                    if st.best.is_none_or(|(_, c)| cand.1.key() > c.key()) { st.best = Some(cand); }
                }
                let (table_id, pos, filter_vec) = (st.table_id, st.pos, st.filter_vec);
                if let Some(bi) = self.next_alt_longest_branch(table_id, pos, &mut st.next_bi, &mut st.mask, filter_vec)? {
                    st.cur_bi = bi;
                    return Ok(Ok(ProbeTask::seq(self.module.alt_tables[table_id as usize].branches[bi], pos, st.depth, st.branch_score)));
                }
                let Some(ProbeFrame::AltLongestPrefix(st)) = stack.pop() else { unreachable!() };
                return Ok(Ok(ProbeTask::prefix(st.best.map(|(end, mut s)| {
                    let best_cuts = s.has_cut();
                    if s.terminated && !self.flags.ratchet && !s.cut_alt {
                        s.cut_rule |= st.best_cut_rule_rank.is_some_and(|r| st.best_cut_alt_rank.is_none_or(|a| r >= a));
                    }
                    if st.match_count > 1 && !best_cuts { s.ambiguous = true; }
                    s.cut_alt = st.score.cut_alt; s.cut_rule |= st.score.cut_rule;
                    (end, s)
                }))));
            }
            Some(ProbeFrame::ProtoPrefix(st)) => {
                let ProbeRet::Prefix(opt) = ret else { unreachable!() };
                if let Some((end, mut s)) = opt {
                    s.cut_alt = false; s.cut_rule = false; st.match_count += 1;
                    if st.best.is_none_or(|(_, c)| s.key() > c.key()) { st.best = Some((end, s)); }
                }
                let (owner_rid, pos, depth, branch_score) = (st.owner_rid, st.pos, st.depth, st.branch_score);
                if let Some(cid) = self.next_proto_cand(owner_rid, pos, &mut st.next_ci, &mut st.mask, false)? {
                    let fwd = self.s.param_stack.last().cloned().flatten();
                    return Ok(Ok(self.enter_probe_rule(stack, cid, fwd, (false, false), RestoreRuleMode::Prefix, ProbePos { pos, depth, score: branch_score })?));
                }
                let Some(ProbeFrame::ProtoPrefix(st)) = stack.pop() else { unreachable!() };
                return Ok(Ok(ProbeTask::prefix(st.best.map(|(end, mut s)| {
                    if st.match_count > 1 && !s.has_cut() { s.ambiguous = true; }
                    s.cut_alt = st.score.cut_alt; s.cut_rule = st.score.cut_rule;
                    (end, s)
                }))));
            }
            Some(ProbeFrame::ConjOrdered(st)) => {
                self.rewind(st.mark);
                let ProbeRet::Prefix(Some((end, sb))) = ret else { stack.pop(); return Ok(Ok(ProbeTask::prefix(None))); };
                match st.first_res { Some((_, ref mut s0)) => { s0.cut_alt |= sb.cut_alt; s0.cut_rule |= sb.cut_rule; } None => st.first_res = Some((end, sb)) }
                let branches = &self.module.conj_tables[st.table_id as usize].branches;
                if (st.next_bi as usize) < branches.len() {
                    self.tick()?;
                    let npc = branches[st.next_bi as usize]; st.next_bi += 1; st.mark = self.mark();
                    return Ok(Ok(ProbeTask::seq(npc, st.pos, st.depth, LtmScore::zero())));
                }
                let (end0, mut s0) = st.first_res.unwrap();
                s0.terminated = true; stack.pop();
                return Ok(Ok(ProbeTask::prefix(Some((end0, s0)))));
            }
            Some(ProbeFrame::ConjLongestPrefix(st)) => {
                self.rewind(st.mark);
                let ProbeRet::Prefix(Some((end, s))) = ret else { stack.pop(); return Ok(Ok(ProbeTask::prefix(None))); };
                st.min_end = st.min_end.min(end); st.max_end = st.max_end.max(end);
                st.any_terminated |= s.terminated; st.any_cut_alt |= s.cut_alt; st.any_cut_rule |= s.cut_rule; st.any_ambiguous |= s.ambiguous;
                st.max_lit_prefix = st.max_lit_prefix.max(s.lit_prefix);
                if s.still_lit { st.max_still_lit_prefix = Some(st.max_still_lit_prefix.map_or(s.lit_prefix, |c| c.max(s.lit_prefix))); }
                let branches = &self.module.conj_tables[st.table_id as usize].branches;
                if (st.next_bi as usize) < branches.len() {
                    self.tick()?;
                    let npc = branches[st.next_bi as usize]; st.next_bi += 1; st.mark = self.mark();
                    return Ok(Ok(ProbeTask::seq(npc, st.pos, st.depth, LtmScore::zero())));
                }
                let Some(ProbeFrame::ConjLongestPrefix(st)) = stack.pop() else { unreachable!() };
                let md = st.min_end.saturating_sub(st.pos);
                let sc = build_conj_score(
                    LtmScore { terminated: st.score.terminated || st.any_terminated, cut_alt: st.score.cut_alt || st.any_cut_alt, cut_rule: st.score.cut_rule || st.any_cut_rule, ambiguous: st.score.ambiguous || st.any_ambiguous || st.min_end != st.max_end, ..st.score },
                    md, st.max_lit_prefix.min(md), st.max_still_lit_prefix.is_some_and(|l| l >= md),
                );
                return Ok(Ok(ProbeTask::prefix(Some((st.min_end, sc)))));
            }
            Some(ProbeFrame::AltLongestEndpoints(st)) => {
                let ProbeRet::Endpoints(sub_ends) = ret else { unreachable!() };
                for (e, s) in sub_ends { self.push_decl_endpoint(&mut st.local_ends, e, s)?; }
                let branches = &self.module.alt_tables[st.table_id as usize].branches;
                if (st.next_bi as usize) < branches.len() {
                    self.tick()?;
                    let npc = branches[st.next_bi as usize]; st.next_bi += 1;
                    return Ok(Ok(ProbeTask::ends(npc, st.pos, st.depth, st.branch_score, true)));
                }
                let Some(ProbeFrame::AltLongestEndpoints(st)) = stack.pop() else { unreachable!() };
                return Ok(Ok(ProbeTask::end_list(self.finalize_alt_endpoints(st.local_ends, st.score)?)));
            }
            Some(ProbeFrame::ProtoEndpoints(st)) => {
                let ProbeRet::Prefix(opt) = ret else { unreachable!() };
                if let Some((e, mut s)) = opt { s.cut_alt = false; s.cut_rule = false; self.push_decl_endpoint(&mut st.local_ends, e, s)?; }
                let (owner_rid, pos, depth, branch_score) = (st.owner_rid, st.pos, st.depth, st.branch_score);
                if let Some(cid) = self.next_proto_cand(owner_rid, pos, &mut st.next_ci, &mut st.mask, true)? {
                    let fwd = self.s.param_stack.last().cloned().flatten();
                    return Ok(Ok(self.enter_probe_rule(stack, cid, fwd, (false, false), RestoreRuleMode::AtomicPrefix, ProbePos { pos, depth, score: branch_score })?));
                }
                let Some(ProbeFrame::ProtoEndpoints(st)) = stack.pop() else { unreachable!() };
                return Ok(Ok(ProbeTask::end_list(self.finalize_alt_endpoints(st.local_ends, st.score)?)));
            }
            _ => {}
        }

        let next = match stack.pop().unwrap() {
            ProbeFrame::SeqCont { next_pc, depth } => match ret {
                ProbeRet::Prefix(None) => ProbeTask::prefix(None),
                ProbeRet::Prefix(Some((p, sc))) if sc.stops_seq() => ProbeTask::prefix(Some((p, sc))),
                ProbeRet::Prefix(Some((p, sc))) => ProbeTask::seq(next_pc, p, depth, sc),
                _ => unreachable!(),
            },
            ProbeFrame::RestoreFlags { prev_flags } => { self.flags = prev_flags; ProbeTask::Deliver(ret) }
            ProbeFrame::RestoreRule { prev_flags, prev_rid, prev_pos_base, prev_cap_base, pushed_param, saved_cut_alt, saved_cut_rule, mode } => {
                if pushed_param { self.s.param_stack.pop(); }
                self.flags = prev_flags; self.current_rule_id = prev_rid;
                self.pos_base = prev_pos_base as usize; self.cap_base = prev_cap_base as usize;
                let fix = |(e, mut s): (usize, LtmScore)| { s.cut_alt = saved_cut_alt; s.cut_rule = saved_cut_rule; (e, s) };
                match mode {
                    RestoreRuleMode::Prefix => { let ProbeRet::Prefix(opt) = ret else { unreachable!() }; ProbeTask::prefix(opt.map(fix)) }
                    RestoreRuleMode::AtomicPrefix => { let ProbeRet::Endpoints(ends) = ret else { unreachable!() }; ProbeTask::prefix(best_endpoint(&ends).map(fix)) }
                    RestoreRuleMode::AtomicEndpoints => {
                        let ProbeRet::Endpoints(ends) = ret else { unreachable!() };
                        match best_endpoint(&ends).map(fix) { Some((e, s)) => self.single_end(e, s)?, None => ProbeTask::end_list(Vec::new()) }
                    }
                }
            }
            ProbeFrame::AtomicPick => { let ProbeRet::Endpoints(ends) = ret else { unreachable!() }; ProbeTask::prefix(best_endpoint(&ends)) }
            ProbeFrame::PrefixToEndpoints => match ret {
                ProbeRet::Prefix(Some((e, s))) => self.single_end(e, s)?,
                ProbeRet::Prefix(None) => ProbeTask::end_list(Vec::new()),
                _ => unreachable!(),
            },
            ProbeFrame::GoalPrefix => { let ProbeRet::Prefix(opt) = ret else { unreachable!() }; ProbeTask::prefix(opt.map(|(p, mut s)| { s.terminated = true; (p, s) })) }
            ProbeFrame::QuantPrefix(mut st) => {
                let t = self.handle_quant_prefix_return(stack, &mut st, ret)?;
                self.finish_or_push_quant_prefix(stack, &mut scratch.quant_prefix_pool, st, &t)?;
                t
            }
            ProbeFrame::ConjLongestEndpoints(st) => self.handle_conj_longest_ends_return(stack, st, ret, &mut scratch.ends_pool)?,
            ProbeFrame::EndpointsSeq(mut st) => {
                let ProbeRet::Endpoints(item_ends) = ret else { unreachable!() };
                let step_hit_cut = item_ends.iter().any(|(_, s)| s.has_cut());
                for (e, s) in item_ends { self.push_decl_endpoint(&mut st.next, e, s)?; }
                if step_hit_cut { st.f_idx = st.frontier.len(); }
                self.advance_endpoints_seq(stack, st)?
            }
            ProbeFrame::QuantRatchetEndpoints(mut st) => {
                let ProbeRet::Prefix(opt) = ret else { unreachable!() };
                let t = self.handle_quant_ratchet_ends_return(stack, &mut st, opt)?;
                if !matches!(t, ProbeTask::Deliver(_)) {
                    let pick = stack.pop().unwrap();
                    self.push_probe_frame(stack, ProbeFrame::QuantRatchetEndpoints(st))?;
                    self.push_probe_frame(stack, pick)?;
                }
                t
            }
            ProbeFrame::QuantGreedyEndpoints(mut st) => {
                let t = self.handle_quant_greedy_ends_return(&mut st, ret, &mut scratch.ends_pool)?;
                if !matches!(t, ProbeTask::Deliver(_)) { self.push_probe_frame(stack, ProbeFrame::QuantGreedyEndpoints(st))?; }
                else if scratch.greedy_pool.len() < 8 { st.fast_cands.clear(); scratch.greedy_pool.push(st); }
                t
            }
            ProbeFrame::QuantDfs(st) => self.handle_quant_dfs_return(stack, st, ret)?,
            _ => unreachable!(),
        };
        Ok(Ok(next))
    }

    fn handle_conj_longest_ends_return(&mut self, stack: &mut Vec<ProbeFrame>, mut st: Box<ConjEndsState>, ret: ProbeRet, pool_ends: &mut Vec<Vec<(usize, LtmScore)>>) -> Result<ProbeTask, RegexRuntimeError> {
        self.rewind(st.mark);
        let ProbeRet::Endpoints(mut b_ends) = ret else { unreachable!() };
        if b_ends.is_empty() {
            if pool_ends.len() < 8 { pool_ends.push(b_ends); }
            return Ok(ProbeTask::end_list(Vec::new()));
        }
        let mut branch_best: Option<(usize, LtmScore)> = None;
        let mut branch_best_term: Option<(usize, LtmScore)> = None;
        for &(e, s) in &b_ends {
            if s.terminated {
                st.any_terminated = true; st.any_cut_alt |= s.cut_alt; st.any_cut_rule |= s.cut_rule;
                if branch_best_term.is_none_or(|(_, c)| s.key() > c.key()) { branch_best_term = Some((e, s)); }
            }
            if branch_best.is_none_or(|(_, c)| s.key() > c.key()) { branch_best = Some((e, s)); }
        }
        if let Some((be, bs)) = branch_best {
            st.min_end = st.min_end.min(be); st.max_lit_prefix = st.max_lit_prefix.max(bs.lit_prefix);
            if bs.still_lit { st.max_still_lit_prefix = Some(st.max_still_lit_prefix.map_or(bs.lit_prefix, |c| c.max(bs.lit_prefix))); }
        }
        if let Some((te, _)) = branch_best_term { st.term_min_end = st.term_min_end.min(te); }

        if st.next_bi == 1 {
            let mut saw_term = false;
            for &(e, s) in &b_ends {
                if s.terminated { saw_term = true; continue; }
                let di = e.saturating_sub(st.pos);
                let (li, fl) = (s.lit_prefix.min(di), s.still_lit && s.lit_prefix >= di);
                if let Some(entry) = st.common_non_term.iter_mut().find(|(ce, _, _, _)| *ce == e) { entry.1 = entry.1.max(li); entry.2 |= fl; }
                else if st.common_non_term.len() < MAX_DECL_ENDPOINTS { self.charge_vec_push(&st.common_non_term)?; st.common_non_term.push((e, li, fl, saw_term)); }
            }
        } else {
            let mut i = 0usize;
            while i < st.common_non_term.len() {
                self.tick()?;
                let end = st.common_non_term[i].0;
                let di = end.saturating_sub(st.pos);
                let (mut found, mut saw_term, mut blk, mut b_lit, mut b_full) = (false, false, false, 0usize, false);
                for &(e, s) in &b_ends {
                    if s.terminated { saw_term = true; continue; }
                    if e == end {
                        if !found { found = true; blk = saw_term; }
                        b_lit = b_lit.max(s.lit_prefix.min(di)); b_full |= s.still_lit && s.lit_prefix >= di;
                    }
                }
                if found { st.common_non_term[i].1 = st.common_non_term[i].1.max(b_lit); st.common_non_term[i].2 |= b_full; st.common_non_term[i].3 |= blk; i += 1; }
                else { st.common_non_term.remove(i); }
            }
        }
        b_ends.clear();
        if pool_ends.len() < 8 { pool_ends.push(b_ends); }

        let branches = &self.module.conj_tables[st.table_id as usize].branches;
        if (st.next_bi as usize) < branches.len() {
            self.tick()?;
            let npc = branches[st.next_bi as usize]; st.next_bi += 1; st.mark = self.mark();
            let (p, d) = (st.pos, st.depth);
            self.push_probe_frame(stack, ProbeFrame::ConjLongestEndpoints(st))?;
            return Ok(ProbeTask::ends(npc, p, d, LtmScore::zero(), true));
        }

        self.charge_alloc(st.common_non_term.len().saturating_mul(core::mem::size_of::<(usize, LtmScore, bool)>()))?;
        let mut common_scores: Vec<(usize, LtmScore, bool)> = st.common_non_term.into_iter().map(|(end, li, fl, blk)| {
            (end, build_conj_score(LtmScore { ambiguous: false, ..st.score }, end.saturating_sub(st.pos), li, fl), blk)
        }).collect();
        common_scores.sort_by_key(|a| Reverse(a.1.key()));

        let barrier = st.any_terminated.then(|| {
            let be = st.min_end.min(st.term_min_end);
            let bd = be.saturating_sub(st.pos);
            (be, build_conj_score(LtmScore { terminated: true, cut_alt: st.score.cut_alt || st.any_cut_alt, cut_rule: st.score.cut_rule || st.any_cut_rule, ambiguous: false, ..st.score }, bd, st.max_lit_prefix.min(bd), st.max_still_lit_prefix.is_some_and(|l| l >= bd)))
        });

        let (mut local_ends, mut emitted_barrier, mut barrier_stopped) = (Vec::new(), false, false);
        for (end, s, blocked_before) in common_scores {
            if !emitted_barrier {
                if let Some((be, bs)) = barrier {
                    let first = match s.key().cmp(&bs.key()) { Ordering::Greater => false, Ordering::Equal => blocked_before, Ordering::Less => true };
                    if first {
                        self.push_decl_endpoint(&mut local_ends, be, bs)?;
                        emitted_barrier = true;
                        if bs.has_cut() { barrier_stopped = true; break; }
                    }
                }
            }
            self.push_decl_endpoint(&mut local_ends, end, s)?;
        }
        if !emitted_barrier && !barrier_stopped { if let Some((be, bs)) = barrier { self.push_decl_endpoint(&mut local_ends, be, bs)?; } }
        if self.flags.ratchet { match best_endpoint(&local_ends) { Some((e, s)) => self.single_end(e, s), None => Ok(ProbeTask::end_list(Vec::new())) } }
        else { Ok(ProbeTask::end_list(local_ends)) }
    }

    fn handle_quant_dfs_return(&mut self, stack: &mut Vec<ProbeFrame>, mut st: Box<QuantDfsState>, ret: ProbeRet) -> Result<ProbeTask, RegexRuntimeError> {
        let q = self.module.quants[st.qid as usize];
        let ProbeRet::Endpoints(ends) = ret else { unreachable!() };
        let early_ret = match st.wait.take().unwrap() {
            QuantDfsWait::InitSep { pos, score, count } => {
                self.charge_vec_push(&st.dfs_stack)?;
                st.dfs_stack.push(QuantDfsFrame { cur_pos: pos, cur_score: score, count, probed_sep: true, sep_ends: ends, sep_idx: 0, body_ends: Vec::new(), body_idx: 0 });
                None
            }
            QuantDfsWait::BodyEnds => { if let Some(f) = st.dfs_stack.last_mut() { f.body_ends = ends; f.body_idx = 0; } None }
            QuantDfsWait::FinishSep { pos, clean_cur } => {
                let mut hit_cut = false;
                for (e_pos, mut e_score) in ends {
                    self.tick()?;
                    reset_quant_lit(q, &mut e_score, st.base_lit_prefix);
                    e_score.ambiguous = false;
                    let cut = e_score.has_cut();
                    self.push_dfs_entry(&mut st.out, &mut st.out_index, e_pos, e_score)?;
                    if cut { hit_cut = true; break; }
                }
                if hit_cut { Some(ProbeTask::Deliver(ProbeRet::QuantDfs(core::mem::take(&mut st.out), true))) }
                else { self.push_dfs_entry(&mut st.out, &mut st.out_index, pos, clean_cur)?; None }
            }
        };
        if let Some(done) = early_ret { Ok(done) }
        else if let Some(sub) = self.advance_quant_dfs(&mut st)? {
            if !matches!(sub, ProbeTask::Deliver(_)) { self.push_probe_frame(stack, ProbeFrame::QuantDfs(st))?; }
            Ok(sub)
        } else { Ok(ProbeTask::Deliver(ProbeRet::QuantDfs(st.out, false))) }
    }

    fn advance_endpoints_seq(&mut self, stack: &mut Vec<ProbeFrame>, mut st: Box<EndpointsSeqState>) -> Result<ProbeTask, RegexRuntimeError> {
        loop {
            while st.f_idx < st.frontier.len() {
                let (fpos, fscore) = st.frontier[st.f_idx]; st.f_idx += 1;
                self.tick()?;
                if fscore.terminated {
                    self.push_decl_endpoint(&mut st.next, fpos, fscore)?;
                    if fscore.has_cut() { st.f_idx = st.frontier.len(); break; }
                } else {
                    let (item_pc, d) = (st.item_pc, st.depth);
                    self.push_probe_frame(stack, ProbeFrame::EndpointsSeq(st))?;
                    return Ok(ProbeTask::ends(item_pc, fpos, d, LtmScore { ambiguous: false, ..fscore }, false));
                }
            }
            if st.next.is_empty() { return Ok(ProbeTask::end_list(Vec::new())); }
            let next_op = self.module.ops[st.next_pc as usize];
            if is_ltm_stop_op(next_op) { return Ok(ProbeTask::end_list(st.next)); }
            st.frontier = core::mem::take(&mut st.next); st.f_idx = 0; st.item_pc = st.next_pc;
            st.next_pc = next_item_pc(self.module, next_op, st.item_pc);
        }
    }

    fn step_quant_prefix_loop(&mut self, st: &mut QuantPrefixState) -> Result<ProbeTask, RegexRuntimeError> {
        let q = self.module.quants[st.qid as usize];
        if q.max.is_none_or(|m| st.count < m) {
            self.tick()?;
            st.trailing_cand = None; st.probed_sep = false; st.from_atomic = false;
            if st.count > 0 {
                if let Some(sep_pc) = q.sep_pc {
                    st.probed_sep = true; st.phase = QuantPrefixPhase::Sep;
                    return Ok(ProbeTask::seq(sep_pc, st.cur_pos, st.depth, st.cur_score));
                }
            }
            st.iter_pos = st.cur_pos; st.iter_score = st.cur_score; st.phase = QuantPrefixPhase::Body;
            return Ok(ProbeTask::seq(q.body_pc, st.iter_pos, st.depth, st.iter_score));
        }
        self.finish_quant_prefix_loop(st)
    }

    fn finish_quant_prefix_loop(&mut self, st: &mut QuantPrefixState) -> Result<ProbeTask, RegexRuntimeError> {
        let q = self.module.quants[st.qid as usize];
        if !st.hit_barrier && !st.had_ambiguous_sep && st.count > 0 && st.count >= q.min && q.trailing_sep && (q.max == Some(st.count) || st.broke_on_zero_progress) {
            if let Some(sep_pc) = q.sep_pc {
                st.from_atomic = false; st.phase = QuantPrefixPhase::PostTrailSep;
                return Ok(ProbeTask::seq(sep_pc, st.cur_pos, st.depth, st.cur_score));
            }
        }
        self.begin_quant_prefix_tail_or_return(st)
    }

    fn begin_quant_prefix_tail_or_return(&mut self, st: &mut QuantPrefixState) -> Result<ProbeTask, RegexRuntimeError> {
        if !st.has_tail {
            return Ok(ProbeTask::prefix(st.best.map(|(end, mut s)| {
                if (st.valid_counts > 1 || st.had_ambiguous_sep) && !s.has_cut() { s.ambiguous = true; }
                (end, s)
            })));
        }
        let q = self.module.quants[st.qid as usize];
        st.best = st.barrier_best;
        st.tail_yields = usize::from(st.barrier_best.is_some());
        if q.mode == QuantMode::Ratchet {
            if !st.hit_barrier {
                if let Some(&(mid, mid_score)) = st.candidates.last() {
                    st.candidates.clear(); st.phase = QuantPrefixPhase::TailCand; st.tail_idx = 0;
                    return Ok(ProbeTask::seq(st.tail_pc, mid, st.depth, mid_score));
                }
            }
            self.finalize_quant_prefix_tail(st)
        } else {
            st.tail_idx = 0; st.phase = QuantPrefixPhase::TailDfs;
            self.advance_quant_prefix_tail(st)
        }
    }

    fn advance_quant_prefix_tail(&mut self, st: &mut QuantPrefixState) -> Result<ProbeTask, RegexRuntimeError> {
        loop {
            let next_pair = match st.phase {
                QuantPrefixPhase::TailDfs if st.tail_idx < st.dfs_entries.len() => { let pair = st.dfs_entries[st.tail_idx]; st.tail_idx += 1; Some(pair) }
                QuantPrefixPhase::TailDfs if st.dfs_hit_cut => return self.finalize_quant_prefix_tail(st),
                QuantPrefixPhase::TailDfs => { st.phase = QuantPrefixPhase::TailCand; st.tail_idx = st.candidates.len(); continue; }
                QuantPrefixPhase::TailCand if st.tail_idx > 0 => { st.tail_idx -= 1; Some(st.candidates[st.tail_idx]) }
                QuantPrefixPhase::TailCand => None,
                _ => unreachable!(),
            };
            let Some((mid, mid_score)) = next_pair else { return self.finalize_quant_prefix_tail(st) };
            self.tick()?;
            if mid_score.terminated {
                st.tail_yields += 1; merge_priority_score(&mut st.best, mid, mid_score);
                if mid_score.has_cut() { return self.finalize_quant_prefix_tail(st); }
                continue;
            }
            return Ok(ProbeTask::seq(st.tail_pc, mid, st.depth, mid_score));
        }
    }

    fn finalize_quant_prefix_tail(&self, st: &QuantPrefixState) -> Result<ProbeTask, RegexRuntimeError> {
        Ok(ProbeTask::prefix(st.best.map(|(end, mut s)| { if st.tail_yields > 1 && !s.has_cut() { s.ambiguous = true; } (end, s) })))
    }

    fn handle_quant_prefix_return(&mut self, stack: &mut Vec<ProbeFrame>, st: &mut QuantPrefixState, ret: ProbeRet) -> Result<ProbeTask, RegexRuntimeError> {
        let q = self.module.quants[st.qid as usize];
        match st.phase {
            QuantPrefixPhase::Sep => {
                let ProbeRet::Prefix(opt) = ret else { unreachable!() };
                let from_atomic = core::mem::replace(&mut st.from_atomic, false);
                let Some((after_sep, mut sep_score)) = opt else { return self.finish_quant_prefix_loop(st) };
                reset_quant_lit(q, &mut sep_score, st.base_score.lit_prefix);
                if !from_atomic && sep_score.ambiguous && !sep_score.has_cut() {
                    return self.enter_quant_ambig_fallback(stack, st, q, q.sep_pc.unwrap(), st.cur_pos, st.cur_score);
                }
                if sep_score.terminated {
                    st.hit_barrier = true;
                    let keep_sep = (q.trailing_sep && st.count >= q.min) || st.count < q.min;
                    if keep_sep {
                        self.record_quant_terminated(st, q, after_sep, sep_score)?;
                    } else if !st.has_tail && from_atomic {
                        if let Some((end, mut s)) = st.best { inherit_cut_flags(&mut s, sep_score); st.best = Some((end, s)); }
                    } else if st.has_tail && q.mode == QuantMode::Ratchet {
                        if let Some(&(lp, mut ls)) = st.candidates.last() { inherit_cut_flags(&mut ls, sep_score); merge_barrier_score(&mut st.barrier_best, lp, ls); }
                    } else {
                        let mut term_s = if st.has_tail { LtmScore { ambiguous: false, ..st.cur_score } } else { st.cur_score };
                        inherit_cut_flags(&mut term_s, sep_score);
                        self.record_quant_terminated(st, q, st.cur_pos, term_s)?;
                    }
                    return self.finish_quant_prefix_loop(st);
                }
                if from_atomic { sep_score.ambiguous = false; }
                if q.trailing_sep { st.trailing_cand = Some((after_sep, sep_score)); }
                st.iter_pos = after_sep; st.iter_score = sep_score; st.phase = QuantPrefixPhase::Body;
                Ok(ProbeTask::seq(q.body_pc, st.iter_pos, st.depth, st.iter_score))
            }
            QuantPrefixPhase::Body => {
                let ProbeRet::Prefix(opt) = ret else { unreachable!() };
                let from_atomic = core::mem::replace(&mut st.from_atomic, false);
                let Some((after_body, mut body_score)) = opt else {
                    if st.count >= q.min { if let Some((ap, sc)) = st.trailing_cand { self.record_quant_cand(st, ap, sc)?; } }
                    return self.finish_quant_prefix_loop(st);
                };
                reset_quant_lit(q, &mut body_score, st.base_score.lit_prefix);
                if !from_atomic && body_score.ambiguous && !body_score.has_cut() {
                    return self.enter_quant_ambig_fallback(stack, st, q, q.body_pc, st.iter_pos, st.iter_score);
                }
                let prev_count = st.count;
                st.count = st.count.saturating_add(1);
                if body_score.terminated {
                    st.hit_barrier = true;
                    if st.has_tail && q.mode != QuantMode::Ratchet && !body_score.has_cut() && prev_count >= q.min {
                        if let Some((ap, sc)) = st.trailing_cand { self.charge_vec_push(&st.candidates)?; st.candidates.push((ap, sc)); }
                    }
                    self.record_quant_terminated(st, q, after_body, body_score)?;
                    return self.finish_quant_prefix_loop(st);
                }
                if from_atomic { body_score.ambiguous = false; }
                if !from_atomic && st.has_tail && q.mode != QuantMode::Ratchet && prev_count >= q.min {
                    if let Some((ap, sc)) = st.trailing_cand { self.charge_vec_push(&st.candidates)?; st.candidates.push((ap, sc)); }
                }
                if st.count >= q.min { self.record_quant_cand(st, after_body, body_score)?; }
                if after_body == st.cur_pos {
                    st.cur_score = body_score;
                    if st.count >= q.min { st.broke_on_zero_progress = true; return self.finish_quant_prefix_loop(st); }
                    if q.sep_pc.is_none() || st.probed_sep {
                        st.count = q.min; self.record_quant_cand(st, after_body, body_score)?;
                        st.broke_on_zero_progress = true; return self.finish_quant_prefix_loop(st);
                    }
                } else { st.cur_pos = after_body; st.cur_score = body_score; }
                self.step_quant_prefix_loop(st)
            }
            QuantPrefixPhase::Dfs => {
                let ProbeRet::QuantDfs(entries, hit_cut) = ret else { unreachable!() };
                if st.has_tail { st.dfs_entries = entries; st.dfs_hit_cut = hit_cut; }
                else if self.merge_quant_entries_no_tail(st, entries, None, hit_cut) { st.hit_barrier = true; }
                self.finish_quant_prefix_loop(st)
            }
            QuantPrefixPhase::PostTrailSep => {
                let ProbeRet::Prefix(opt) = ret else { unreachable!() };
                let from_atomic = core::mem::replace(&mut st.from_atomic, false);
                if let Some((after_sep, mut sep_score)) = opt {
                    reset_quant_lit(q, &mut sep_score, st.base_score.lit_prefix);
                    if !from_atomic && sep_score.ambiguous && !sep_score.has_cut() {
                        if q.mode == QuantMode::Ratchet { st.from_atomic = true; self.push_probe_frame(stack, ProbeFrame::AtomicPick)?; }
                        else { st.phase = QuantPrefixPhase::PostTrailSepEnds; }
                        return Ok(ProbeTask::ends(q.sep_pc.unwrap(), st.cur_pos, st.depth, LtmScore { ambiguous: false, ..st.cur_score }, true));
                    }
                    if sep_score.terminated {
                        if st.has_tail { st.hit_barrier = true; }
                        self.record_quant_terminated(st, q, after_sep, sep_score)?;
                    } else if st.has_tail {
                        if from_atomic { sep_score.ambiguous = false; }
                        let dst = if q.mode == QuantMode::Ratchet { &mut st.candidates } else { &mut st.dfs_entries };
                        self.charge_vec_push(dst)?; dst.push((after_sep, sep_score));
                    } else { self.record_quant_cand(st, after_sep, sep_score)?; }
                }
                self.begin_quant_prefix_tail_or_return(st)
            }
            QuantPrefixPhase::PostTrailSepEnds => {
                let ProbeRet::Endpoints(sep_ends) = ret else { unreachable!() };
                if st.has_tail {
                    let mut seen_tsep = BTreeMap::new();
                    for (e_pos, mut e_score) in sep_ends {
                        reset_quant_lit(q, &mut e_score, st.base_score.lit_prefix);
                        e_score.ambiguous = false;
                        let cut = e_score.has_cut();
                        self.push_dfs_entry(&mut st.dfs_entries, &mut seen_tsep, e_pos, e_score)?;
                        if cut { st.dfs_hit_cut = true; break; }
                    }
                } else { self.merge_quant_entries_no_tail(st, sep_ends, Some(q), false); }
                self.begin_quant_prefix_tail_or_return(st)
            }
            QuantPrefixPhase::TailDfs | QuantPrefixPhase::TailCand => {
                let ProbeRet::Prefix(opt) = ret else { unreachable!() };
                if let Some((p, s)) = opt {
                    st.tail_yields += 1;
                    if q.mode == QuantMode::Ratchet { merge_barrier_score(&mut st.best, p, s); return self.finalize_quant_prefix_tail(st); }
                    merge_priority_score(&mut st.best, p, s);
                    if s.has_cut() { return self.finalize_quant_prefix_tail(st); }
                } else if q.mode == QuantMode::Ratchet { return self.finalize_quant_prefix_tail(st); }
                self.advance_quant_prefix_tail(st)
            }
        }
    }

    fn step_quant_ratchet_ends(&mut self, stack: &mut Vec<ProbeFrame>, st: &mut QuantRatchetEndsState) -> Result<ProbeTask, RegexRuntimeError> {
        let q = self.module.quants[st.qid as usize];
        if q.max.is_none_or(|m| st.count < m) {
            self.tick()?;
            st.trailing_cand = None; st.probed_sep = false;
            let pc = match (st.count > 0, q.sep_pc) {
                (true, Some(sep_pc)) => { st.probed_sep = true; st.phase = QuantRatchetEndsPhase::Sep; sep_pc }
                _ => { st.phase = QuantRatchetEndsPhase::Body; q.body_pc }
            };
            self.push_probe_frame(stack, ProbeFrame::AtomicPick)?;
            return Ok(ProbeTask::ends(pc, st.cur_pos, st.depth, LtmScore { ambiguous: false, ..st.cur_score }, true));
        }
        self.finish_quant_ratchet_ends(stack, st)
    }

    fn finish_quant_ratchet_ends(&mut self, stack: &mut Vec<ProbeFrame>, st: &mut QuantRatchetEndsState) -> Result<ProbeTask, RegexRuntimeError> {
        let q = self.module.quants[st.qid as usize];
        if let Some((end, s)) = st.terminated_endpoint { return self.single_end(end, s); }
        if st.count < q.min { return Ok(ProbeTask::end_list(Vec::new())); }
        if q.trailing_sep && st.count > 0 && !st.used_trailing_cand && !st.sep_failed {
            if let Some(sep_pc) = q.sep_pc {
                st.phase = QuantRatchetEndsPhase::PostTrailSep;
                self.push_probe_frame(stack, ProbeFrame::AtomicPick)?;
                return Ok(ProbeTask::ends(sep_pc, st.cur_pos, st.depth, LtmScore { ambiguous: false, ..st.cur_score }, true));
            }
        }
        self.single_end(st.cur_pos, st.cur_score)
    }

    fn handle_quant_ratchet_ends_return(&mut self, stack: &mut Vec<ProbeFrame>, st: &mut QuantRatchetEndsState, opt: Option<(usize, LtmScore)>) -> Result<ProbeTask, RegexRuntimeError> {
        let q = self.module.quants[st.qid as usize];
        match st.phase {
            QuantRatchetEndsPhase::Sep => {
                let Some((after_sep, mut s_score)) = opt else { st.sep_failed = true; return self.finish_quant_ratchet_ends(stack, st); };
                reset_quant_lit(q, &mut s_score, st.base_lit_prefix);
                if s_score.terminated {
                    st.terminated_endpoint = Some(if (q.trailing_sep && st.count >= q.min) || st.count < q.min { (after_sep, s_score) } else {
                        let mut term_cur = st.cur_score; inherit_cut_flags(&mut term_cur, s_score); (st.cur_pos, term_cur)
                    });
                    return self.finish_quant_ratchet_ends(stack, st);
                }
                s_score.ambiguous = false;
                if q.trailing_sep { st.trailing_cand = Some((after_sep, s_score)); }
                st.phase = QuantRatchetEndsPhase::Body;
                self.push_probe_frame(stack, ProbeFrame::AtomicPick)?;
                Ok(ProbeTask::ends(q.body_pc, after_sep, st.depth, LtmScore { ambiguous: false, ..s_score }, true))
            }
            QuantRatchetEndsPhase::Body => {
                let Some((after_body, mut b_score)) = opt else {
                    if st.count >= q.min {
                        if let Some((ap, sc)) = st.trailing_cand { st.cur_pos = ap; st.cur_score = sc; st.used_trailing_cand = true; }
                    }
                    return self.finish_quant_ratchet_ends(stack, st);
                };
                reset_quant_lit(q, &mut b_score, st.base_lit_prefix);
                st.count = st.count.saturating_add(1);
                if b_score.terminated { st.terminated_endpoint = Some((after_body, b_score)); return self.finish_quant_ratchet_ends(stack, st); }
                b_score.ambiguous = false;
                let progressed = after_body > st.cur_pos;
                st.cur_pos = after_body; st.cur_score = b_score;
                if !progressed {
                    if st.count >= q.min { return self.finish_quant_ratchet_ends(stack, st); }
                    if q.sep_pc.is_none() || st.probed_sep { st.count = q.min; return self.finish_quant_ratchet_ends(stack, st); }
                }
                self.step_quant_ratchet_ends(stack, st)
            }
            QuantRatchetEndsPhase::PostTrailSep => {
                if let Some((after_sep, mut s_score)) = opt {
                    reset_quant_lit(q, &mut s_score, st.base_lit_prefix);
                    s_score.ambiguous = false; st.cur_pos = after_sep; st.cur_score = s_score;
                }
                self.single_end(st.cur_pos, st.cur_score)
            }
        }
    }

    fn handle_quant_greedy_ends_return(&mut self, st: &mut QuantGreedyEndsState, ret: ProbeRet, pool_ends: &mut Vec<Vec<(usize, LtmScore)>>) -> Result<ProbeTask, RegexRuntimeError> {
        let q = self.module.quants[st.qid as usize];
        let (dfs_entries, term_entry, mut stopped_by_cut) = match st.phase {
            QuantGreedyEndsPhase::Body => {
                let ProbeRet::Prefix(opt) = ret else { unreachable!() };
                if let Some((after_body, mut b_score)) = opt {
                    reset_quant_lit(q, &mut b_score, st.base_lit_prefix);
                    if b_score.ambiguous && !b_score.has_cut() {
                        if st.count >= q.min && st.fast_cands.last().is_some_and(|&(p, _)| p == st.cur_pos) { st.fast_cands.pop(); }
                        st.phase = QuantGreedyEndsPhase::Dfs;
                        return Ok(ProbeTask::QuantDfsStart {
                            qid: st.qid, base_lit_prefix: st.base_lit_prefix,
                            at: ProbePos { pos: st.cur_pos, depth: st.depth, score: st.cur_score }, start_count: st.count,
                        });
                    }
                    st.count = st.count.saturating_add(1);
                    if b_score.terminated { st.term_entry = Some((after_body, b_score)); } else {
                        b_score.ambiguous = false;
                        if st.count >= q.min || after_body == st.cur_pos { self.charge_vec_push(&st.fast_cands)?; st.fast_cands.push((after_body, b_score)); }
                        if after_body != st.cur_pos {
                            st.cur_pos = after_body; st.cur_score = b_score;
                            if q.max.is_none_or(|m| st.count < m) { self.tick()?; return Ok(ProbeTask::seq(q.body_pc, st.cur_pos, st.depth, st.cur_score)); }
                        }
                    }
                }
                (Vec::new(), st.term_entry, false)
            }
            QuantGreedyEndsPhase::Dfs => { let ProbeRet::QuantDfs(entries, hit_cut) = ret else { unreachable!() }; (entries, None, hit_cut) }
        };
        let mut out = pool_ends.pop().unwrap_or_default();
        out.clear();
        for (e, s) in term_entry.into_iter().chain(dfs_entries) {
            let cut = s.has_cut();
            self.push_decl_endpoint(&mut out, e, s)?;
            if cut { stopped_by_cut = true; break; }
        }
        if !stopped_by_cut { for &(e, s) in st.fast_cands.iter().rev() { self.push_decl_endpoint(&mut out, e, s)?; } }
        Ok(ProbeTask::end_list(out))
    }
}
