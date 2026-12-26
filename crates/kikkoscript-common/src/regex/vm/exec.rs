use alloc::{
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    sync::Arc,
    vec,
    vec::Vec,
};
use core::fmt;

use super::{
    atoms::{
        check_anchor, collect_repeat_atom_offsets, describe_op_expected,
        eq_param_strings_budgeted, first_set_may_match_at, match_ascii_byte_budgeted,
        match_builtin, match_char_set, match_composite_class, match_default_ws,
        match_literal_budgeted, match_logical_newline, match_neg_builtin, match_not_newline,
        next_unit_end_budgeted, resync_grapheme_start_budgeted, scan_repeat_atom, AtomCtx,
        RepeatScanResult,
    },
    ir::{
        cap_name_id, is_implicit_builtin_cap, BytecodeModule, GoalDescSpec, GoalFail, GoalSeqItem,
        LtmScore, MatchSignal, Op, Pc, PosEntry, QuantSpec, RepeatAtom, VmRuleArg,
        CALL_FLAG_NEGATED, CALL_FLAG_SILENT, CALL_FLAG_ZERO_WIDTH,
    },
    ltm::LtmScratch,
    ltm_dfa::{
        run_ltm_dfa, run_ltm_dfa_winner, BranchMeta, DfaExec, DfaInput, DfaScratch, DfaWinner,
        DirectProtoExec,
    },
};
use crate::{
    regex::{
        ast::{sanitize_display_snippet, QuantMode, RegexFlags},
        types::{
            format_found_at, line_col_at, DfaFallbackReason, DfaSiteInspectKind, DfaTelemetry,
            FlatCap, FlatCst, FlatCstNode, GrammarOptions, HighlightSpan, ParseError,
            ParseErrorKind, RegexRuntimeError, RuleId, SliceContext, TraceEvent, TraceEventKind,
            DEFAULT_MAX_RULE_DEPTH, FLAT_ALIAS_NONE,
        },
    },
    unicode::{
        grapheme::{is_flat_ascii, is_guaranteed_grapheme_break, next_grapheme_end_budgeted},
        norm::bytes_eq_budgeted,
    },
};

pub(super) const CALL_FLAG_WS_WRAPPER: u8 = 1 << 3;
/// Hard native Rust recursion cap across sub-VM re-entries (`match_lookbehind`,
/// `run_subrule_from_ltm`, and LTM `Op::Lookahead`) independent of host `max_depth`.
pub(super) const MAX_SUB_VM_DEPTH: usize = 128;
const OVERRIDE_NONE: usize = usize::MAX;
const DIAG_NONE: u32 = u32::MAX;

#[inline]
pub(super) fn check_u32_idx(len: usize) -> Result<u32, RegexRuntimeError> {
    if len >= u32::MAX as usize {
        return Err(RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize));
    }
    Ok(len as u32)
}

#[inline]
fn shrink_vec_if_over<T>(v: &mut Vec<T>, max_bytes: usize) {
    let elem = core::mem::size_of::<T>();
    if elem > 0 && v.capacity().saturating_mul(elem) > max_bytes {
        v.shrink_to(max_bytes / elem);
    }
}

#[inline]
pub(super) fn vec_push_delta_bytes<T>(v: &Vec<T>) -> usize {
    let cap = v.capacity();
    if v.len() >= cap {
        let new_cap = if cap == 0 { 4 } else { cap.saturating_mul(2) };
        new_cap.saturating_sub(cap).saturating_mul(core::mem::size_of::<T>())
    } else {
        0
    }
}

#[inline]
fn vec_extend_delta_bytes<T>(v: &Vec<T>, add: usize) -> usize {
    if add == 0 {
        return 0;
    }
    let needed = v.len().saturating_add(add);
    let cap = v.capacity();
    if needed <= cap {
        0
    } else {
        let new_cap = cap.saturating_mul(2).max(needed).max(4);
        new_cap.saturating_sub(cap).saturating_mul(core::mem::size_of::<T>())
    }
}

#[inline]
fn push_billed<T>(v: &mut Vec<T>, val: T, alloc_used: &mut usize, alloc_budget: usize, check_u32: bool) -> Result<u32, RegexRuntimeError> {
    let idx = if check_u32 { check_u32_idx(v.len())? } else { 0 };
    let b = vec_push_delta_bytes(v);
    if b > 0 {
        let next = alloc_used.saturating_add(b);
        if next > alloc_budget { return Err(RegexRuntimeError::OutputLimitExceeded(alloc_budget)); }
        *alloc_used = next;
    }
    v.push(val);
    Ok(idx)
}

#[inline]
fn next_sep_or_body<P>(has_prev: bool, q: QuantSpec, sep_p: P, body_p: P) -> (P, Pc) {
    match (has_prev, q.sep_pc) {
        (true, Some(sep_pc)) => (sep_p, sep_pc),
        _ => (body_p, q.body_pc),
    }
}

#[inline]
fn can_fast_forward_zero_progress(
    q: QuantSpec, progressed: bool, count: usize, cur_mark: Mark,
    iter_mark: Mark, trace: bool, no_commit: bool,
) -> bool {
    !progressed && count < q.min && cur_mark == iter_mark
        && (q.sep_pc.is_none() || count > 1) && !trace
        && q.max.is_none_or(|m| q.min <= m) && no_commit
}

/// Fast-skips a contiguous ASCII byte run matched by `skip_mask`, debiting 1 step per 64 bytes.
#[inline(always)]
fn skip_ascii_mask_run(
    bytes: &[u8], match_end: usize, skip_mask: u128, pos: &mut usize, count: &mut usize, step_budget: &mut usize,
) -> Result<(), RegexRuntimeError> {
    if skip_mask == 0 || *pos >= match_end { return Ok(()); }
    let (start_run, mut cur) = (*pos, *pos);
    let skip_limit = match_end.min(start_run.saturating_add(step_budget.saturating_mul(64)));
    while cur < skip_limit {
        let b = bytes[cur];
        if b >= 128 || (skip_mask & (1u128 << b)) == 0 { break; }
        cur += 1;
    }
    let skipped_n = cur - start_run;
    if skipped_n > 0 {
        *step_budget = step_budget.saturating_sub((skipped_n + 63) >> 6);
        *count = count.saturating_add(skipped_n);
    }
    *pos = cur;
    if cur == skip_limit && skip_limit < match_end {
        let b = bytes[cur];
        if b < 128 && (skip_mask & (1u128 << b)) != 0 { *step_budget = 0; return Err(RegexRuntimeError::StepBudgetExceeded); }
    }
    Ok(())
}

#[derive(Clone, Copy)]
pub(super) struct VmMode { pub(super) trace: bool, pub(super) flat: bool, pub(super) diag: bool }
impl VmMode {
    pub(super) const PLAIN: Self = Self { trace: false, flat: false, diag: false };
    pub(super) const FLAT: Self = Self { trace: false, flat: true, diag: false };
    #[inline] pub(super) const fn parse(trace: bool) -> Self { Self { trace, flat: false, diag: true } }
}

#[derive(Clone, Copy)]
pub(super) struct VmLimits { pub(super) step_budget: usize, pub(super) max_depth: usize, pub(super) alloc_budget: usize }
impl VmLimits {
    #[inline] pub(super) fn from_options(step_budget: usize, o: GrammarOptions) -> Self { Self { step_budget, max_depth: o.max_depth.max(1), alloc_budget: o.max_alloc_bytes } }
    #[inline] pub(super) const fn standalone(step_budget: usize, alloc_budget: usize) -> Self { Self { step_budget, max_depth: DEFAULT_MAX_RULE_DEPTH, alloc_budget } }
}

#[derive(Clone, Copy)] pub(super) enum CallArgs<'a> { Explicit(&'a [VmRuleArg]), Forward }
#[derive(Clone, Copy)] enum ProbeTarget { Alt(u32), Proto(Pc) }
#[derive(Clone, Copy)] enum ProbeFilter { All, Mask(u64), ScanVec }
#[derive(Clone, Copy)] struct LazyDfaTarget { table_id: u32, dfa_id: u32, stop_b: u8 }

/// O(1) Copy backtrack checkpoint into `Vm`'s flat trails (40 bytes on 64-bit).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Mark {
    cap_len: u32, pos_len: u32, next_pos_scope: u32, child_len: u32,
    alias_undo_len: u32, span_or_cst_len: u32, cap_start_override: usize, cap_end_override: usize,
}

impl Mark {
    #[inline] fn cap_start(self) -> Option<usize> { (self.cap_start_override != OVERRIDE_NONE).then_some(self.cap_start_override) }
    #[inline] fn cap_end(self) -> Option<usize> { (self.cap_end_override != OVERRIDE_NONE).then_some(self.cap_end_override) }
}

#[derive(Debug, Clone, Copy)] struct PosOpenEntry { start_pos: usize, parent_scope: u32, child_scope: u32 }
#[derive(Debug, Clone, Copy)] struct NamedOpenEntry { name_id: u32, start_pos: usize, begin_child_len: usize }
#[derive(Debug, Clone, Copy)] struct NamedCapUndoEndState { entry: NamedOpenEntry, cap_mark: Mark, alias_undo_len: usize }
#[derive(Debug, Clone, Copy)] struct OpenStackHeights { sub_open: u32, alt_open: u32, pos_open: u32, named_open: u32, flags_open: u32 }
type SharedExpected = Arc<Vec<String>>;
type OptExpected = Option<SharedExpected>;
type CommittedFail = Arc<(usize, u32, OptExpected)>;
type SharedGoalFail = Arc<GoalFail>;

#[inline]
fn opt_expected_ptr_eq(a: &OptExpected, b: &OptExpected) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => Arc::ptr_eq(x, y),
        (None, None) => true,
        _ => false,
    }
}

#[derive(Debug, Clone, Default)] struct SavedDiag { committed_fail: Option<CommittedFail>, goal_fail: Option<SharedGoalFail> }
#[derive(Debug, Clone)] struct SavedFullDiag { furthest_pos: usize, furthest_rule: u32, furthest_expected: OptExpected, committed_fail: Option<CommittedFail>, goal_fail: Option<SharedGoalFail> }
#[derive(Debug, Clone)] struct CommitSavedDiag { furthest_pos: usize, furthest_rule: u32, furthest_expected: OptExpected }

#[derive(Debug, Clone)]
struct RuleCallDiag {
    outer_furthest_pos: usize, outer_furthest_rule: u32, outer_furthest_expected: OptExpected,
    saved_committed: Option<Option<CommittedFail>>, saved_goal: Option<Option<SharedGoalFail>>, prev_goal_seq: u64,
}

#[derive(Debug, Clone, Copy)] enum CallReturnTarget { Pc(Pc), GoalAfterOpenWs(u32), GoalBeforeCloseWs(u32) }

#[derive(Debug, Clone, Copy)]
struct RuleCallFrame {
    rid: RuleId, call_flags: u8, prev_flags: RegexFlags, prev_record_pos: bool,
    prev_record_named: bool, prev_rule_id: RuleId, prev_pos_base: u32, prev_cap_base: u32,
    prev_pos_scope: u32, diag_idx: u32,
    start_pos: usize, return_target: CallReturnTarget, sub_mark: Mark, heights: OpenStackHeights,
}

#[derive(Debug, Clone, Copy)]
enum AltSource {
    Ordered { table_id: u32 },
    OrderedMasked { table_id: u32, rem_mask: u64 },
    Longest { table_id: u32, ranked_start: u32, ranked_len: u32 },
    Proto { after_cand_pc: Pc, ranked_start: u32, ranked_len: u32 },
}

#[derive(Debug, Clone, Copy)]
struct AltFrame {
    source: AltSource, join: Pc, next_idx: u32, diag_idx: u32,
    start_pos: usize, mark: Mark, body_matched: bool, k_cut_alt: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)] enum QuantRatchetPhase { Sep, Body, TrailingSep }
#[derive(Debug, Clone, Copy)] struct QuantRatchetFrame { qid: u32, count: usize, cur_pos: usize, start_mark: Mark, iter_mark: Mark, phase: QuantRatchetPhase, heights: OpenStackHeights, entry_commit_guards: u32 }
#[derive(Debug, Clone, Copy, PartialEq, Eq)] enum QuantSimpleLazyPhase { TryK, Sep, Body }
#[derive(Debug, Clone)] struct QuantSimpleLazyState { qid: u32, count: usize, cur_pos: usize, start_mark: Mark, iter_mark: Mark, finish_mark: Mark, zero_progress_final: bool, phase: QuantSimpleLazyPhase, heights: OpenStackHeights, entry_commit_guards: u32 }
#[derive(Debug, Clone, Copy, PartialEq, Eq)] enum QuantSimpleGreedyPhase { CollectSep, CollectBody, BacktrackK }
#[derive(Debug, Clone)] struct QuantGreedyState { qid: u32, count: usize, cur_pos: usize, iter_mark: Mark, phase: QuantSimpleGreedyPhase, heights: OpenStackHeights, checkpoints: Vec<(usize, Mark)>, try_idx: usize, entry_commit_guards: u32 }
#[derive(Debug, Clone, Copy, PartialEq, Eq)] enum QuantCompPhase { Sep, Body }
#[derive(Debug, Clone)] struct QuantCompState { qid: u32, count: usize, start_pos: usize, mark: Mark, body_succeeded: bool, k_cut_alt: bool, direct_k: bool, phase: QuantCompPhase, entry_commit_guards: u32 }
#[derive(Debug, Clone)] struct GoalOpenState { meta_id: u32, open_pos: usize, start_mark: Mark, saved_goal: Option<Option<SharedGoalFail>> }
#[derive(Debug, Clone)] struct GoalInnerState { open_fidx: usize, meta_id: u32, open_pos: usize, inner_mark: Mark, goal_ever_matched: bool, deepest_goal_miss: Option<usize>, goal_desc: String, open_desc: String, in_inner: bool }
#[derive(Debug, Clone)] struct ConjPureCheckState { driver_fidx: usize, table_id: u32, idx: u32, start_pos: usize, target_end: usize, mark: Mark, heights: OpenStackHeights }
#[derive(Debug, Clone)] struct ConjExactState { driver_fidx: usize, table_id: u32, idx: u32, start_pos: usize, target_end: usize, mark: Mark, hit_target: bool, downstream_override: Option<MatchSignal>, orig_suppress: usize }
#[derive(Debug, Clone)] struct ConjDriverZeroState { table_id: u32, start_pos: usize, mark: Mark, orig_suppress: usize, own_ratchet_abort: bool, downstream_override: Option<MatchSignal>, diag: Option<SavedDiag> }
#[derive(Debug, Clone, Default)]
struct TrailBackup {
    caps: Vec<(u32, usize, usize)>,
    pos: Vec<PosEntry>,
    child_stage: Vec<u32>,
    cst_nodes: Vec<FlatCstNode>,
    cst_child_refs: Vec<u32>,
    cst_caps: Vec<FlatCap>,
    alias_undo: Vec<u32>,
    spans: Vec<HighlightSpan>,
    cs: Option<usize>,
    ce: Option<usize>,
}
#[derive(Debug, Clone)] struct ConjNonZeroState { table_id: u32, driver_idx: u32, start_pos: usize, mark: Mark, orig_suppress: usize, orig_trace: bool, seen_ends: BTreeSet<usize>, exact_override: Option<MatchSignal>, own_ratchet_abort: bool, diag: Option<SavedDiag>, pre_driver_furthest: Option<(usize, u32, OptExpected)>, saved: Option<Box<TrailBackup>>, replaying_trace: bool, post_replay: Option<(MatchSignal, SavedFullDiag, u64)> }
#[derive(Debug, Clone)] struct LookaheadState { positive: bool, start_pos: usize, join_pc: Pc, mark: Mark, saved_match_end: usize, heights: OpenStackHeights, diag: Option<SavedDiag> }

#[derive(Debug, Clone)]
enum Frame {
    SubVmBarrier { target_end: Option<usize>, heights: OpenStackHeights },
    PosCapUndoBegin { mark: Mark },
    PosCapUndoEnd { entry: PosOpenEntry, cap_mark: Mark },
    NamedCapUndoBegin { mark: Mark },
    NamedCapUndoEnd(Box<NamedCapUndoEndState>),
    FlagsUndoBegin,
    FlagsUndoEnd { prev_flags: RegexFlags, new_flags: RegexFlags },
    CommitGuard { is_rule_cut: bool, cut_pos: usize, saved_diag: Option<Box<CommitSavedDiag>> },
    Alt { idx: u32 },
    AltInK { alt_frame_idx: usize },
    QuantAtomGreedy { qid: u32, cur_count: u32, cur_pos: usize, mark: Mark },
    QuantRatchet { idx: u32 },
    QuantSimpleLazy(Box<QuantSimpleLazyState>),
    QuantSimpleGreedy(Box<QuantGreedyState>),
    QuantCompGreedy(Box<QuantCompState>),
    QuantCompLazyTryK(Box<QuantCompState>),
    QuantCompLazyStep(Box<QuantCompState>),
    QuantCompSepInBody { frame_idx: usize },
    QuantCompInK { frame_idx: usize },
    QuantFinishSep { join_pc: Pc, fallback_pos: usize, mark: Mark },
    QuantFinishSepInK { frame_idx: usize },
    GoalOpen(Box<GoalOpenState>),
    GoalInInner(Box<GoalInnerState>),
    GoalTryClose { inner_fidx: usize, meta_id: u32, before_goal: usize, matched_this_goal: bool, in_goal: bool },
    GoalInK { close_fidx: usize },
    ConjPureCheck(Box<ConjPureCheckState>),
    ConjExact(Box<ConjExactState>),
    ConjExactInNext { fidx: usize },
    ConjInK { driver_fidx: usize },
    ConjDriverZero(Box<ConjDriverZeroState>),
    ConjDriverZeroInExact { driver_fidx: usize },
    ConjDriverNonZero(Box<ConjNonZeroState>),
    ConjDriverNonZeroInExact { driver_fidx: usize },
    Lookahead { idx: u32 },
    RuleCall { call_idx: u32 },
}

const _: () = assert!(core::mem::size_of::<Frame>() <= 64);

#[cfg(test)]
pub(super) const FRAME_SIZE: usize = core::mem::size_of::<Frame>();

/// Reusable backing buffers carried across lines/scans to eliminate per-line `Vec` churn.
/// `Send + Sync`; `Clone` resets to empty buffers so cloning a highlighter allocates nothing.
#[derive(Default)]
pub(in crate::regex) struct VmScratch {
    frames: Vec<Frame>, call_stack: Vec<RuleCallFrame>, call_diag_stack: Vec<RuleCallDiag>,
    alt_stack: Vec<AltFrame>, alt_diag_stack: Vec<SavedDiag>, ranked_buf: Vec<u32>,
    scored_buf: Vec<(usize, usize, u32)>, quant_ratchet_stack: Vec<QuantRatchetFrame>,
    lookahead_stack: Vec<LookaheadState>,
    sub_open: Vec<usize>, alt_open: Vec<usize>, pos_open: Vec<PosOpenEntry>,
    named_open: Vec<NamedOpenEntry>, flags_open: Vec<(RegexFlags, RegexFlags)>,
    pub(super) cap_trail: Vec<(u32, usize, usize)>, pub(super) pos_trail: Vec<PosEntry>,
    pub(super) child_stage: Vec<u32>, pub(super) cst_nodes: Vec<FlatCstNode>,
    pub(super) cst_child_refs: Vec<u32>, pub(super) cst_caps: Vec<FlatCap>, alias_undo: Vec<u32>,
    pub(super) span_trail: Vec<HighlightSpan>, pub(super) param_stack: Vec<Option<Arc<[String]>>>,
    pub(super) ltm_scratch: LtmScratch, pub(super) dfa_scratch: Option<Box<DfaScratch>>,
    #[allow(clippy::vec_box)] quant_greedy_pool: Vec<Box<QuantGreedyState>>,
    #[allow(clippy::vec_box)] quant_lazy_pool: Vec<Box<QuantSimpleLazyState>>,
    #[allow(clippy::vec_box)] quant_comp_pool: Vec<Box<QuantCompState>>,
}

impl Clone for VmScratch { fn clone(&self) -> Self { VmScratch::default() } }
impl fmt::Debug for VmScratch { fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str("VmScratch { .. }") } }

impl VmScratch {
    fn clear_attempt(&mut self, clear_spans: bool, clear_params: bool) {
        self.frames.clear(); self.call_stack.clear(); self.call_diag_stack.clear();
        self.alt_stack.clear(); self.alt_diag_stack.clear(); self.ranked_buf.clear();
        self.scored_buf.clear(); self.quant_ratchet_stack.clear(); self.lookahead_stack.clear();
        self.sub_open.clear(); self.alt_open.clear(); self.pos_open.clear(); self.named_open.clear();
        self.flags_open.clear(); self.cap_trail.clear(); self.pos_trail.clear();
        self.child_stage.clear(); self.cst_nodes.clear(); self.cst_child_refs.clear(); self.cst_caps.clear();
        self.alias_undo.clear();
        if let Some(ds) = self.dfa_scratch.as_mut() { ds.clear_attempt(); }
        if clear_spans { self.span_trail.clear(); }
        if clear_params { self.param_stack.clear(); }
    }

    pub(in crate::regex) fn retained_capacity_bytes(&self) -> usize {
        let mut total = 0usize;
        total = total.saturating_add(self.frames.capacity().saturating_mul(core::mem::size_of::<Frame>()));
        total = total.saturating_add(self.call_stack.capacity().saturating_mul(core::mem::size_of::<RuleCallFrame>()));
        total = total.saturating_add(self.call_diag_stack.capacity().saturating_mul(core::mem::size_of::<RuleCallDiag>()));
        total = total.saturating_add(self.alt_stack.capacity().saturating_mul(core::mem::size_of::<AltFrame>()));
        total = total.saturating_add(self.alt_diag_stack.capacity().saturating_mul(core::mem::size_of::<SavedDiag>()));
        total = total.saturating_add(self.ranked_buf.capacity().saturating_mul(core::mem::size_of::<u32>()));
        total = total.saturating_add(self.scored_buf.capacity().saturating_mul(core::mem::size_of::<(usize, usize, u32)>()));
        total = total.saturating_add(self.quant_ratchet_stack.capacity().saturating_mul(core::mem::size_of::<QuantRatchetFrame>()));
        total = total.saturating_add(self.lookahead_stack.capacity().saturating_mul(core::mem::size_of::<LookaheadState>()));
        total = total.saturating_add(self.sub_open.capacity().saturating_mul(core::mem::size_of::<usize>()));
        total = total.saturating_add(self.alt_open.capacity().saturating_mul(core::mem::size_of::<usize>()));
        total = total.saturating_add(self.pos_open.capacity().saturating_mul(core::mem::size_of::<PosOpenEntry>()));
        total = total.saturating_add(self.named_open.capacity().saturating_mul(core::mem::size_of::<NamedOpenEntry>()));
        total = total.saturating_add(self.flags_open.capacity().saturating_mul(core::mem::size_of::<(RegexFlags, RegexFlags)>()));
        total = total.saturating_add(self.cap_trail.capacity().saturating_mul(core::mem::size_of::<(u32, usize, usize)>()));
        total = total.saturating_add(self.pos_trail.capacity().saturating_mul(core::mem::size_of::<PosEntry>()));
        total = total.saturating_add(self.child_stage.capacity().saturating_mul(core::mem::size_of::<u32>()));
        total = total.saturating_add(self.cst_nodes.capacity().saturating_mul(core::mem::size_of::<FlatCstNode>()));
        total = total.saturating_add(self.cst_child_refs.capacity().saturating_mul(core::mem::size_of::<u32>()));
        total = total.saturating_add(self.cst_caps.capacity().saturating_mul(core::mem::size_of::<FlatCap>()));
        total = total.saturating_add(self.alias_undo.capacity().saturating_mul(core::mem::size_of::<u32>()));
        total = total.saturating_add(self.span_trail.capacity().saturating_mul(core::mem::size_of::<HighlightSpan>()));
        total = total.saturating_add(self.param_stack.capacity().saturating_mul(core::mem::size_of::<Option<Arc<[String]>>>()));
        let cp_elem = core::mem::size_of::<(usize, Mark)>();
        for st in &self.quant_greedy_pool {
            total = total
                .saturating_add(core::mem::size_of::<QuantGreedyState>())
                .saturating_add(st.checkpoints.capacity().saturating_mul(cp_elem));
        }
        total = total
            .saturating_add(
                self.quant_lazy_pool
                    .len()
                    .saturating_mul(core::mem::size_of::<QuantSimpleLazyState>()),
            )
            .saturating_add(
                self.quant_comp_pool
                    .len()
                    .saturating_mul(core::mem::size_of::<QuantCompState>()),
            );
        total
            .saturating_add(self.ltm_scratch.retained_capacity_bytes())
            .saturating_add(
                self.dfa_scratch.as_deref().map_or(0, |ds| {
                    core::mem::size_of::<DfaScratch>().saturating_add(ds.retained_capacity_bytes())
                }),
            )
    }

    #[cfg(test)]
    pub(in crate::regex) fn hot_buffer_identity(&self) -> (usize, usize, usize, usize) {
        (
            self.frames.as_ptr() as usize,
            self.frames.capacity(),
            self.sub_open.as_ptr() as usize,
            self.sub_open.capacity(),
        )
    }

    #[cfg(test)]
    pub(in crate::regex) fn span_trail_identity(&self) -> (usize, usize) {
        (self.span_trail.as_ptr() as usize, self.span_trail.capacity())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)] pub(super) enum AtomicLitKind { ZeroWidth, Literal, NonLiteral }
#[derive(Debug, Clone, Copy, PartialEq, Eq)] pub(super) enum AtomicOutcome { Matched { end: usize, lit_kind: AtomicLitKind }, UnsetBackref, Fail }
enum StepControl { Next(Pc, usize), Unwind(MatchSignal) }
enum SurvivorFilter { None, Single(usize), Mask(u64), ScanVec, All }

#[inline]
pub(super) fn is_rule_transparent(mask: Option<&[u64]>, rule_id: RuleId) -> bool {
    let Some(words) = mask else { return false };
    let idx = rule_id.0 as usize;
    words.get(idx >> 6).is_some_and(|&w| ((w >> (idx & 63)) & 1) != 0)
}

/// Non-recursive explicit heap-stack bytecode VM executing [`BytecodeModule`].
pub(super) struct Vm<'a> {
    pub(super) module: &'a BytecodeModule, pub(super) input: &'a str, pub(super) match_end: usize,
    pub(super) flags: RegexFlags, pub(super) step_budget: usize, pub(super) initial_step_budget: usize,
    pub(super) max_depth: usize,
    pub(super) rule_depth: usize, pub(super) alloc_budget: usize, pub(super) alloc_used: usize,
    pub(super) slice_ctx: SliceContext, pub(super) max_lookbehind_bytes: Option<usize>,
    pub(super) current_rule_id: RuleId, pub(super) pos_base: usize, pub(super) cap_base: usize,
    active_pos_scope: u32, next_pos_scope: u32, record_pos_in_flat: bool, record_named_in_flat: bool,
    cap_start_override: Option<usize>, cap_end_override: Option<usize>,
    pub(super) trace: Vec<TraceEvent>, pub(super) telemetry: Option<Box<DfaTelemetry>>,
    pub(super) furthest_pos: usize,
    furthest_rule: u32, furthest_expected: OptExpected,
    pub(super) committed_fail: Option<CommittedFail>, pub(super) goal_fail: Option<SharedGoalFail>,
    goal_fail_seq: u64, commit_guard_count: u32, pub(super) suppress_failures: usize, pub(super) trace_enabled: bool,
    pub(super) diag_enabled: bool, flat_spans: bool, pub(super) record_spans: bool,
    pub(super) highlight_id_map: Option<&'a [Option<RuleId>]>,
    pub(super) transparent_mask: Option<&'a [u64]>,
    pub(super) sub_vm_depth: usize, pub(super) s: VmScratch,
}

impl<'a> Vm<'a> {
    pub(super) fn new(
        module: &'a BytecodeModule, input: &'a str, start_rule: RuleId, limits: VmLimits, mode: VmMode,
    ) -> Self {
        Self::with_scratch(module, input, start_rule, limits, mode, VmScratch::default())
    }

    pub(super) fn with_scratch(
        module: &'a BytecodeModule, input: &'a str, start_rule: RuleId, limits: VmLimits, mode: VmMode, mut s: VmScratch,
    ) -> Self {
        debug_assert!(!mode.trace || mode.diag);
        s.clear_attempt(true, true);
        let rm = module.rule(start_rule);
        Vm {
            module, input, match_end: input.len(), flags: rm.flags, step_budget: limits.step_budget,
            initial_step_budget: limits.step_budget,
            max_depth: limits.max_depth, rule_depth: 0, alloc_budget: limits.alloc_budget, alloc_used: 0,
            slice_ctx: SliceContext::full_document(), max_lookbehind_bytes: None, current_rule_id: start_rule,
            pos_base: 0, cap_base: 0, active_pos_scope: 0, next_pos_scope: 1,
            record_pos_in_flat: rm.has_backrefs, record_named_in_flat: rm.has_named_backrefs,
            cap_start_override: None, cap_end_override: None, trace: Vec::new(), telemetry: None,
            furthest_pos: 0, furthest_rule: rm.name_id, furthest_expected: None,
            committed_fail: None, goal_fail: None, goal_fail_seq: 0, commit_guard_count: 0, suppress_failures: 0,
            trace_enabled: mode.trace, diag_enabled: mode.diag, flat_spans: mode.flat, record_spans: true,
            highlight_id_map: None, transparent_mask: None, sub_vm_depth: 0, s,
        }
    }

    #[inline(always)]
    pub(super) fn steps_used(&self) -> usize {
        self.initial_step_budget.saturating_sub(self.step_budget)
    }

    #[cold]
    #[inline(never)]
    fn record_telemetry_fallback(
        &mut self,
        site_kind: DfaSiteInspectKind,
        offset: usize,
        reason: DfaFallbackReason,
    ) {
        if let Some(t) = self.telemetry.as_deref_mut() {
            let rule_name = self.module.str_at(self.module.rule(self.current_rule_id).name_id);
            t.record_fallback(rule_name, site_kind, offset, reason);
        }
    }

    #[inline(always)]
    pub(super) fn atom_ctx(&self) -> AtomCtx<'a> {
        AtomCtx { input: self.input, match_end: self.match_end, flags: self.flags, alloc_budget: self.alloc_budget, alloc_used: self.alloc_used }
    }

    #[inline(always)]
    fn dfa_input(&self, rule_depth: usize) -> DfaInput<'a> {
        DfaInput {
            input: self.input,
            match_end: self.match_end,
            slice_ctx: self.slice_ctx,
            rule_depth,
            max_depth: self.max_depth,
            sub_vm_depth: self.sub_vm_depth,
        }
    }

    pub(super) fn into_scratch(mut self) -> VmScratch {
        self.s.clear_attempt(true, true);
        let max_flat_bytes = (self.alloc_budget / 4).min(16 * 1024);
        let max_pool_item_bytes = max_flat_bytes.min(4 * 1024);
        shrink_vec_if_over(&mut self.s.frames, max_flat_bytes);
        shrink_vec_if_over(&mut self.s.call_stack, max_flat_bytes);
        shrink_vec_if_over(&mut self.s.call_diag_stack, max_flat_bytes);
        shrink_vec_if_over(&mut self.s.alt_stack, max_flat_bytes);
        shrink_vec_if_over(&mut self.s.alt_diag_stack, max_flat_bytes);
        shrink_vec_if_over(&mut self.s.ranked_buf, max_flat_bytes);
        shrink_vec_if_over(&mut self.s.scored_buf, max_flat_bytes);
        shrink_vec_if_over(&mut self.s.quant_ratchet_stack, max_flat_bytes);
        shrink_vec_if_over(&mut self.s.lookahead_stack, max_flat_bytes);
        shrink_vec_if_over(&mut self.s.sub_open, max_flat_bytes);
        shrink_vec_if_over(&mut self.s.alt_open, max_flat_bytes);
        shrink_vec_if_over(&mut self.s.pos_open, max_flat_bytes);
        shrink_vec_if_over(&mut self.s.named_open, max_flat_bytes);
        shrink_vec_if_over(&mut self.s.flags_open, max_flat_bytes);
        shrink_vec_if_over(&mut self.s.cap_trail, max_flat_bytes);
        shrink_vec_if_over(&mut self.s.pos_trail, max_flat_bytes);
        shrink_vec_if_over(&mut self.s.child_stage, max_flat_bytes);
        shrink_vec_if_over(&mut self.s.cst_nodes, max_flat_bytes);
        shrink_vec_if_over(&mut self.s.cst_child_refs, max_flat_bytes);
        shrink_vec_if_over(&mut self.s.cst_caps, max_flat_bytes);
        shrink_vec_if_over(&mut self.s.alias_undo, max_flat_bytes);
        shrink_vec_if_over(&mut self.s.span_trail, max_flat_bytes);
        shrink_vec_if_over(&mut self.s.param_stack, max_flat_bytes);
        let cp_elem = core::mem::size_of::<(usize, Mark)>();
        self.s.quant_greedy_pool.retain_mut(|st| {
            st.checkpoints.clear();
            st.checkpoints.capacity().saturating_mul(cp_elem) <= max_pool_item_bytes
        });
        if self.s.quant_lazy_pool.len() > 8 {
            self.s.quant_lazy_pool.truncate(8);
            self.s.quant_lazy_pool.shrink_to(8);
        }
        if self.s.quant_comp_pool.len() > 8 {
            self.s.quant_comp_pool.truncate(8);
            self.s.quant_comp_pool.shrink_to(8);
        }
        self.s.ltm_scratch.trim_for_reuse(max_flat_bytes, max_pool_item_bytes);
        if let Some(ds) = self.s.dfa_scratch.as_mut() {
            ds.trim_for_reuse(max_flat_bytes);
        }
        self.s
    }

    /// Resets per-attempt execution state while preserving pooled `Vec` capacities.
    pub(super) fn reset_attempt(&mut self, rule_id: RuleId, clear_spans: bool) {
        let rule = self.module.rule(rule_id);
        self.flags = rule.flags; self.current_rule_id = rule_id; self.rule_depth = 0;
        self.pos_base = 0; self.cap_base = 0; self.active_pos_scope = 0; self.next_pos_scope = 1;
        self.record_pos_in_flat = rule.has_backrefs;
        self.record_named_in_flat = rule.has_named_backrefs;
        self.cap_start_override = None; self.cap_end_override = None;
        self.commit_guard_count = 0;
        self.s.clear_attempt(clear_spans, false);
    }

    /// Fast attempt reset for `DirectProtoExec::SingleTail` in `FLAT` mode: skips
    /// clearing all 20 scratch vectors when frames and CST trails are already empty.
    #[inline]
    pub(super) fn reset_attempt_single_tail(&mut self, cand_rid: RuleId) {
        let rule = self.module.rule(cand_rid);
        self.flags = rule.flags;
        self.current_rule_id = cand_rid;
        self.rule_depth = 1;
        self.pos_base = 0;
        self.cap_base = 0;
        self.active_pos_scope = 0;
        self.next_pos_scope = 1;
        self.record_pos_in_flat = rule.has_backrefs;
        self.record_named_in_flat = rule.has_named_backrefs;
        self.cap_start_override = None;
        self.cap_end_override = None;
        self.commit_guard_count = 0;
        if !self.s.pos_trail.is_empty() {
            self.s.pos_trail.clear();
        }
        if !self.s.param_stack.is_empty() {
            self.s.param_stack.clear();
        }
        if !self.s.frames.is_empty()
            || !self.s.cap_trail.is_empty()
            || !self.s.child_stage.is_empty()
            || !self.s.cst_nodes.is_empty()
            || !self.s.alias_undo.is_empty()
        {
            self.s.clear_attempt(false, false);
        } else if let Some(ds) = self.s.dfa_scratch.as_mut() {
            ds.clear_attempt();
        }
        debug_assert!(self.s.call_stack.is_empty());
        debug_assert!(self.s.alt_stack.is_empty());
        debug_assert!(self.s.sub_open.is_empty());
        debug_assert!(self.s.alt_open.is_empty());
    }

    #[inline] pub(super) fn tick(&mut self) -> Result<(), RegexRuntimeError> {
        if self.step_budget == 0 { return Err(RegexRuntimeError::StepBudgetExceeded); }
        self.step_budget -= 1; Ok(())
    }

    #[inline] fn tick_n(&mut self, steps: usize) -> Result<(), RegexRuntimeError> {
        if steps > 0 {
            if self.step_budget < steps { self.step_budget = 0; return Err(RegexRuntimeError::StepBudgetExceeded); }
            self.step_budget -= steps;
        }
        Ok(())
    }

    #[inline] pub(super) fn charge_alloc(&mut self, bytes: usize) -> Result<(), RegexRuntimeError> {
        let next = self
            .alloc_used
            .checked_add(bytes)
            .ok_or(RegexRuntimeError::OutputLimitExceeded(self.alloc_budget))?;
        if next > self.alloc_budget { return Err(RegexRuntimeError::OutputLimitExceeded(self.alloc_budget)); }
        self.alloc_used = next; Ok(())
    }

    #[inline] pub(super) fn charge_vec_push<T>(&mut self, v: &Vec<T>) -> Result<(), RegexRuntimeError> {
        let b = vec_push_delta_bytes(v);
        if b > 0 { self.charge_alloc(b)?; }
        Ok(())
    }

    #[inline] pub(super) fn push_param(&mut self, val: Option<Arc<[String]>>) -> Result<(), RegexRuntimeError> { push_billed(&mut self.s.param_stack, val, &mut self.alloc_used, self.alloc_budget, false)?; Ok(()) }
    #[inline] fn push_frame(&mut self, frame: Frame) -> Result<usize, RegexRuntimeError> { Ok(push_billed(&mut self.s.frames, frame, &mut self.alloc_used, self.alloc_budget, true)? as usize) }
    #[inline] fn push_sub_open(&mut self, fidx: usize) -> Result<(), RegexRuntimeError> { push_billed(&mut self.s.sub_open, fidx, &mut self.alloc_used, self.alloc_budget, true)?; Ok(()) }
    #[inline] fn push_cap(&mut self, name_id: u32, start: usize, end: usize) -> Result<(), RegexRuntimeError> { push_billed(&mut self.s.cap_trail, (name_id, start, end), &mut self.alloc_used, self.alloc_budget, true)?; Ok(()) }

    #[inline]
    fn push_alt_frame(&mut self, af: AltFrame) -> Result<usize, RegexRuntimeError> {
        let idx = push_billed(&mut self.s.alt_stack, af, &mut self.alloc_used, self.alloc_budget, true)?;
        let fidx = self.push_frame(Frame::Alt { idx })?;
        push_billed(&mut self.s.alt_open, fidx, &mut self.alloc_used, self.alloc_budget, true)?;
        Ok(fidx)
    }

    #[inline]
    fn pop_alt_frame(&mut self, idx: u32) {
        let af = self.s.alt_stack[idx as usize];
        self.s.alt_stack.truncate(idx as usize);
        if af.diag_idx != DIAG_NONE { self.s.alt_diag_stack.truncate(af.diag_idx as usize); }
        if let AltSource::Longest { ranked_start, .. } | AltSource::Proto { ranked_start, .. } = af.source {
            self.s.ranked_buf.truncate(ranked_start as usize);
        }
    }

    #[inline]
    fn push_alt_diag<const DIAG: bool>(&mut self) -> Result<u32, RegexRuntimeError> {
        if !DIAG || (self.committed_fail.is_none() && self.goal_fail.is_none()) { return Ok(DIAG_NONE); }
        let sd = SavedDiag { committed_fail: self.committed_fail.clone(), goal_fail: self.goal_fail.clone() };
        push_billed(&mut self.s.alt_diag_stack, sd, &mut self.alloc_used, self.alloc_budget, true)
    }

    #[inline]
    fn open_heights(&self) -> OpenStackHeights {
        OpenStackHeights {
            sub_open: self.s.sub_open.len() as u32, alt_open: self.s.alt_open.len() as u32,
            pos_open: self.s.pos_open.len() as u32, named_open: self.s.named_open.len() as u32, flags_open: self.s.flags_open.len() as u32,
        }
    }

    #[inline]
    fn truncate_open_heights(&mut self, h: OpenStackHeights, keep_sub: bool) {
        self.s.sub_open.truncate(h.sub_open as usize + usize::from(keep_sub));
        self.s.alt_open.truncate(h.alt_open as usize);
        self.s.pos_open.truncate(h.pos_open as usize);
        self.s.named_open.truncate(h.named_open as usize);
        self.s.flags_open.truncate(h.flags_open as usize);
    }

    #[inline]
    pub(super) fn mark(&self) -> Mark {
        Mark {
            cap_len: self.s.cap_trail.len() as u32, pos_len: self.s.pos_trail.len() as u32,
            next_pos_scope: self.next_pos_scope, child_len: self.s.child_stage.len() as u32,
            alias_undo_len: self.s.alias_undo.len() as u32,
            span_or_cst_len: if self.flat_spans {
                self.s.span_trail.len() as u32
            } else {
                self.s.cst_nodes.len() as u32
            },
            cap_start_override: self.cap_start_override.unwrap_or(OVERRIDE_NONE),
            cap_end_override: self.cap_end_override.unwrap_or(OVERRIDE_NONE),
        }
    }

    #[inline]
    pub(super) fn rewind(&mut self, m: Mark) {
        self.s.cap_trail.truncate(m.cap_len as usize); self.s.pos_trail.truncate(m.pos_len as usize);
        self.next_pos_scope = m.next_pos_scope; self.s.child_stage.truncate(m.child_len as usize);
        self.s.alias_undo.truncate(m.alias_undo_len as usize);
        if self.flat_spans {
            self.s.span_trail.truncate(m.span_or_cst_len as usize);
        } else {
            let n = m.span_or_cst_len as usize;
            if n < self.s.cst_nodes.len() {
                self.s.cst_nodes.truncate(n);
                let (refs_len, caps_len) = if n == 0 {
                    (0, 0)
                } else {
                    let last = self.s.cst_nodes[n - 1];
                    (
                        (last.first_child + last.child_count) as usize,
                        (last.first_cap + last.cap_count) as usize,
                    )
                };
                self.s.cst_child_refs.truncate(refs_len);
                self.s.cst_caps.truncate(caps_len);
            }
        }
        self.cap_start_override = m.cap_start(); self.cap_end_override = m.cap_end();
    }

    #[inline]
    pub(super) fn effective_match_bounds(&self, start: usize, end: usize) -> (usize, usize) {
        let s = self.cap_start_override.unwrap_or(start).clamp(start, end);
        (s, self.cap_end_override.unwrap_or(end).clamp(s, end))
    }

    #[inline]
    pub(super) fn push_highlight_span(&mut self, rule_id: RuleId, depth: usize, start: usize, end: usize) -> Result<(), RegexRuntimeError> {
        if !self.record_spans || start >= end { return Ok(()); }
        if is_rule_transparent(self.transparent_mask, rule_id) { return Ok(()); }
        let out_rid = match self.highlight_id_map {
            Some(remap) => match remap.get(rule_id.0 as usize).copied().flatten() { Some(rid) => rid, None => return Ok(()) },
            None => rule_id,
        };
        check_u32_idx(self.s.span_trail.len())?;
        self.charge_alloc(core::mem::size_of::<HighlightSpan>())?;
        self.s.span_trail.push(HighlightSpan { rule_id: out_rid, depth: depth.min(u16::MAX as usize) as u16, start, end });
        Ok(())
    }

    /// Compacts the live staged CST arena into a tight BFS-ordered [`FlatCst`]
    /// where every node's children occupy contiguous `nodes[first_child .. +child_count]`
    /// and every node's captures occupy contiguous `caps[first_cap .. +cap_count]`.
    pub(super) fn finalize_flat_cst(
        &mut self,
        root_id: RuleId,
        root_start: usize,
        root_end: usize,
    ) -> Result<FlatCst, RegexRuntimeError> {
        let root_start_u32 = u32::try_from(root_start)
            .map_err(|_| RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize))?;
        let root_end_u32 = u32::try_from(root_end)
            .map_err(|_| RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize))?;
        let root_child_count = u32::try_from(self.s.child_stage.len())
            .map_err(|_| RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize))?;
        let mut visible_root_caps = 0usize;
        for &(name_id, cs, ce) in &self.s.cap_trail {
            if is_implicit_builtin_cap(name_id) {
                continue;
            }
            if cs > u32::MAX as usize || ce > u32::MAX as usize {
                return Err(RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize));
            }
            visible_root_caps += 1;
        }
        let root_cap_count = u32::try_from(visible_root_caps)
            .map_err(|_| RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize))?;
        let total_nodes = 1usize
            .checked_add(self.s.cst_nodes.len())
            .filter(|&n| n <= u32::MAX as usize)
            .ok_or(RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize))?;
        let total_caps = visible_root_caps
            .checked_add(self.s.cst_caps.len())
            .filter(|&n| n <= u32::MAX as usize)
            .ok_or(RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize))?;

        let node_bytes = total_nodes
            .checked_mul(core::mem::size_of::<FlatCstNode>())
            .ok_or(RegexRuntimeError::OutputLimitExceeded(self.alloc_budget))?;
        let cap_bytes = total_caps
            .checked_mul(core::mem::size_of::<FlatCap>())
            .ok_or(RegexRuntimeError::OutputLimitExceeded(self.alloc_budget))?;
        let compact_bytes = node_bytes
            .checked_add(cap_bytes)
            .ok_or(RegexRuntimeError::OutputLimitExceeded(self.alloc_budget))?;
        self.charge_alloc(compact_bytes)?;

        let mut out_nodes: Vec<FlatCstNode> = Vec::with_capacity(total_nodes);
        let mut out_caps: Vec<FlatCap> = Vec::with_capacity(total_caps);

        let mut compacted_items = 1usize; // root node
        for i in 0..self.s.cap_trail.len() {
            let (name_id, cs, ce) = self.s.cap_trail[i];
            compacted_items = compacted_items.saturating_add(1);
            if (compacted_items & 63) == 0 {
                self.tick()?;
            }
            if is_implicit_builtin_cap(name_id) {
                continue;
            }
            out_caps.push(FlatCap {
                name_id,
                start: cs as u32,
                end: ce as u32,
            });
        }
        out_nodes.push(FlatCstNode {
            rule_id: root_id.0,
            alias_id: FLAT_ALIAS_NONE,
            start: root_start_u32,
            end: root_end_u32,
            first_child: 1,
            child_count: root_child_count,
            first_cap: 0,
            cap_count: root_cap_count,
        });
        for &raw_idx in &self.s.child_stage {
            out_nodes.push(self.s.cst_nodes[raw_idx as usize]);
        }

        let mut cursor = 1usize;
        while cursor < out_nodes.len() {
            let raw = out_nodes[cursor];
            let prev_chunks = compacted_items >> 6;
            compacted_items = compacted_items
                .saturating_add(1)
                .saturating_add(raw.cap_count as usize);
            let ticks = (compacted_items >> 6).saturating_sub(prev_chunks);
            if ticks > 0 {
                self.tick_n(ticks)?;
            }
            let new_first_cap = out_caps.len() as u32;
            if raw.cap_count > 0 {
                let cs = raw.first_cap as usize;
                let ce = cs + raw.cap_count as usize;
                out_caps.extend_from_slice(&self.s.cst_caps[cs..ce]);
            }
            let new_first_child = out_nodes.len() as u32;
            if raw.child_count > 0 {
                let rs = raw.first_child as usize;
                let re = rs + raw.child_count as usize;
                for &child_raw_idx in &self.s.cst_child_refs[rs..re] {
                    out_nodes.push(self.s.cst_nodes[child_raw_idx as usize]);
                }
            }
            out_nodes[cursor].first_child = new_first_child;
            out_nodes[cursor].first_cap = new_first_cap;
            cursor += 1;
        }

        debug_assert_eq!(out_nodes.len(), total_nodes);
        debug_assert_eq!(out_caps.len(), total_caps);

        self.s.cap_trail.clear();
        self.s.child_stage.clear();
        self.s.cst_nodes.clear();
        self.s.cst_child_refs.clear();
        self.s.cst_caps.clear();
        self.s.alias_undo.clear();

        Ok(FlatCst {
            nodes: out_nodes,
            caps: out_caps,
            root: 0,
        })
    }

    #[inline]
    pub(super) fn push_trace(&mut self, mut ev: TraceEvent) -> Result<(), RegexRuntimeError> {
        let cap_bytes = ev.captures.iter().fold(0usize, |acc, (k, v)| acc.saturating_add(k.len()).saturating_add(v.len()).saturating_add(48));
        self.charge_alloc(ev.rule.len().saturating_add(ev.detail.len()).saturating_add(cap_bytes).saturating_add(96))?;
        ev.steps_used = self.steps_used();
        ev.alloc_bytes = self.alloc_used;
        self.trace.push(ev);
        Ok(())
    }

    fn push_trace_from_trail(&mut self, kind: TraceEventKind, rule: &str, depth: usize, offset: usize, end: usize, detail: String) -> Result<(), RegexRuntimeError> {
        let cap_bytes = self.s.cap_trail.iter().filter(|&&(k_id, _, _)| !is_implicit_builtin_cap(k_id)).fold(0usize, |acc, &(k_id, s, e)| acc.saturating_add(self.module.str_at(k_id).len()).saturating_add(e.saturating_sub(s)).saturating_add(48));
        self.charge_alloc(rule.len().saturating_add(detail.len()).saturating_add(cap_bytes).saturating_add(96))?;
        let captures = self.s.cap_trail.iter().filter(|&&(k_id, _, _)| !is_implicit_builtin_cap(k_id)).map(|&(k_id, s, e)| (self.module.str_at(k_id).to_string(), self.input[s..e].to_string())).collect();
        let steps_used = self.steps_used();
        let alloc_bytes = self.alloc_used;
        self.trace.push(TraceEvent { kind, rule: rule.to_string(), depth, offset, end, detail, captures, steps_used, alloc_bytes });
        Ok(())
    }

    pub(super) fn push_trace_from_cap_slice(
        &mut self,
        kind: TraceEventKind,
        rule: &str,
        depth: usize,
        offset: usize,
        end: usize,
        cap_start: usize,
    ) -> Result<(), RegexRuntimeError> {
        let slice = &self.s.cap_trail[cap_start..];
        let cap_bytes = slice
            .iter()
            .filter(|&&(k_id, _, _)| !is_implicit_builtin_cap(k_id))
            .fold(0usize, |acc, &(k_id, s, e)| {
                acc.saturating_add(self.module.str_at(k_id).len())
                    .saturating_add(e.saturating_sub(s))
                    .saturating_add(48)
            });
        self.charge_alloc(
            rule.len()
                .saturating_add(end.saturating_sub(offset))
                .saturating_add(cap_bytes)
                .saturating_add(96),
        )?;
        let mut captures = BTreeMap::new();
        for &(k_id, s, e) in &self.s.cap_trail[cap_start..] {
            if is_implicit_builtin_cap(k_id) {
                continue;
            }
            captures.insert(
                self.module.str_at(k_id).to_string(),
                self.input[s..e].to_string(),
            );
        }
        let steps_used = self.steps_used();
        let alloc_bytes = self.alloc_used;
        self.trace.push(TraceEvent {
            kind,
            rule: rule.to_string(),
            depth,
            offset,
            end,
            detail: self.input[offset..end].to_string(),
            captures,
            steps_used,
            alloc_bytes,
        });
        Ok(())
    }

    #[inline] fn current_rule_name_id(&self) -> u32 { self.module.rule(self.current_rule_id).name_id }
    #[inline] fn current_param(&self, index: usize) -> Option<&str> { self.s.param_stack.last().and_then(|o| o.as_deref()).and_then(|f| f.get(index)).map(String::as_str) }

    #[inline]
    fn latest_pos_slot(slice: &[PosEntry], scope: u32, target: u16) -> Option<(usize, usize)> {
        let mut found: Option<(usize, usize)> = None;
        for entry in slice.iter().rev() {
            if entry.scope_id != scope || entry.slot != target { continue; }
            match found {
                None => found = Some((entry.start, entry.end)),
                Some((cs, ce)) if entry.end == cs => found = Some((entry.start, ce)),
                Some(_) => break,
            }
        }
        found
    }

    #[inline] fn current_backref_span(&self, index: usize) -> Option<(usize, usize)> { Self::latest_pos_slot(&self.s.pos_trail[self.pos_base..], self.active_pos_scope, u16::try_from(index).ok()?) }
    #[inline] fn current_backref(&self, index: usize) -> Option<&'a str> { let (s, e) = self.current_backref_span(index)?; self.input.get(s..e) }

    #[inline]
    fn current_named_backref_span(&mut self, name_id: u32) -> Result<Option<(usize, usize)>, RegexRuntimeError> {
        let base = self.cap_base.min(self.s.cap_trail.len());
        let mut scanned = 0usize;
        let mut idx = self.s.cap_trail.len();
        while idx > base {
            idx -= 1;
            scanned += 1;
            if (scanned & 63) == 0 {
                self.tick()?;
            }
            let (k_id, s, e) = self.s.cap_trail[idx];
            if cap_name_id(k_id) == name_id {
                return Ok(Some((s, e)));
            }
        }
        Ok(None)
    }

    #[inline]
    fn current_named_backref(&mut self, name_id: u32) -> Result<Option<&'a str>, RegexRuntimeError> {
        let Some((s, e)) = self.current_named_backref_span(name_id)? else {
            return Ok(None);
        };
        Ok(self.input.get(s..e))
    }

    pub(super) fn materialize_top_pos_slots(&mut self) -> Result<Vec<Option<(usize, usize)>>, RegexRuntimeError> {
        let Some(hi) = self.s.pos_trail.iter().filter(|e| e.scope_id == 0).map(|e| e.slot as usize).max() else { return Ok(Vec::new()); };
        let slot_count = hi.saturating_add(1);
        self.charge_alloc(slot_count.saturating_mul(core::mem::size_of::<Option<(usize, usize)>>()))?;
        Ok((0..slot_count).map(|i| Self::latest_pos_slot(&self.s.pos_trail, 0, i as u16)).collect())
    }

    #[inline]
    fn eval_param_eq(&mut self, index: u16, rhs_is_param: bool, rhs: u32, positive: bool) -> Result<bool, RegexRuntimeError> {
        let frame_arc = self.s.param_stack.last().and_then(|o| o.as_ref()).cloned();
        let Some(lhs) = frame_arc.as_deref().and_then(|f| f.get(index as usize)).map(String::as_str) else { return Ok(!positive); };
        let rhs_str = if rhs_is_param {
            match frame_arc.as_deref().and_then(|f| f.get(rhs as usize)).map(String::as_str) { Some(s) => s, None => return Ok(!positive) }
        } else {
            self.module.lit(rhs)
        };
        Ok(eq_param_strings_budgeted(lhs, rhs_str, self.flags, &mut self.step_budget)? == positive)
    }

    pub(super) fn eval_param_frame(&mut self, args: CallArgs<'_>) -> Result<Option<Option<Arc<[String]>>>, RegexRuntimeError> {
        let args = match args {
            CallArgs::Forward => return Ok(Some(self.s.param_stack.last().cloned().flatten())),
            CallArgs::Explicit([]) => return Ok(Some(None)),
            CallArgs::Explicit(a) => a,
        };
        if let Some(Some(cur)) = self.s.param_stack.last() {
            if args.len() == cur.len() && args.iter().enumerate().all(|(i, a)| matches!(a, VmRuleArg::Param(p) if *p as usize == i)) {
                return Ok(Some(Some(Arc::clone(cur))));
            }
        }
        let mut est = 32usize.saturating_add(args.len().saturating_mul(24));
        for &a in args {
            match a {
                VmRuleArg::Lit(lid) => est = est.saturating_add(self.module.lit(lid).len()),
                VmRuleArg::Param(i) => { let Some(val) = self.current_param(i as usize) else { return Ok(None) }; est = est.saturating_add(val.len()); }
            }
        }
        self.charge_alloc(est)?;
        let v: Vec<String> = args.iter().map(|&a| match a {
            VmRuleArg::Lit(lid) => self.module.lit(lid).to_string(),
            VmRuleArg::Param(i) => self.current_param(i as usize).unwrap().to_string(),
        }).collect();
        Ok(Some(Some(Arc::from(v.into_boxed_slice()))))
    }

    #[inline] fn can_note_failure(&self, pos: usize) -> bool { self.diag_enabled && self.suppress_failures == 0 && pos >= self.furthest_pos }
    #[inline] fn furthest_expected_slice(&self) -> &[String] { self.furthest_expected.as_deref().map_or(&[], Vec::as_slice) }

    #[inline]
    fn has_wrapped_expected(&self, open: char, inner: &str, close: char) -> bool {
        let want_len = inner.len().saturating_add(2);
        self.furthest_expected_slice().iter().any(|s| {
            s.len() == want_len && s.starts_with(open) && s.ends_with(close) && &s[1..s.len() - 1] == inner
        })
    }

    #[inline]
    fn furthest_insert_container_cost(&self, pos: usize) -> usize {
        if pos > self.furthest_pos || self.furthest_expected.is_none() {
            core::mem::size_of::<Vec<String>>()
                .saturating_add(16)
                .saturating_add(core::mem::size_of::<String>())
        } else if let Some(fe) = self.furthest_expected.as_ref() {
            if Arc::strong_count(fe) > 1 {
                let cur = &**fe;
                core::mem::size_of::<Vec<String>>()
                    .saturating_add(16)
                    .saturating_add(cur.len().saturating_add(1).saturating_mul(core::mem::size_of::<String>()))
                    .saturating_add(cur.iter().fold(0usize, |acc, s| acc.saturating_add(s.len())))
            } else {
                vec_push_delta_bytes(fe)
            }
        } else {
            0
        }
    }

    #[inline]
    fn push_furthest_infallible(&mut self, pos: usize, rule_id: u32, desc: String) {
        if pos > self.furthest_pos {
            self.furthest_pos = pos;
            self.furthest_rule = rule_id;
            self.furthest_expected = Some(Arc::new(vec![desc]));
        } else if let Some(fe) = self.furthest_expected.as_mut() {
            if Arc::strong_count(fe) > 1 {
                let cur = &**fe;
                let mut next = Vec::with_capacity(cur.len() + 1);
                next.extend(cur.iter().cloned());
                next.push(desc);
                *fe = Arc::new(next);
            } else {
                Arc::make_mut(fe).push(desc);
            }
        } else {
            self.furthest_expected = Some(Arc::new(vec![desc]));
        }
    }

    #[inline]
    pub(super) fn note_failure_op(&mut self, pos: usize, op: Op) -> Result<(), RegexRuntimeError> {
        if self.can_note_failure(pos) {
            if let Some(desc) = describe_op_expected(self.module, op) {
                self.note_failure_desc_unchecked(pos, desc)?;
            }
        }
        Ok(())
    }

    #[inline]
    fn note_failure_desc_ref(&mut self, pos: usize, desc: &str) -> Result<(), RegexRuntimeError> {
        if self.can_note_failure(pos)
            && (pos > self.furthest_pos
                || (self.furthest_expected_slice().len() < 12 && !self.furthest_expected_slice().iter().any(|s| s == desc)))
        {
            let cost = self.furthest_insert_container_cost(pos).saturating_add(desc.len());
            self.charge_alloc(cost)?;
            self.push_furthest_infallible(pos, self.current_rule_name_id(), desc.to_string());
        }
        Ok(())
    }

    #[inline]
    fn note_failure_desc_unchecked(&mut self, pos: usize, desc: String) -> Result<(), RegexRuntimeError> {
        let cur = self.furthest_expected_slice();
        if pos > self.furthest_pos || (cur.len() < 12 && !cur.contains(&desc)) {
            let cost = self.furthest_insert_container_cost(pos).saturating_add(desc.len());
            self.charge_alloc(cost)?;
            self.push_furthest_infallible(pos, self.current_rule_name_id(), desc);
        }
        Ok(())
    }

    #[inline]
    fn note_failure_wrapped_unchecked(&mut self, pos: usize, open: char, inner: &str, close: char) -> Result<(), RegexRuntimeError> {
        if pos > self.furthest_pos || (self.furthest_expected_slice().len() < 12 && !self.has_wrapped_expected(open, inner, close)) {
            let cost = self.furthest_insert_container_cost(pos).saturating_add(inner.len()).saturating_add(2);
            self.charge_alloc(cost)?;
            self.push_furthest_infallible(pos, self.current_rule_name_id(), format!("{open}{inner}{close}"));
        }
        Ok(())
    }

    fn merge_expected_items(&mut self, items: &[String]) -> Result<(), RegexRuntimeError> {
        for item in items {
            let cur = self.furthest_expected_slice();
            if cur.len() >= 12 { break; }
            if cur.contains(item) { continue; }
            let cost = self.furthest_insert_container_cost(self.furthest_pos).saturating_add(item.len());
            self.charge_alloc(cost)?;
            self.push_furthest_infallible(self.furthest_pos, self.furthest_rule, item.clone());
        }
        Ok(())
    }

    fn merge_furthest(&mut self, sub_fp: usize, sub_fr: u32, sub_fe: OptExpected) -> Result<(), RegexRuntimeError> {
        if sub_fp > self.furthest_pos {
            self.furthest_pos = sub_fp;
            self.furthest_rule = sub_fr;
            self.furthest_expected = sub_fe;
        } else if sub_fp == self.furthest_pos {
            let sub_non_empty = sub_fe.as_deref().is_some_and(|v| !v.is_empty());
            if self.furthest_expected_slice().is_empty() {
                self.furthest_rule = sub_fr;
                if sub_non_empty {
                    self.furthest_expected = sub_fe;
                    return Ok(());
                }
            }
            if sub_non_empty && !opt_expected_ptr_eq(&self.furthest_expected, &sub_fe) {
                if let Some(sub) = sub_fe.as_deref() {
                    self.merge_expected_items(sub)?;
                }
            }
        }
        Ok(())
    }

    fn save_full_diag(&self, diag: bool) -> SavedFullDiag {
        SavedFullDiag {
            furthest_pos: self.furthest_pos, furthest_rule: self.furthest_rule,
            furthest_expected: if diag { self.furthest_expected.clone() } else { None },
            committed_fail: if diag { self.committed_fail.clone() } else { None },
            goal_fail: if diag { self.goal_fail.clone() } else { None },
        }
    }

    fn restore_full_diag(&mut self, d: SavedFullDiag) {
        self.furthest_pos = d.furthest_pos; self.furthest_rule = d.furthest_rule;
        self.furthest_expected = d.furthest_expected; self.committed_fail = d.committed_fail; self.goal_fail = d.goal_fail;
    }

    fn save_diag_inline(&self, diag: bool) -> Option<SavedDiag> {
        (diag && (self.committed_fail.is_some() || self.goal_fail.is_some())).then(|| SavedDiag {
            committed_fail: self.committed_fail.clone(), goal_fail: self.goal_fail.clone(),
        })
    }

    fn clear_stale_diag_before(&mut self, pos: usize, saved_cf: Option<CommittedFail>, saved_gf: Option<SharedGoalFail>) {
        if self.committed_fail.as_deref().is_some_and(|(p, _, _)| *p < pos) { self.committed_fail = saved_cf; }
        if self.goal_fail.as_deref().is_some_and(|gf| gf.offset <= pos) { self.goal_fail = saved_gf; }
    }

    fn record_committed_cand(&mut self, pos: usize, rule_id: u32, expected: OptExpected) -> Result<(), RegexRuntimeError> {
        if self.diag_enabled && self.suppress_failures == 0 && self.committed_fail.as_deref().is_none_or(|(p, _, _)| pos >= *p) {
            let payload_bytes = core::mem::size_of::<(usize, u32, OptExpected)>().saturating_add(16);
            self.charge_alloc(payload_bytes)?;
            self.committed_fail = Some(Arc::new((pos, rule_id, expected)));
        }
        Ok(())
    }

    fn record_goal_fail(&mut self, offset: usize, rule: String, goal_desc: String, open_desc: String, open_offset: usize) -> Result<(), RegexRuntimeError> {
        if self.diag_enabled && self.suppress_failures == 0 && self.goal_fail.as_deref().is_none_or(|prev| offset >= prev.offset) {
            let payload_bytes = core::mem::size_of::<GoalFail>()
                .saturating_add(16)
                .saturating_add(rule.len())
                .saturating_add(goal_desc.len())
                .saturating_add(open_desc.len());
            self.charge_alloc(payload_bytes)?;
            self.goal_fail = Some(Arc::new(GoalFail { offset, rule, goal_desc, open_desc, open_offset }));
            self.goal_fail_seq = self.goal_fail_seq.wrapping_add(1);
        }
        Ok(())
    }

    fn format_sanitized_quoted(&mut self, s: &str) -> Result<String, RegexRuntimeError> {
        let mut est = 2usize;
        for (idx, ch) in s.chars().enumerate() {
            if idx >= 24 {
                est += 3;
                break;
            }
            est += match ch {
                '\n' | '\r' | '\t' | '\0' => 2,
                c if crate::regex::types::is_invisible_or_bidi(c) => {
                    if (c as u32) <= 0xFF { 4 } else { 10 }
                }
                c => c.len_utf8(),
            };
        }
        self.charge_alloc(est)?;
        Ok(format!("'{}'", sanitize_display_snippet(s)))
    }

    fn format_opt_desc(&mut self, opt: Option<&str>, idx: u16) -> Result<String, RegexRuntimeError> {
        match opt {
            Some(l) => self.format_sanitized_quoted(l),
            None => {
                self.charge_alloc(6)?;
                Ok(format!("${}", idx))
            }
        }
    }

    fn format_opt_named_desc(&mut self, opt: Option<&str>, name_id: u32) -> Result<String, RegexRuntimeError> {
        match opt {
            Some(l) => self.format_sanitized_quoted(l),
            None => {
                let name = self.module.str_at(name_id);
                self.charge_alloc(name.len().saturating_add(4))?;
                Ok(format!("$<{}>", name))
            }
        }
    }

    fn eval_goal_desc(&mut self, spec: &'a GoalDescSpec, open_slice: Option<(usize, usize)>) -> Result<String, RegexRuntimeError> {
        self.tick()?;
        match spec {
            GoalDescSpec::Static(id) => {
                let s = self.module.str_at(*id);
                self.charge_alloc(s.len())?;
                Ok(s.to_string())
            }
            GoalDescSpec::Param(idx) => {
                let frame_arc = self.s.param_stack.last().and_then(|o| o.as_ref()).cloned();
                let opt = frame_arc.as_deref().and_then(|f| f.get(*idx as usize)).map(String::as_str);
                self.format_opt_desc(opt, *idx)
            }
            GoalDescSpec::Backref(idx) => {
                let opt = self.current_backref(*idx as usize);
                self.format_opt_desc(opt, *idx)
            }
            GoalDescSpec::NamedBackref(name_id) => {
                let opt = self.current_named_backref(*name_id)?;
                self.format_opt_named_desc(opt, *name_id)
            }
            GoalDescSpec::Seq(items) => {
                let frame_arc = self.s.param_stack.last().and_then(|o| o.as_ref()).cloned();
                let (mut combined, mut combined_chars, mut all_lit) = (String::new(), 0usize, !items.is_empty());
                for item in items {
                    self.tick()?;
                    let slice_opt: Option<&str> = match item {
                        GoalSeqItem::RawLit(id) => Some(self.module.str_at(*id)),
                        GoalSeqItem::Param(i) => frame_arc.as_deref().and_then(|f| f.get(*i as usize)).map(String::as_str),
                        GoalSeqItem::Backref(i) => self.current_backref(*i as usize),
                        GoalSeqItem::NamedBackref(name_id) => self.current_named_backref(*name_id)?,
                        GoalSeqItem::Other(_) => None,
                    };
                    if let Some(s) = slice_opt {
                        if combined_chars < 25 {
                            for ch in s.chars() {
                                self.charge_alloc(ch.len_utf8())?;
                                combined.push(ch);
                                combined_chars += 1;
                                if combined_chars >= 25 { break; }
                            }
                        }
                    } else {
                        all_lit = false;
                        break;
                    }
                }
                if all_lit && !combined.is_empty() {
                    self.format_sanitized_quoted(&combined)
                } else {
                    let mut parts: Vec<String> = Vec::new();
                    for item in items.iter().take(4) {
                        self.tick()?;
                        let p = match item {
                            GoalSeqItem::RawLit(id) => self.format_sanitized_quoted(self.module.str_at(*id))?,
                            GoalSeqItem::Param(i) => {
                                let opt = frame_arc.as_deref().and_then(|f| f.get(*i as usize)).map(String::as_str);
                                self.format_opt_desc(opt, *i)?
                            }
                            GoalSeqItem::Backref(i) => {
                                let opt = self.current_backref(*i as usize);
                                self.format_opt_desc(opt, *i)?
                            }
                            GoalSeqItem::NamedBackref(name_id) => {
                                let opt = self.current_named_backref(*name_id)?;
                                self.format_opt_named_desc(opt, *name_id)?
                            }
                            GoalSeqItem::Other(sub) => self.eval_goal_desc(sub, None)?,
                        };
                        self.charge_vec_push(&parts)?;
                        parts.push(p);
                    }
                    if parts.is_empty() {
                        let fallback = "closing goal";
                        self.charge_alloc(fallback.len())?;
                        return Ok(fallback.to_string());
                    }
                    let joined_len = parts
                        .iter()
                        .fold(parts.len().saturating_sub(1), |acc, s| acc.saturating_add(s.len()));
                    self.charge_alloc(joined_len)?;
                    Ok(parts.join(" "))
                }
            }
            GoalDescSpec::OpenFallback { atom_desc: Some(id), .. } => {
                let s = self.module.str_at(*id);
                self.charge_alloc(s.len())?;
                Ok(s.to_string())
            }
            GoalDescSpec::OpenFallback { atom_desc: None, fallback } => {
                if let Some((s, e)) = open_slice {
                    let slice = self.input.get(s..e).unwrap_or("");
                    if !slice.is_empty() {
                        return self.format_sanitized_quoted(slice);
                    }
                }
                self.eval_goal_desc(fallback, None)
            }
        }
    }

    pub(super) fn build_parse_error(&self, start_rule: &str) -> ParseError {
        if let Some(gf) = self.goal_fail.as_deref() {
            if gf.offset >= self.furthest_pos && self.committed_fail.as_deref().is_none_or(|(cp, _, _)| gf.offset >= *cp) {
                let ((line, col), (ol, oc)) = (line_col_at(self.input, gf.offset), line_col_at(self.input, gf.open_offset));
                let found = format_found_at(self.input, gf.offset);
                let rule = if gf.rule.is_empty() { start_rule.to_string() } else { gf.rule.clone() };
                let message = format!("Expected closing {} (to match {} at line {}:{}) in <{}> at line {}:{} (found {})", gf.goal_desc, gf.open_desc, ol, oc, rule, line, col, found);
                return ParseError { kind: ParseErrorKind::ParseError, offset: gf.offset, line, col, rule, expected: vec![gf.goal_desc.clone()], found, committed: true, message };
            }
        }
        let (offset, rule, expected, committed) = if let Some((p, r_id, exp)) = self.committed_fail.as_deref() {
            (*p, self.module.str_at(*r_id).to_string(), exp.as_deref().cloned().unwrap_or_default(), true)
        } else {
            let r_str = self.module.str_at(self.furthest_rule);
            (self.furthest_pos, if r_str.is_empty() { start_rule.to_string() } else { r_str.to_string() }, self.furthest_expected.as_deref().cloned().unwrap_or_default(), false)
        };
        let ((line, col), found) = (line_col_at(self.input, offset), format_found_at(self.input, offset));
        let message = if expected.is_empty() {
            format!("Parse failed in <{}> at line {}:{} (found {})", rule, line, col, found)
        } else {
            format!("Expected {} in <{}> at line {}:{} (found {})", expected.join(" or "), rule, line, col, found)
        };
        ParseError { kind: ParseErrorKind::ParseError, offset, line, col, rule, expected, found, committed, message }
    }

    fn merge_commit_diag(&mut self, is_rule_cut: bool, saved: CommitSavedDiag, record_cut: bool) -> Result<(), RegexRuntimeError> {
        let post_pos = self.furthest_pos;
        let post_rule = core::mem::replace(&mut self.furthest_rule, saved.furthest_rule);
        let post_expected = core::mem::replace(&mut self.furthest_expected, saved.furthest_expected);
        self.furthest_pos = saved.furthest_pos;
        let post_non_empty = post_expected.as_deref().is_some_and(|v| !v.is_empty());
        if post_pos > self.furthest_pos && post_non_empty {
            self.furthest_pos = post_pos;
            self.furthest_rule = post_rule;
            self.furthest_expected = post_expected.clone();
        } else if !is_rule_cut && post_pos == self.furthest_pos && post_non_empty {
            if self.furthest_expected_slice().is_empty() {
                self.furthest_expected = post_expected.clone();
            } else if !opt_expected_ptr_eq(&self.furthest_expected, &post_expected) {
                if let Some(pe) = post_expected.as_deref() { self.merge_expected_items(pe)?; }
            }
        }
        if record_cut { self.record_committed_cand(post_pos, post_rule, post_expected) } else { Ok(()) }
    }

    fn recycle_quant_greedy(&mut self, mut state: Box<QuantGreedyState>) {
        if self.s.quant_greedy_pool.len() < 8 { state.checkpoints.clear(); self.s.quant_greedy_pool.push(state); }
    }

    fn recycle_quant_lazy(&mut self, state: Box<QuantSimpleLazyState>) {
        if self.s.quant_lazy_pool.len() < 8 { self.s.quant_lazy_pool.push(state); }
    }

    fn recycle_quant_comp(&mut self, state: Box<QuantCompState>) {
        if self.s.quant_comp_pool.len() < 64 { self.s.quant_comp_pool.push(state); }
    }

    fn take_quant_lazy_state(
        &mut self, qid: u32, count: usize, cur_pos: usize, marks: (Mark, Mark),
        phase: QuantSimpleLazyPhase, heights: OpenStackHeights,
    ) -> Result<Box<QuantSimpleLazyState>, RegexRuntimeError> {
        let ((start_mark, iter_mark), entry_commit_guards) = (marks, self.commit_guard_count);
        match self.s.quant_lazy_pool.pop() {
            Some(mut r) => {
                r.qid = qid; r.count = count; r.cur_pos = cur_pos; r.start_mark = start_mark;
                r.iter_mark = iter_mark; r.finish_mark = iter_mark; r.zero_progress_final = false;
                r.phase = phase; r.heights = heights; r.entry_commit_guards = entry_commit_guards;
                Ok(r)
            }
            None => {
                self.charge_alloc(core::mem::size_of::<QuantSimpleLazyState>())?;
                Ok(Box::new(QuantSimpleLazyState {
                    qid, count, cur_pos, start_mark, iter_mark, finish_mark: iter_mark,
                    zero_progress_final: false, phase, heights, entry_commit_guards,
                }))
            }
        }
    }

    fn take_quant_comp_state(&mut self, qid: u32, count: usize, start_pos: usize, mark: Mark, phase: QuantCompPhase) -> Result<Box<QuantCompState>, RegexRuntimeError> {
        let entry_commit_guards = self.commit_guard_count;
        let mut st = match self.s.quant_comp_pool.pop() {
            Some(r) => r,
            None => {
                self.charge_alloc(core::mem::size_of::<QuantCompState>())?;
                Box::new(QuantCompState { qid, count, start_pos, mark, body_succeeded: false, k_cut_alt: false, direct_k: false, phase, entry_commit_guards })
            }
        };
        st.qid = qid; st.count = count; st.start_pos = start_pos; st.mark = mark;
        st.body_succeeded = false; st.k_cut_alt = false; st.direct_k = false;
        st.phase = phase; st.entry_commit_guards = entry_commit_guards;
        Ok(st)
    }

    #[inline]
    fn pop_frame_side_state<const DIAG: bool>(&mut self, frame: Frame) -> Result<(), RegexRuntimeError> {
        match frame {
            Frame::CommitGuard { is_rule_cut, saved_diag, .. } => {
                self.commit_guard_count -= 1;
                if DIAG {
                    if let Some(sd) = saved_diag {
                        self.merge_commit_diag(is_rule_cut, *sd, false)?;
                    }
                }
            }
            Frame::QuantSimpleGreedy(state) => self.recycle_quant_greedy(state),
            Frame::QuantSimpleLazy(state) => self.recycle_quant_lazy(state),
            Frame::QuantCompGreedy(state) | Frame::QuantCompLazyStep(state) | Frame::QuantCompLazyTryK(state) => self.recycle_quant_comp(state),
            Frame::Alt { idx } => self.pop_alt_frame(idx),
            Frame::QuantRatchet { idx } => self.s.quant_ratchet_stack.truncate(idx as usize),
            Frame::Lookahead { idx } => self.s.lookahead_stack.truncate(idx as usize),
            Frame::RuleCall { call_idx } => {
                let s = self.s.call_stack[call_idx as usize];
                self.s.call_stack.truncate(call_idx as usize);
                if s.diag_idx != DIAG_NONE { self.s.call_diag_stack.truncate(s.diag_idx as usize); }
            }
            _ => {}
        }
        Ok(())
    }

    fn cleanup_frames_above<const DIAG: bool>(&mut self, barrier_fidx: usize) -> Result<(), RegexRuntimeError> {
        while self.s.frames.len() > barrier_fidx + 1 {
            if let Some(frame) = self.s.frames.pop() { self.pop_frame_side_state::<DIAG>(frame)?; }
        }
        Ok(())
    }

    fn cleanup_frames_above_dyn(&mut self, diag: bool, barrier_fidx: usize) -> Result<(), RegexRuntimeError> {
        if diag { self.cleanup_frames_above::<true>(barrier_fidx) } else { self.cleanup_frames_above::<false>(barrier_fidx) }
    }

    fn cleanup_frames_to(&mut self, target_len: usize) {
        while self.s.frames.len() > target_len {
            if let Some(frame) = self.s.frames.pop() { let _ = self.pop_frame_side_state::<false>(frame); }
        }
    }

    #[cold]
    #[inline(never)]
    fn unwind_frames_on_err<const DIAG: bool>(&mut self, target_len: usize) {
        while self.s.frames.len() > target_len {
            if let Some(frame) = self.s.frames.pop() {
                match frame {
                    Frame::RuleCall { call_idx } => {
                        let s = self.s.call_stack[call_idx as usize];
                        self.s.call_stack.truncate(call_idx as usize);
                        self.restore_rule_call_state(s);
                        if s.diag_idx != DIAG_NONE && (s.diag_idx as usize) < self.s.call_diag_stack.len() {
                            self.s.call_diag_stack.truncate(s.diag_idx as usize + 1);
                            let _ = self.pop_call_diag(DIAG, s);
                        }
                    }
                    Frame::ConjDriverNonZero(mut state) => {
                        self.trace_enabled = state.orig_trace;
                        self.suppress_failures = state.orig_suppress;
                        if DIAG && state.replaying_trace {
                            if let Some((_, fd, gs)) = state.post_replay.take() {
                                self.restore_full_diag(fd);
                                self.goal_fail_seq = gs;
                            }
                        }
                    }
                    Frame::ConjDriverZero(state) => {
                        self.suppress_failures = state.orig_suppress;
                    }
                    Frame::ConjExact(state) => {
                        self.suppress_failures = state.orig_suppress;
                    }
                    Frame::Lookahead { idx } => {
                        if (idx as usize) < self.s.lookahead_stack.len() {
                            self.s.lookahead_stack.truncate(idx as usize + 1);
                            let st = self.s.lookahead_stack.pop().unwrap();
                            self.restore_lookahead(DIAG, st);
                        }
                    }
                    Frame::FlagsUndoBegin => {
                        if let Some((pf, _)) = self.s.flags_open.pop() {
                            self.flags = pf;
                        }
                    }
                    Frame::FlagsUndoEnd { prev_flags, new_flags } => {
                        self.flags = new_flags;
                        self.s.flags_open.push((prev_flags, new_flags));
                    }
                    other => { let _ = self.pop_frame_side_state::<false>(other); }
                }
            }
        }
    }

    #[inline]
    fn match_lit(&mut self, lit: &str, pos: usize) -> Result<Option<usize>, RegexRuntimeError> {
        match_literal_budgeted(self.atom_ctx(), lit, pos, &mut self.step_budget)
    }

    #[inline]
    fn scan_fast_atom<const DIAG: bool>(&mut self, q: QuantSpec, pos: usize) -> Result<RepeatScanResult, RegexRuntimeError> {
        let atom = q.fast_atom.unwrap();
        let scan = scan_repeat_atom(self.module, self.atom_ctx(), atom, pos, q.max, &mut self.step_budget)?;
        if DIAG && scan.stopped_by_mismatch { self.note_failure_op(scan.end_pos, atom.to_op())?; }
        Ok(scan)
    }

    /// Shared atomic instruction executor used by both `exec.rs` and `ltm.rs`.
    #[inline]
    pub(super) fn exec_atomic_op<const LTM: bool, const DIAG: bool>(&mut self, op: Op, pos: usize) -> Result<AtomicOutcome, RegexRuntimeError> {
        let (matched, lit_kind) = match op {
            Op::LitAsciiByte(b) => (match_ascii_byte_budgeted(self.atom_ctx(), b, pos, &mut self.step_budget)?, AtomicLitKind::Literal),
            Op::Lit(lit_id) => (self.match_lit(self.module.lit(lit_id), pos)?, AtomicLitKind::Literal),
            Op::AnyChar => (next_unit_end_budgeted(self.input, pos, self.match_end, self.flags.ascii, &mut self.step_budget)?, AtomicLitKind::NonLiteral),
            Op::LogicalNewline => (match_logical_newline(self.input, self.match_end, pos, self.flags.ascii), AtomicLitKind::NonLiteral),
            Op::NotNewline => (match_not_newline(self.input, self.match_end, pos, self.flags.ascii, &mut self.step_budget)?, AtomicLitKind::NonLiteral),
            Op::Anchor(anchor) => (check_anchor(self.input, self.slice_ctx, anchor, pos, self.flags.ascii, &mut self.step_budget)?.then_some(pos), AtomicLitKind::ZeroWidth),
            Op::CharBuiltin(cls) | Op::BuiltinOrRule { class: cls, override_rid: None } => (match_builtin(self.input, self.match_end, self.slice_ctx, cls, pos, self.flags, &mut self.step_budget)?, AtomicLitKind::NonLiteral),
            Op::NegBuiltin(cls) => (match_neg_builtin(self.input, self.match_end, cls, pos, self.flags, &mut self.step_budget)?, AtomicLitKind::NonLiteral),
            Op::Class(id) => (match_char_set(self.atom_ctx(), &self.module.char_sets[id as usize], pos, &mut self.step_budget)?, AtomicLitKind::NonLiteral),
            Op::CompositeClass(id) => (match_composite_class(self.atom_ctx(), &self.module.composite_classes[id as usize], pos, &mut self.step_budget)?, AtomicLitKind::NonLiteral),
            Op::SigSpace { ws_rid: None } => return Ok(match match_default_ws(self.input, self.match_end, self.slice_ctx, pos, self.flags.ascii, &mut self.step_budget)? {
                Some(end) => AtomicOutcome::Matched { end, lit_kind: AtomicLitKind::NonLiteral },
                None => { if DIAG { self.note_failure_desc_ref(pos, "<ws>")?; } AtomicOutcome::Fail }
            }),
            Op::MatchParam(idx) => {
                let frame_arc = self.s.param_stack.last().and_then(|o| o.as_ref()).cloned();
                let Some(lit) = frame_arc.as_deref().and_then(|f| f.get(idx as usize)).map(String::as_str) else {
                    if !LTM && DIAG && self.can_note_failure(pos) { self.note_failure_desc_unchecked(pos, format!("${}", idx))?; }
                    return Ok(AtomicOutcome::Fail);
                };
                return Ok(match self.match_lit(lit, pos)? {
                    Some(end) => AtomicOutcome::Matched { end, lit_kind: AtomicLitKind::Literal },
                    None => { if DIAG && self.can_note_failure(pos) { self.note_failure_wrapped_unchecked(pos, '\'', lit, '\'')?; } AtomicOutcome::Fail }
                });
            }
            Op::Backref(idx) => {
                let Some(lit) = self.current_backref(idx as usize) else {
                    if LTM { return Ok(AtomicOutcome::UnsetBackref); }
                    if DIAG && self.can_note_failure(pos) { self.note_failure_desc_unchecked(pos, format!("${}", idx))?; }
                    return Ok(AtomicOutcome::Fail);
                };
                return Ok(match self.match_lit(lit, pos)? {
                    Some(end) => AtomicOutcome::Matched { end, lit_kind: AtomicLitKind::NonLiteral },
                    None => { if DIAG && self.can_note_failure(pos) { self.note_failure_desc_unchecked(pos, format!("'{}'", sanitize_display_snippet(lit)))?; } AtomicOutcome::Fail }
                });
            }
            Op::NamedBackref(name_id) => {
                if LTM {
                    return Ok(AtomicOutcome::UnsetBackref);
                }
                let Some(lit) = self.current_named_backref(name_id)? else {
                    if DIAG && self.can_note_failure(pos) {
                        self.note_failure_desc_unchecked(pos, format!("$<{}>", self.module.str_at(name_id)))?;
                    }
                    return Ok(AtomicOutcome::Fail);
                };
                return Ok(match self.match_lit(lit, pos)? {
                    Some(end) => AtomicOutcome::Matched { end, lit_kind: AtomicLitKind::NonLiteral },
                    None => { if DIAG && self.can_note_failure(pos) { self.note_failure_desc_unchecked(pos, format!("'{}'", sanitize_display_snippet(lit)))?; } AtomicOutcome::Fail }
                });
            }
            Op::ParamEq { index, rhs_is_param, positive, rhs } => {
                return Ok(if self.eval_param_eq(index, rhs_is_param, rhs, positive)? { AtomicOutcome::Matched { end: pos, lit_kind: AtomicLitKind::ZeroWidth } } else { AtomicOutcome::Fail });
            }
            Op::CallBuiltinSubrule { class, name_id, flags } => {
                let hit = match_builtin(self.input, self.match_end, self.slice_ctx, class, pos, self.flags, &mut self.step_budget)?;
                return Ok(if (flags & CALL_FLAG_ZERO_WIDTH) != 0 {
                    if hit.is_some() != ((flags & CALL_FLAG_NEGATED) != 0) { AtomicOutcome::Matched { end: pos, lit_kind: AtomicLitKind::ZeroWidth } } else { AtomicOutcome::Fail }
                } else if let Some(end) = hit {
                    AtomicOutcome::Matched { end, lit_kind: AtomicLitKind::NonLiteral }
                } else {
                    if !LTM && DIAG && self.can_note_failure(pos) { self.note_failure_wrapped_unchecked(pos, '<', self.module.str_at(name_id), '>')?; }
                    AtomicOutcome::Fail
                });
            }
            _ => unreachable!("non-atomic op passed to exec_atomic_op"),
        };
        match matched {
            Some(end) => Ok(AtomicOutcome::Matched { end, lit_kind }),
            None => { if DIAG { self.note_failure_op(pos, op)?; } Ok(AtomicOutcome::Fail) }
        }
    }

    pub(super) fn run_sub_region<const TRACE: bool, const FLAT: bool, const DIAG: bool>(
        &mut self, start_pc: Pc, start_pos: usize, target_end: Option<usize>,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        let barrier_fidx = check_u32_idx(self.s.frames.len())? as usize;
        check_u32_idx(self.s.sub_open.len())?;
        let delta = vec_push_delta_bytes(&self.s.frames).saturating_add(vec_push_delta_bytes(&self.s.sub_open));
        if delta > 0 { self.charge_alloc(delta)?; }
        let heights = self.open_heights();
        self.s.frames.push(Frame::SubVmBarrier { target_end, heights });
        self.s.sub_open.push(barrier_fidx);
        let res = self.run_loop::<TRACE, FLAT, DIAG>(start_pc, start_pos);
        if res.is_err() { self.unwind_frames_on_err::<DIAG>(barrier_fidx); self.truncate_open_heights(heights, false); }
        res
    }

    pub(super) fn run_sub_region_dynamic(&mut self, start_pc: Pc, start_pos: usize, target_end: Option<usize>) -> Result<MatchSignal, RegexRuntimeError> {
        if self.flat_spans { self.run_sub_region::<false, true, false>(start_pc, start_pos, target_end) }
        else if self.diag_enabled { self.run_sub_region::<false, false, true>(start_pc, start_pos, target_end) }
        else { self.run_sub_region::<false, false, false>(start_pc, start_pos, target_end) }
    }

    pub(super) fn run_subrule_from_ltm(&mut self, rid: RuleId, call_flags: u8, args: &[VmRuleArg], pos: usize) -> Result<MatchSignal, RegexRuntimeError> {
        if self.sub_vm_depth >= MAX_SUB_VM_DEPTH { return Err(RegexRuntimeError::MaxDepthExceeded); }
        self.sub_vm_depth += 1;
        let prev_trace = core::mem::replace(&mut self.trace_enabled, false);
        let heights = self.open_heights();
        let res = (|| {
            let barrier_fidx = check_u32_idx(self.s.frames.len())? as usize;
            check_u32_idx(self.s.sub_open.len())?;
            let delta = vec_push_delta_bytes(&self.s.frames).saturating_add(vec_push_delta_bytes(&self.s.sub_open));
            if delta > 0 { self.charge_alloc(delta)?; }
            self.s.frames.push(Frame::SubVmBarrier { target_end: None, heights });
            self.s.sub_open.push(barrier_fidx);
            let ret_pc = self.module.return_pc;
            debug_assert_eq!(self.module.ops[ret_pc as usize], Op::Return);
            let diag = self.diag_enabled && !self.flat_spans;
            let run = match self.enter_rule_call_dyn((false, diag), rid, call_flags, CallArgs::Explicit(args), pos, CallReturnTarget::Pc(ret_pc)) {
                Ok(Some(ep)) if self.flat_spans => self.run_loop::<false, true, false>(ep, pos),
                Ok(Some(ep)) if self.diag_enabled => self.run_loop::<false, false, true>(ep, pos),
                Ok(Some(ep)) => self.run_loop::<false, false, false>(ep, pos),
                Ok(None) => {
                    self.cleanup_frames_to(barrier_fidx); self.truncate_open_heights(heights, false);
                    Ok(if (call_flags & CALL_FLAG_NEGATED) != 0 { MatchSignal::Matched(pos) } else { MatchSignal::Fail })
                }
                Err(e) => Err(e),
            };
            if run.is_err() {
                if diag { self.unwind_frames_on_err::<true>(barrier_fidx); }
                else { self.unwind_frames_on_err::<false>(barrier_fidx); }
                self.truncate_open_heights(heights, false);
            }
            run
        })();
        self.trace_enabled = prev_trace;
        self.sub_vm_depth -= 1;
        res
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn alloc_lookbehind_vm(
        eng: &Vm<'a>, rem_depth: usize, pos: usize, has_backref: bool, has_named_br: bool,
        lb_params: Vec<Option<Arc<[String]>>>, lb_pos: Vec<PosEntry>,
        lb_caps: Vec<(u32, usize, usize)>, scratch: VmScratch,
    ) -> Box<Vm<'a>> {
        let mut sub = Box::new(Vm::with_scratch(
            eng.module, eng.input, eng.current_rule_id,
            VmLimits { step_budget: eng.step_budget, max_depth: rem_depth, alloc_budget: eng.alloc_budget.saturating_sub(eng.alloc_used) },
            VmMode::PLAIN, scratch,
        ));
        sub.flags = eng.flags;
        sub.match_end = pos.min(eng.match_end);
        sub.max_lookbehind_bytes = eng.max_lookbehind_bytes;
        sub.slice_ctx = eng.slice_ctx;
        sub.s.param_stack = lb_params;
        sub.record_pos_in_flat = eng.record_pos_in_flat || has_backref;
        sub.record_named_in_flat = eng.record_named_in_flat || has_named_br;
        sub.s.pos_trail = lb_pos;
        sub.s.cap_trail = lb_caps;
        sub.suppress_failures = 1;
        sub.sub_vm_depth = eng.sub_vm_depth.saturating_add(1);
        sub
    }

    #[cold]
    #[inline(never)]
    pub(super) fn match_lookbehind(&mut self, lb_id: u32, pos: usize) -> Result<bool, RegexRuntimeError> {
        if self.sub_vm_depth >= MAX_SUB_VM_DEPTH { return Err(RegexRuntimeError::MaxDepthExceeded); }
        let meta = self.module.lookbehinds[lb_id as usize];
        let rem_depth = self.max_depth.saturating_sub(self.rule_depth.saturating_add(1));
        if rem_depth == 0 { return Err(RegexRuntimeError::MaxDepthExceeded); }
        let prefix = &self.input[..pos];

        if !self.flags.ignore_case {
            if let Some(lit_id) = meta.lit_fast_id {
                let lit = self.module.lit(lit_id);
                self.tick()?;
                if self.flags.ascii {
                    if self.max_lookbehind_bytes.is_some_and(|c| lit.len() > c) || lit.len() > pos { return Ok(false); }
                    self.tick_n(lit.len() / 64)?;
                    return Ok(prefix.ends_with(lit));
                }
                if lit.is_empty() { return Ok(true); }
                if self.max_lookbehind_bytes.is_none_or(|c| lit.len() <= c) && lit.len() <= pos {
                    let mut flat_safe = true;
                    for (ci, chunk) in lit.as_bytes().chunks(64).enumerate() {
                        if ci > 0 { self.tick()?; }
                        if !chunk.iter().all(|&b| b < 0x80 && !matches!(b, b'\r' | b';' | b'K' | b'`')) { flat_safe = false; break; }
                    }
                    if flat_safe {
                        let start = pos - lit.len();
                        if !bytes_eq_budgeted(&prefix.as_bytes()[start..], lit.as_bytes(), &mut self.step_budget)
                            .map_err(|_| RegexRuntimeError::StepBudgetExceeded)?
                        {
                            return Ok(false);
                        }
                        if start == 0 || matches!((prefix[..start].chars().next_back(), lit.chars().next()), (Some(p), Some(f)) if is_guaranteed_grapheme_break(p, f)) {
                            return Ok(true);
                        }
                    }
                }
            }
        }

        let min_start = self.max_lookbehind_bytes.map_or(0, |c| pos.saturating_sub(c));
        let mut lb_pos = Vec::new();
        if let Some(max_idx) = meta.max_br {
            for slot in 0..=(max_idx as usize).min(255) {
                if let Some((s, e)) = self.current_backref_span(slot) {
                    self.charge_alloc(core::mem::size_of::<PosEntry>())?;
                    lb_pos.push(PosEntry { scope_id: 0, slot: slot as u16, start: s, end: e });
                }
            }
        }
        let needed_pos = lb_pos.len();
        let mut lb_caps: Vec<(u32, usize, usize)> = Vec::new();
        if meta.has_named_br {
            let base = self.cap_base.min(self.s.cap_trail.len());
            let mut seen_names: BTreeSet<u32> = BTreeSet::new();
            let mut scanned = 0usize;
            let mut idx = self.s.cap_trail.len();
            while idx > base {
                idx -= 1;
                scanned += 1;
                if (scanned & 63) == 0 { self.tick()?; }
                let (k_id, s, e) = self.s.cap_trail[idx];
                let base_id = cap_name_id(k_id);
                if !seen_names.contains(&base_id) {
                    let btree_cost = core::mem::size_of::<u32>().saturating_add(24);
                    self.charge_alloc(vec_push_delta_bytes(&lb_caps).saturating_add(btree_cost))?;
                    seen_names.insert(base_id);
                    lb_caps.push((k_id, s, e));
                }
            }
        }
        let needed_caps = lb_caps.len();
        let mut lb_params = match self.s.param_stack.last().cloned().flatten() {
            Some(frame) => { self.charge_alloc(core::mem::size_of::<Option<Arc<[String]>>>())?; vec![Some(frame)] }
            None => Vec::new(),
        };
        let mut sub_scratch = Box::new(VmScratch::default());
        let mut try_start = |eng: &mut Vm<'a>, start: usize| -> Result<bool, RegexRuntimeError> {
            eng.tick()?;
            let mut sub = Self::alloc_lookbehind_vm(
                eng, rem_depth, pos, meta.max_br.is_some(), meta.has_named_br,
                core::mem::take(&mut lb_params), core::mem::take(&mut lb_pos),
                core::mem::take(&mut lb_caps), core::mem::take(&mut *sub_scratch),
            );
            let res = sub.run_sub_region::<false, false, false>(meta.body_pc, start, Some(pos));
            eng.step_budget = sub.step_budget;
            let sub_alloc = sub.alloc_used;
            sub.s.pos_trail.truncate(needed_pos);
            sub.s.cap_trail.truncate(needed_caps);
            lb_pos = core::mem::take(&mut sub.s.pos_trail);
            lb_caps = core::mem::take(&mut sub.s.cap_trail);
            lb_params = core::mem::take(&mut sub.s.param_stack);
            *sub_scratch = sub.into_scratch();
            eng.charge_alloc(sub_alloc)?;
            Ok(matches!(res?, MatchSignal::Matched(e) if e == pos))
        };

        let floor_boundary = |mut idx: usize| { while idx > 0 && !prefix.is_char_boundary(idx) { idx -= 1; } idx };
        let ascii_fast = self.flags.ascii || (pos.saturating_sub(min_start) <= 256 && {
            let ws = floor_boundary(min_start.saturating_sub(1));
            self.tick_n(pos.saturating_sub(ws) / 64)?;
            is_flat_ascii(&prefix[ws..pos])
        });
        if ascii_fast {
            for start in core::iter::once(pos).chain(prefix.char_indices().rev().map(|(i, _)| i).take_while(|&i| i >= min_start)) {
                if try_start(self, start)? { return Ok(true); }
            }
        } else {
            let resync_floor = floor_boundary(self.max_lookbehind_bytes.map_or(0, |c| min_start.saturating_sub(c)));
            let scan = resync_grapheme_start_budgeted(prefix, resync_floor, floor_boundary(min_start), &mut self.step_budget)?;
            let (mut starts, mut cur, mut fwd) = (Vec::new(), scan, 0usize);
            while cur < pos {
                if cur >= min_start { self.charge_alloc(core::mem::size_of::<usize>())?; starts.push(cur); }
                match next_grapheme_end_budgeted(prefix, cur, &mut fwd, &mut self.step_budget).map_err(|_| RegexRuntimeError::StepBudgetExceeded)? {
                    Some(next) => cur = next,
                    None => break,
                }
            }
            self.charge_alloc(core::mem::size_of::<usize>())?;
            starts.push(pos);
            for &start in starts.iter().rev() { if try_start(self, start)? { return Ok(true); } }
        }
        Ok(false)
    }

    #[cold]
    #[inline(never)]
    fn push_call_diag_infallible(&mut self, diag: bool, zero_width: bool, rid: RuleId, pos: usize) {
        let rule = self.module.rule(rid);
        let entry = RuleCallDiag {
            outer_furthest_pos: self.furthest_pos,
            outer_furthest_rule: if diag { core::mem::replace(&mut self.furthest_rule, rule.name_id) } else { 0 },
            outer_furthest_expected: if diag { self.furthest_expected.take() } else { None },
            saved_committed: (diag && zero_width).then(|| self.committed_fail.clone()),
            saved_goal: (diag && zero_width).then(|| self.goal_fail.clone()),
            prev_goal_seq: self.goal_fail_seq,
        };
        if diag { self.furthest_pos = pos; }
        self.s.call_diag_stack.push(entry);
    }

    fn enter_rule_call_dyn(
        &mut self, trace_diag: (bool, bool), rid: RuleId, call_flags: u8,
        args: CallArgs<'_>, pos: usize, return_target: CallReturnTarget,
    ) -> Result<Option<Pc>, RegexRuntimeError> {
        match trace_diag {
            (true, true) => self.enter_rule_call::<true, true>(rid, call_flags, args, pos, return_target),
            (false, true) => self.enter_rule_call::<false, true>(rid, call_flags, args, pos, return_target),
            (true, false) => self.enter_rule_call::<true, false>(rid, call_flags, args, pos, return_target),
            (false, false) => self.enter_rule_call::<false, false>(rid, call_flags, args, pos, return_target),
        }
    }

    fn enter_rule_call<const TRACE: bool, const DIAG: bool>(
        &mut self, rid: RuleId, call_flags: u8, args: CallArgs<'_>,
        pos: usize, return_target: CallReturnTarget,
    ) -> Result<Option<Pc>, RegexRuntimeError> {
        if self.rule_depth >= self.max_depth { return Err(RegexRuntimeError::MaxDepthExceeded); }
        let (silent, zero_width, negated, ws_wrapper) = (
            (call_flags & CALL_FLAG_SILENT) != 0, (call_flags & CALL_FLAG_ZERO_WIDTH) != 0,
            (call_flags & CALL_FLAG_NEGATED) != 0, (call_flags & CALL_FLAG_WS_WRAPPER) != 0,
        );
        let rule = self.module.rule(rid);
        let no_args = match args {
            CallArgs::Forward => self.s.param_stack.last().is_none_or(Option::is_none),
            CallArgs::Explicit(a) => a.is_empty(),
        };
        if !zero_width && !negated && !DIAG && !TRACE && !ws_wrapper && no_args && self.module.use_first_sets
            && !first_set_may_match_at(self.input, self.match_end, rule.first_set, pos)
        {
            return Ok(None);
        }
        let Some(eval_args) = self.eval_param_frame(args)? else { return Ok(None) };

        // Pre-check all stack indices and combined allocation deltas before mutating VM state.
        let need_diag_slot = DIAG || TRACE;
        let diag_idx = if need_diag_slot { check_u32_idx(self.s.call_diag_stack.len())? } else { DIAG_NONE };
        let call_idx = check_u32_idx(self.s.call_stack.len())?;
        let fidx = check_u32_idx(self.s.frames.len())? as usize;
        check_u32_idx(self.s.sub_open.len())?;
        let total_delta = (if need_diag_slot { vec_push_delta_bytes(&self.s.call_diag_stack) } else { 0 })
            .saturating_add(vec_push_delta_bytes(&self.s.param_stack))
            .saturating_add(vec_push_delta_bytes(&self.s.call_stack))
            .saturating_add(vec_push_delta_bytes(&self.s.frames))
            .saturating_add(vec_push_delta_bytes(&self.s.sub_open));
        if TRACE && self.trace_enabled && !silent {
            self.push_trace(TraceEvent {
                kind: TraceEventKind::Enter, rule: self.module.str_at(rule.name_id).to_string(),
                depth: self.rule_depth + 1, offset: pos, end: pos,
                detail: self.module.str_at(rule.source_id).to_string(), captures: BTreeMap::new(),
                steps_used: 0, alloc_bytes: 0,
            })?;
        }
        if total_delta > 0 { self.charge_alloc(total_delta)?; }
        if need_diag_slot { self.push_call_diag_infallible(DIAG, zero_width, rid, pos); }

        let sub_mark = self.mark();
        let prev_flags = core::mem::replace(&mut self.flags, rule.flags);
        self.cap_start_override = None; self.cap_end_override = None;
        let prev_rule_id = core::mem::replace(&mut self.current_rule_id, rid);
        let prev_pos_base = core::mem::replace(&mut self.pos_base, sub_mark.pos_len as usize) as u32;
        let prev_cap_base = core::mem::replace(&mut self.cap_base, sub_mark.cap_len as usize) as u32;
        let prev_pos_scope = core::mem::replace(&mut self.active_pos_scope, 0);
        self.next_pos_scope = 1;
        let prev_record_pos = core::mem::replace(&mut self.record_pos_in_flat, rule.has_backrefs);
        let prev_record_named = core::mem::replace(&mut self.record_named_in_flat, rule.has_named_backrefs);
        self.rule_depth += 1;
        self.s.param_stack.push(eval_args);
        if negated || ws_wrapper { self.suppress_failures += 1; }
        let heights = self.open_heights();
        self.s.call_stack.push(RuleCallFrame {
            rid, call_flags, prev_flags, prev_record_pos, prev_record_named, prev_rule_id, prev_pos_base, prev_cap_base, prev_pos_scope, diag_idx, start_pos: pos, return_target, sub_mark, heights,
        });
        self.s.frames.push(Frame::RuleCall { call_idx });
        self.s.sub_open.push(fidx);
        Ok(Some(rule.entry_pc))
    }

    #[inline]
    fn restore_rule_call_state(&mut self, s: RuleCallFrame) {
        self.truncate_open_heights(s.heights, false);
        if (s.call_flags & (CALL_FLAG_NEGATED | CALL_FLAG_WS_WRAPPER)) != 0 { self.suppress_failures -= 1; }
        self.rule_depth -= 1; self.s.param_stack.pop();
        self.pos_base = s.prev_pos_base as usize; self.cap_base = s.prev_cap_base as usize;
        self.active_pos_scope = s.prev_pos_scope;
        self.next_pos_scope = s.sub_mark.next_pos_scope;
        self.record_pos_in_flat = s.prev_record_pos; self.record_named_in_flat = s.prev_record_named;
        self.flags = s.prev_flags; self.cap_start_override = s.sub_mark.cap_start();
        self.cap_end_override = s.sub_mark.cap_end(); self.current_rule_id = s.prev_rule_id;
    }

    #[cold]
    #[inline(never)]
    fn pop_call_diag(&mut self, diag: bool, s: RuleCallFrame) -> (usize, u32, OptExpected, u64) {
        if s.diag_idx == DIAG_NONE { return (s.start_pos, 0, None, 0); }
        let d = self.s.call_diag_stack.pop().unwrap();
        let sfp = self.furthest_pos;
        let sfr = if diag { core::mem::replace(&mut self.furthest_rule, d.outer_furthest_rule) } else { 0 };
        let sfe = if diag { core::mem::replace(&mut self.furthest_expected, d.outer_furthest_expected) } else { None };
        if diag {
            self.furthest_pos = d.outer_furthest_pos;
            if let Some(prev_cf) = d.saved_committed { self.committed_fail = prev_cf; }
            if let Some(prev_gf) = d.saved_goal { self.goal_fail = prev_gf; }
        }
        (sfp, sfr, sfe, d.prev_goal_seq)
    }

    #[cold]
    #[inline(never)]
    fn finish_rule_call_cst(&mut self, trace: bool, s: RuleCallFrame, node_start: usize, node_end: usize) -> Result<(), RegexRuntimeError> {
        let (cap_start, child_start) = (s.sub_mark.cap_len as usize, s.sub_mark.child_len as usize);
        let ns_u32 = u32::try_from(node_start)
            .map_err(|_| RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize))?;
        let ne_u32 = u32::try_from(node_end)
            .map_err(|_| RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize))?;
        let mut cap_count = 0usize;
        for &(k_id, cs, ce) in &self.s.cap_trail[cap_start..] {
            if is_implicit_builtin_cap(k_id) {
                continue;
            }
            if cs > u32::MAX as usize || ce > u32::MAX as usize {
                return Err(RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize));
            }
            cap_count += 1;
        }
        let child_count = self.s.child_stage.len().saturating_sub(child_start);
        let first_cap = check_u32_idx(self.s.cst_caps.len())?;
        let first_child = check_u32_idx(self.s.cst_child_refs.len())?;
        let node_idx = check_u32_idx(self.s.cst_nodes.len())?;
        let cap_count_u32 = u32::try_from(cap_count)
            .map_err(|_| RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize))?;
        let child_count_u32 = u32::try_from(child_count)
            .map_err(|_| RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize))?;
        if first_cap.checked_add(cap_count_u32).is_none()
            || first_child.checked_add(child_count_u32).is_none()
        {
            return Err(RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize));
        }
        let rule_name_id = self.module.rule(s.rid).name_id;
        if trace && self.trace_enabled {
            let rule_name = self.module.str_at(rule_name_id);
            self.push_trace_from_cap_slice(
                TraceEventKind::Match,
                rule_name,
                self.rule_depth + 1,
                node_start,
                node_end,
                cap_start,
            )?;
        }
        let growth = vec_push_delta_bytes(&self.s.cst_nodes)
            .saturating_add(vec_extend_delta_bytes(&self.s.cst_child_refs, child_count))
            .saturating_add(vec_extend_delta_bytes(&self.s.cst_caps, cap_count))
            .saturating_add(if child_count == 0 { vec_push_delta_bytes(&self.s.child_stage) } else { 0 });
        if growth > 0 {
            self.charge_alloc(growth)?;
        }
        if cap_count > 0 {
            self.s.cst_caps.reserve(cap_count);
            for &(k_id, cs, ce) in &self.s.cap_trail[cap_start..] {
                if is_implicit_builtin_cap(k_id) {
                    continue;
                }
                self.s.cst_caps.push(FlatCap {
                    name_id: k_id,
                    start: cs as u32,
                    end: ce as u32,
                });
            }
        }
        self.s.cap_trail.truncate(cap_start);
        self.s.pos_trail.truncate(s.sub_mark.pos_len as usize);
        self.s.alias_undo.truncate(s.sub_mark.alias_undo_len as usize);
        if child_count > 0 {
            self.s
                .cst_child_refs
                .extend_from_slice(&self.s.child_stage[child_start..]);
            self.s.child_stage.truncate(child_start);
        }
        self.s.cst_nodes.push(FlatCstNode {
            rule_id: s.rid.0,
            alias_id: FLAT_ALIAS_NONE,
            start: ns_u32,
            end: ne_u32,
            first_child,
            child_count: child_count_u32,
            first_cap,
            cap_count: cap_count_u32,
        });
        check_u32_idx(self.s.child_stage.len())?;
        self.s.child_stage.push(node_idx);
        self.push_cap(rule_name_id, node_start, node_end)
    }

    #[cold]
    #[inline(never)]
    fn fail_rule_call_diag_trace(&mut self, trace: bool, diag: bool, s: RuleCallFrame) -> Result<(), RegexRuntimeError> {
        let (silent, zero_width, negated, ws_wrapper) = (
            (s.call_flags & CALL_FLAG_SILENT) != 0, (s.call_flags & CALL_FLAG_ZERO_WIDTH) != 0,
            (s.call_flags & CALL_FLAG_NEGATED) != 0, (s.call_flags & CALL_FLAG_WS_WRAPPER) != 0,
        );
        let (sub_fp, sub_fr, sub_fe, prev_goal_seq) = self.pop_call_diag(diag, s);
        let rule_name = self.module.str_at(self.module.rule(s.rid).name_id);
        if zero_width {
            if !negated && diag && self.can_note_failure(s.start_pos) { self.note_failure_wrapped_unchecked(s.start_pos, '<', rule_name, '>')?; }
            return Ok(());
        }
        if ws_wrapper {
            if diag { self.note_failure_desc_ref(s.start_pos, "<ws>")?; }
            return Ok(());
        }
        let sub_fe_slice: &[String] = sub_fe.as_deref().map_or(&[], Vec::as_slice);
        if diag && self.suppress_failures == 0 {
            if !sub_fe_slice.is_empty() { self.merge_furthest(sub_fp, sub_fr, sub_fe.clone())?; }
            else if self.can_note_failure(s.start_pos) { self.note_failure_wrapped_unchecked(s.start_pos, '<', rule_name, '>')?; }
        }
        if trace && self.trace_enabled && !silent {
            let goal_detail = (self.goal_fail_seq != prev_goal_seq).then(|| {
                self.goal_fail.as_ref().and_then(|gf| {
                    (gf.rule == rule_name && gf.offset >= sub_fp.max(s.start_pos)).then(|| {
                        let (ol, oc) = line_col_at(self.input, gf.open_offset);
                        (gf.offset, format!("expected closing {} (to match {} at line {}:{})", gf.goal_desc, gf.open_desc, ol, oc))
                    })
                })
            }).flatten();
            let (fail_end, detail) = match goal_detail {
                Some(pair) => pair,
                None if sub_fe_slice.is_empty() => (sub_fp.max(s.start_pos), String::new()),
                None => {
                    let est_detail = sub_fe_slice.iter().fold(
                        9usize.saturating_add(sub_fe_slice.len().saturating_sub(1).saturating_mul(4)),
                        |acc, item| acc.saturating_add(item.len()),
                    );
                    let est_total = self.alloc_used
                        .saturating_add(rule_name.len())
                        .saturating_add(est_detail)
                        .saturating_add(96);
                    if est_total > self.alloc_budget {
                        return Err(RegexRuntimeError::OutputLimitExceeded(self.alloc_budget));
                    }
                    (sub_fp.max(s.start_pos), format!("expected {}", sub_fe_slice.join(" or ")))
                }
            };
            self.push_trace(TraceEvent { kind: TraceEventKind::Fail, rule: rule_name.to_string(), depth: self.rule_depth + 1, offset: s.start_pos, end: fail_end, detail, captures: BTreeMap::new(), steps_used: 0, alloc_bytes: 0 })?;
        }
        Ok(())
    }

    #[inline]
    fn return_rule_call<const TRACE: bool, const FLAT: bool, const DIAG: bool>(&mut self, barrier_fidx: usize, call_idx: u32, pos: usize) -> Result<StepControl, RegexRuntimeError> {
        self.cleanup_frames_above::<DIAG>(barrier_fidx)?;
        self.s.frames.pop();
        let s = self.s.call_stack[call_idx as usize];
        self.s.call_stack.truncate(call_idx as usize);
        let (sub_cs, sub_ce) = (self.cap_start_override, self.cap_end_override);
        self.restore_rule_call_state(s);

        let (silent, zero_width, negated, ws_wrapper) = (
            (s.call_flags & CALL_FLAG_SILENT) != 0, (s.call_flags & CALL_FLAG_ZERO_WIDTH) != 0,
            (s.call_flags & CALL_FLAG_NEGATED) != 0, (s.call_flags & CALL_FLAG_WS_WRAPPER) != 0,
        );
        if DIAG || TRACE {
            let (sub_fp, sub_fr, sub_fe, _) = self.pop_call_diag(DIAG, s);
            if DIAG && !zero_width && self.suppress_failures == 0 && !ws_wrapper && sub_fp > pos && sub_fe.as_deref().is_some_and(|v| !v.is_empty()) {
                self.merge_furthest(sub_fp, sub_fr, sub_fe)?;
            }
        }
        if zero_width {
            self.rewind(s.sub_mark);
            return Ok(if negated { StepControl::Unwind(MatchSignal::Fail) } else {
                let CallReturnTarget::Pc(ret_pc) = s.return_target else { unreachable!() };
                StepControl::Next(ret_pc, s.start_pos)
            });
        }
        if silent {
            self.rewind(s.sub_mark);
        } else {
            let ns = sub_cs.unwrap_or(s.start_pos).clamp(s.start_pos, pos);
            let ne = sub_ce.unwrap_or(pos).clamp(ns, pos);
            if FLAT {
                self.s.pos_trail.truncate(s.sub_mark.pos_len as usize);
                self.s.cap_trail.truncate(s.sub_mark.cap_len as usize);
                if self.record_named_in_flat {
                    let rule_name_id = self.module.rule(s.rid).name_id;
                    self.push_cap(rule_name_id, ns, ne)?;
                }
                self.push_highlight_span(s.rid, self.rule_depth + 1, ns, ne)?;
            } else {
                self.finish_rule_call_cst(TRACE, s, ns, ne)?;
            }
        }
        let next_pc = match s.return_target {
            CallReturnTarget::Pc(ret_pc) => ret_pc,
            CallReturnTarget::GoalAfterOpenWs(inner_fidx) => {
                let idx = inner_fidx as usize;
                let Frame::GoalInInner(state) = &mut self.s.frames[idx] else { unreachable!() };
                state.in_inner = true;
                let inner_pc = self.module.goal_meta[state.meta_id as usize].inner_pc;
                self.push_sub_open(idx)?;
                inner_pc
            }
            CallReturnTarget::GoalBeforeCloseWs(close_fidx) => {
                let idx = close_fidx as usize;
                let Frame::GoalTryClose { meta_id, before_goal, in_goal, .. } = &mut self.s.frames[idx] else { unreachable!() };
                *before_goal = pos; *in_goal = true;
                let goal_pc = self.module.goal_meta[*meta_id as usize].goal_pc;
                self.push_sub_open(idx)?;
                goal_pc
            }
        };
        Ok(StepControl::Next(next_pc, pos))
    }

    // -------------------------------------------------------------------------
    // Cold outlined handlers (kept out of `run_loop<TRACE, FLAT, DIAG>`).
    // -------------------------------------------------------------------------

    #[cold]
    #[inline(never)]
    fn push_fast_atom_multibyte_greedy(&mut self, qid: u32, atom: RepeatAtom, start_pos: usize, count: usize) -> Result<(), RegexRuntimeError> {
        let offsets = collect_repeat_atom_offsets(self.module, self.atom_ctx(), atom, start_pos, count, &mut self.step_budget, &mut self.alloc_used)?;
        let mark = self.mark();
        let mut state = self.take_quant_greedy_state(qid, count, offsets[count], mark, QuantSimpleGreedyPhase::BacktrackK, self.open_heights())?;
        for p in offsets { self.charge_vec_push(&state.checkpoints)?; state.checkpoints.push((p, mark)); }
        state.try_idx = count;
        self.push_frame(Frame::QuantSimpleGreedy(state))?;
        Ok(())
    }

    fn take_quant_greedy_state(&mut self, qid: u32, count: usize, cur_pos: usize, iter_mark: Mark, phase: QuantSimpleGreedyPhase, heights: OpenStackHeights) -> Result<Box<QuantGreedyState>, RegexRuntimeError> {
        let entry_commit_guards = self.commit_guard_count;
        let mut state = match self.s.quant_greedy_pool.pop() {
            Some(mut r) => { r.checkpoints.clear(); r }
            None => { self.charge_alloc(core::mem::size_of::<QuantGreedyState>())?; Box::new(QuantGreedyState { qid, count, cur_pos, iter_mark, phase, heights, checkpoints: Vec::new(), try_idx: 0, entry_commit_guards }) }
        };
        state.qid = qid; state.count = count; state.cur_pos = cur_pos;
        state.iter_mark = iter_mark; state.phase = phase; state.heights = heights;
        state.try_idx = 0; state.entry_commit_guards = entry_commit_guards;
        Ok(state)
    }

    #[cold]
    #[inline(never)]
    fn exec_commit(&mut self, trace: bool, diag: bool, is_rule_cut: bool, pos: usize) -> Result<(), RegexRuntimeError> {
        if let Some(Frame::CommitGuard { is_rule_cut: prev, cut_pos, .. }) = self.s.frames.last_mut() {
            if *cut_pos == pos { *prev |= is_rule_cut; return Ok(()); }
        }
        check_u32_idx(self.s.frames.len())?;
        let diag_bytes = if diag { core::mem::size_of::<CommitSavedDiag>() } else { 0 };
        let total_bytes = vec_push_delta_bytes(&self.s.frames).saturating_add(diag_bytes);
        if trace && self.trace_enabled {
            self.push_trace_from_trail(TraceEventKind::Cut, "<cut>", self.rule_depth, pos, pos, if is_rule_cut { "::: rule commit".into() } else { ":: alt commit".into() })?;
        }
        if total_bytes > 0 { self.charge_alloc(total_bytes)?; }
        let saved_diag = diag.then(|| {
            let cur_rn = self.current_rule_name_id();
            let sd = CommitSavedDiag {
                furthest_pos: self.furthest_pos,
                furthest_rule: core::mem::replace(&mut self.furthest_rule, cur_rn),
                furthest_expected: self.furthest_expected.take(),
            };
            self.furthest_pos = pos;
            Box::new(sd)
        });
        self.s.frames.push(Frame::CommitGuard { is_rule_cut, cut_pos: pos, saved_diag });
        self.commit_guard_count += 1;
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn exec_named_cap_begin(&mut self, name_id: u32, pos: usize) -> Result<(), RegexRuntimeError> {
        let mark = self.mark();
        push_billed(&mut self.s.named_open, NamedOpenEntry { name_id, start_pos: pos, begin_child_len: mark.child_len as usize }, &mut self.alloc_used, self.alloc_budget, true)?;
        self.push_frame(Frame::NamedCapUndoBegin { mark })?;
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn exec_named_cap_end(&mut self, pos: usize) -> Result<(), RegexRuntimeError> {
        let entry = self.s.named_open.pop().unwrap();
        let (cap_mark, alias_undo_len) = (self.mark(), self.s.alias_undo.len());
        if !is_implicit_builtin_cap(entry.name_id) {
            for idx in entry.begin_child_len..self.s.child_stage.len() {
                let nid = self.s.child_stage[idx];
                if self.s.cst_nodes[nid as usize].alias_id == FLAT_ALIAS_NONE {
                    check_u32_idx(self.s.alias_undo.len())?;
                    let delta = vec_push_delta_bytes(&self.s.alias_undo);
                    if delta > 0 {
                        self.charge_alloc(delta)?;
                    }
                    self.s.cst_nodes[nid as usize].alias_id = entry.name_id;
                    self.s.alias_undo.push(nid);
                }
            }
        }
        self.push_cap(entry.name_id, entry.start_pos, pos)?;
        self.charge_alloc(core::mem::size_of::<NamedCapUndoEndState>())?;
        self.push_frame(Frame::NamedCapUndoEnd(Box::new(NamedCapUndoEndState { entry, cap_mark, alias_undo_len })))?;
        Ok(())
    }

    #[inline]
    fn filter_dispatch_survivors<const TRACE: bool, const DIAG: bool>(
        &mut self, d64: Option<&super::ir::Dispatch64>, bytes: &[u8], pos: usize, count: usize,
        mut get_first_set: impl FnMut(&BytecodeModule, usize) -> crate::regex::compiled::FirstSet,
    ) -> Result<SurvivorFilter, RegexRuntimeError> {
        if !self.module.use_first_sets || count == 0 || (TRACE && self.trace_enabled) {
            return Ok(SurvivorFilter::All);
        }
        if let Some(d64) = d64 {
            let mask = d64.survivors_mask(&bytes[..self.match_end], pos);
            return Ok(match mask.count_ones() {
                0 if !DIAG => SurvivorFilter::None,
                1 if !DIAG => SurvivorFilter::Single(mask.trailing_zeros() as usize),
                0 => SurvivorFilter::All,
                _ => SurvivorFilter::Mask(mask),
            });
        }
        let (mut sc, mut last_i) = (0usize, 0usize);
        for i in 0..count {
            if i & 63 == 0 { self.tick()?; }
            if first_set_may_match_at(self.input, self.match_end, get_first_set(self.module, i), pos) { last_i = i; sc += 1; }
        }
        Ok(match sc {
            0 if !DIAG => SurvivorFilter::None,
            1 if !DIAG => SurvivorFilter::Single(last_i),
            0 => SurvivorFilter::All,
            _ => SurvivorFilter::ScanVec,
        })
    }

    fn run_ltm_dfa_at(&mut self, dfa_id: u32, pos: usize) -> Result<DfaExec, RegexRuntimeError> {
        let dfa = &self.module.ltm_dfas[dfa_id as usize];
        if self.s.dfa_scratch.is_none() {
            let next = self.alloc_used.saturating_add(core::mem::size_of::<DfaScratch>());
            if next > self.alloc_budget {
                return Ok(DfaExec::FallbackToVm(DfaFallbackReason::DfaFallbackTransition));
            }
            self.alloc_used = next;
            self.s.dfa_scratch = Some(Box::new(DfaScratch::default()));
        }
        let inp = self.dfa_input(self.rule_depth);
        let ds = self.s.dfa_scratch.as_deref_mut().unwrap();
        run_ltm_dfa(dfa, inp, pos, &mut self.step_budget, &mut self.alloc_used, self.alloc_budget, ds)
    }

    #[inline]
    pub(super) fn run_direct_proto_dfa(&mut self, dfa_id: u32, pos: usize) -> Result<DirectProtoExec, RegexRuntimeError> {
        if let Some(t) = self.telemetry.as_deref_mut() {
            t.dfa_attempts = t.dfa_attempts.saturating_add(1);
        }
        let dfa = &self.module.ltm_dfas[dfa_id as usize];
        let inp = self.dfa_input(0);
        match run_ltm_dfa_winner(dfa, inp, pos, &mut self.step_budget)? {
            DfaWinner::NoMatch => {
                if let Some(t) = self.telemetry.as_deref_mut() {
                    t.dfa_no_match = t.dfa_no_match.saturating_add(1);
                }
                Ok(DirectProtoExec::NoMatch)
            }
            DfaWinner::Winner { branch, end, unique } => {
                let meta = dfa.branch_meta[branch];
                if meta.is_pure_flat() {
                    if let Some(t) = self.telemetry.as_deref_mut() {
                        t.dfa_fast_pure = t.dfa_fast_pure.saturating_add(1);
                    }
                    Ok(DirectProtoExec::PureTerminal { cand_rid: meta.proto_rule_id(), end })
                } else if unique || meta.is_infallible() {
                    if let Some(t) = self.telemetry.as_deref_mut() {
                        t.dfa_fast_single = t.dfa_fast_single.saturating_add(1);
                    }
                    Ok(DirectProtoExec::SingleTail { cand_rid: meta.proto_rule_id() })
                } else {
                    if self.telemetry.is_some() {
                        self.record_telemetry_fallback(
                            DfaSiteInspectKind::ProtoDispatch,
                            pos,
                            DfaFallbackReason::DfaFallbackTransition,
                        );
                    }
                    Ok(DirectProtoExec::FallbackToVm)
                }
            }
            DfaWinner::FallbackToVm(reason) => {
                if self.telemetry.is_some() {
                    self.record_telemetry_fallback(DfaSiteInspectKind::ProtoDispatch, pos, reason);
                }
                Ok(DirectProtoExec::FallbackToVm)
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn enter_dfa_ranked_alt(&mut self, diag: bool, target: ProbeTarget, join: Pc, pos: usize) -> Result<StepControl, RegexRuntimeError> {
        let cur_rid = self.current_rule_id;
        let touched_len = {
            let ds = self.s.dfa_scratch.as_deref_mut().unwrap();
            if ds.touched.len() > 1 { ds.sort_touched(); }
            ds.touched.len()
        };
        let first_idx = self.s.dfa_scratch.as_deref().unwrap().touched[0] as usize;
        let ranked_start = check_u32_idx(self.s.ranked_buf.len())?;
        let ranked_len = if touched_len > 1 {
            let len = check_u32_idx(touched_len)?;
            if ranked_start.checked_add(len).is_none() { return Err(RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize)); }
            for i in 0..touched_len {
                let bi = self.s.dfa_scratch.as_deref().unwrap().touched[i] as usize;
                let val = if matches!(target, ProbeTarget::Proto(_)) { self.module.proto_candidates(cur_rid)[bi].0 } else { bi as u32 };
                if let Err(e) = push_billed(&mut self.s.ranked_buf, val, &mut self.alloc_used, self.alloc_budget, true) {
                    self.s.ranked_buf.truncate(ranked_start as usize);
                    return Err(e);
                }
            }
            len
        } else { 0 };
        let diag_idx = if diag { self.push_alt_diag::<true>()? } else { DIAG_NONE };
        let source = match target {
            ProbeTarget::Proto(after_cand_pc) => AltSource::Proto { after_cand_pc, ranked_start, ranked_len },
            ProbeTarget::Alt(table_id) => AltSource::Longest { table_id, ranked_start, ranked_len },
        };
        self.push_alt_frame(AltFrame {
            source, join, next_idx: u32::from(ranked_len != 0), diag_idx, start_pos: pos,
            mark: self.mark(), body_matched: false, k_cut_alt: false,
        })?;
        match target {
            ProbeTarget::Proto(after_cand_pc) => {
                let cid = self.module.proto_candidates(cur_rid)[first_idx];
                Ok(self.enter_rule_call_dyn((false, diag), cid, 0, CallArgs::Forward, pos, CallReturnTarget::Pc(after_cand_pc))?
                    .map_or(StepControl::Unwind(MatchSignal::Fail), |ep| StepControl::Next(ep, pos)))
            }
            ProbeTarget::Alt(table_id) => Ok(StepControl::Next(self.module.alt_tables[table_id as usize].branches[first_idx], pos)),
        }
    }

    #[inline(always)]
    fn try_ltm_dfa_fast_path<const IS_PROTO: bool, const TRACE: bool, const FLAT: bool, const DIAG: bool>(
        &mut self, dfa_id: u32, target: ProbeTarget, join: Pc, pos: usize,
    ) -> Result<Option<StepControl>, RegexRuntimeError> {
        let site_kind = if IS_PROTO {
            DfaSiteInspectKind::ProtoDispatch
        } else {
            DfaSiteInspectKind::AltLongest
        };
        if let Some(t) = self.telemetry.as_deref_mut() {
            t.dfa_attempts = t.dfa_attempts.saturating_add(1);
        }
        let suppress_ok = !DIAG || self.suppress_failures > 0;
        let finish_pure = |vm: &mut Vm<'a>, meta: BranchMeta, end: usize| -> Result<Option<StepControl>, RegexRuntimeError> {
            if IS_PROTO {
                if FLAT && !DIAG && meta.is_pure_flat() {
                    vm.push_highlight_span(meta.proto_rule_id(), vm.rule_depth + 1, pos, end)?;
                    return Ok(Some(StepControl::Next(join, end)));
                }
            } else {
                if (if FLAT { meta.is_pure_flat() } else { meta.is_pure_cst() }) && suppress_ok {
                    return Ok(Some(StepControl::Next(join, end)));
                }
                if FLAT && !DIAG {
                    if let Some(rid) = meta.single_rule_span() {
                        vm.push_highlight_span(rid, vm.rule_depth + 1, pos, end)?;
                        return Ok(Some(StepControl::Next(join, end)));
                    }
                }
            }
            Ok(None)
        };
        let enter_single = |vm: &mut Vm<'a>, branch: usize, meta: BranchMeta| -> Result<StepControl, RegexRuntimeError> {
            if IS_PROTO {
                Ok(vm.enter_rule_call::<TRACE, DIAG>(meta.proto_rule_id(), 0, CallArgs::Forward, pos, CallReturnTarget::Pc(join))?
                    .map_or(StepControl::Unwind(MatchSignal::Fail), |ep| StepControl::Next(ep, pos)))
            } else {
                let ProbeTarget::Alt(table_id) = target else { unreachable!() };
                Ok(StepControl::Next(vm.module.alt_tables[table_id as usize].branches[branch], pos))
            }
        };

        if self.flags.ratchet && suppress_ok {
            let (dfa, inp, saved_budget) = (&self.module.ltm_dfas[dfa_id as usize], self.dfa_input(self.rule_depth), self.step_budget);
            match run_ltm_dfa_winner(dfa, inp, pos, &mut self.step_budget)? {
                DfaWinner::NoMatch => {
                    if let Some(t) = self.telemetry.as_deref_mut() {
                        t.dfa_no_match = t.dfa_no_match.saturating_add(1);
                    }
                    return Ok(Some(StepControl::Unwind(MatchSignal::Fail)));
                }
                DfaWinner::Winner { branch, end, unique } => {
                    let meta = dfa.branch_meta[branch];
                    if let Some(ctrl) = finish_pure(self, meta, end)? {
                        if let Some(t) = self.telemetry.as_deref_mut() {
                            t.dfa_fast_pure = t.dfa_fast_pure.saturating_add(1);
                        }
                        return Ok(Some(ctrl));
                    }
                    if meta.is_infallible() || (unique && !DIAG) {
                        if let Some(t) = self.telemetry.as_deref_mut() {
                            t.dfa_fast_single = t.dfa_fast_single.saturating_add(1);
                        }
                        return Ok(Some(enter_single(self, branch, meta)?));
                    }
                    self.step_budget = saved_budget;
                }
                DfaWinner::FallbackToVm(reason) => {
                    if self.telemetry.is_some() {
                        self.record_telemetry_fallback(site_kind, pos, reason);
                    }
                    return Ok(None);
                }
            }
        }
        match self.run_ltm_dfa_at(dfa_id, pos)? {
            DfaExec::NoMatch { .. } if suppress_ok => {
                if let Some(t) = self.telemetry.as_deref_mut() {
                    t.dfa_no_match = t.dfa_no_match.saturating_add(1);
                }
                Ok(Some(StepControl::Unwind(MatchSignal::Fail)))
            }
            DfaExec::NoMatch { guard_rejected } => {
                if guard_rejected {
                    if self.telemetry.is_some() {
                        self.record_telemetry_fallback(site_kind, pos, DfaFallbackReason::GuardMismatch);
                    }
                } else if let Some(t) = self.telemetry.as_deref_mut() {
                    t.dfa_no_match = t.dfa_no_match.saturating_add(1);
                }
                Ok(None)
            }
            DfaExec::Single { branch, decl_len } => {
                let meta = self.module.ltm_dfas[dfa_id as usize].branch_meta[branch];
                if let Some(ctrl) = finish_pure(self, meta, pos + decl_len)? {
                    if let Some(t) = self.telemetry.as_deref_mut() {
                        t.dfa_fast_pure = t.dfa_fast_pure.saturating_add(1);
                    }
                    return Ok(Some(ctrl));
                }
                if let Some(t) = self.telemetry.as_deref_mut() {
                    t.dfa_fast_single = t.dfa_fast_single.saturating_add(1);
                }
                if !DIAG { return Ok(Some(enter_single(self, branch, meta)?)); }
                Ok(Some(self.enter_dfa_ranked_alt(DIAG, target, join, pos)?))
            }
            DfaExec::Multi => {
                if let Some(t) = self.telemetry.as_deref_mut() {
                    t.dfa_ranked_multi = t.dfa_ranked_multi.saturating_add(1);
                }
                Ok(Some(self.enter_dfa_ranked_alt(DIAG, target, join, pos)?))
            }
            DfaExec::FallbackToVm(reason) => {
                if self.telemetry.is_some() {
                    self.record_telemetry_fallback(site_kind, pos, reason);
                }
                Ok(None)
            }
        }
    }

    #[inline(never)]
    fn exec_alt_longest<const TRACE: bool, const FLAT: bool, const DIAG: bool>(&mut self, table_id: u32, join: Pc, pos: usize, bytes: &[u8]) -> Result<StepControl, RegexRuntimeError> {
        let tbl = &self.module.alt_tables[table_id as usize];
        if tbl.branches.is_empty() { return Ok(StepControl::Unwind(MatchSignal::Fail)); }
        if !TRACE && self.module.dfa_enabled {
            if let Some(dfa_id) = tbl.dfa_id {
                if let Some(ctrl) = self.try_ltm_dfa_fast_path::<false, TRACE, FLAT, DIAG>(dfa_id, ProbeTarget::Alt(table_id), join, pos)? {
                    return Ok(ctrl);
                }
            } else if self.telemetry.is_some() {
                self.record_telemetry_fallback(DfaSiteInspectKind::AltLongest, pos, DfaFallbackReason::NoDfaForSite);
            }
        } else if self.telemetry.is_some() {
            let reason = if TRACE {
                DfaFallbackReason::TraceMode
            } else {
                DfaFallbackReason::DfaDisabled
            };
            self.record_telemetry_fallback(DfaSiteInspectKind::AltLongest, pos, reason);
        }
        self.exec_alt_longest_fallback::<TRACE, DIAG>(table_id, join, pos, bytes)
    }

    #[inline]
    fn exec_alt_longest_fallback<const TRACE: bool, const DIAG: bool>(&mut self, table_id: u32, join: Pc, pos: usize, bytes: &[u8]) -> Result<StepControl, RegexRuntimeError> {
        let tbl = &self.module.alt_tables[table_id as usize];
        let (d64, fs_len) = (tbl.dispatch.as_deref(), tbl.first_sets.len());
        let filter = match self.filter_dispatch_survivors::<TRACE, DIAG>(d64, bytes, pos, fs_len, |m, i| m.alt_tables[table_id as usize].first_sets[i])? {
            SurvivorFilter::None => return Ok(StepControl::Unwind(MatchSignal::Fail)),
            SurvivorFilter::Single(bi) => {
                let tbl = &self.module.alt_tables[table_id as usize];
                if tbl.has_cut {
                    // Branches containing `::` or `:::` cannot bypass declarative LTM
                    // probing: if `probe_declarative_prefix` rejects the branch (for
                    // example, a later `&&` conjunct fails while an earlier one hits
                    // `:::`), uncompiled LTM never enters the branch or fires the cut.
                    if bi < 64 { ProbeFilter::Mask(1u64 << bi) } else { ProbeFilter::ScanVec }
                } else {
                    return Ok(StepControl::Next(tbl.branches[bi], pos));
                }
            }
            SurvivorFilter::Mask(m) => ProbeFilter::Mask(m),
            SurvivorFilter::ScanVec => ProbeFilter::ScanVec,
            SurvivorFilter::All => ProbeFilter::All,
        };
        self.exec_alt_or_proto_probe(TRACE, DIAG, ProbeTarget::Alt(table_id), join, pos, filter)
    }

    #[inline(never)]
    fn exec_proto_dispatch<const TRACE: bool, const FLAT: bool, const DIAG: bool>(&mut self, pc: Pc, join: Pc, pos: usize, bytes: &[u8]) -> Result<StepControl, RegexRuntimeError> {
        let cur_rid = self.current_rule_id;
        let cand_len = self.module.proto_candidates(cur_rid).len();
        if cand_len == 0 { return Ok(StepControl::Unwind(MatchSignal::Fail)); }
        let after_cand_pc = pc + 1;
        if !TRACE && self.module.dfa_enabled {
            if let Some(dfa_id) = self.module.rule(cur_rid).proto_dfa_id {
                if let Some(ctrl) = self.try_ltm_dfa_fast_path::<true, TRACE, FLAT, DIAG>(dfa_id, ProbeTarget::Proto(after_cand_pc), join, pos)? {
                    return Ok(ctrl);
                }
            } else if self.telemetry.is_some() {
                self.record_telemetry_fallback(DfaSiteInspectKind::ProtoDispatch, pos, DfaFallbackReason::NoDfaForSite);
            }
        } else if self.telemetry.is_some() {
            let reason = if TRACE {
                DfaFallbackReason::TraceMode
            } else {
                DfaFallbackReason::DfaDisabled
            };
            self.record_telemetry_fallback(DfaSiteInspectKind::ProtoDispatch, pos, reason);
        }
        self.exec_proto_dispatch_fallback::<TRACE, DIAG>(cur_rid, cand_len, after_cand_pc, join, pos, bytes)
    }

    #[inline]
    fn exec_proto_dispatch_fallback<const TRACE: bool, const DIAG: bool>(
        &mut self, cur_rid: RuleId, cand_len: usize, after_cand_pc: Pc, join: Pc, pos: usize, bytes: &[u8],
    ) -> Result<StepControl, RegexRuntimeError> {
        let d64 = self.module.rule(cur_rid).proto_dispatch.as_deref();
        let filter = match self.filter_dispatch_survivors::<TRACE, DIAG>(d64, bytes, pos, cand_len, |m, i| m.rule(m.proto_candidates(cur_rid)[i]).first_set)? {
            SurvivorFilter::None => return Ok(StepControl::Unwind(MatchSignal::Fail)),
            SurvivorFilter::Single(ci) if self.rule_depth < self.max_depth => {
                let cid = self.module.proto_candidates(cur_rid)[ci];
                return Ok(self.enter_rule_call::<TRACE, DIAG>(cid, 0, CallArgs::Forward, pos, CallReturnTarget::Pc(join))?
                    .map_or(StepControl::Unwind(MatchSignal::Fail), |ep| StepControl::Next(ep, pos)));
            }
            SurvivorFilter::Single(ci) => if ci < 64 { ProbeFilter::Mask(1u64 << ci) } else { ProbeFilter::ScanVec },
            SurvivorFilter::Mask(m) => ProbeFilter::Mask(m),
            SurvivorFilter::ScanVec => ProbeFilter::ScanVec,
            SurvivorFilter::All => ProbeFilter::All,
        };
        self.exec_alt_or_proto_probe(TRACE, DIAG, ProbeTarget::Proto(after_cand_pc), join, pos, filter)
    }

    #[inline]
    fn exec_alt_branch_end<const DIAG: bool>(&mut self, join: Pc, pos: usize) -> Result<(), RegexRuntimeError> {
        let matches_active = self.s.alt_open.last().is_some_and(|&afidx| {
            self.s.sub_open.last().is_none_or(|&sf| afidx > sf)
                && matches!(self.s.frames[afidx], Frame::Alt { idx } if self.s.alt_stack[idx as usize].join == join)
        });
        if !matches_active { return Ok(()); }
        let alt_frame_idx = self.s.alt_open.pop().unwrap();
        let (cur_mark, is_top) = (self.mark(), alt_frame_idx + 1 == self.s.frames.len());
        let Frame::Alt { idx } = self.s.frames[alt_frame_idx] else { unreachable!() };
        let af = &mut self.s.alt_stack[idx as usize];
        af.body_matched = true;
        let has_more = match af.source {
            AltSource::Ordered { table_id } => (af.next_idx as usize) < self.module.alt_tables[table_id as usize].branches.len(),
            AltSource::OrderedMasked { rem_mask, .. } => rem_mask != 0,
            AltSource::Longest { ranked_len, .. } | AltSource::Proto { ranked_len, .. } => af.next_idx < ranked_len,
        };
        let can_tail_pop = is_top && (self.flags.ratchet || !has_more) && cur_mark == af.mark;
        let diag_idx = af.diag_idx;
        if DIAG {
            let (scf, sgf) = if diag_idx != DIAG_NONE {
                let d = &self.s.alt_diag_stack[diag_idx as usize];
                (d.committed_fail.clone(), d.goal_fail.clone())
            } else { (None, None) };
            self.clear_stale_diag_before(pos, scf, sgf);
        }
        if can_tail_pop { self.s.frames.pop(); self.pop_alt_frame(idx); }
        else { self.push_frame(Frame::AltInK { alt_frame_idx })?; }
        Ok(())
    }

    #[inline]
    fn unwind_alt<const TRACE: bool, const DIAG: bool>(&mut self, idx: u32, sig: &mut MatchSignal) -> Result<Option<StepControl>, RegexRuntimeError> {
        let af = self.s.alt_stack[idx as usize];
        self.rewind(af.mark);
        if *sig == MatchSignal::Fail && (!self.flags.ratchet || !af.body_matched) {
            let advance = |vm: &mut Vm<'a>| {
                let slot = &mut vm.s.alt_stack[idx as usize];
                slot.next_idx += 1; slot.body_matched = false; slot.k_cut_alt = false;
            };
            match af.source {
                AltSource::Ordered { table_id } => {
                    let branches = &self.module.alt_tables[table_id as usize].branches;
                    if (af.next_idx as usize) < branches.len() {
                        let next_pc = branches[af.next_idx as usize];
                        advance(self);
                        return Ok(Some(StepControl::Next(next_pc, af.start_pos)));
                    }
                }
                AltSource::OrderedMasked { table_id, rem_mask } if rem_mask != 0 => {
                    let bi = rem_mask.trailing_zeros() as usize;
                    let next_mask = rem_mask & (rem_mask - 1);
                    let next_pc = self.module.alt_tables[table_id as usize].branches[bi];
                    let slot = &mut self.s.alt_stack[idx as usize];
                    slot.source = AltSource::OrderedMasked { table_id, rem_mask: next_mask };
                    slot.body_matched = false;
                    slot.k_cut_alt = false;
                    return Ok(Some(StepControl::Next(next_pc, af.start_pos)));
                }
                AltSource::Longest { table_id, ranked_start, ranked_len } if af.next_idx < ranked_len => {
                    let bi = self.s.ranked_buf[(ranked_start + af.next_idx) as usize];
                    advance(self);
                    if TRACE && self.trace_enabled {
                        self.push_trace_from_trail(TraceEventKind::Backtrack, "<ltm>", self.rule_depth, af.start_pos, af.start_pos, format!("try branch #{}", bi))?;
                    }
                    return Ok(Some(StepControl::Next(self.module.alt_tables[table_id as usize].branches[bi as usize], af.start_pos)));
                }
                AltSource::Proto { after_cand_pc, ranked_start, ranked_len } if af.next_idx < ranked_len => {
                    let cid = RuleId(self.s.ranked_buf[(ranked_start + af.next_idx) as usize]);
                    advance(self);
                    return Ok(self.enter_rule_call::<TRACE, DIAG>(cid, 0, CallArgs::Forward, af.start_pos, CallReturnTarget::Pc(after_cand_pc))?.map(|ep| StepControl::Next(ep, af.start_pos)));
                }
                _ => {}
            }
        }
        self.s.frames.pop();
        self.pop_alt_frame(idx);
        self.s.alt_open.pop();
        if *sig == MatchSignal::CutAlt && !af.k_cut_alt { *sig = MatchSignal::Fail; }
        Ok(None)
    }

    #[cold]
    #[inline(never)]
    fn exec_alt_or_proto_probe(
        &mut self, trace: bool, diag: bool, target: ProbeTarget, join: Pc, pos: usize, filter: ProbeFilter,
    ) -> Result<StepControl, RegexRuntimeError> {
        let prev_trace = core::mem::replace(&mut self.trace_enabled, false);
        let saved = self.save_full_diag(diag);
        let cur_rid = self.current_rule_id;
        let total_count = match target {
            ProbeTarget::Proto(_) => self.module.proto_candidates(cur_rid).len(),
            ProbeTarget::Alt(tid) => self.module.alt_tables[tid as usize].branches.len(),
        };

        let mut scored = core::mem::take(&mut self.s.scored_buf);
        scored.clear();
        let probe_one = |vm: &mut Vm<'a>, i: usize, scored: &mut Vec<(usize, usize, u32)>| -> Result<(), RegexRuntimeError> {
            let probed = match target {
                ProbeTarget::Proto(_) => vm.probe_proto_candidate(vm.module.proto_candidates(cur_rid)[i], pos)?,
                ProbeTarget::Alt(tid) => {
                    let pm = vm.mark();
                    let p = vm.probe_declarative_prefix(vm.module.alt_tables[tid as usize].branches[i], pos, vm.rule_depth, LtmScore::zero())?;
                    vm.rewind(pm);
                    p.map(|(_, sc)| sc)
                }
            };
            if let Some(sc) = probed { vm.charge_vec_push(scored)?; scored.push((sc.decl_len, sc.lit_prefix, i as u32)); }
            Ok(())
        };

        let probe_res: Result<(), RegexRuntimeError> = (|| {
            if let ProbeFilter::Mask(mut m) = filter {
                while m != 0 { let i = m.trailing_zeros() as usize; m &= m - 1; probe_one(self, i, &mut scored)?; }
            } else {
                let scan_vec = matches!(filter, ProbeFilter::ScanVec);
                for i in 0..total_count {
                    if i & 63 == 0 { self.tick()?; }
                    if scan_vec {
                        let fs = match target {
                            ProbeTarget::Proto(_) => self.module.rule(self.module.proto_candidates(cur_rid)[i]).first_set,
                            ProbeTarget::Alt(tid) => self.module.alt_tables[tid as usize].first_sets[i],
                        };
                        if !first_set_may_match_at(self.input, self.match_end, fs, pos) { continue; }
                    }
                    probe_one(self, i, &mut scored)?;
                }
            }
            if diag && scored.is_empty() && !matches!(filter, ProbeFilter::All) {
                self.restore_full_diag(saved.clone());
                for i in 0..total_count { if i & 63 == 0 { self.tick()?; } probe_one(self, i, &mut scored)?; }
            }
            Ok(())
        })();
        self.trace_enabled = prev_trace;
        if let Err(e) = probe_res { scored.clear(); self.s.scored_buf = scored; return Err(e); }
        if scored.is_empty() {
            self.s.scored_buf = scored;
            if diag { self.committed_fail = saved.committed_fail; self.goal_fail = saved.goal_fail; }
            return Ok(StepControl::Unwind(MatchSignal::Fail));
        }
        let (saved_cf, saved_gf) = (saved.committed_fail.clone(), saved.goal_fail.clone());
        if diag { self.restore_full_diag(saved); }
        if scored.len() > 1 { scored.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.cmp(&a.1)).then_with(|| a.2.cmp(&b.2))); }
        if matches!(target, ProbeTarget::Alt(_)) && trace && self.trace_enabled && scored.len() > 1 {
            let (w_decl, w_lit, w_idx) = scored[0];
            if let Err(e) = self.push_trace_from_trail(TraceEventKind::Ltm, "<ltm>", self.rule_depth, pos, pos + w_decl, format!("branch #{} won (decl={}, lit={}) over {} alt(s)", w_idx, w_decl, w_lit, scored.len() - 1)) {
                scored.clear(); self.s.scored_buf = scored; return Err(e);
            }
        }

        let first_idx = scored[0].2 as usize;
        let ranked = (|| -> Result<(u32, u32), RegexRuntimeError> {
            let ranked_start = check_u32_idx(self.s.ranked_buf.len())?;
            if scored.len() <= 1 { return Ok((ranked_start, 0)); }
            let len = check_u32_idx(scored.len())?;
            if ranked_start.checked_add(len).is_none() { return Err(RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize)); }
            for &(_, _, idx) in &scored {
                let val = if matches!(target, ProbeTarget::Proto(_)) { self.module.proto_candidates(cur_rid)[idx as usize].0 } else { idx };
                if let Err(e) = push_billed(&mut self.s.ranked_buf, val, &mut self.alloc_used, self.alloc_budget, true) {
                    self.s.ranked_buf.truncate(ranked_start as usize);
                    return Err(e);
                }
            }
            Ok((ranked_start, len))
        })();
        scored.clear();
        self.s.scored_buf = scored;
        let (ranked_start, ranked_len) = ranked?;

        let diag_idx = if diag && (saved_cf.is_some() || saved_gf.is_some()) {
            push_billed(&mut self.s.alt_diag_stack, SavedDiag { committed_fail: saved_cf, goal_fail: saved_gf }, &mut self.alloc_used, self.alloc_budget, true)?
        } else { DIAG_NONE };
        let source = match target {
            ProbeTarget::Proto(after_cand_pc) => AltSource::Proto { after_cand_pc, ranked_start, ranked_len },
            ProbeTarget::Alt(table_id) => AltSource::Longest { table_id, ranked_start, ranked_len },
        };
        self.push_alt_frame(AltFrame { source, join, next_idx: u32::from(ranked_len != 0), diag_idx, start_pos: pos, mark: self.mark(), body_matched: false, k_cut_alt: false })?;
        match target {
            ProbeTarget::Proto(after_cand_pc) => {
                let cid = self.module.proto_candidates(cur_rid)[first_idx];
                Ok(self.enter_rule_call_dyn((trace, diag), cid, 0, CallArgs::Forward, pos, CallReturnTarget::Pc(after_cand_pc))?.map_or(StepControl::Unwind(MatchSignal::Fail), |ep| StepControl::Next(ep, pos)))
            }
            ProbeTarget::Alt(table_id) => Ok(StepControl::Next(self.module.alt_tables[table_id as usize].branches[first_idx], pos)),
        }
    }

    fn enter_quant_finish(&mut self, qid: u32, count: usize, cur_pos: usize) -> Result<Pc, RegexRuntimeError> {
        let q = self.module.quants[qid as usize];
        if q.trailing_sep && count > 0 {
            if let Some(sep_pc) = q.sep_pc {
                let fidx = self.push_frame(Frame::QuantFinishSep { join_pc: q.join_pc, fallback_pos: cur_pos, mark: self.mark() })?;
                self.push_sub_open(fidx)?;
                return Ok(sep_pc);
            }
        }
        Ok(q.join_pc)
    }

    #[inline]
    fn pop_quant_ratchet(&mut self, idx: u32, heights: OpenStackHeights) {
        self.s.frames.pop(); self.s.quant_ratchet_stack.truncate(idx as usize); self.truncate_open_heights(heights, false);
    }

    #[inline]
    fn unwind_quant_ratchet(&mut self, idx: u32, sig: MatchSignal) -> Option<StepControl> {
        let qr = self.s.quant_ratchet_stack[idx as usize];
        self.rewind(qr.iter_mark);
        let q = self.module.quants[qr.qid as usize];
        if sig == MatchSignal::Fail {
            match qr.phase {
                QuantRatchetPhase::TrailingSep => { self.pop_quant_ratchet(idx, qr.heights); return Some(StepControl::Next(q.join_pc, qr.cur_pos)); }
                QuantRatchetPhase::Sep | QuantRatchetPhase::Body if qr.count >= q.min => {
                    if q.trailing_sep && qr.count > 0 {
                        if let Some(sep_pc) = q.sep_pc {
                            let m = self.mark();
                            let slot = &mut self.s.quant_ratchet_stack[idx as usize];
                            slot.iter_mark = m; slot.phase = QuantRatchetPhase::TrailingSep;
                            self.truncate_open_heights(qr.heights, true);
                            return Some(StepControl::Next(sep_pc, qr.cur_pos));
                        }
                    }
                    self.pop_quant_ratchet(idx, qr.heights);
                    return Some(StepControl::Next(q.join_pc, qr.cur_pos));
                }
                _ => {}
            }
        }
        self.pop_quant_ratchet(idx, qr.heights);
        self.rewind(qr.start_mark);
        None
    }

    #[inline]
    fn return_quant_ratchet<const TRACE: bool, const DIAG: bool>(&mut self, barrier_fidx: usize, idx: u32, pos: usize) -> Result<StepControl, RegexRuntimeError> {
        let qr = self.s.quant_ratchet_stack[idx as usize];
        let q = self.module.quants[qr.qid as usize];
        let next_count = qr.count.saturating_add(1);
        let progressed = pos > qr.cur_pos;
        let no_commit = if qr.phase == QuantRatchetPhase::Body && !progressed && next_count < q.min {
            self.commit_guard_count == qr.entry_commit_guards
        } else {
            false
        };
        self.cleanup_frames_above::<DIAG>(barrier_fidx)?;
        Ok(match qr.phase {
            QuantRatchetPhase::Sep => { self.s.quant_ratchet_stack[idx as usize].phase = QuantRatchetPhase::Body; self.truncate_open_heights(qr.heights, true); StepControl::Next(q.body_pc, pos) }
            QuantRatchetPhase::TrailingSep => { self.pop_quant_ratchet(idx, qr.heights); StepControl::Next(q.join_pc, pos) }
            QuantRatchetPhase::Body => {
                let (mut count, cur_mark) = (next_count, self.mark());
                if can_fast_forward_zero_progress(q, progressed, count, cur_mark, qr.iter_mark, TRACE, no_commit) { count = q.min; }
                if (!progressed && count >= q.min) || q.max.is_some_and(|m| count >= m) {
                    if count < q.min { self.pop_quant_ratchet(idx, qr.heights); self.rewind(qr.start_mark); return Ok(StepControl::Unwind(MatchSignal::Fail)); }
                    if q.trailing_sep && count > 0 {
                        if let Some(sep_pc) = q.sep_pc {
                            let slot = &mut self.s.quant_ratchet_stack[idx as usize];
                            slot.count = count; slot.cur_pos = pos; slot.iter_mark = cur_mark; slot.phase = QuantRatchetPhase::TrailingSep;
                            self.truncate_open_heights(qr.heights, true);
                            return Ok(StepControl::Next(sep_pc, pos));
                        }
                    }
                    self.pop_quant_ratchet(idx, qr.heights);
                    StepControl::Next(q.join_pc, pos)
                } else {
                    let (np, npc) = next_sep_or_body(true, q, QuantRatchetPhase::Sep, QuantRatchetPhase::Body);
                    let slot = &mut self.s.quant_ratchet_stack[idx as usize];
                    slot.count = count; slot.cur_pos = pos; slot.iter_mark = cur_mark; slot.phase = np;
                    self.truncate_open_heights(qr.heights, true);
                    StepControl::Next(npc, pos)
                }
            }
        })
    }

    #[inline]
    fn lazy_skip_lit_byte(&self, q: QuantSpec, pos: usize) -> bool {
        self.flags.ascii
            && !self.flags.ignore_case
            && !q.trailing_sep
            && q.sep_pc.is_none()
            && pos < self.match_end
            && matches!(self.module.ops[q.join_pc as usize], Op::LitAsciiByte(b) if self.input.as_bytes()[pos] != b)
    }

    #[inline]
    fn body_dfa_target(&self, body_pc: Pc) -> Option<(u32, u32)> {
        let ops = self.module.ops.as_slice();
        let Op::AltLongest { table_id, join } = ops[body_pc as usize] else { return None };
        if ops[join as usize] != Op::Return { return None; }
        let dfa_id = self.module.alt_tables[table_id as usize].dfa_id?;
        let dfa = &self.module.ltm_dfas[dfa_id as usize];
        (dfa.all_ascii_mode
            && self.rule_depth.saturating_add(dfa.max_call_depth as usize) <= self.max_depth
            && !(dfa.uses_sub_vm && self.sub_vm_depth >= MAX_SUB_VM_DEPTH))
            .then_some((table_id, dfa_id))
    }

    #[inline]
    fn lazy_dfa_prefix_target(&self, q: QuantSpec) -> Option<LazyDfaTarget> {
        if !self.module.dfa_enabled || !self.flags.ratchet || !self.flags.ascii || self.flags.ignore_case
            || q.mode != QuantMode::Lazy || q.sep_pc.is_some() || q.trailing_sep || q.min != 0 || q.max.is_some()
        {
            return None;
        }
        let Op::LitAsciiByte(stop_b) = self.module.ops[q.join_pc as usize] else { return None };
        let (table_id, dfa_id) = self.body_dfa_target(q.body_pc)?;
        Some(LazyDfaTarget { table_id, dfa_id, stop_b })
    }

    /// Iterative zero-recursion fast loop for `FLAT && !TRACE && !DIAG` lazy
    /// `AltLongest` quantifiers terminated by an ASCII byte (such as string bodies).
    #[inline(never)]
    fn advance_lazy_dfa_prefix(
        &mut self, qid: u32, target: LazyDfaTarget, mut pos: usize,
        resume: Option<(usize, usize, Mark, OpenStackHeights)>,
    ) -> Result<StepControl, RegexRuntimeError> {
        let (existing_fidx, mut count, start_mark, heights) = match resume {
            Some((fidx, c, sm, h)) => (Some(fidx), c, sm, h),
            None => (None, 0, self.mark(), self.open_heights()),
        };
        let q = self.module.quants[qid as usize];
        let (bytes, match_end) = (self.input.as_bytes(), self.match_end);
        let skip_mask = self.module.ltm_dfas[target.dfa_id as usize].pure_single_byte_mask & !(1u128 << target.stop_b);

        let pop_existing = |vm: &mut Vm<'a>| {
            if let Some(fidx) = existing_fidx {
                debug_assert_eq!(fidx + 1, vm.s.frames.len());
                if let Some(Frame::QuantSimpleLazy(st)) = vm.s.frames.pop() { vm.recycle_quant_lazy(st); }
                vm.truncate_open_heights(heights, false);
            }
        };
        let fail_clean = |vm: &mut Vm<'a>| -> StepControl {
            pop_existing(vm);
            vm.rewind(start_mark);
            StepControl::Unwind(MatchSignal::Fail)
        };
        let handoff = |vm: &mut Vm<'a>, cur: usize, cur_count: usize, phase: QuantSimpleLazyPhase, target_pc: Pc| -> Result<StepControl, RegexRuntimeError> {
            let cur_mark = vm.mark();
            match existing_fidx {
                Some(fidx) => {
                    let keep_sub = phase != QuantSimpleLazyPhase::TryK;
                    vm.truncate_open_heights(heights, keep_sub);
                    let h_saved = if keep_sub { heights } else { vm.open_heights() };
                    if let Frame::QuantSimpleLazy(st) = &mut vm.s.frames[fidx] {
                        st.count = cur_count; st.cur_pos = cur; st.iter_mark = cur_mark; st.finish_mark = cur_mark;
                        st.zero_progress_final = false; st.phase = phase; st.heights = h_saved;
                    }
                }
                None => {
                    let st = vm.take_quant_lazy_state(qid, cur_count, cur, (start_mark, cur_mark), phase, heights)?;
                    let fidx = vm.push_frame(Frame::QuantSimpleLazy(st))?;
                    if phase != QuantSimpleLazyPhase::TryK { vm.push_sub_open(fidx)?; }
                }
            }
            Ok(StepControl::Next(target_pc, cur))
        };

        let dfa = &self.module.ltm_dfas[target.dfa_id as usize];
        let inp = self.dfa_input(self.rule_depth);
        loop {
            skip_ascii_mask_run(bytes, match_end, skip_mask, &mut pos, &mut count, &mut self.step_budget)?;
            if pos >= match_end { return Ok(fail_clean(self)); }
            if bytes[pos] == target.stop_b {
                let enclosing_sub = if existing_fidx.is_some() {
                    self.s.sub_open.len().checked_sub(2).map(|i| self.s.sub_open[i])
                } else { self.s.sub_open.last().copied() };
                let return_cannot_backtrack = self.module.ops.get(q.join_pc as usize + 1) == Some(&Op::Return)
                    && enclosing_sub.is_none_or(|fidx| matches!(self.s.frames[fidx], Frame::SubVmBarrier { target_end: None, .. } | Frame::RuleCall { .. }));
                if return_cannot_backtrack { pop_existing(self); return Ok(StepControl::Next(q.join_pc, pos)); }
                return handoff(self, pos, count, QuantSimpleLazyPhase::TryK, q.join_pc);
            }
            match run_ltm_dfa_winner(dfa, inp, pos, &mut self.step_budget)? {
                DfaWinner::NoMatch => {
                    if let Some(t) = self.telemetry.as_deref_mut() {
                        t.dfa_attempts = t.dfa_attempts.saturating_add(1);
                        t.dfa_no_match = t.dfa_no_match.saturating_add(1);
                    }
                    return Ok(fail_clean(self));
                }
                DfaWinner::Winner { branch, end, unique } => {
                    let meta = dfa.branch_meta[branch];
                    if end > pos {
                        if meta.is_pure_flat() {
                            if let Some(t) = self.telemetry.as_deref_mut() {
                                t.dfa_attempts = t.dfa_attempts.saturating_add(1);
                                t.dfa_fast_pure = t.dfa_fast_pure.saturating_add(1);
                            }
                            pos = end; count = count.saturating_add(1); continue;
                        }
                        if let Some(rid) = meta.single_rule_span() {
                            if let Some(t) = self.telemetry.as_deref_mut() {
                                t.dfa_attempts = t.dfa_attempts.saturating_add(1);
                                t.dfa_fast_pure = t.dfa_fast_pure.saturating_add(1);
                            }
                            self.push_highlight_span(rid, self.rule_depth + 1, pos, end)?;
                            pos = end; count = count.saturating_add(1); continue;
                        }
                        if unique || meta.is_infallible() {
                            if let Some(t) = self.telemetry.as_deref_mut() {
                                t.dfa_attempts = t.dfa_attempts.saturating_add(1);
                                t.dfa_fast_single = t.dfa_fast_single.saturating_add(1);
                            }
                            let target_pc = self.module.alt_tables[target.table_id as usize].branches[branch];
                            return handoff(self, pos, count, QuantSimpleLazyPhase::Body, target_pc);
                        }
                        // Handing off to `q.body_pc`: skip telemetry here so `Op::AltLongest`
                        // records the authoritative dispatch without double-counting.
                        return handoff(self, pos, count, QuantSimpleLazyPhase::Body, q.body_pc);
                    }
                    if meta.is_pure_flat() || meta.single_rule_span().is_some() {
                        if let Some(t) = self.telemetry.as_deref_mut() {
                            t.dfa_attempts = t.dfa_attempts.saturating_add(1);
                            t.dfa_fast_pure = t.dfa_fast_pure.saturating_add(1);
                        }
                        return Ok(fail_clean(self));
                    }
                    return handoff(self, pos, count, QuantSimpleLazyPhase::Body, q.body_pc);
                }
                DfaWinner::FallbackToVm(_) => {
                    // Handing off to `q.body_pc`: skip telemetry here so `Op::AltLongest`
                    // records the authoritative dispatch or fallback without double-counting.
                    return handoff(self, pos, count, QuantSimpleLazyPhase::Body, q.body_pc);
                }
            }
        }
    }

    #[inline]
    fn ratchet_dfa_loop_target(&self, q: QuantSpec) -> Option<u32> {
        if !self.module.dfa_enabled || q.sep_pc.is_some() || q.min != 0 || q.max.is_some() { return None; }
        self.body_dfa_target(q.body_pc).map(|(_, dfa_id)| dfa_id)
    }

    /// Iterative zero-frame loop for `Op::QuantRatchet` over an ASCII `AltLongest` DFA
    /// (such as whitespace + comment skippers).
    #[inline(never)]
    fn advance_ratchet_dfa_loop<const FLAT: bool>(&mut self, qid: u32, dfa_id: u32, mut pos: usize) -> Result<StepControl, RegexRuntimeError> {
        let q = self.module.quants[qid as usize];
        let (bytes, match_end, start_mark) = (self.input.as_bytes(), self.match_end, self.mark());
        let dfa = &self.module.ltm_dfas[dfa_id as usize];
        let skip_mask = if FLAT { dfa.pure_single_byte_mask } else { dfa.pure_single_byte_mask_cst };
        let (start_accepts, inp, mut count) = (dfa.start_accepts(), self.dfa_input(self.rule_depth), 0usize);

        loop {
            skip_ascii_mask_run(bytes, match_end, skip_mask, &mut pos, &mut count, &mut self.step_budget)?;
            if pos >= match_end && !start_accepts { return Ok(StepControl::Next(q.join_pc, pos)); }
            match run_ltm_dfa_winner(dfa, inp, pos, &mut self.step_budget)? {
                DfaWinner::NoMatch => {
                    if let Some(t) = self.telemetry.as_deref_mut() {
                        t.dfa_attempts = t.dfa_attempts.saturating_add(1);
                        t.dfa_no_match = t.dfa_no_match.saturating_add(1);
                    }
                    return Ok(StepControl::Next(q.join_pc, pos));
                }
                DfaWinner::Winner { branch, end, .. } => {
                    let meta = dfa.branch_meta[branch];
                    if if FLAT { meta.is_pure_flat() } else { meta.is_pure_cst() } {
                        if let Some(t) = self.telemetry.as_deref_mut() {
                            t.dfa_attempts = t.dfa_attempts.saturating_add(1);
                            t.dfa_fast_pure = t.dfa_fast_pure.saturating_add(1);
                        }
                        if end == pos { return Ok(StepControl::Next(q.join_pc, pos)); }
                        pos = end; count = count.saturating_add(1); continue;
                    }
                    if FLAT {
                        if let Some(rid) = meta.single_rule_span() {
                            if let Some(t) = self.telemetry.as_deref_mut() {
                                t.dfa_attempts = t.dfa_attempts.saturating_add(1);
                                t.dfa_fast_pure = t.dfa_fast_pure.saturating_add(1);
                            }
                            if end == pos { return Ok(StepControl::Next(q.join_pc, pos)); }
                            self.push_highlight_span(rid, self.rule_depth + 1, pos, end)?;
                            pos = end; count = count.saturating_add(1); continue;
                        }
                    }
                }
                DfaWinner::FallbackToVm(_) => {}
            }
            let (heights, iter_mark) = (self.open_heights(), self.mark());
            let idx = push_billed(
                &mut self.s.quant_ratchet_stack,
                QuantRatchetFrame { qid, count, cur_pos: pos, start_mark, iter_mark, phase: QuantRatchetPhase::Body, heights, entry_commit_guards: self.commit_guard_count },
                &mut self.alloc_used, self.alloc_budget, true,
            )?;
            let fidx = self.push_frame(Frame::QuantRatchet { idx })?;
            self.push_sub_open(fidx)?;
            return Ok(StepControl::Next(q.body_pc, pos));
        }
    }

    fn exec_quant_simple_cold(&mut self, trace: bool, diag: bool, qid: u32, pos: usize) -> Result<StepControl, RegexRuntimeError> {
        let q = self.module.quants[qid as usize];
        let (m, heights) = (self.mark(), self.open_heights());
        if q.mode == QuantMode::Lazy {
            if q.min > 0 && q.max == Some(0) { return Ok(StepControl::Unwind(MatchSignal::Fail)); }
            let skip_try_k = q.min == 0 && q.max != Some(0) && !trace && !diag && self.lazy_skip_lit_byte(q, pos);
            if skip_try_k { self.tick()?; }
            let phase = if q.min == 0 && !skip_try_k { QuantSimpleLazyPhase::TryK } else { QuantSimpleLazyPhase::Body };
            let st = self.take_quant_lazy_state(qid, 0, pos, (m, m), phase, heights)?;
            let fidx = self.push_frame(Frame::QuantSimpleLazy(st))?;
            if phase == QuantSimpleLazyPhase::TryK { return Ok(StepControl::Next(q.join_pc, pos)); }
            self.push_sub_open(fidx)?;
            return Ok(StepControl::Next(q.body_pc, pos));
        }
        if q.max == Some(0) { return Ok(if q.min == 0 { StepControl::Next(q.join_pc, pos) } else { StepControl::Unwind(MatchSignal::Fail) }); }
        let mut state = self.take_quant_greedy_state(qid, 0, pos, m, QuantSimpleGreedyPhase::CollectBody, heights)?;
        self.charge_vec_push(&state.checkpoints)?;
        state.checkpoints.push((pos, m));
        let fidx = self.push_frame(Frame::QuantSimpleGreedy(state))?;
        self.push_sub_open(fidx)?;
        Ok(StepControl::Next(q.body_pc, pos))
    }

    #[inline(never)]
    fn unwind_quant_simple_lazy(&mut self, sig: MatchSignal) -> Result<Option<StepControl>, RegexRuntimeError> {
        let fidx = self.s.frames.len() - 1;
        let Frame::QuantSimpleLazy(st) = &mut self.s.frames[fidx] else { unreachable!() };
        let q = self.module.quants[st.qid as usize];
        match st.phase {
            QuantSimpleLazyPhase::TryK => {
                let (fm, sm, zpf, count, cur_pos) = (st.finish_mark, st.start_mark, st.zero_progress_final, st.count, st.cur_pos);
                self.rewind(fm);
                if sig != MatchSignal::Fail || zpf || q.max.is_some_and(|m| count >= m) {
                    if let Some(Frame::QuantSimpleLazy(st)) = self.s.frames.pop() { self.recycle_quant_lazy(st); }
                    self.rewind(sm);
                    return Ok(None);
                }
                let (m, h2) = (self.mark(), self.open_heights());
                let (np, npc) = next_sep_or_body(count > 0, q, QuantSimpleLazyPhase::Sep, QuantSimpleLazyPhase::Body);
                if let Frame::QuantSimpleLazy(st) = &mut self.s.frames[fidx] {
                    st.iter_mark = m; st.finish_mark = m; st.zero_progress_final = false; st.phase = np; st.heights = h2;
                }
                self.push_sub_open(fidx)?;
                Ok(Some(StepControl::Next(npc, cur_pos)))
            }
            QuantSimpleLazyPhase::Sep | QuantSimpleLazyPhase::Body => {
                let Some(Frame::QuantSimpleLazy(st)) = self.s.frames.pop() else { unreachable!() };
                let (heights, iter_mark, start_mark) = (st.heights, st.iter_mark, st.start_mark);
                self.recycle_quant_lazy(st);
                self.truncate_open_heights(heights, false); self.rewind(iter_mark); self.rewind(start_mark);
                Ok(None)
            }
        }
    }

    #[inline(never)]
    fn return_quant_simple_lazy(&mut self, trace: bool, flat: bool, diag: bool, barrier_fidx: usize, pos: usize) -> Result<StepControl, RegexRuntimeError> {
        let (qid, phase, heights, start_mark, iter_mark, prev_count, prev_pos, entry_cg) = match &self.s.frames[barrier_fidx] {
            Frame::QuantSimpleLazy(st) => (st.qid, st.phase, st.heights, st.start_mark, st.iter_mark, st.count, st.cur_pos, st.entry_commit_guards),
            _ => unreachable!(),
        };
        let q = self.module.quants[qid as usize];
        let next_count = prev_count.saturating_add(1);
        let progressed = pos > prev_pos;
        let no_commit = if phase != QuantSimpleLazyPhase::Sep && !progressed && next_count < q.min {
            self.commit_guard_count == entry_cg
        } else {
            false
        };
        self.cleanup_frames_above_dyn(diag, barrier_fidx)?;
        if phase == QuantSimpleLazyPhase::Sep {
            if let Frame::QuantSimpleLazy(st) = &mut self.s.frames[barrier_fidx] { st.phase = QuantSimpleLazyPhase::Body; }
            self.truncate_open_heights(heights, true);
            return Ok(StepControl::Next(q.body_pc, pos));
        }
        let (mut count, cur_mark) = (next_count, self.mark());
        if can_fast_forward_zero_progress(q, progressed, count, cur_mark, iter_mark, trace, no_commit) { count = q.min; }
        if count >= q.min {
            if progressed && flat && !trace && !diag {
                if let Some(target) = self.lazy_dfa_prefix_target(q) {
                    return self.advance_lazy_dfa_prefix(qid, target, pos, Some((barrier_fidx, count, start_mark, heights)));
                }
            }
            if progressed
                && !trace
                && !diag
                && q.max.is_none_or(|m| count < m)
                && self.lazy_skip_lit_byte(q, pos)
            {
                self.tick()?;
                if let Frame::QuantSimpleLazy(st) = &mut self.s.frames[barrier_fidx] {
                    st.count = count; st.cur_pos = pos; st.iter_mark = cur_mark; st.finish_mark = cur_mark;
                    st.zero_progress_final = false; st.phase = QuantSimpleLazyPhase::Body;
                }
                self.truncate_open_heights(heights, true);
                return Ok(StepControl::Next(q.body_pc, pos));
            }
            self.truncate_open_heights(heights, false);
            let h2 = self.open_heights();
            if let Frame::QuantSimpleLazy(st) = &mut self.s.frames[barrier_fidx] {
                st.count = count; st.cur_pos = pos; st.iter_mark = cur_mark; st.finish_mark = cur_mark;
                st.zero_progress_final = !progressed; st.phase = QuantSimpleLazyPhase::TryK; st.heights = h2;
            }
            Ok(StepControl::Next(self.enter_quant_finish(qid, count, pos)?, pos))
        } else if q.max.is_some_and(|m| count >= m) {
            if let Some(Frame::QuantSimpleLazy(st)) = self.s.frames.pop() { self.recycle_quant_lazy(st); }
            self.truncate_open_heights(heights, false); self.rewind(start_mark);
            Ok(StepControl::Unwind(MatchSignal::Fail))
        } else {
            let (np, npc) = next_sep_or_body(true, q, QuantSimpleLazyPhase::Sep, QuantSimpleLazyPhase::Body);
            if let Frame::QuantSimpleLazy(st) = &mut self.s.frames[barrier_fidx] {
                st.count = count; st.cur_pos = pos; st.iter_mark = cur_mark; st.finish_mark = cur_mark; st.zero_progress_final = false; st.phase = np;
            }
            self.truncate_open_heights(heights, true);
            Ok(StepControl::Next(npc, pos))
        }
    }

    fn pop_quant_greedy_fail(&mut self) {
        let Some(Frame::QuantSimpleGreedy(state)) = self.s.frames.pop() else { unreachable!() };
        self.rewind(state.checkpoints[0].1);
        self.recycle_quant_greedy(state);
    }

    fn begin_quant_greedy_backtrack(&mut self, fidx: usize, qid: u32) -> Result<StepControl, RegexRuntimeError> {
        let h2 = self.open_heights();
        let (ti, p, m) = {
            let Frame::QuantSimpleGreedy(st) = &mut self.s.frames[fidx] else { unreachable!() };
            let ti = st.checkpoints.len() - 1;
            let (p, m) = st.checkpoints[ti];
            st.try_idx = ti; st.cur_pos = p; st.iter_mark = m; st.phase = QuantSimpleGreedyPhase::BacktrackK; st.heights = h2;
            (ti, p, m)
        };
        self.rewind(m);
        Ok(StepControl::Next(self.enter_quant_finish(qid, ti, p)?, p))
    }

    #[cold]
    #[inline(never)]
    fn unwind_quant_simple_greedy(&mut self, trace: bool, sig: MatchSignal) -> Result<Option<StepControl>, RegexRuntimeError> {
        let fidx = self.s.frames.len() - 1;
        let Frame::QuantSimpleGreedy(st) = &mut self.s.frames[fidx] else { unreachable!() };
        let (qid, phase, heights, iter_mark, count, try_idx) = (st.qid, st.phase, st.heights, st.iter_mark, st.count, st.try_idx);
        let q = self.module.quants[qid as usize];
        match phase {
            QuantSimpleGreedyPhase::CollectSep | QuantSimpleGreedyPhase::CollectBody => {
                self.truncate_open_heights(heights, false); self.rewind(iter_mark);
                if sig != MatchSignal::Fail || count < q.min { self.pop_quant_greedy_fail(); return Ok(None); }
                Ok(Some(self.begin_quant_greedy_backtrack(fidx, qid)?))
            }
            QuantSimpleGreedyPhase::BacktrackK => {
                if sig != MatchSignal::Fail || try_idx <= q.min { self.pop_quant_greedy_fail(); return Ok(None); }
                let next_idx = try_idx - 1;
                let (cp_pos, cp_mark) = {
                    let Frame::QuantSimpleGreedy(st) = &mut self.s.frames[fidx] else { unreachable!() };
                    let (p, m) = st.checkpoints[next_idx];
                    st.try_idx = next_idx; st.cur_pos = p; st.iter_mark = m; (p, m)
                };
                self.rewind(cp_mark);
                if trace && self.trace_enabled {
                    self.push_trace_from_trail(TraceEventKind::Backtrack, "<quant>", self.rule_depth, cp_pos, cp_pos, format!("count={}", next_idx))?;
                }
                Ok(Some(StepControl::Next(self.enter_quant_finish(qid, next_idx, cp_pos)?, cp_pos)))
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn return_quant_simple_greedy(&mut self, trace: bool, diag: bool, barrier_fidx: usize, pos: usize) -> Result<StepControl, RegexRuntimeError> {
        let (qid, phase, heights, iter_mark, prev_count, prev_pos, entry_cg) = match &self.s.frames[barrier_fidx] {
            Frame::QuantSimpleGreedy(st) => (st.qid, st.phase, st.heights, st.iter_mark, st.count, st.cur_pos, st.entry_commit_guards),
            _ => unreachable!(),
        };
        let q = self.module.quants[qid as usize];
        let count = prev_count.saturating_add(1);
        let progressed = pos > prev_pos;
        let no_commit = if phase != QuantSimpleGreedyPhase::CollectSep && !progressed && count < q.min {
            self.commit_guard_count == entry_cg
        } else {
            false
        };
        self.cleanup_frames_above_dyn(diag, barrier_fidx)?;
        if phase == QuantSimpleGreedyPhase::CollectSep {
            if let Frame::QuantSimpleGreedy(st) = &mut self.s.frames[barrier_fidx] { st.phase = QuantSimpleGreedyPhase::CollectBody; }
            self.truncate_open_heights(heights, true);
            return Ok(StepControl::Next(q.body_pc, pos));
        }
        let cur_mark = self.mark();
        if can_fast_forward_zero_progress(q, progressed, count, cur_mark, iter_mark, trace, no_commit) {
            let Some(Frame::QuantSimpleGreedy(state)) = self.s.frames.pop() else { unreachable!() };
            self.truncate_open_heights(heights, false); self.recycle_quant_greedy(state);
            return Ok(StepControl::Next(self.enter_quant_finish(qid, q.min, pos)?, pos));
        }
        let cp_delta = match &self.s.frames[barrier_fidx] { Frame::QuantSimpleGreedy(st) => vec_push_delta_bytes(&st.checkpoints), _ => unreachable!() };
        if cp_delta > 0 { self.charge_alloc(cp_delta)?; }
        if let Frame::QuantSimpleGreedy(st) = &mut self.s.frames[barrier_fidx] { st.count = count; st.checkpoints.push((pos, cur_mark)); }
        if (!progressed && count >= q.min) || q.max.is_some_and(|m| count >= m) {
            self.truncate_open_heights(heights, false);
            if count < q.min { self.pop_quant_greedy_fail(); return Ok(StepControl::Unwind(MatchSignal::Fail)); }
            self.begin_quant_greedy_backtrack(barrier_fidx, qid)
        } else {
            let (np, npc) = next_sep_or_body(true, q, QuantSimpleGreedyPhase::CollectSep, QuantSimpleGreedyPhase::CollectBody);
            if let Frame::QuantSimpleGreedy(st) = &mut self.s.frames[barrier_fidx] { st.cur_pos = pos; st.iter_mark = cur_mark; st.phase = np; }
            self.truncate_open_heights(heights, true);
            Ok(StepControl::Next(npc, pos))
        }
    }

    #[cold]
    #[inline(never)]
    fn push_quant_comp_step(&mut self, qid: u32, count: usize, pos: usize, is_greedy: bool) -> Result<Option<Pc>, RegexRuntimeError> {
        let q = self.module.quants[qid as usize];
        if q.max.is_some_and(|m| count >= m) { return Ok(None); }
        let (phase, next_pc) = next_sep_or_body(count > 0, q, QuantCompPhase::Sep, QuantCompPhase::Body);
        let st = self.take_quant_comp_state(qid, count, pos, self.mark(), phase)?;
        let fidx = self.push_frame(if is_greedy { Frame::QuantCompGreedy(st) } else { Frame::QuantCompLazyStep(st) })?;
        self.push_sub_open(fidx)?;
        Ok(Some(next_pc))
    }

    #[cold]
    #[inline(never)]
    fn enter_quant_comp(&mut self, qid: u32, count: usize, pos: usize, is_greedy: bool) -> Result<Option<Pc>, RegexRuntimeError> {
        self.tick()?;
        let q = self.module.quants[qid as usize];
        if is_greedy {
            if let Some(npc) = self.push_quant_comp_step(qid, count, pos, true)? { return Ok(Some(npc)); }
            return Ok(if count >= q.min { Some(self.enter_quant_finish(qid, count, pos)?) } else { None });
        }
        if count >= q.min {
            let st = self.take_quant_comp_state(qid, count, pos, self.mark(), QuantCompPhase::Body)?;
            self.push_frame(Frame::QuantCompLazyTryK(st))?;
            return Ok(Some(self.enter_quant_finish(qid, count, pos)?));
        }
        self.push_quant_comp_step(qid, count, pos, false)
    }

    #[cold]
    #[inline(never)]
    fn return_quant_comp(&mut self, trace: bool, barrier_fidx: usize, pos: usize) -> Result<StepControl, RegexRuntimeError> {
        let (is_greedy, qid, count, start_pos, iter_mark, phase, entry_cg) = match &self.s.frames[barrier_fidx] {
            Frame::QuantCompGreedy(st) => (true, st.qid, st.count, st.start_pos, st.mark, st.phase, st.entry_commit_guards),
            Frame::QuantCompLazyStep(st) => (false, st.qid, st.count, st.start_pos, st.mark, st.phase, st.entry_commit_guards),
            _ => unreachable!(),
        };
        let q = self.module.quants[qid as usize];
        if phase == QuantCompPhase::Sep {
            self.s.sub_open.pop();
            self.push_frame(Frame::QuantCompSepInBody { frame_idx: barrier_fidx })?;
            match &mut self.s.frames[barrier_fidx] {
                Frame::QuantCompGreedy(st) | Frame::QuantCompLazyStep(st) => st.phase = QuantCompPhase::Body,
                _ => unreachable!(),
            }
            self.push_sub_open(barrier_fidx)?;
            return Ok(StepControl::Next(q.body_pc, pos));
        }
        let mut next_count = count.saturating_add(1);
        let progressed = pos > start_pos;
        let no_commit = if !progressed && next_count < q.min { self.commit_guard_count == entry_cg } else { false };
        self.s.sub_open.pop();
        let direct_k = is_greedy && barrier_fidx + 1 == self.s.frames.len();
        if let Frame::QuantCompGreedy(st) = &mut self.s.frames[barrier_fidx] { st.body_succeeded = true; st.direct_k = direct_k; }
        if !direct_k { self.push_frame(Frame::QuantCompInK { frame_idx: barrier_fidx })?; }
        if can_fast_forward_zero_progress(q, progressed, next_count, self.mark(), iter_mark, trace, no_commit) { next_count = q.min; }
        if pos == start_pos && next_count >= q.min {
            Ok(StepControl::Next(self.enter_quant_finish(qid, next_count, pos)?, pos))
        } else {
            Ok(self.enter_quant_comp(qid, next_count, pos, is_greedy)?.map_or(StepControl::Unwind(MatchSignal::Fail), |npc| StepControl::Next(npc, pos)))
        }
    }

    #[cold]
    #[inline(never)]
    fn try_goal_ws(&mut self, sigspace: bool, trace: bool, diag: bool, pos: usize, ret_target: CallReturnTarget) -> Result<Result<usize, StepControl>, RegexRuntimeError> {
        if !sigspace { return Ok(Ok(pos)); }
        if let Some(ws_rid) = self.module.ws_rule {
            return Ok(Err(match self.enter_rule_call_dyn((trace, diag), ws_rid, CALL_FLAG_SILENT | CALL_FLAG_WS_WRAPPER, CallArgs::Explicit(&[]), pos, ret_target)? {
                Some(ep) => StepControl::Next(ep, pos),
                None => {
                    if diag { self.note_failure_desc_ref(pos, "<ws>")?; }
                    StepControl::Unwind(MatchSignal::Fail)
                }
            }));
        }
        Ok(match match_default_ws(self.input, self.match_end, self.slice_ctx, pos, self.flags.ascii, &mut self.step_budget)? {
            Some(p) => Ok(p),
            None => {
                if diag { self.note_failure_desc_ref(pos, "<ws>")?; }
                Err(StepControl::Unwind(MatchSignal::Fail))
            }
        })
    }

    #[cold]
    #[inline(never)]
    fn exec_goal(&mut self, diag: bool, goal_id: u32, pos: usize) -> Result<Pc, RegexRuntimeError> {
        let open_pc = self.module.goal_meta[goal_id as usize].open_pc;
        self.charge_alloc(core::mem::size_of::<GoalOpenState>())?;
        let fidx = self.push_frame(Frame::GoalOpen(Box::new(GoalOpenState {
            meta_id: goal_id, open_pos: pos, start_mark: self.mark(), saved_goal: diag.then(|| self.goal_fail.clone()),
        })))?;
        self.push_sub_open(fidx)?;
        Ok(open_pc)
    }

    #[cold]
    #[inline(never)]
    fn return_goal(&mut self, trace: bool, diag: bool, barrier_fidx: usize, pos: usize) -> Result<StepControl, RegexRuntimeError> {
        match &self.s.frames[barrier_fidx] {
            Frame::GoalOpen(st) => {
                let (meta_id, open_pos) = (st.meta_id, st.open_pos);
                self.s.sub_open.pop();
                let m = &self.module.goal_meta[meta_id as usize];
                let (sigspace, inner_pc) = (m.sigspace, m.inner_pc);
                let (goal_desc, open_desc) = if diag || (trace && self.trace_enabled) {
                    (self.eval_goal_desc(&m.goal_desc, None)?, self.eval_goal_desc(&m.open_desc, Some((open_pos, pos)))?)
                } else { (String::new(), String::new()) };
                if trace && self.trace_enabled {
                    let cur_rule = self.module.str_at(self.current_rule_name_id()).to_string();
                    self.push_trace_from_trail(TraceEventKind::Goal, &cur_rule, self.rule_depth, open_pos, pos, format!("open {} expecting {}", open_desc, goal_desc))?;
                }
                self.charge_alloc(core::mem::size_of::<GoalInnerState>())?;
                let inner_fidx = self.push_frame(Frame::GoalInInner(Box::new(GoalInnerState {
                    open_fidx: barrier_fidx, meta_id, open_pos, inner_mark: self.mark(), goal_ever_matched: false, deepest_goal_miss: None, goal_desc, open_desc, in_inner: false,
                })))?;
                let pos = match self.try_goal_ws(sigspace, trace, diag, pos, CallReturnTarget::GoalAfterOpenWs(check_u32_idx(inner_fidx)?))? {
                    Ok(p) => p, Err(ctrl) => return Ok(ctrl),
                };
                if let Frame::GoalInInner(state) = &mut self.s.frames[inner_fidx] { state.in_inner = true; }
                self.push_sub_open(inner_fidx)?;
                Ok(StepControl::Next(inner_pc, pos))
            }
            Frame::GoalInInner(state) => {
                let meta_id = state.meta_id;
                self.s.sub_open.pop();
                let (sigspace, goal_pc) = { let m = &self.module.goal_meta[meta_id as usize]; (m.sigspace, m.goal_pc) };
                let close_fidx = self.push_frame(Frame::GoalTryClose { inner_fidx: barrier_fidx, meta_id, before_goal: pos, matched_this_goal: false, in_goal: false })?;
                let pos = match self.try_goal_ws(sigspace, trace, diag, pos, CallReturnTarget::GoalBeforeCloseWs(check_u32_idx(close_fidx)?))? {
                    Ok(p) => p, Err(ctrl) => return Ok(ctrl),
                };
                if let Frame::GoalTryClose { before_goal, in_goal, .. } = &mut self.s.frames[close_fidx] { *before_goal = pos; *in_goal = true; }
                self.push_sub_open(close_fidx)?;
                Ok(StepControl::Next(goal_pc, pos))
            }
            Frame::GoalTryClose { inner_fidx, meta_id, before_goal, .. } => {
                let (inner_fidx, meta_id, before_goal) = (*inner_fidx, *meta_id, *before_goal);
                self.s.sub_open.pop();
                if let Frame::GoalTryClose { matched_this_goal, .. } = &mut self.s.frames[barrier_fidx] { *matched_this_goal = true; }
                let (open_fidx, goal_desc) = match &mut self.s.frames[inner_fidx] {
                    Frame::GoalInInner(state) => {
                        state.goal_ever_matched = true;
                        (state.open_fidx, if trace && self.trace_enabled { state.goal_desc.clone() } else { String::new() })
                    }
                    _ => unreachable!(),
                };
                if diag && self.goal_fail.as_ref().is_some_and(|gf| gf.offset <= pos) {
                    if let Frame::GoalOpen(st) = &self.s.frames[open_fidx] { if let Some(sg) = &st.saved_goal { self.goal_fail = sg.clone(); } }
                }
                if trace && self.trace_enabled {
                    let cur_rule = self.module.str_at(self.current_rule_name_id()).to_string();
                    self.push_trace_from_trail(TraceEventKind::Goal, &cur_rule, self.rule_depth, before_goal, pos, format!("matched closing {}", goal_desc))?;
                }
                self.push_frame(Frame::GoalInK { close_fidx: barrier_fidx })?;
                Ok(StepControl::Next(self.module.goal_meta[meta_id as usize].join_pc, pos))
            }
            _ => unreachable!(),
        }
    }

    #[cold]
    #[inline(never)]
    fn unwind_goal_in_inner(&mut self, trace: bool, diag: bool, state: GoalInnerState) -> Result<(), RegexRuntimeError> {
        if state.in_inner { self.s.sub_open.pop(); }
        self.rewind(state.inner_mark);
        if !state.goal_ever_matched {
            if let Some(miss_pos) = state.deepest_goal_miss {
                if diag || (trace && self.trace_enabled) {
                    let cur_rule = self.module.str_at(self.current_rule_name_id()).to_string();
                    if diag {
                        self.record_goal_fail(miss_pos, cur_rule.clone(), state.goal_desc.clone(), state.open_desc.clone(), state.open_pos)?;
                        self.note_failure_desc_ref(miss_pos, &state.goal_desc)?;
                    }
                    if trace && self.trace_enabled {
                        let (ol, oc) = line_col_at(self.input, state.open_pos);
                        self.push_trace_from_trail(TraceEventKind::Goal, &cur_rule, self.rule_depth, miss_pos, miss_pos, format!("missing closing {} (to match {} at line {}:{})", state.goal_desc, state.open_desc, ol, oc))?;
                    }
                }
            }
        }
        self.s.sub_open.push(state.open_fidx);
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn enter_conj_exact_step(&mut self, trace: bool, diag: bool, driver_fidx: usize, table_id: u32, idx: u32, span: (usize, usize)) -> Result<(Pc, usize), RegexRuntimeError> {
        let (start_pos, target_end) = span;
        let tbl = &self.module.conj_tables[table_id as usize];
        if (idx as usize) >= tbl.branches.len() {
            if diag {
                let (scf, sgf) = match &self.s.frames[driver_fidx] {
                    Frame::ConjDriverZero(st) => st.diag.as_ref().map_or((None, None), |d| (d.committed_fail.clone(), d.goal_fail.clone())),
                    Frame::ConjDriverNonZero(st) => st.diag.as_ref().map_or((None, None), |d| (d.committed_fail.clone(), d.goal_fail.clone())),
                    _ => (None, None),
                };
                self.clear_stale_diag_before(target_end, scf, sgf);
            }
            let join_pc = tbl.join_pc;
            self.push_frame(Frame::ConjInK { driver_fidx })?;
            return Ok((join_pc, target_end));
        }
        let is_pure = !trace && tbl.pure_span_preds.get(idx as usize).copied().unwrap_or(false);
        let branch_pc = tbl.branches[idx as usize];
        let fidx = if is_pure {
            self.tick()?;
            let heights = self.open_heights();
            self.charge_alloc(core::mem::size_of::<ConjPureCheckState>())?;
            self.push_frame(Frame::ConjPureCheck(Box::new(ConjPureCheckState { driver_fidx, table_id, idx, start_pos, target_end, mark: self.mark(), heights })))?
        } else {
            let orig_suppress = self.suppress_failures;
            self.charge_alloc(core::mem::size_of::<ConjExactState>())?;
            self.push_frame(Frame::ConjExact(Box::new(ConjExactState {
                driver_fidx, table_id, idx, start_pos, target_end, mark: self.mark(), hit_target: false, downstream_override: None, orig_suppress,
            })))?
        };
        self.push_sub_open(fidx)?;
        Ok((branch_pc, start_pos))
    }

    fn push_conj_driver_zero(&mut self, table_id: u32, pos: usize, diag: Option<SavedDiag>) -> Result<(), RegexRuntimeError> {
        let orig_suppress = self.suppress_failures;
        self.charge_alloc(core::mem::size_of::<ConjDriverZeroState>())?;
        let fidx = self.push_frame(Frame::ConjDriverZero(Box::new(ConjDriverZeroState {
            table_id, start_pos: pos, mark: self.mark(), orig_suppress, own_ratchet_abort: false, downstream_override: None, diag,
        })))?;
        self.push_sub_open(fidx)
    }

    #[cold]
    #[inline(never)]
    fn exec_conj_ordered(&mut self, trace: bool, diag: bool, conj_id: u32, pos: usize) -> Result<StepControl, RegexRuntimeError> {
        let tbl = &self.module.conj_tables[conj_id as usize];
        let Some(&first_pc) = tbl.branches.first() else { return Ok(StepControl::Next(tbl.join_pc, pos)) };
        if trace && self.trace_enabled && tbl.branches.len() > 1 {
            self.push_trace_from_trail(TraceEventKind::Conj, "<conj>", self.rule_depth, pos, pos, format!("&& ordered ({} branches)", tbl.branches.len()))?;
        }
        let saved_diag = self.save_diag_inline(diag);
        self.push_conj_driver_zero(conj_id, pos, saved_diag)?;
        Ok(StepControl::Next(first_pc, pos))
    }

    #[cold]
    #[inline(never)]
    fn exec_conj_longest(&mut self, trace: bool, diag: bool, conj_id: u32, pos: usize) -> Result<StepControl, RegexRuntimeError> {
        let tbl = &self.module.conj_tables[conj_id as usize];
        let branch_count = tbl.branches.len();
        if branch_count == 0 { return Ok(StepControl::Next(tbl.join_pc, pos)); }
        let fallback_driver_idx = tbl.fallback_driver_idx as usize;
        let orig_trace = core::mem::replace(&mut self.trace_enabled, false);
        let saved = self.save_full_diag(diag);
        let mut best_driver: Option<(usize, usize, usize)> = None;
        let probe_res: Result<bool, RegexRuntimeError> = (|| {
            for bi in 0..branch_count {
                self.tick()?;
                let pm = self.mark();
                let cand = self.probe_declarative_prefix(self.module.conj_tables[conj_id as usize].branches[bi], pos, self.rule_depth, LtmScore::zero())?;
                self.rewind(pm);
                let Some((_, sc)) = cand else { return Ok(false) };
                if !sc.terminated && best_driver.is_none_or(|(bi0, d0, l0)| sc.decl_len.cmp(&d0).then_with(|| l0.cmp(&sc.lit_prefix)).then_with(|| bi.cmp(&bi0)) == core::cmp::Ordering::Less) {
                    best_driver = Some((bi, sc.decl_len, sc.lit_prefix));
                }
            }
            Ok(true)
        })();
        self.trace_enabled = orig_trace;

        if !probe_res? {
            if diag { self.committed_fail = saved.committed_fail; self.goal_fail = saved.goal_fail; }
            return Ok(StepControl::Unwind(MatchSignal::Fail));
        }
        let saved_diag = diag.then(|| SavedDiag { committed_fail: saved.committed_fail.clone(), goal_fail: saved.goal_fail.clone() });
        if diag { self.restore_full_diag(saved); }
        let driver_idx = best_driver.map_or(fallback_driver_idx.min(branch_count - 1), |(i, _, _)| i);
        if trace && self.trace_enabled {
            self.push_trace_from_trail(TraceEventKind::Conj, "<conj>", self.rule_depth, pos, pos, format!("& ltm ({} branches, driver #{})", branch_count, driver_idx))?;
        }
        let driver_pc = self.module.conj_tables[conj_id as usize].branches[driver_idx];
        if driver_idx == 0 {
            self.push_conj_driver_zero(conj_id, pos, saved_diag)?;
        } else {
            let orig_suppress = self.suppress_failures;
            let fidx = check_u32_idx(self.s.frames.len())? as usize;
            check_u32_idx(self.s.sub_open.len())?;
            let total_bytes = core::mem::size_of::<ConjNonZeroState>()
                .saturating_add(vec_push_delta_bytes(&self.s.frames))
                .saturating_add(vec_push_delta_bytes(&self.s.sub_open));
            self.charge_alloc(total_bytes)?;
            let pre_driver_furthest = (trace && orig_trace).then(|| (self.furthest_pos, self.furthest_rule, self.furthest_expected.clone()));
            self.trace_enabled = false;
            self.s.frames.push(Frame::ConjDriverNonZero(Box::new(ConjNonZeroState {
                table_id: conj_id, driver_idx: driver_idx as u32, start_pos: pos, mark: self.mark(),
                orig_suppress, orig_trace, seen_ends: BTreeSet::new(), exact_override: None, own_ratchet_abort: false,
                diag: saved_diag, pre_driver_furthest, saved: None, replaying_trace: false, post_replay: None,
            })));
            self.s.sub_open.push(fidx);
        }
        Ok(StepControl::Next(driver_pc, pos))
    }

    fn split_trail_backup(&mut self, m: Mark) -> Result<Option<Box<TrailBackup>>, RegexRuntimeError> {
        let (cst_n, refs_n, caps_n, span_n) = if self.flat_spans {
            (0usize, 0usize, 0usize, m.span_or_cst_len as usize)
        } else {
            let n = m.span_or_cst_len as usize;
            let (rn, cn) = if n == 0 {
                (0, 0)
            } else {
                let last = self.s.cst_nodes[n - 1];
                (
                    (last.first_child + last.child_count) as usize,
                    (last.first_cap + last.cap_count) as usize,
                )
            };
            (n, rn, cn, 0)
        };
        let has_trail_delta = self.s.cap_trail.len() > m.cap_len as usize
            || self.s.pos_trail.len() > m.pos_len as usize
            || self.s.child_stage.len() > m.child_len as usize
            || (!self.flat_spans
                && (self.s.cst_nodes.len() > cst_n
                    || self.s.cst_child_refs.len() > refs_n
                    || self.s.cst_caps.len() > caps_n))
            || self.s.alias_undo.len() > m.alias_undo_len as usize
            || (self.flat_spans && self.s.span_trail.len() > span_n)
            || self.cap_start_override != m.cap_start()
            || self.cap_end_override != m.cap_end();
        if !has_trail_delta {
            return Ok(None);
        }
        let bytes = core::mem::size_of::<TrailBackup>()
            .saturating_add(self.s.cap_trail.len().saturating_sub(m.cap_len as usize).saturating_mul(core::mem::size_of::<(u32, usize, usize)>()))
            .saturating_add(self.s.pos_trail.len().saturating_sub(m.pos_len as usize).saturating_mul(core::mem::size_of::<PosEntry>()))
            .saturating_add(self.s.child_stage.len().saturating_sub(m.child_len as usize).saturating_mul(core::mem::size_of::<u32>()))
            .saturating_add(if self.flat_spans { 0 } else { self.s.cst_nodes.len().saturating_sub(cst_n).saturating_mul(core::mem::size_of::<FlatCstNode>()) })
            .saturating_add(if self.flat_spans { 0 } else { self.s.cst_child_refs.len().saturating_sub(refs_n).saturating_mul(core::mem::size_of::<u32>()) })
            .saturating_add(if self.flat_spans { 0 } else { self.s.cst_caps.len().saturating_sub(caps_n).saturating_mul(core::mem::size_of::<FlatCap>()) })
            .saturating_add(self.s.alias_undo.len().saturating_sub(m.alias_undo_len as usize).saturating_mul(core::mem::size_of::<u32>()))
            .saturating_add(if self.flat_spans { self.s.span_trail.len().saturating_sub(span_n).saturating_mul(core::mem::size_of::<HighlightSpan>()) } else { 0 });
        self.charge_alloc(bytes)?;
        Ok(Some(Box::new(TrailBackup {
            caps: self.s.cap_trail.split_off(m.cap_len as usize),
            pos: self.s.pos_trail.split_off(m.pos_len as usize),
            child_stage: self.s.child_stage.split_off(m.child_len as usize),
            cst_nodes: if self.flat_spans { Vec::new() } else { self.s.cst_nodes.split_off(cst_n) },
            cst_child_refs: if self.flat_spans { Vec::new() } else { self.s.cst_child_refs.split_off(refs_n) },
            cst_caps: if self.flat_spans { Vec::new() } else { self.s.cst_caps.split_off(caps_n) },
            alias_undo: self.s.alias_undo.split_off(m.alias_undo_len as usize),
            spans: if self.flat_spans { self.s.span_trail.split_off(span_n) } else { Vec::new() },
            cs: core::mem::replace(&mut self.cap_start_override, m.cap_start()),
            ce: core::mem::replace(&mut self.cap_end_override, m.cap_end()),
        })))
    }

    fn restore_trail_backup(&mut self, m: Mark, backup: Option<Box<TrailBackup>>) {
        self.rewind(m);
        if let Some(b) = backup {
            self.s.cap_trail.extend(b.caps); self.s.pos_trail.extend(b.pos);
            self.s.child_stage.extend(b.child_stage); self.s.cst_nodes.extend(b.cst_nodes);
            self.s.cst_child_refs.extend(b.cst_child_refs); self.s.cst_caps.extend(b.cst_caps);
            self.s.alias_undo.extend(b.alias_undo); self.s.span_trail.extend(b.spans);
            self.cap_start_override = b.cs; self.cap_end_override = b.ce;
        }
    }

    #[cold]
    #[inline(never)]
    fn return_conj(&mut self, trace: bool, diag: bool, barrier_fidx: usize, pos: usize) -> Result<StepControl, RegexRuntimeError> {
        match &self.s.frames[barrier_fidx] {
            Frame::ConjPureCheck(st) => {
                if pos != st.target_end { return Ok(StepControl::Unwind(MatchSignal::Fail)); }
                let (driver_fidx, table_id, next_idx, start_pos, target_end, m, h) = (st.driver_fidx, st.table_id, st.idx + 1, st.start_pos, st.target_end, st.mark, st.heights);
                let tbl = &self.module.conj_tables[table_id as usize];
                if !trace && (next_idx as usize) < tbl.branches.len() && tbl.pure_span_preds.get(next_idx as usize).copied().unwrap_or(false) {
                    let next_pc = tbl.branches[next_idx as usize];
                    self.tick()?;
                    self.cleanup_frames_above_dyn(diag, barrier_fidx)?;
                    self.truncate_open_heights(h, true);
                    self.rewind(m);
                    if let Frame::ConjPureCheck(st) = &mut self.s.frames[barrier_fidx] { st.idx = next_idx; }
                    return Ok(StepControl::Next(next_pc, start_pos));
                }
                self.cleanup_frames_above_dyn(diag, barrier_fidx)?;
                self.s.frames.pop(); self.truncate_open_heights(h, false); self.rewind(m);
                let (npc, npos) = self.enter_conj_exact_step(trace, diag, driver_fidx, table_id, next_idx, (start_pos, target_end))?;
                Ok(StepControl::Next(npc, npos))
            }
            Frame::ConjExact(st) => {
                if st.downstream_override.is_some() { return Ok(StepControl::Unwind(MatchSignal::CutRule)); }
                if pos != st.target_end { return Ok(StepControl::Unwind(MatchSignal::Fail)); }
                let (driver_fidx, table_id, next_idx, start_pos, target_end) = (st.driver_fidx, st.table_id, st.idx + 1, st.start_pos, st.target_end);
                if let Frame::ConjExact(st) = &mut self.s.frames[barrier_fidx] { st.hit_target = true; }
                self.s.sub_open.pop();
                self.push_frame(Frame::ConjExactInNext { fidx: barrier_fidx })?;
                let (npc, npos) = self.enter_conj_exact_step(trace, diag, driver_fidx, table_id, next_idx, (start_pos, target_end))?;
                Ok(StepControl::Next(npc, npos))
            }
            Frame::ConjDriverZero(st) => {
                if st.downstream_override.is_some() { return Ok(StepControl::Unwind(MatchSignal::CutRule)); }
                let (table_id, start_pos) = (st.table_id, st.start_pos);
                self.s.sub_open.pop();
                self.push_frame(Frame::ConjDriverZeroInExact { driver_fidx: barrier_fidx })?;
                let (npc, npos) = self.enter_conj_exact_step(trace, diag, barrier_fidx, table_id, 1, (start_pos, pos))?;
                Ok(StepControl::Next(npc, npos))
            }
            Frame::ConjDriverNonZero(state) => {
                if state.replaying_trace || state.seen_ends.contains(&pos) { return Ok(StepControl::Unwind(MatchSignal::Fail)); }
                if state.exact_override.is_some() { return Ok(StepControl::Unwind(MatchSignal::CutRule)); }
                let (table_id, start_pos, orig_trace, m) = (state.table_id, state.start_pos, state.orig_trace, state.mark);
                let backup = self.split_trail_backup(m)?;
                if let Frame::ConjDriverNonZero(st) = &mut self.s.frames[barrier_fidx] {
                    st.seen_ends.insert(pos); st.saved = backup; st.own_ratchet_abort = false;
                }
                self.trace_enabled = orig_trace; self.s.sub_open.pop();
                self.push_frame(Frame::ConjDriverNonZeroInExact { driver_fidx: barrier_fidx })?;
                let (npc, npos) = self.enter_conj_exact_step(trace, diag, barrier_fidx, table_id, 0, (start_pos, pos))?;
                Ok(StepControl::Next(npc, npos))
            }
            _ => unreachable!(),
        }
    }

    #[cold]
    #[inline(never)]
    fn unwind_conj_driver_non_zero_in_exact(&mut self, driver_fidx: usize, sig: &mut MatchSignal) {
        self.trace_enabled = false;
        self.s.sub_open.push(driver_fidx);
        if let Frame::ConjDriverNonZero(state) = &mut self.s.frames[driver_fidx] {
            match *sig {
                MatchSignal::RatchetAbort => {
                    state.exact_override = Some(if state.own_ratchet_abort { MatchSignal::Fail } else { MatchSignal::RatchetAbort });
                    self.suppress_failures = state.orig_suppress + 1; *sig = MatchSignal::CutRule;
                }
                MatchSignal::CutAlt | MatchSignal::CutRule => {
                    state.exact_override = Some(*sig); self.suppress_failures = state.orig_suppress + 1; *sig = MatchSignal::CutRule;
                }
                MatchSignal::Fail => { let (m, b) = (state.mark, core::mem::take(&mut state.saved)); self.restore_trail_backup(m, b); }
                MatchSignal::Matched(_) => unreachable!(),
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn unwind_conj_driver_non_zero(&mut self, trace: bool, mut state: Box<ConjNonZeroState>, sig: &mut MatchSignal) -> Result<Option<StepControl>, RegexRuntimeError> {
        self.s.sub_open.pop(); self.trace_enabled = state.orig_trace; self.suppress_failures = state.orig_suppress; self.rewind(state.mark);
        if state.replaying_trace {
            if let Some((dsig, fd, gs)) = state.post_replay.take() { self.restore_full_diag(fd); self.goal_fail_seq = gs; *sig = dsig; }
            return Ok(None);
        }
        if let Some(ov) = state.exact_override { *sig = ov; return Ok(None); }
        if trace && state.orig_trace && state.seen_ends.is_empty() {
            state.post_replay = Some((*sig, self.save_full_diag(true), self.goal_fail_seq));
            if let Some((p, r, e)) = state.pre_driver_furthest.take() { self.furthest_pos = p; self.furthest_rule = r; self.furthest_expected = e; }
            if let Some(d) = state.diag.clone() { self.committed_fail = d.committed_fail; self.goal_fail = d.goal_fail; }
            state.replaying_trace = true;
            let (branch_pc, start_p) = (self.module.conj_tables[state.table_id as usize].branches[state.driver_idx as usize], state.start_pos);
            let fidx = self.push_frame(Frame::ConjDriverNonZero(state))?;
            self.push_sub_open(fidx)?;
            return Ok(Some(StepControl::Next(branch_pc, start_p)));
        }
        Ok(None)
    }

    #[cold]
    #[inline(never)]
    fn exec_lookahead(&mut self, diag: bool, positive: bool, body_pc: Pc, join_pc: Pc, pos: usize) -> Result<Pc, RegexRuntimeError> {
        let idx = check_u32_idx(self.s.lookahead_stack.len())?;
        let fidx = check_u32_idx(self.s.frames.len())? as usize;
        check_u32_idx(self.s.sub_open.len())?;
        let total_bytes = vec_push_delta_bytes(&self.s.lookahead_stack)
            .saturating_add(vec_push_delta_bytes(&self.s.frames))
            .saturating_add(vec_push_delta_bytes(&self.s.sub_open));
        if total_bytes > 0 { self.charge_alloc(total_bytes)?; }
        let saved_diag = self.save_diag_inline(diag);
        let saved_match_end = core::mem::replace(&mut self.match_end, self.input.len());
        if !positive { self.suppress_failures += 1; }
        let heights = self.open_heights();
        self.s.lookahead_stack.push(LookaheadState {
            positive, start_pos: pos, join_pc, mark: self.mark(), saved_match_end, heights, diag: saved_diag,
        });
        self.s.frames.push(Frame::Lookahead { idx });
        self.s.sub_open.push(fidx);
        Ok(body_pc)
    }

    #[inline]
    fn restore_lookahead(&mut self, diag: bool, st: LookaheadState) {
        self.truncate_open_heights(st.heights, false); self.match_end = st.saved_match_end;
        if !st.positive { self.suppress_failures -= 1; }
        self.rewind(st.mark);
        if diag { let (cf, gf) = st.diag.map_or((None, None), |d| (d.committed_fail, d.goal_fail)); self.committed_fail = cf; self.goal_fail = gf; }
    }

    // -------------------------------------------------------------------------
    // Main non-recursive bytecode interpreter loop (`TRACE`, `FLAT`, `DIAG`).
    // -------------------------------------------------------------------------

    #[inline]
    fn run_unwind<const TRACE: bool, const FLAT: bool, const DIAG: bool>(
        &mut self, mut sig: MatchSignal,
    ) -> Result<Result<(Pc, usize), MatchSignal>, RegexRuntimeError> {
        loop {
            match self.s.frames.last() {
                None => return Ok(Err(sig)),
                Some(&Frame::Alt { idx }) => { if let Some(StepControl::Next(npc, npos)) = self.unwind_alt::<TRACE, DIAG>(idx, &mut sig)? { return Ok(Ok((npc, npos))); } continue; }
                Some(&Frame::QuantAtomGreedy { qid, cur_count, cur_pos, mark }) => {
                    self.rewind(mark);
                    let q = self.module.quants[qid as usize];
                    if sig == MatchSignal::Fail && (cur_count as usize) > q.min {
                        let (nc, np) = (cur_count - 1, cur_pos - 1);
                        if TRACE && self.trace_enabled { self.push_trace_from_trail(TraceEventKind::Backtrack, "<quant>", self.rule_depth, np, np, format!("count={}", nc))?; }
                        if let Some(Frame::QuantAtomGreedy { cur_count: c, cur_pos: p, .. }) = self.s.frames.last_mut() { *c = nc; *p = np; }
                        return Ok(Ok((q.join_pc, np)));
                    }
                    self.s.frames.pop(); continue;
                }
                Some(&Frame::QuantRatchet { idx }) => { if let Some(StepControl::Next(npc, npos)) = self.unwind_quant_ratchet(idx, sig) { return Ok(Ok((npc, npos))); } continue; }
                Some(Frame::QuantSimpleLazy(_)) => { if let Some(StepControl::Next(npc, npos)) = self.unwind_quant_simple_lazy(sig)? { return Ok(Ok((npc, npos))); } continue; }
                Some(Frame::QuantSimpleGreedy(_)) => { if let Some(StepControl::Next(npc, npos)) = self.unwind_quant_simple_greedy(TRACE, sig)? { return Ok(Ok((npc, npos))); } continue; }
                _ => {}
            }

            match self.s.frames.pop().unwrap() {
                Frame::SubVmBarrier { heights, .. } => { self.truncate_open_heights(heights, false); return Ok(Err(sig)); }
                Frame::PosCapUndoBegin { mark } => { if let Some(e) = self.s.pos_open.pop() { self.active_pos_scope = e.parent_scope; } self.rewind(mark); }
                Frame::PosCapUndoEnd { entry, cap_mark } => { self.rewind(cap_mark); self.active_pos_scope = entry.child_scope; self.s.pos_open.push(entry); }
                Frame::NamedCapUndoBegin { mark } => { self.s.named_open.pop(); self.rewind(mark); }
                Frame::NamedCapUndoEnd(st) => {
                    let drain_from = st.alias_undo_len.min(self.s.alias_undo.len());
                    for nid in self.s.alias_undo.drain(drain_from..) {
                        if let Some(node) = self.s.cst_nodes.get_mut(nid as usize) {
                            node.alias_id = FLAT_ALIAS_NONE;
                        }
                    }
                    self.rewind(st.cap_mark);
                    self.s.named_open.push(st.entry);
                }
                Frame::FlagsUndoBegin => { if let Some((pf, _)) = self.s.flags_open.pop() { self.flags = pf; } }
                Frame::FlagsUndoEnd { prev_flags, new_flags } => { self.flags = new_flags; self.s.flags_open.push((prev_flags, new_flags)); }
                Frame::CommitGuard { is_rule_cut, saved_diag, .. } => {
                    self.commit_guard_count -= 1;
                    let will_cut = matches!(sig, MatchSignal::Fail | MatchSignal::RatchetAbort) || (is_rule_cut && sig == MatchSignal::CutAlt);
                    if DIAG { if let Some(sd) = saved_diag { self.merge_commit_diag(is_rule_cut, *sd, will_cut)?; } }
                    if will_cut { sig = if is_rule_cut { MatchSignal::CutRule } else { MatchSignal::CutAlt }; }
                }
                Frame::AltInK { alt_frame_idx } => {
                    self.s.alt_open.push(alt_frame_idx);
                    if let Frame::Alt { idx } = self.s.frames[alt_frame_idx] { self.s.alt_stack[idx as usize].k_cut_alt = sig == MatchSignal::CutAlt; }
                }
                Frame::QuantCompInK { frame_idx } => {
                    self.s.sub_open.push(frame_idx);
                    if let Frame::QuantCompGreedy(st) = &mut self.s.frames[frame_idx] { st.k_cut_alt = sig == MatchSignal::CutAlt; }
                }
                Frame::QuantCompSepInBody { frame_idx } => {
                    self.s.sub_open.pop();
                    if let Frame::QuantCompGreedy(st) | Frame::QuantCompLazyStep(st) = &mut self.s.frames[frame_idx] { st.phase = QuantCompPhase::Sep; }
                    self.s.sub_open.push(frame_idx);
                }
                Frame::QuantCompGreedy(st) => {
                    let (direct_k, mark, k_cut_alt, body_succeeded, qid, count, start_pos) =
                        (st.direct_k, st.mark, st.k_cut_alt, st.body_succeeded, st.qid, st.count, st.start_pos);
                    self.recycle_quant_comp(st);
                    if !direct_k { self.s.sub_open.pop(); }
                    self.rewind(mark);
                    let eff_k_cut = k_cut_alt || (direct_k && sig == MatchSignal::CutAlt);
                    match sig {
                        MatchSignal::CutRule | MatchSignal::RatchetAbort => {}
                        MatchSignal::CutAlt if !body_succeeded || eff_k_cut => {}
                        MatchSignal::Fail | MatchSignal::CutAlt => {
                            if count >= self.module.quants[qid as usize].min {
                                let npc = self.enter_quant_finish(qid, count, start_pos)?;
                                return Ok(Ok((npc, start_pos)));
                            }
                            sig = MatchSignal::Fail;
                        }
                        MatchSignal::Matched(_) => unreachable!(),
                    }
                }
                Frame::QuantCompLazyTryK(st) => {
                    let (mark, qid, count, start_pos) = (st.mark, st.qid, st.count, st.start_pos);
                    self.recycle_quant_comp(st);
                    self.rewind(mark);
                    if sig == MatchSignal::Fail {
                        if let Some(npc) = self.push_quant_comp_step(qid, count, start_pos, false)? { return Ok(Ok((npc, start_pos))); }
                    }
                }
                Frame::QuantCompLazyStep(st) => { let mark = st.mark; self.recycle_quant_comp(st); self.s.sub_open.pop(); self.rewind(mark); }
                Frame::QuantFinishSepInK { frame_idx } | Frame::GoalInK { close_fidx: frame_idx } => self.s.sub_open.push(frame_idx),
                Frame::QuantFinishSep { join_pc, fallback_pos, mark } => {
                    self.s.sub_open.pop(); self.rewind(mark);
                    if sig == MatchSignal::Fail { return Ok(Ok((join_pc, fallback_pos))); }
                }
                Frame::GoalTryClose { inner_fidx, before_goal, matched_this_goal, in_goal, .. } => {
                    if in_goal {
                        self.s.sub_open.pop();
                        if !matched_this_goal && sig == MatchSignal::Fail {
                            if let Frame::GoalInInner(state) = &mut self.s.frames[inner_fidx] {
                                state.deepest_goal_miss = Some(state.deepest_goal_miss.map_or(before_goal, |p| p.max(before_goal)));
                            }
                        }
                    }
                    self.s.sub_open.push(inner_fidx);
                }
                Frame::GoalInInner(state) => self.unwind_goal_in_inner(TRACE, DIAG, *state)?,
                Frame::GoalOpen(st) => { self.s.sub_open.pop(); self.rewind(st.start_mark); }
                Frame::ConjInK { driver_fidx } => {
                    if sig == MatchSignal::Fail && self.flags.ratchet {
                        match &mut self.s.frames[driver_fidx] {
                            Frame::ConjDriverZero(st) => st.own_ratchet_abort = true,
                            Frame::ConjDriverNonZero(st) => st.own_ratchet_abort = true,
                            _ => {}
                        }
                        sig = MatchSignal::RatchetAbort;
                    }
                }
                Frame::ConjPureCheck(st) => { self.truncate_open_heights(st.heights, false); self.rewind(st.mark); }
                Frame::ConjExactInNext { fidx } | Frame::ConjDriverZeroInExact { driver_fidx: fidx } => {
                    self.s.sub_open.push(fidx);
                    if matches!(sig, MatchSignal::CutAlt | MatchSignal::CutRule) {
                        match &mut self.s.frames[fidx] {
                            Frame::ConjExact(st) => { st.downstream_override = Some(sig); self.suppress_failures = st.orig_suppress + 1; }
                            Frame::ConjDriverZero(st) => { st.downstream_override = Some(sig); self.suppress_failures = st.orig_suppress + 1; }
                            _ => {}
                        }
                        sig = MatchSignal::CutRule;
                    }
                }
                Frame::ConjExact(st) => {
                    self.s.sub_open.pop(); self.suppress_failures = st.orig_suppress; self.rewind(st.mark);
                    if let Some(ov) = st.downstream_override { sig = ov; } else if TRACE && self.trace_enabled && !st.hit_target && sig == MatchSignal::Fail {
                        self.push_trace_from_trail(TraceEventKind::Backtrack, "<conj>", self.rule_depth, st.start_pos, st.target_end, format!("branch #{} rejected span [{}..{}]", st.idx, st.start_pos, st.target_end))?;
                    }
                }
                Frame::ConjDriverZero(st) => {
                    self.s.sub_open.pop(); self.suppress_failures = st.orig_suppress; self.rewind(st.mark);
                    if let Some(ov) = st.downstream_override { sig = ov; }
                    else if st.own_ratchet_abort && sig == MatchSignal::RatchetAbort { sig = MatchSignal::Fail; }
                }
                Frame::ConjDriverNonZeroInExact { driver_fidx } => self.unwind_conj_driver_non_zero_in_exact(driver_fidx, &mut sig),
                Frame::ConjDriverNonZero(state) => { if let Some(StepControl::Next(npc, npos)) = self.unwind_conj_driver_non_zero(TRACE, state, &mut sig)? { return Ok(Ok((npc, npos))); } }
                Frame::Lookahead { idx } => {
                    self.s.lookahead_stack.truncate(idx as usize + 1);
                    let st = self.s.lookahead_stack.pop().unwrap();
                    let (positive, start_pos, join_pc) = (st.positive, st.start_pos, st.join_pc);
                    self.restore_lookahead(DIAG, st);
                    if !positive { return Ok(Ok((join_pc, start_pos))); }
                    sig = MatchSignal::Fail;
                }
                Frame::RuleCall { call_idx } => {
                    let s = self.s.call_stack[call_idx as usize];
                    self.s.call_stack.truncate(call_idx as usize);
                    self.restore_rule_call_state(s); self.rewind(s.sub_mark);
                    if DIAG || TRACE { self.fail_rule_call_diag_trace(TRACE, DIAG, s)?; }
                    if (s.call_flags & CALL_FLAG_ZERO_WIDTH) != 0 && (s.call_flags & CALL_FLAG_NEGATED) != 0 {
                        let CallReturnTarget::Pc(ret_pc) = s.return_target else { unreachable!() };
                        return Ok(Ok((ret_pc, s.start_pos)));
                    }
                    sig = MatchSignal::Fail;
                }
                _ => unreachable!(),
            }
        }
    }

    #[inline]
    fn exec_return<const TRACE: bool, const FLAT: bool, const DIAG: bool>(
        &mut self, pos: usize,
    ) -> Result<Result<StepControl, MatchSignal>, RegexRuntimeError> {
        let Some(&barrier_fidx) = self.s.sub_open.last() else { return Ok(Err(MatchSignal::Matched(pos))); };
        match &self.s.frames[barrier_fidx] {
            Frame::SubVmBarrier { target_end, heights } => {
                if target_end.is_some_and(|req| pos != req) { return Ok(Ok(StepControl::Unwind(MatchSignal::Fail))); }
                let h = *heights;
                self.cleanup_frames_above::<DIAG>(barrier_fidx)?; self.s.frames.pop(); self.truncate_open_heights(h, false);
                Ok(Err(MatchSignal::Matched(pos)))
            }
            Frame::RuleCall { call_idx } => Ok(Ok(self.return_rule_call::<TRACE, FLAT, DIAG>(barrier_fidx, *call_idx, pos)?)),
            Frame::QuantRatchet { idx } => Ok(Ok(self.return_quant_ratchet::<TRACE, DIAG>(barrier_fidx, *idx, pos)?)),
            Frame::Lookahead { idx } => {
                let idx = *idx;
                self.cleanup_frames_above::<DIAG>(barrier_fidx)?;
                self.s.frames.pop();
                self.s.lookahead_stack.truncate(idx as usize + 1);
                let st = self.s.lookahead_stack.pop().unwrap();
                let (positive, start_pos, join_pc) = (st.positive, st.start_pos, st.join_pc);
                self.restore_lookahead(DIAG, st);
                Ok(Ok(if positive { StepControl::Next(join_pc, start_pos) } else { StepControl::Unwind(MatchSignal::Fail) }))
            }
            Frame::QuantSimpleLazy(_) => Ok(Ok(self.return_quant_simple_lazy(TRACE, FLAT, DIAG, barrier_fidx, pos)?)),
            Frame::QuantSimpleGreedy(_) => Ok(Ok(self.return_quant_simple_greedy(TRACE, DIAG, barrier_fidx, pos)?)),
            Frame::QuantCompGreedy(_) | Frame::QuantCompLazyStep(_) => Ok(Ok(self.return_quant_comp(TRACE, barrier_fidx, pos)?)),
            Frame::QuantFinishSep { join_pc, .. } => {
                let jpc = *join_pc; self.s.sub_open.pop();
                self.push_frame(Frame::QuantFinishSepInK { frame_idx: barrier_fidx })?;
                Ok(Ok(StepControl::Next(jpc, pos)))
            }
            Frame::GoalOpen(_) | Frame::GoalInInner(_) | Frame::GoalTryClose { .. } => Ok(Ok(self.return_goal(TRACE, DIAG, barrier_fidx, pos)?)),
            Frame::ConjPureCheck(_) | Frame::ConjExact(_) | Frame::ConjDriverZero(_) | Frame::ConjDriverNonZero(_) => Ok(Ok(self.return_conj(TRACE, DIAG, barrier_fidx, pos)?)),
            _ => unreachable!("unexpected frame on sub_open"),
        }
    }

    #[inline]
    fn exec_non_recursive_op<const TRACE: bool, const FLAT: bool, const DIAG: bool>(
        &mut self, op: Op, pc: Pc, pos: usize,
    ) -> Result<Result<StepControl, MatchSignal>, RegexRuntimeError> {
        Ok(Ok(match op {
            Op::BareCommit | Op::BareCommitRule | Op::LtmGroupBegin { .. } | Op::LtmGroupEnd => StepControl::Next(pc + 1, pos),
            Op::LitAsciiByte(_) | Op::Lit(_) | Op::AnyChar | Op::LogicalNewline | Op::NotNewline
            | Op::Anchor(_) | Op::CharBuiltin(_) | Op::NegBuiltin(_) | Op::BuiltinOrRule { override_rid: None, .. }
            | Op::SigSpace { ws_rid: None } | Op::Class(_) | Op::CompositeClass(_) | Op::MatchParam(_)
            | Op::Backref(_) | Op::NamedBackref(_) | Op::ParamEq { .. } | Op::CallBuiltinSubrule { .. } => match self.exec_atomic_op::<false, DIAG>(op, pos)? {
                AtomicOutcome::Matched { end, .. } => StepControl::Next(pc + 1, end),
                AtomicOutcome::Fail | AtomicOutcome::UnsetBackref => StepControl::Unwind(MatchSignal::Fail),
            },
            Op::RepeatRatchetAtom(qid) => {
                let q = self.module.quants[qid as usize];
                if q.max == Some(0) {
                    if q.min == 0 { StepControl::Next(q.join_pc, pos) } else { StepControl::Unwind(MatchSignal::Fail) }
                } else {
                    let scan = self.scan_fast_atom::<DIAG>(q, pos)?;
                    if scan.count < q.min { StepControl::Unwind(MatchSignal::Fail) } else { StepControl::Next(q.join_pc, scan.end_pos) }
                }
            }
            Op::BuiltinOrRule { override_rid: Some(rid), .. } => {
                if let Some(ep) = self.enter_rule_call::<TRACE, DIAG>(rid, 0, CallArgs::Explicit(&[]), pos, CallReturnTarget::Pc(pc + 1))? { StepControl::Next(ep, pos) }
                else { StepControl::Unwind(MatchSignal::Fail) }
            }
            Op::SigSpace { ws_rid: Some(rid) } => {
                if let Some(ep) = self.enter_rule_call::<TRACE, DIAG>(rid, CALL_FLAG_SILENT | CALL_FLAG_WS_WRAPPER, CallArgs::Explicit(&[]), pos, CallReturnTarget::Pc(pc + 1))? {
                    StepControl::Next(ep, pos)
                } else {
                    if DIAG { self.note_failure_desc_ref(pos, "<ws>")?; }
                    StepControl::Unwind(MatchSignal::Fail)
                }
            }
            Op::Commit => { self.exec_commit(TRACE, DIAG, false, pos)?; StepControl::Next(pc + 1, pos) }
            Op::CommitRule => { self.exec_commit(TRACE, DIAG, true, pos)?; StepControl::Next(pc + 1, pos) }
            Op::CaptureStart => { self.cap_start_override = Some(pos); StepControl::Next(pc + 1, pos) }
            Op::CaptureEnd => { self.cap_end_override = Some(pos); StepControl::Next(pc + 1, pos) }
            Op::PushFlags { flags: new_flags, .. } => {
                check_u32_idx(self.s.flags_open.len())?;
                check_u32_idx(self.s.frames.len())?;
                let delta = vec_push_delta_bytes(&self.s.flags_open).saturating_add(vec_push_delta_bytes(&self.s.frames));
                if delta > 0 { self.charge_alloc(delta)?; }
                let prev_flags = core::mem::replace(&mut self.flags, new_flags);
                self.s.flags_open.push((prev_flags, new_flags));
                self.s.frames.push(Frame::FlagsUndoBegin);
                StepControl::Next(pc + 1, pos)
            }
            Op::PopFlags => {
                check_u32_idx(self.s.frames.len())?;
                let delta = vec_push_delta_bytes(&self.s.frames);
                if delta > 0 { self.charge_alloc(delta)?; }
                let (prev_flags, new_flags) = self.s.flags_open.pop().unwrap();
                self.flags = prev_flags;
                self.s.frames.push(Frame::FlagsUndoEnd { prev_flags, new_flags });
                StepControl::Next(pc + 1, pos)
            }
            Op::PosCapBegin { .. } => {
                if !FLAT || self.record_pos_in_flat {
                    check_u32_idx(self.s.pos_open.len())?;
                    check_u32_idx(self.s.frames.len())?;
                    let delta = vec_push_delta_bytes(&self.s.pos_open).saturating_add(vec_push_delta_bytes(&self.s.frames));
                    if delta > 0 { self.charge_alloc(delta)?; }
                    let (mark, child_scope) = (self.mark(), self.next_pos_scope);
                    self.next_pos_scope = child_scope.wrapping_add(1);
                    let parent_scope = core::mem::replace(&mut self.active_pos_scope, child_scope);
                    self.s.pos_open.push(PosOpenEntry { start_pos: pos, parent_scope, child_scope });
                    self.s.frames.push(Frame::PosCapUndoBegin { mark });
                }
                StepControl::Next(pc + 1, pos)
            }
            Op::PosCapEnd(slot) => {
                if !FLAT || self.record_pos_in_flat {
                    check_u32_idx(self.s.pos_trail.len())?;
                    check_u32_idx(self.s.frames.len())?;
                    let delta = vec_push_delta_bytes(&self.s.pos_trail).saturating_add(vec_push_delta_bytes(&self.s.frames));
                    if delta > 0 { self.charge_alloc(delta)?; }
                    let (entry, cap_mark) = (self.s.pos_open.pop().unwrap(), self.mark());
                    self.active_pos_scope = entry.parent_scope;
                    self.s.pos_trail.push(PosEntry { scope_id: entry.parent_scope, slot, start: entry.start_pos, end: pos });
                    self.s.frames.push(Frame::PosCapUndoEnd { entry, cap_mark });
                }
                StepControl::Next(pc + 1, pos)
            }
            Op::NamedCapBegin { name_id, .. } => { if !FLAT || self.record_named_in_flat { self.exec_named_cap_begin(name_id, pos)?; } StepControl::Next(pc + 1, pos) }
            Op::NamedCapEnd(_) => { if !FLAT || self.record_named_in_flat { self.exec_named_cap_end(pos)?; } StepControl::Next(pc + 1, pos) }
            Op::AltOrdered { table_id, join } => {
                let tbl = &self.module.alt_tables[table_id as usize];
                if tbl.branches.is_empty() { return Ok(Ok(StepControl::Unwind(MatchSignal::Fail))); }
                if !TRACE && !DIAG && self.module.use_first_sets && !tbl.has_cut {
                    if let Some(d64) = tbl.dispatch.as_deref() {
                        let mask = d64.survivors_mask(&self.input.as_bytes()[..self.match_end], pos);
                        if mask == 0 {
                            return Ok(Ok(StepControl::Unwind(MatchSignal::Fail)));
                        }
                        let first_bi = mask.trailing_zeros() as usize;
                        let rem_mask = mask & (mask - 1);
                        let first_pc = tbl.branches[first_bi];
                        if rem_mask == 0 {
                            return Ok(Ok(StepControl::Next(first_pc, pos)));
                        }
                        self.push_alt_frame(AltFrame {
                            source: AltSource::OrderedMasked { table_id, rem_mask },
                            join, next_idx: 0, diag_idx: DIAG_NONE, start_pos: pos,
                            mark: self.mark(), body_matched: false, k_cut_alt: false,
                        })?;
                        return Ok(Ok(StepControl::Next(first_pc, pos)));
                    }
                }
                let first_pc = tbl.branches[0];
                let diag_idx = self.push_alt_diag::<DIAG>()?;
                self.push_alt_frame(AltFrame { source: AltSource::Ordered { table_id }, join, next_idx: 1, diag_idx, start_pos: pos, mark: self.mark(), body_matched: false, k_cut_alt: false })?;
                StepControl::Next(first_pc, pos)
            }
            Op::AltBranchEnd { join } => { self.exec_alt_branch_end::<DIAG>(join, pos)?; StepControl::Next(join, pos) }
            Op::ConjOrdered(cid) => self.exec_conj_ordered(TRACE, DIAG, cid, pos)?,
            Op::Goal(goal_id) => StepControl::Next(self.exec_goal(DIAG, goal_id, pos)?, pos),
            Op::QuantRatchet(qid) => {
                let q = self.module.quants[qid as usize];
                if q.max == Some(0) {
                    if q.min == 0 { StepControl::Next(q.join_pc, pos) } else { StepControl::Unwind(MatchSignal::Fail) }
                } else {
                    if !TRACE && (!DIAG || self.suppress_failures > 0) {
                        if let Some(dfa_id) = self.ratchet_dfa_loop_target(q) {
                            return Ok(Ok(self.advance_ratchet_dfa_loop::<FLAT>(qid, dfa_id, pos)?));
                        }
                    }
                    let (heights, start_mark) = (self.open_heights(), self.mark());
                    let idx = push_billed(&mut self.s.quant_ratchet_stack, QuantRatchetFrame { qid, count: 0, cur_pos: pos, start_mark, iter_mark: start_mark, phase: QuantRatchetPhase::Body, heights, entry_commit_guards: self.commit_guard_count }, &mut self.alloc_used, self.alloc_budget, true)?;
                    let fidx = self.push_frame(Frame::QuantRatchet { idx })?;
                    self.push_sub_open(fidx)?;
                    StepControl::Next(q.body_pc, pos)
                }
            }
            Op::QuantSimple(qid) => {
                let q = self.module.quants[qid as usize];
                if FLAT && !TRACE && !DIAG && q.mode == QuantMode::Lazy {
                    if let Some(target) = self.lazy_dfa_prefix_target(q) {
                        return Ok(Ok(self.advance_lazy_dfa_prefix(qid, target, pos, None)?));
                    }
                }
                if q.mode == QuantMode::Greedy {
                    if let Some(atom) = q.fast_atom {
                        if q.max == Some(0) {
                            return Ok(Ok(if q.min == 0 { StepControl::Next(q.join_pc, pos) } else { StepControl::Unwind(MatchSignal::Fail) }));
                        }
                        let scan = self.scan_fast_atom::<DIAG>(q, pos)?;
                        return Ok(Ok(if scan.count < q.min { StepControl::Unwind(MatchSignal::Fail) } else {
                            if scan.count > q.min {
                                if scan.all_single_byte && scan.count <= u32::MAX as usize {
                                    self.push_frame(Frame::QuantAtomGreedy { qid, cur_count: scan.count as u32, cur_pos: scan.end_pos, mark: self.mark() })?;
                                } else {
                                    self.push_fast_atom_multibyte_greedy(qid, atom, pos, scan.count)?;
                                }
                            }
                            StepControl::Next(q.join_pc, scan.end_pos)
                        }));
                    }
                }
                self.exec_quant_simple_cold(TRACE, DIAG, qid, pos)?
            }
            Op::QuantCompound(qid) => {
                let is_greedy = self.module.quants[qid as usize].mode == QuantMode::Greedy;
                if let Some(npc) = self.enter_quant_comp(qid, 0, pos, is_greedy)? { StepControl::Next(npc, pos) } else { StepControl::Unwind(MatchSignal::Fail) }
            }
            Op::Lookahead { positive, body_pc, join_pc, .. } => StepControl::Next(self.exec_lookahead(DIAG, positive, body_pc, join_pc, pos)?, pos),
            Op::CallRule { rid, flags, args_start, args_len } => {
                let args = self.module.rule_args_slice(args_start, args_len);
                if let Some(ep) = self.enter_rule_call::<TRACE, DIAG>(rid, flags, CallArgs::Explicit(args), pos, CallReturnTarget::Pc(pc + 1))? { StepControl::Next(ep, pos) }
                else if (flags & CALL_FLAG_NEGATED) != 0 { StepControl::Next(pc + 1, pos) }
                else { StepControl::Unwind(MatchSignal::Fail) }
            }
            Op::CallMissingRule(name_id) => return Err(RegexRuntimeError::MissingRule(self.module.str_at(name_id).to_string())),
            Op::Return => return self.exec_return::<TRACE, FLAT, DIAG>(pos),
            Op::AltLongest { .. } | Op::ProtoDispatch { .. } | Op::ConjLongest(_) | Op::Lookbehind(_) => unreachable!(),
        }))
    }

    pub(super) fn run_loop<const TRACE: bool, const FLAT: bool, const DIAG: bool>(&mut self, mut pc: Pc, mut pos: usize) -> Result<MatchSignal, RegexRuntimeError> {
        let ops: &[Op] = self.module.ops.as_slice();
        let bytes: &[u8] = self.input.as_bytes();
        let mut unwinding: Option<MatchSignal> = None;

        macro_rules! apply_ctrl {
            ($ctrl:expr) => {
                match $ctrl {
                    StepControl::Next(npc, npos) => { pc = npc; pos = npos; }
                    StepControl::Unwind(s) => unwinding = Some(s),
                }
            };
        }

        loop {
            if let Some(sig) = unwinding.take() {
                match self.run_unwind::<TRACE, FLAT, DIAG>(sig)? {
                    Ok((npc, npos)) => { pc = npc; pos = npos; }
                    Err(done) => return Ok(done),
                }
            }

            self.tick()?;
            let op = ops[pc as usize];
            match op {
                Op::AltLongest { table_id, join } => { let c = self.exec_alt_longest::<TRACE, FLAT, DIAG>(table_id, join, pos, bytes)?; apply_ctrl!(c); }
                Op::ProtoDispatch { join } => { let c = self.exec_proto_dispatch::<TRACE, FLAT, DIAG>(pc, join, pos, bytes)?; apply_ctrl!(c); }
                Op::ConjLongest(cid) => { let c = self.exec_conj_longest(TRACE, DIAG, cid, pos)?; apply_ctrl!(c); }
                Op::Lookbehind(lb_id) => {
                    let meta = self.module.lookbehinds[lb_id as usize];
                    if self.match_lookbehind(lb_id, pos)? == meta.positive { pc = meta.join_pc; } else { unwinding = Some(MatchSignal::Fail); }
                }
                other => match self.exec_non_recursive_op::<TRACE, FLAT, DIAG>(other, pc, pos)? {
                    Ok(c) => apply_ctrl!(c),
                    Err(done) => return Ok(done),
                },
            }
        }
    }

    fn probe_proto_candidate(&mut self, cid: RuleId, pos: usize) -> Result<Option<LtmScore>, RegexRuntimeError> {
        let delta = vec_push_delta_bytes(&self.s.param_stack);
        if delta > 0 { self.charge_alloc(delta)?; }
        let pm = self.mark();
        let crule = self.module.rule(cid);
        let prev_flags = core::mem::replace(&mut self.flags, crule.flags);
        let prev_rid = core::mem::replace(&mut self.current_rule_id, cid);
        let prev_pos_base = core::mem::replace(&mut self.pos_base, self.s.pos_trail.len());
        let prev_cap_base = core::mem::replace(&mut self.cap_base, self.s.cap_trail.len());
        let fwd = self.s.param_stack.last().cloned().flatten();
        self.s.param_stack.push(fwd);
        let probed = self.probe_declarative_prefix(crule.entry_pc, pos, self.rule_depth + 1, LtmScore::zero());
        self.s.param_stack.pop();
        self.pos_base = prev_pos_base; self.cap_base = prev_cap_base;
        self.flags = prev_flags; self.current_rule_id = prev_rid; self.rewind(pm);
        Ok(probed?.map(|(_, sc)| sc))
    }
}
