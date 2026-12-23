//! Declarative-prefix Longest-Token Matching (LTM) byte-transition DFA compiler
//! and zero-allocation runtime executor for Raku S05 `|` and `<*>` dispatch.
//!
//! Compiles eligible `ProtoDispatch` (`<*>`) and `AltLongest` (`|`) sites into
//! equivalence-class compressed, pre-multiplied byte-transition DFAs preserving
//! exact Raku S05 declarative prefix scoring, fixed-count literal quantifier
//! rules, procedural barriers, and trailing zero-width anchor guards.
//!
//! Safety invariants: `#![forbid(unsafe_code)]`, `#![no_std]` + `alloc`, `Send + Sync`.
//! Every allocation and inner loop is pre-charged and step-metered; overflows
//! fail closed (`Ok(None)`) cleanly to the bytecode LTM prober.

use alloc::{collections::BTreeMap, string::String, vec, vec::Vec};

use super::ir::{
    builtin_ascii_mask, compute_charset_ascii_masks, compute_composite_ascii_masks, AsciiMask4,
    BUILTIN_ASCII_MASK,
};
use crate::regex::{
    ast::{
        builtin_class_name, Anchor, BuiltinClass, CharAtom, CharSet, CompositeCharClass,
        QuantMode, RegexFlags, RxNode,
    },
    compiled::CompiledRule,
    types::{RegexRuntimeError, RuleId, SliceContext},
};

pub const MAX_DFA_STATES: usize = 2_048;
pub const MAX_DFA_BYTES: usize = 512 * 1024;
pub const MAX_DFA_BRANCHES: usize = 256;
const MAX_NFA_STATES: usize = 4_096;
const MAX_QUANT_UNROLL: usize = 16;
const MAX_INLINE_DEPTH: u8 = 4;
const MAX_LIT_FRONTIERS: usize = 4;
const MAX_SITE_WORK_STEPS: usize = 65_536;

pub const DFA_DEAD: u16 = u16::MAX;
pub const DFA_FALLBACK: u16 = u16::MAX - 1;
pub const FAST_ACC_NONE: u16 = u16::MAX;
const FAST_ACC_CHECK_POOL: u16 = u16::MAX - 1;
const FAST_ACC_MULTI_BIT: u16 = 0x4000;
const FAST_ACC_BRANCH_MASK: u16 = 0x3FFF;

pub const GUARD_NONE: u8 = 0;
pub const GUARD_RIGHT_WORD_BOUNDARY: u8 = 1 << 0;
pub const GUARD_WORD_BOUNDARY: u8 = 1 << 1;
pub const GUARD_NON_WORD_BOUNDARY: u8 = 1 << 2;
pub const GUARD_END_OF_LINE: u8 = 1 << 3;
pub const GUARD_END_OF_STRING: u8 = 1 << 4;
pub const GUARD_LEFT_WORD_BOUNDARY: u8 = 1 << 5;
const GUARD_WORD_MASK: u8 = GUARD_RIGHT_WORD_BOUNDARY | GUARD_WORD_BOUNDARY | GUARD_NON_WORD_BOUNDARY | GUARD_LEFT_WORD_BOUNDARY;

pub const BRANCH_PURE_FLAT: u8 = 1 << 0;
pub const BRANCH_PURE_CST: u8 = 1 << 1;
pub const BRANCH_INFALLIBLE: u8 = 1 << 2;
pub const BRANCH_SINGLE_RULE_SPAN: u8 = 1 << 3;
pub const EMIT_RULE_NONE: u32 = u32::MAX;

/// Packed per-branch metadata (8 bytes/branch).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BranchMeta { pub flags: u8, pub emit_rule: u32 }
const _: () = assert!(core::mem::size_of::<BranchMeta>() <= 8);

impl BranchMeta {
    #[inline] pub const fn is_pure_flat(self) -> bool { (self.flags & BRANCH_PURE_FLAT) != 0 }
    #[inline] pub const fn is_pure_cst(self) -> bool { (self.flags & BRANCH_PURE_CST) != 0 }
    #[inline] pub const fn is_infallible(self) -> bool { (self.flags & BRANCH_INFALLIBLE) != 0 }
    #[inline] pub const fn proto_rule_id(self) -> RuleId { RuleId(self.emit_rule) }
    #[inline] pub const fn single_rule_span(self) -> Option<RuleId> {
        if (self.flags & BRANCH_SINGLE_RULE_SPAN) != 0 && self.emit_rule != EMIT_RULE_NONE { Some(RuleId(self.emit_rule)) } else { None }
    }
}

/// Compact accept record stored in [`LtmDfa::accept_pool`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DfaAccept { pub branch_idx: u16, pub lit_prefix: u16, pub guard: u8 }

/// Equivalence-class compressed, pre-multiplied byte-transition LTM-DFA.
/// Each state row has length `row_stride = num_classes + 1`: `transitions[row - 1]`
/// stores inline `fast_accept`, and `transitions[row + class]` holds the next
/// pre-multiplied row offset `next_state_id * row_stride + 1`, `DFA_FALLBACK`, or `DFA_DEAD`.
#[derive(Debug, Clone)]
pub struct LtmDfa {
    pub byte_classes: [u8; 256], pub num_classes: u16, pub transitions: Vec<u16>,
    pub state_accepts: Vec<(u32, u16)>, pub accept_pool: Vec<DfaAccept>, pub branch_meta: Vec<BranchMeta>,
    pub pure_single_byte_mask: u128, pub pure_single_byte_mask_cst: u128,
    pub num_branches: u16, pub all_ascii_mode: bool, pub max_call_depth: u8,
}

impl LtmDfa {
    #[inline] pub const fn row_stride(&self) -> usize { self.num_classes as usize + 1 }
    #[inline] pub fn start_accepts(&self) -> bool { self.transitions[0] != FAST_ACC_NONE }
    pub fn heap_bytes(&self) -> usize {
        use core::mem::size_of;
        size_of::<LtmDfa>()
            .saturating_add(self.transitions.len().saturating_mul(size_of::<u16>()))
            .saturating_add(self.state_accepts.len().saturating_mul(size_of::<(u32, u16)>()))
            .saturating_add(self.accept_pool.len().saturating_mul(size_of::<DfaAccept>()))
            .saturating_add(self.branch_meta.len().saturating_mul(size_of::<BranchMeta>()))
    }
}

/// Reusable O(1)-reset generation-stamped scratch space for multi-branch LTM-DFA fallback.
#[derive(Default)]
pub(super) struct DfaScratch {
    pub(super) stamp: Vec<u32>, pub(super) best: Vec<(usize, usize)>,
    pub(super) touched: Vec<u16>, pub(super) gen: u32,
}

impl DfaScratch {
    #[inline] pub(super) fn clear_attempt(&mut self) { self.touched.clear(); }

    pub(super) fn trim_for_reuse(&mut self, max_flat_bytes: usize) {
        fn trim<T>(v: &mut Vec<T>, max_b: usize) -> bool {
            let e = core::mem::size_of::<T>();
            if v.capacity().saturating_mul(e) > max_b {
                v.clear();
                v.shrink_to(max_b / e);
                true
            } else {
                false
            }
        }
        self.touched.clear();
        let trimmed_stamp = trim(&mut self.stamp, max_flat_bytes);
        let trimmed_best = trim(&mut self.best, max_flat_bytes);
        if trimmed_stamp && !trimmed_best {
            self.best.clear();
            self.best.shrink_to(self.stamp.capacity());
        } else if trimmed_best && !trimmed_stamp {
            self.stamp.clear();
            self.stamp.shrink_to(self.best.capacity());
        }
        trim(&mut self.touched, max_flat_bytes);
    }

    pub(super) fn retained_capacity_bytes(&self) -> usize {
        use core::mem::size_of;
        self.stamp.capacity().saturating_mul(size_of::<u32>())
            .saturating_add(self.best.capacity().saturating_mul(size_of::<(usize, usize)>()))
            .saturating_add(self.touched.capacity().saturating_mul(size_of::<u16>()))
    }

    /// Ensures backing arrays hold at least `num_branches` slots, charging exact capacity growth.
    #[inline]
    pub(super) fn prepare(&mut self, num_branches: usize, alloc_used: &mut usize, alloc_budget: usize) -> bool {
        use core::mem::size_of;
        self.touched.clear();
        if self.stamp.len() < num_branches
            || self.best.len() < num_branches
            || self.touched.capacity() < num_branches
        {
            let delta = num_branches.saturating_sub(self.stamp.capacity()).saturating_mul(size_of::<u32>())
                .saturating_add(num_branches.saturating_sub(self.best.capacity()).saturating_mul(size_of::<(usize, usize)>()))
                .saturating_add(num_branches.saturating_sub(self.touched.capacity()).saturating_mul(size_of::<u16>()));
            let next = alloc_used.saturating_add(delta);
            if next > alloc_budget { return false; }
            *alloc_used = next;
            if self.stamp.capacity() < num_branches { self.stamp.reserve_exact(num_branches - self.stamp.len()); }
            if self.best.capacity() < num_branches { self.best.reserve_exact(num_branches - self.best.len()); }
            if self.touched.capacity() < num_branches { self.touched.reserve_exact(num_branches); }
            if self.stamp.len() < num_branches { self.stamp.resize(num_branches, 0); }
            if self.best.len() < num_branches { self.best.resize(num_branches, (0, 0)); }
        }
        let next_gen = self.gen.wrapping_add(1);
        if next_gen == 0 { self.stamp.fill(0); self.gen = 1; } else { self.gen = next_gen; }
        true
    }

    #[inline]
    fn record(&mut self, branch_idx: usize, decl_len: usize, lit_prefix: usize) {
        let g = self.gen;
        if self.stamp[branch_idx] != g {
            self.stamp[branch_idx] = g;
            self.best[branch_idx] = (decl_len, lit_prefix);
            self.touched.push(branch_idx as u16);
        } else if (decl_len, lit_prefix) > self.best[branch_idx] {
            self.best[branch_idx] = (decl_len, lit_prefix);
        }
    }

    #[inline]
    pub(super) fn sort_touched(&mut self) {
        let best = &self.best;
        self.touched.sort_by(|&a, &b| {
            let ((ad, al), (bd, bl)) = (best[a as usize], best[b as usize]);
            bd.cmp(&ad).then_with(|| bl.cmp(&al)).then_with(|| a.cmp(&b))
        });
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum DfaExec { NoMatch, Single { branch: usize, decl_len: usize }, Multi, FallbackToVm }

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum DfaWinner { NoMatch, Winner { branch: usize, end: usize, unique: bool }, FallbackToVm }

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum DirectProtoExec { PureTerminal { cand_rid: RuleId, end: usize }, SingleTail { cand_rid: RuleId }, NoMatch, FallbackToVm }

#[inline]
fn word_neighbor(byte: Option<u8>, fallback_ch: Option<char>, all_ascii: bool) -> Result<bool, ()> {
    if let Some(b) = byte {
        if !all_ascii && b >= 0x80 { return Err(()); }
        Ok(b.is_ascii_alphanumeric() || b == b'_')
    } else if let Some(ch) = fallback_ch {
        if !all_ascii && !ch.is_ascii() { return Err(()); }
        Ok(ch.is_ascii_alphanumeric() || ch == '_')
    } else {
        Ok(false)
    }
}

#[inline]
fn eval_dfa_guard(guard: u8, input: &str, slice_ctx: SliceContext, cur: usize, all_ascii: bool) -> Result<bool, ()> {
    let bytes = input.as_bytes();
    if (guard & GUARD_END_OF_STRING) != 0 && !(cur == bytes.len() && slice_ctx.at_doc_end) { return Ok(false); }
    if (guard & GUARD_END_OF_LINE) != 0 {
        let eol = if cur == bytes.len() {
            slice_ctx.at_doc_end || matches!(slice_ctx.next_char, Some('\n' | '\r'))
        } else {
            bytes[cur] == b'\n'
                || (bytes[cur] == b'\r' && (bytes.get(cur + 1) == Some(&b'\n') || (cur + 1 == bytes.len() && slice_ctx.next_char == Some('\n'))))
        };
        if !eol { return Ok(false); }
    }
    if (guard & GUARD_WORD_MASK) != 0 {
        let before = word_neighbor(cur.checked_sub(1).map(|i| bytes[i]), slice_ctx.prev_char, all_ascii)?;
        let after = word_neighbor(bytes.get(cur).copied(), slice_ctx.next_char, all_ascii)?;
        if ((guard & GUARD_RIGHT_WORD_BOUNDARY) != 0 && !(before && !after))
            || ((guard & GUARD_LEFT_WORD_BOUNDARY) != 0 && !(!before && after))
            || ((guard & GUARD_WORD_BOUNDARY) != 0 && before == after)
            || ((guard & GUARD_NON_WORD_BOUNDARY) != 0 && before != after)
        { return Ok(false); }
    }
    Ok(true)
}

#[inline]
fn record_state_accepts(dfa: &LtmDfa, state: usize, pos: usize, cur: usize, input: &str, slice_ctx: SliceContext, scratch: &mut DfaScratch) -> Result<(), ()> {
    let (acc_start, acc_len) = dfa.state_accepts[state];
    if acc_len == 0 { return Ok(()); }
    let (decl_len, start) = (cur - pos, acc_start as usize);
    for acc in &dfa.accept_pool[start..start + acc_len as usize] {
        if acc.guard != GUARD_NONE && !eval_dfa_guard(acc.guard, input, slice_ctx, cur, dfa.all_ascii_mode)? { continue; }
        scratch.record(acc.branch_idx as usize, decl_len, acc.lit_prefix as usize);
    }
    Ok(())
}

#[cold]
#[inline(never)]
fn check_guarded_state_accepts(dfa: &LtmDfa, state: usize, cur: usize, input: &str, slice_ctx: SliceContext) -> Result<(Option<u16>, bool), ()> {
    let (acc_start, acc_len) = dfa.state_accepts[state];
    let (mut winner, mut multi) = (None, false);
    for acc in &dfa.accept_pool[acc_start as usize..acc_start as usize + acc_len as usize] {
        if acc.guard == GUARD_NONE || eval_dfa_guard(acc.guard, input, slice_ctx, cur, dfa.all_ascii_mode)? {
            match winner {
                None => winner = Some(acc.branch_idx),
                Some(w) if w != acc.branch_idx => { multi = true; break; }
                Some(_) => {}
            }
        }
    }
    Ok((winner, multi))
}

#[inline]
fn can_run_dfa(dfa: &LtmDfa, input: &str, match_end: usize, rule_depth: usize, max_depth: usize) -> bool {
    rule_depth.saturating_add(dfa.max_call_depth as usize) <= max_depth && (dfa.all_ascii_mode || match_end == input.len())
}

/// Shared pre-multiplied byte scan kernel. Returns `Ok(true)` if scanning completed
/// normally, `Ok(false)` to fall back to the bytecode VM prober, or `Err(StepBudgetExceeded)`.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn scan_dfa_bytes<F: FnMut(usize, usize, u16) -> Result<(), ()>>(
    dfa: &LtmDfa, input: &str, match_end: usize, pos: usize, step_budget: &mut usize, mut on_state: F,
) -> Result<bool, RegexRuntimeError> {
    if *step_budget == 0 { return Err(RegexRuntimeError::StepBudgetExceeded); }
    *step_budget -= 1;
    let (bytes, classes, transitions, all_ascii) = (input.as_bytes(), &dfa.byte_classes, dfa.transitions.as_slice(), dfa.all_ascii_mode);
    if on_state(1, pos, transitions[0]).is_err() { return Ok(false); }

    let scan_limit = match_end.min(pos.saturating_add((*step_budget).saturating_mul(64).saturating_add(63)));
    let (mut row, mut cur) = (1usize, pos);
    for &b in &bytes[pos..scan_limit] {
        let next_row = transitions[row + classes[b as usize] as usize];
        if next_row >= DFA_FALLBACK {
            if next_row == DFA_FALLBACK || (!all_ascii && cur + 1 < match_end && bytes[cur + 1] >= 0x80) { return Ok(false); }
            break;
        }
        cur += 1;
        row = next_row as usize;
        if on_state(row, cur, transitions[row - 1]).is_err() { return Ok(false); }
    }
    *step_budget = step_budget.saturating_sub((cur - pos) >> 6);
    if cur == scan_limit && scan_limit < match_end {
        let next_row = transitions[row + classes[bytes[cur] as usize] as usize];
        if next_row == DFA_FALLBACK { return Ok(false); }
        if next_row != DFA_DEAD { *step_budget = 0; return Err(RegexRuntimeError::StepBudgetExceeded); }
        if !all_ascii && cur + 1 < match_end && bytes[cur + 1] >= 0x80 { return Ok(false); }
    }
    Ok(true)
}

/// Zero-scratch single-winner LTM-DFA hot loop for ratchet / direct-proto dispatch.
#[inline]
#[allow(clippy::too_many_arguments)]
pub(super) fn run_ltm_dfa_winner(
    dfa: &LtmDfa, input: &str, match_end: usize, slice_ctx: SliceContext,
    pos: usize, rule_depth: usize, max_depth: usize, step_budget: &mut usize,
) -> Result<DfaWinner, RegexRuntimeError> {
    if !can_run_dfa(dfa, input, match_end, rule_depth, max_depth) { return Ok(DfaWinner::FallbackToVm); }
    let (row_stride, mut best_branch, mut best_end, mut seen_multi) = (dfa.row_stride(), u16::MAX, pos, false);
    if !scan_dfa_bytes(dfa, input, match_end, pos, step_budget, |row, cur, fa| {
        if fa < FAST_ACC_CHECK_POOL {
            let win_b = fa & FAST_ACC_BRANCH_MASK;
            seen_multi |= (fa >= FAST_ACC_MULTI_BIT) | (best_branch != u16::MAX && best_branch != win_b);
            (best_branch, best_end) = (win_b, cur);
        } else if fa == FAST_ACC_CHECK_POOL {
            if let (Some(win_b), state_multi) = check_guarded_state_accepts(dfa, (row - 1) / row_stride, cur, input, slice_ctx)? {
                seen_multi |= state_multi | (best_branch != u16::MAX && best_branch != win_b);
                (best_branch, best_end) = (win_b, cur);
            }
        }
        Ok(())
    })? { return Ok(DfaWinner::FallbackToVm); }
    Ok(if best_branch == u16::MAX { DfaWinner::NoMatch } else { DfaWinner::Winner { branch: best_branch as usize, end: best_end, unique: !seen_multi } })
}

/// Multi-branch LTM-DFA scan recording all matching branches into `scratch`.
#[allow(clippy::too_many_arguments)]
pub(super) fn run_ltm_dfa(
    dfa: &LtmDfa, input: &str, match_end: usize, slice_ctx: SliceContext,
    pos: usize, rule_depth: usize, max_depth: usize, step_budget: &mut usize,
    alloc_used: &mut usize, alloc_budget: usize, scratch: &mut DfaScratch,
) -> Result<DfaExec, RegexRuntimeError> {
    if !can_run_dfa(dfa, input, match_end, rule_depth, max_depth)
        || !scratch.prepare(dfa.num_branches as usize, alloc_used, alloc_budget)
    { return Ok(DfaExec::FallbackToVm); }
    let row_stride = dfa.row_stride();
    if !scan_dfa_bytes(dfa, input, match_end, pos, step_budget, |row, cur, fa| {
        if fa != FAST_ACC_NONE { record_state_accepts(dfa, (row - 1) / row_stride, pos, cur, input, slice_ctx, scratch)?; }
        Ok(())
    })? { return Ok(DfaExec::FallbackToVm); }
    Ok(match scratch.touched.len() {
        0 => DfaExec::NoMatch,
        1 => { let branch = scratch.touched[0] as usize; DfaExec::Single { branch, decl_len: scratch.best[branch].0 } }
        _ => DfaExec::Multi,
    })
}

// =============================================================================
// Compiler: Declarative Prefix NFA -> Equivalence-Class Compressed Byte DFA
// =============================================================================

enum BuildAbort { FailClosed, Fatal(RegexRuntimeError) }
type BuildRes<T> = Result<T, BuildAbort>;

#[derive(Clone, Copy, PartialEq, Eq, Default)]
struct ByteSet256([u64; 4]);

impl ByteSet256 {
    const EMPTY: Self = ByteSet256([0; 4]);
    #[inline] const fn from_ascii_mask(mask: u128) -> Self { ByteSet256([mask as u64, (mask >> 64) as u64, 0, 0]) }
    #[inline] const fn single(b: u8) -> Self { let mut w = [0u64; 4]; w[(b >> 6) as usize] = 1u64 << (b & 63); ByteSet256(w) }
    #[inline] const fn range(lo: u8, hi: u8) -> Self {
        let (mut w, mut b) = ([0u64; 4], lo as usize);
        while b <= hi as usize { w[b >> 6] |= 1u64 << (b & 63); b += 1; }
        ByteSet256(w)
    }
    #[inline] const fn union(self, o: Self) -> Self { ByteSet256([self.0[0] | o.0[0], self.0[1] | o.0[1], self.0[2] | o.0[2], self.0[3] | o.0[3]]) }
    #[inline] const fn contains(self, b: u8) -> bool { ((self.0[(b >> 6) as usize] >> (b & 63)) & 1) != 0 }
    #[inline] const fn is_empty(self) -> bool { (self.0[0] | self.0[1] | self.0[2] | self.0[3]) == 0 }
    #[inline] const fn first_byte(self) -> Option<u8> {
        let mut i = 0;
        while i < 4 { if self.0[i] != 0 { return Some((i * 64 + self.0[i].trailing_zeros() as usize) as u8); } i += 1; }
        None
    }
}

const UTF8_CONT: ByteSet256 = ByteSet256::range(0x80, 0xBF);
const UTF8_LEAD2: ByteSet256 = ByteSet256::range(0xC2, 0xDF);
const UTF8_LEAD3: ByteSet256 = ByteSet256::range(0xE0, 0xEF);
const UTF8_LEAD4: ByteSet256 = ByteSet256::range(0xF0, 0xF4);
const NON_ASCII_BYTES: ByteSet256 = ByteSet256([0, 0, u64::MAX, u64::MAX]);
const UNICODE_FALLBACK_BYTES: ByteSet256 = ByteSet256([1u64 << b'\r', 0, u64::MAX, u64::MAX]);

#[derive(Clone, Copy)]
struct UnitMask { ascii: u128, non_ascii: bool }

impl UnitMask {
    const EMPTY: Self = UnitMask { ascii: 0, non_ascii: false };
    const ALL: Self = UnitMask { ascii: u128::MAX, non_ascii: true };
    #[inline] const fn union(self, o: Self) -> Self { UnitMask { ascii: self.ascii | o.ascii, non_ascii: self.non_ascii || o.non_ascii } }
    #[inline] const fn disjoint(self, o: Self) -> bool { (self.ascii & o.ascii) == 0 && !(self.non_ascii && o.non_ascii) }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum LitState { StillLit(u16), Frozen(u16) }

impl LitState {
    #[inline] const fn lit_prefix(self) -> u16 { match self { LitState::StillLit(k) | LitState::Frozen(k) => k } }
    #[inline] const fn freeze(self) -> Self { LitState::Frozen(self.lit_prefix()) }
    #[inline] fn add_lit(self, bytes: usize) -> BuildRes<Self> {
        match self {
            LitState::StillLit(k) => u16::try_from(bytes).ok().and_then(|inc| k.checked_add(inc)).map(LitState::StillLit).ok_or(BuildAbort::FailClosed),
            LitState::Frozen(k) => Ok(LitState::Frozen(k)),
        }
    }
}

#[derive(Clone, Copy, Default)]
struct NfaNode { trans: Option<(ByteSet256, u16)>, eps1: Option<u16>, eps2: Option<u16>, accept: Option<DfaAccept> }

struct DfaSiteBudget<'a> {
    step_budget: &'a mut usize, tick_stride: usize, site_ticks: usize,
    site_cap: usize, scratch_bytes: usize, retained_bytes: usize,
}

impl<'a> DfaSiteBudget<'a> {
    fn new(step_budget: &'a mut usize, tick_stride: usize, dfa_bytes_used: usize, compiler_rem_alloc: Option<usize>) -> Self {
        let dfa_rem = MAX_DFA_BYTES.saturating_sub(dfa_bytes_used);
        DfaSiteBudget {
            step_budget, tick_stride: tick_stride.max(1), site_ticks: 0,
            site_cap: compiler_rem_alloc.map_or(dfa_rem, |rem| dfa_rem.min(rem)),
            scratch_bytes: 0, retained_bytes: 0,
        }
    }

    #[inline]
    fn step(&mut self) -> BuildRes<()> {
        if self.site_ticks >= MAX_SITE_WORK_STEPS { return Err(BuildAbort::FailClosed); }
        let n = self.site_ticks;
        self.site_ticks += 1;
        if n % self.tick_stride == 0 {
            if *self.step_budget == 0 { return Err(BuildAbort::Fatal(RegexRuntimeError::StepBudgetExceeded)); }
            *self.step_budget -= 1;
        }
        Ok(())
    }

    #[inline]
    fn charge(&mut self, bytes: usize, retained: bool) -> BuildRes<()> {
        if self.scratch_bytes.saturating_add(self.retained_bytes).saturating_add(bytes) > self.site_cap {
            return Err(BuildAbort::FailClosed);
        }
        if retained { self.retained_bytes += bytes; } else { self.scratch_bytes += bytes; }
        Ok(())
    }
}

#[inline]
fn reserve_vec_billed<T>(v: &mut Vec<T>, additional: usize, cap_max: usize, retained: bool, budget: &mut DfaSiteBudget<'_>) -> BuildRes<()> {
    let needed = v.len().saturating_add(additional);
    if needed > cap_max { return Err(BuildAbort::FailClosed); }
    if needed <= v.capacity() { return Ok(()); }
    let next_cap = v.capacity().saturating_mul(2).max(needed).max(8).min(cap_max);
    let delta = next_cap.saturating_sub(v.capacity()).saturating_mul(core::mem::size_of::<T>());
    budget.charge(delta, retained)?;
    v.reserve_exact(next_cap - v.len());
    Ok(())
}

#[derive(Default, Clone, Copy)]
struct BranchFlags {
    has_tail: bool, non_silent_subrules: u8, has_pos_cap: bool, has_named_cap: bool,
    has_cap_bounds: bool, has_greedy_var_quant: bool, has_non_ratchet_alt: bool,
}

#[derive(Clone, Copy)]
struct LowerCtx {
    flags: RegexFlags, branch_idx: u16, at_tail: bool, in_seq: bool,
    forbid_ambiguous: bool, allow_barriers: bool, outer_stop_first: Option<UnitMask>, inline_depth: u8,
}

#[derive(Clone, Copy)]
struct TailInfo {
    is_empty: bool, only_trailing_guards: bool, trailing_guards: u8, immediate_lazy: bool,
    trailing_cap_bounds: bool, first_mask: UnitMask, nullable: bool, has_anchor: bool,
}

impl TailInfo {
    const EMPTY: Self = TailInfo { is_empty: true, only_trailing_guards: false, trailing_guards: GUARD_NONE, immediate_lazy: false, trailing_cap_bounds: false, first_mask: UnitMask::EMPTY, nullable: true, has_anchor: false };
    const IMMEDIATE_LAZY: Self = TailInfo { is_empty: false, only_trailing_guards: false, trailing_guards: GUARD_NONE, immediate_lazy: true, trailing_cap_bounds: false, first_mask: UnitMask::EMPTY, nullable: true, has_anchor: false };
    #[inline] const fn trailing_guard(guards: u8, trailing_cap_bounds: bool) -> Self { TailInfo { is_empty: false, only_trailing_guards: true, trailing_guards: guards, immediate_lazy: false, trailing_cap_bounds, first_mask: UnitMask::EMPTY, nullable: true, has_anchor: true } }
    #[inline] const fn prepend(m: UnitMask, n: bool, a: bool, next: Self) -> Self {
        TailInfo { is_empty: false, only_trailing_guards: false, trailing_guards: GUARD_NONE, immediate_lazy: false, trailing_cap_bounds: next.trailing_cap_bounds, first_mask: if n { m.union(next.first_mask) } else { m }, nullable: n && next.nullable, has_anchor: a || next.has_anchor }
    }
}

fn charset_is_ascii_only(cs: &CharSet) -> bool {
    cs.chars.iter().all(|c| c.is_ascii()) && cs.ranges.iter().all(|&(lo, hi)| lo > hi || (lo.is_ascii() && hi.is_ascii()))
}

fn composite_is_ascii_only(cc: &CompositeCharClass) -> bool {
    cc.terms.iter().all(|(_, atom)| match atom { CharAtom::Builtin(_) => true, CharAtom::Set(cs) => charset_is_ascii_only(cs) })
}

#[inline]
fn trailing_anchor_guard(a: Anchor) -> Option<u8> {
    match a {
        Anchor::RightWordBoundary => Some(GUARD_RIGHT_WORD_BOUNDARY),
        Anchor::WordBoundary => Some(GUARD_WORD_BOUNDARY),
        Anchor::NonWordBoundary => Some(GUARD_NON_WORD_BOUNDARY),
        Anchor::EndOfLine => Some(GUARD_END_OF_LINE),
        Anchor::EndOfString => Some(GUARD_END_OF_STRING),
        Anchor::LeftWordBoundary => Some(GUARD_LEFT_WORD_BOUNDARY),
        Anchor::StartOfString | Anchor::StartOfLine => None,
    }
}

/// Checks if an `AltLongest` branch root (modulo transparent wrappers) is a single
/// non-silent zero-arg subrule call, returning its target `RuleId`.
fn single_root_subrule(mut node: &RxNode, name_to_id: &BTreeMap<String, RuleId>) -> Option<RuleId> {
    loop {
        match node {
            RxNode::PosCapture(_, inner) | RxNode::NamedCapture(_, inner) | RxNode::WithFlags { body: inner, .. } => node = inner,
            RxNode::AltLongest(bs) if bs.len() == 1 => node = &bs[0],
            RxNode::Seq(xs) => {
                let mut found: Option<&RxNode> = None;
                for x in xs {
                    match x {
                        RxNode::Empty => continue,
                        RxNode::Literal(s) if s.is_empty() => continue,
                        RxNode::CaptureStart | RxNode::CaptureEnd => return None,
                        other => { if found.is_some() { return None; } found = Some(other); }
                    }
                }
                node = found?;
            }
            RxNode::Subrule { name, silent: false, zero_width: false, negated: false, args } if args.is_empty() => {
                return name_to_id.get(name.as_str()).copied();
            }
            RxNode::Builtin(cls) => {
                if *cls == BuiltinClass::Ws { return None; }
                return name_to_id.get(builtin_class_name(*cls)).copied();
            }
            _ => return None,
        }
    }
}

struct NfaBuilder<'a, 'b, 'c> {
    rules: &'a [CompiledRule], name_to_id: &'a BTreeMap<String, RuleId>,
    nodes: Vec<NfaNode>, visiting: Vec<RuleId>,
    all_ascii_mode: bool, needs_non_ascii_fallback: bool, max_call_depth: u8,
    budget: &'b mut DfaSiteBudget<'c>,
}

impl<'a, 'b, 'c> NfaBuilder<'a, 'b, 'c> {
    fn new(rules: &'a [CompiledRule], name_to_id: &'a BTreeMap<String, RuleId>, budget: &'b mut DfaSiteBudget<'c>, base_call_depth: u8) -> Self {
        NfaBuilder { rules, name_to_id, nodes: Vec::new(), visiting: Vec::new(), all_ascii_mode: true, needs_non_ascii_fallback: false, max_call_depth: base_call_depth, budget }
    }

    fn alloc_node(&mut self) -> BuildRes<u16> {
        self.budget.step()?;
        if self.nodes.len() >= MAX_NFA_STATES { return Err(BuildAbort::FailClosed); }
        reserve_vec_billed(&mut self.nodes, 1, MAX_NFA_STATES, false, self.budget)?;
        let id = self.nodes.len() as u16;
        self.nodes.push(NfaNode::default());
        Ok(id)
    }

    #[inline]
    fn link_eps(&mut self, from: u16, to: u16) -> BuildRes<()> {
        let n = &mut self.nodes[from as usize];
        if n.eps1.is_none() { n.eps1 = Some(to); return Ok(()); }
        if n.eps2.is_none() { n.eps2 = Some(to); return Ok(()); }
        let bridge = self.alloc_node()?;
        let old2 = self.nodes[from as usize].eps2;
        self.nodes[bridge as usize].eps1 = old2;
        self.nodes[bridge as usize].eps2 = Some(to);
        self.nodes[from as usize].eps2 = Some(bridge);
        Ok(())
    }

    fn emit_accept(&mut self, from: u16, acc: DfaAccept) -> BuildRes<()> {
        let acc_node = self.alloc_node()?;
        self.nodes[acc_node as usize].accept = Some(acc);
        self.link_eps(from, acc_node)
    }

    fn emit_accept_frontier(&mut self, frontier: Vec<(u16, LitState)>, branch_idx: u16, guard: u8) -> BuildRes<()> {
        for (node_id, ls) in frontier {
            self.emit_accept(node_id, DfaAccept { branch_idx, lit_prefix: ls.lit_prefix(), guard })?;
        }
        Ok(())
    }

    fn emit_single_unit(&mut self, entry: u16, exit: u16, ascii_mask: u128, non_ascii_all: bool, flags: RegexFlags) -> BuildRes<()> {
        let bs = ByteSet256::from_ascii_mask(if flags.ascii { ascii_mask } else { ascii_mask & !(1u128 << b'\r') });
        if !bs.is_empty() { let n = self.alloc_node()?; self.nodes[n as usize].trans = Some((bs, exit)); self.link_eps(entry, n)?; }
        if flags.ascii && non_ascii_all {
            let mut cont = exit;
            for lead in [UTF8_LEAD2, UTF8_LEAD3, UTF8_LEAD4] {
                let (c, l) = (self.alloc_node()?, self.alloc_node()?);
                self.nodes[c as usize].trans = Some((UTF8_CONT, cont));
                self.nodes[l as usize].trans = Some((lead, c));
                self.link_eps(entry, l)?;
                cont = c;
            }
        }
        Ok(())
    }

    fn emit_single_unit_frontier(&mut self, frontier: Vec<(u16, LitState)>, ascii_mask: u128, non_ascii_all: bool, flags: RegexFlags) -> BuildRes<Vec<(u16, LitState)>> {
        let mut out = Vec::with_capacity(frontier.len());
        for (start_node, ls) in frontier {
            let exit = self.alloc_node()?;
            self.emit_single_unit(start_node, exit, ascii_mask, non_ascii_all, flags)?;
            out.push((exit, ls.freeze()));
        }
        self.compact_frontier(out)
    }

    fn unroll_single_unit(&mut self, mut cur: u16, count: usize, ascii_mask: u128, non_ascii_all: bool, flags: RegexFlags) -> BuildRes<u16> {
        for _ in 0..count {
            let nxt = self.alloc_node()?;
            self.emit_single_unit(cur, nxt, ascii_mask, non_ascii_all, flags)?;
            cur = nxt;
        }
        Ok(cur)
    }

    /// Pure single-unit classification: returns `(ascii_mask, non_ascii_all, unit_mask, needs_non_ascii_fb)`.
    fn single_unit_info(&self, node: &RxNode, flags: RegexFlags) -> Option<(u128, bool, UnitMask, bool)> {
        match node {
            RxNode::Literal(s) if s.len() == 1 && s.as_bytes()[0] < 0x80 => {
                let b = s.as_bytes()[0];
                let mask = if flags.ignore_case { (1u128 << b.to_ascii_lowercase()) | (1u128 << b.to_ascii_uppercase()) } else { 1u128 << b };
                Some((mask, false, UnitMask { ascii: mask, non_ascii: !flags.ascii }, false))
            }
            RxNode::AnyChar => Some((u128::MAX, true, UnitMask::ALL, false)),
            RxNode::NotNewline => {
                let mask = !BUILTIN_ASCII_MASK[BuiltinClass::VSpace as usize];
                Some((mask, true, UnitMask { ascii: mask, non_ascii: true }, false))
            }
            RxNode::CharBuiltin(cls) | RxNode::Builtin(cls)
                if cls.is_single_char() && (matches!(node, RxNode::CharBuiltin(_)) || !self.name_to_id.contains_key(builtin_class_name(*cls))) =>
            {
                let mask = builtin_ascii_mask(*cls, flags.ignore_case);
                Some((mask, false, UnitMask { ascii: mask, non_ascii: !flags.ascii && !matches!(cls, BuiltinClass::XDigit) }, false))
            }
            RxNode::NegBuiltin(cls) if cls.is_single_char() => {
                let mask = !builtin_ascii_mask(*cls, flags.ignore_case);
                Some((mask, true, UnitMask { ascii: mask, non_ascii: true }, false))
            }
            RxNode::Class(cs) => {
                let mask = AsciiMask4::from_tuple(compute_charset_ascii_masks(cs)).for_flags(flags);
                let ascii_only = flags.ascii && charset_is_ascii_only(cs);
                let na = if ascii_only { cs.negated } else { true };
                Some((mask, ascii_only && cs.negated, UnitMask { ascii: mask, non_ascii: na }, flags.ascii && !ascii_only))
            }
            RxNode::CompositeClass(cc) => {
                let mask = AsciiMask4::from_tuple(compute_composite_ascii_masks(cc)).for_flags(flags);
                let ascii_only = flags.ascii && composite_is_ascii_only(cc);
                let na = if ascii_only { cc.matches('\u{00E9}', flags.ignore_case, true) } else { true };
                Some((mask, ascii_only && na, UnitMask { ascii: mask, non_ascii: na }, flags.ascii && !ascii_only))
            }
            _ => None,
        }
    }

    fn classify_single_unit(&mut self, node: &RxNode, flags: RegexFlags) -> Option<(u128, bool, UnitMask)> {
        let (mask, na, um, needs_fb) = self.single_unit_info(node, flags)?;
        self.needs_non_ascii_fallback |= needs_fb;
        Some((mask, na, um))
    }

    /// Returns `(is_empty, has_cap_bounds)` for nodes that consume zero input in LTM.
    fn is_ltm_empty_node(&mut self, node: &RxNode) -> BuildRes<(bool, bool)> {
        self.budget.step()?;
        match node {
            RxNode::Empty => Ok((true, false)),
            RxNode::CaptureStart | RxNode::CaptureEnd => Ok((true, true)),
            RxNode::Literal(s) => Ok((s.is_empty(), false)),
            RxNode::Seq(xs) => {
                let mut has_cap_bounds = false;
                for x in xs {
                    let (empty, cap) = self.is_ltm_empty_node(x)?;
                    if !empty { return Ok((false, false)); }
                    has_cap_bounds |= cap;
                }
                Ok((true, has_cap_bounds))
            }
            _ => Ok((false, false)),
        }
    }

    fn conservative_first_info(&mut self, node: &RxNode, flags: RegexFlags, depth: usize) -> BuildRes<Option<(UnitMask, bool, bool)>> {
        self.budget.step()?;
        if depth > MAX_INLINE_DEPTH as usize + 4 { return Ok(None); }
        if let Some((_, _, um, _)) = self.single_unit_info(node, flags) {
            return Ok(Some((um, false, false)));
        }
        let res = match node {
            RxNode::Empty | RxNode::CaptureStart | RxNode::CaptureEnd => Some((UnitMask::EMPTY, true, false)),
            RxNode::Anchor(_) => Some((UnitMask::EMPTY, true, true)),
            RxNode::Literal(s) => match s.chars().next() {
                None => Some((UnitMask::EMPTY, true, false)),
                Some(ch) if ch.is_ascii() => {
                    let b = ch as u8;
                    let ascii = if flags.ignore_case { (1u128 << b.to_ascii_lowercase()) | (1u128 << b.to_ascii_uppercase()) } else { 1u128 << b };
                    Some((UnitMask { ascii, non_ascii: !flags.ascii }, false, false))
                }
                Some(_) if flags.ascii => Some((UnitMask { ascii: 0, non_ascii: true }, false, false)),
                Some(_) => None,
            },
            RxNode::LogicalNewline => Some((UnitMask { ascii: BUILTIN_ASCII_MASK[BuiltinClass::VSpace as usize], non_ascii: true }, false, false)),
            RxNode::Builtin(c) => {
                if *c == BuiltinClass::Ws {
                    None
                } else if let Some(&rid) = self.name_to_id.get(builtin_class_name(*c)) {
                    let fs = self.rules[rid.0 as usize].first_set;
                    Some((UnitMask { ascii: fs.ascii_mask, non_ascii: fs.matches_non_ascii }, fs.nullable, true))
                } else if *c == BuiltinClass::Ident {
                    Some((UnitMask { ascii: BUILTIN_ASCII_MASK[BuiltinClass::Alpha as usize] | (1u128 << b'_'), non_ascii: !flags.ascii }, false, false))
                } else {
                    None
                }
            }
            RxNode::PosCapture(_, inner) | RxNode::NamedCapture(_, inner) => return self.conservative_first_info(inner, flags, depth + 1),
            RxNode::WithFlags { flags: f2, body } => return self.conservative_first_info(body, *f2, depth + 1),
            RxNode::Seq(xs) => {
                let (mut mask, mut nullable, mut has_anchor) = (UnitMask::EMPTY, true, false);
                for x in xs {
                    if matches!(x, RxNode::Quant { mode: QuantMode::Lazy, .. }) { break; }
                    let Some((m, n, a)) = self.conservative_first_info(x, flags, depth + 1)? else { return Ok(None) };
                    if nullable { mask = mask.union(m); }
                    nullable &= n;
                    has_anchor |= a;
                }
                Some((mask, nullable, has_anchor))
            }
            RxNode::AltLongest(bs) => {
                let (mut mask, mut nullable, mut has_anchor) = (UnitMask::EMPTY, false, false);
                for b in bs {
                    let Some((m, n, a)) = self.conservative_first_info(b, flags, depth + 1)? else { return Ok(None) };
                    mask = mask.union(m);
                    nullable |= n;
                    has_anchor |= a;
                }
                Some((mask, nullable, has_anchor))
            }
            RxNode::Quant { body, min, max, mode, sep: None, trailing_sep: false, .. } => {
                if *mode == QuantMode::Lazy { Some((UnitMask::EMPTY, true, false)) }
                else if *max == Some(0) { Some((UnitMask::EMPTY, *min == 0, false)) }
                else {
                    let Some((m, n, a)) = self.conservative_first_info(body, flags, depth + 1)? else { return Ok(None) };
                    Some((m, *min == 0 || n, a))
                }
            }
            RxNode::Goal { open, .. } => return self.conservative_first_info(open, flags, depth + 1),
            RxNode::Subrule { name, zero_width: false, negated: false, args, .. } if args.is_empty() => {
                let Some(&rid) = self.name_to_id.get(name.as_str()) else { return Ok(None) };
                let r = &self.rules[rid.0 as usize];
                return self.conservative_first_info(&r.program.root, r.program.flags, depth + 1);
            }
            _ => None,
        };
        Ok(res)
    }

    fn compact_frontier(&mut self, frontier: Vec<(u16, LitState)>) -> BuildRes<Vec<(u16, LitState)>> {
        if frontier.len() <= 1 { return Ok(frontier); }
        let mut grouped: Vec<(u16, LitState)> = Vec::new();
        for (node, ls) in frontier {
            if let Some((dst, _)) = grouped.iter().find(|(_, s)| *s == ls).copied() {
                self.link_eps(node, dst)?;
            } else {
                if grouped.len() >= MAX_LIT_FRONTIERS { return Err(BuildAbort::FailClosed); }
                let merge = self.alloc_node()?;
                self.link_eps(node, merge)?;
                grouped.push((merge, ls));
            }
        }
        Ok(grouped)
    }

    fn freeze_frontier(&mut self, frontier: Vec<(u16, LitState)>) -> BuildRes<Vec<(u16, LitState)>> {
        let frozen: Vec<(u16, LitState)> = frontier.into_iter().map(|(n, ls)| (n, ls.freeze())).collect();
        self.compact_frontier(frozen)
    }

    fn build_node(&mut self, node: &RxNode, frontier: Vec<(u16, LitState)>, ctx: LowerCtx, bflags: &mut BranchFlags) -> BuildRes<Vec<(u16, LitState)>> {
        self.budget.step()?;
        if frontier.is_empty() { return Ok(frontier); }
        self.all_ascii_mode &= ctx.flags.ascii;

        match node {
            RxNode::Empty => Ok(frontier),
            RxNode::CaptureStart | RxNode::CaptureEnd => { bflags.has_cap_bounds = true; Ok(frontier) }
            RxNode::Literal(s) => {
                if s.is_empty() { return Ok(frontier); }
                if !ctx.flags.ascii && (!s.is_ascii() || s.as_bytes().contains(&b'\r')) { return Err(BuildAbort::FailClosed); }
                let mut out = Vec::with_capacity(frontier.len());
                for (start_node, ls) in frontier {
                    let next_ls = ls.add_lit(s.len())?;
                    let mut cur = start_node;
                    for &b in s.as_bytes() {
                        let (nxt, edge) = (self.alloc_node()?, self.alloc_node()?);
                        let bs = if ctx.flags.ignore_case && b.is_ascii_alphabetic() {
                            ByteSet256::single(b.to_ascii_lowercase()).union(ByteSet256::single(b.to_ascii_uppercase()))
                        } else {
                            ByteSet256::single(b)
                        };
                        self.nodes[edge as usize].trans = Some((bs, nxt));
                        self.link_eps(cur, edge)?;
                        cur = nxt;
                    }
                    out.push((cur, next_ls));
                }
                Ok(out)
            }
            RxNode::AnyChar | RxNode::NotNewline | RxNode::CharBuiltin(_) | RxNode::NegBuiltin(_)
            | RxNode::Class(_) | RxNode::CompositeClass(_) => {
                let (ascii_mask, non_ascii_all, _) = self.classify_single_unit(node, ctx.flags).ok_or(BuildAbort::FailClosed)?;
                self.emit_single_unit_frontier(frontier, ascii_mask, non_ascii_all, ctx.flags)
            }
            RxNode::LogicalNewline => {
                if !ctx.at_tail || !ctx.flags.ascii { return Err(BuildAbort::FailClosed); }
                let vspace = BUILTIN_ASCII_MASK[BuiltinClass::VSpace as usize];
                let mut out = Vec::with_capacity(frontier.len());
                for (start_node, ls) in frontier {
                    let (exit, e_vs, e_cr, e_lf) = (self.alloc_node()?, self.alloc_node()?, self.alloc_node()?, self.alloc_node()?);
                    self.nodes[e_vs as usize].trans = Some((ByteSet256::from_ascii_mask(vspace), exit));
                    self.nodes[e_lf as usize].trans = Some((ByteSet256::single(b'\n'), exit));
                    self.nodes[e_cr as usize].trans = Some((ByteSet256::single(b'\r'), e_lf));
                    self.link_eps(start_node, e_vs)?;
                    self.link_eps(start_node, e_cr)?;
                    out.push((exit, ls.freeze()));
                }
                self.compact_frontier(out)
            }
            RxNode::Builtin(cls) => {
                if *cls == BuiltinClass::Ws { return Err(BuildAbort::FailClosed); }
                if let Some(&rid) = self.name_to_id.get(builtin_class_name(*cls)) {
                    bflags.non_silent_subrules = bflags.non_silent_subrules.saturating_add(1);
                    return self.build_inlined_subrule(rid, frontier, ctx, bflags);
                }
                if *cls == BuiltinClass::Ident {
                    if !ctx.at_tail { return Err(BuildAbort::FailClosed); }
                    let first = BUILTIN_ASCII_MASK[BuiltinClass::Alpha as usize] | (1u128 << b'_');
                    let after = self.emit_single_unit_frontier(frontier, first, false, ctx.flags)?;
                    return self.build_single_unit_quant(after, BUILTIN_ASCII_MASK[BuiltinClass::Word as usize], false, 0, None, ctx.flags);
                }
                if !cls.is_single_char() { return Err(BuildAbort::FailClosed); }
                self.emit_single_unit_frontier(frontier, builtin_ascii_mask(*cls, ctx.flags.ignore_case), false, ctx.flags)
            }
            RxNode::Anchor(a) => {
                if !ctx.at_tail || !ctx.allow_barriers { return Err(BuildAbort::FailClosed); }
                self.emit_accept_frontier(frontier, ctx.branch_idx, trailing_anchor_guard(*a).ok_or(BuildAbort::FailClosed)?)?;
                Ok(Vec::new())
            }
            RxNode::PosCapture(_, inner) | RxNode::NamedCapture(_, inner) | RxNode::WithFlags { body: inner, .. } => {
                let mut next_ctx = LowerCtx { in_seq: false, forbid_ambiguous: ctx.forbid_ambiguous || !ctx.at_tail, ..ctx };
                if let RxNode::WithFlags { flags: f2, .. } = node { next_ctx.flags = *f2; }
                else if matches!(node, RxNode::PosCapture(_, _)) { bflags.has_pos_cap = true; }
                else { bflags.has_named_cap = true; }
                self.build_node(inner, frontier, next_ctx, bflags)
            }
            RxNode::Subrule { name, silent, zero_width, negated, args } => {
                if *zero_width || *negated || !args.is_empty() { return Err(BuildAbort::FailClosed); }
                if !*silent { bflags.non_silent_subrules = bflags.non_silent_subrules.saturating_add(1); }
                let rid = *self.name_to_id.get(name.as_str()).ok_or(BuildAbort::FailClosed)?;
                self.build_inlined_subrule(rid, frontier, ctx, bflags)
            }
            RxNode::Seq(items) => {
                let seq_ctx = LowerCtx { forbid_ambiguous: ctx.forbid_ambiguous || (ctx.in_seq && !ctx.at_tail), ..ctx };
                self.build_seq(items, frontier, seq_ctx, bflags)
            }
            RxNode::AltLongest(branches) => {
                if branches.is_empty() { return Ok(Vec::new()); }
                let forbid_ambiguous = ctx.forbid_ambiguous || !ctx.at_tail;
                if branches.len() == 1 {
                    return self.build_node(&branches[0], frontier, LowerCtx { in_seq: false, forbid_ambiguous, ..ctx }, bflags);
                }
                if !ctx.flags.ratchet { bflags.has_non_ratchet_alt = true; }
                if !ctx.at_tail || ctx.forbid_ambiguous {
                    let mut seen_mask = UnitMask::EMPTY;
                    for br in branches {
                        let (m, nullable, _) = self.conservative_first_info(br, ctx.flags, 0)?.ok_or(BuildAbort::FailClosed)?;
                        if nullable || !seen_mask.disjoint(m) { return Err(BuildAbort::FailClosed); }
                        seen_mask = seen_mask.union(m);
                    }
                }
                let br_ctx = LowerCtx { in_seq: false, forbid_ambiguous, outer_stop_first: None, ..ctx };
                let mut all_exits = Vec::new();
                for br in branches {
                    let mut br_in = Vec::with_capacity(frontier.len());
                    for &(src, ls) in &frontier {
                        let entry = self.alloc_node()?;
                        self.link_eps(src, entry)?;
                        br_in.push((entry, ls));
                    }
                    all_exits.extend(self.build_node(br, br_in, br_ctx, bflags)?);
                    if all_exits.len() > MAX_LIT_FRONTIERS { all_exits = self.compact_frontier(all_exits)?; }
                }
                self.compact_frontier(all_exits)
            }
            RxNode::Goal { open, .. } => {
                if !ctx.allow_barriers { return Err(BuildAbort::FailClosed); }
                bflags.has_tail = true;
                let open_ctx = LowerCtx { at_tail: true, in_seq: false, forbid_ambiguous: false, allow_barriers: false, outer_stop_first: None, ..ctx };
                let open_out = self.build_node(open, frontier, open_ctx, bflags)?;
                self.emit_accept_frontier(open_out, ctx.branch_idx, GUARD_NONE)?;
                Ok(Vec::new())
            }
            RxNode::Quant { body, min, max, mode, sep, trailing_sep, .. } => {
                self.build_quant(body, *min, *max, *mode, sep.is_some(), *trailing_sep, frontier, ctx, None, bflags)
            }
            _ => Err(BuildAbort::FailClosed),
        }
    }

    fn build_inlined_subrule(&mut self, rid: RuleId, frontier: Vec<(u16, LitState)>, ctx: LowerCtx, bflags: &mut BranchFlags) -> BuildRes<Vec<(u16, LitState)>> {
        if ctx.inline_depth >= MAX_INLINE_DEPTH || self.visiting.contains(&rid) { return Err(BuildAbort::FailClosed); }
        let rule = &self.rules[rid.0 as usize];
        if !rule.program.params.is_empty() { return Err(BuildAbort::FailClosed); }
        let next_depth = ctx.inline_depth + 1;
        self.max_call_depth = self.max_call_depth.max(next_depth);
        self.visiting.push(rid);
        let sub_ctx = LowerCtx { flags: rule.program.flags, in_seq: false, forbid_ambiguous: ctx.forbid_ambiguous || !ctx.at_tail, inline_depth: next_depth, ..ctx };
        let res = self.build_node(&rule.program.root, frontier, sub_ctx, bflags);
        self.visiting.pop();
        res
    }

    /// Precomputes suffix `TailInfo` in a single O(L) backward pass and lowers each item.
    fn build_seq(&mut self, items: &[RxNode], mut frontier: Vec<(u16, LitState)>, ctx: LowerCtx, bflags: &mut BranchFlags) -> BuildRes<Vec<(u16, LitState)>> {
        if items.is_empty() || frontier.is_empty() { return Ok(frontier); }
        let eff_len = items.iter().position(|x| matches!(x, RxNode::Quant { mode: QuantMode::Lazy, .. })).map_or(items.len(), |i| i + 1);
        self.budget.charge(eff_len.saturating_mul(core::mem::size_of::<Option<TailInfo>>()), false)?;
        let (mut tails, mut suffix_tail) = (vec![None; eff_len], Some(TailInfo::EMPTY));
        for k in (0..eff_len).rev() {
            self.budget.step()?;
            tails[k] = suffix_tail;
            if k == 0 { break; }
            let item = &items[k];
            let (empty, cap_bounds) = self.is_ltm_empty_node(item)?;
            if empty {
                if cap_bounds {
                    if let Some(st) = suffix_tail.as_mut() { st.trailing_cap_bounds = true; }
                }
                continue;
            }
            if matches!(item, RxNode::Quant { mode: QuantMode::Lazy, .. }) { suffix_tail = Some(TailInfo::IMMEDIATE_LAZY); continue; }
            if let (RxNode::Anchor(a), Some(nt)) = (item, suffix_tail) {
                if let Some(g) = trailing_anchor_guard(*a) {
                    if nt.is_empty || nt.immediate_lazy || nt.only_trailing_guards { suffix_tail = Some(TailInfo::trailing_guard(nt.trailing_guards | g, nt.trailing_cap_bounds)); continue; }
                }
            }
            suffix_tail = suffix_tail.and_then(|nt| self.conservative_first_info(item, ctx.flags, 0).transpose().map(|r| r.map(|(m, n, a)| TailInfo::prepend(m, n, a, nt)))).transpose()?;
        }

        for idx in 0..eff_len {
            let (item, rest) = (&items[idx], &items[idx + 1..]);
            if let RxNode::Anchor(a) = item {
                if !ctx.at_tail || !ctx.allow_barriers { return Err(BuildAbort::FailClosed); }
                let mut guard = trailing_anchor_guard(*a).ok_or(BuildAbort::FailClosed)?;
                for later in rest {
                    let (empty, cap_bounds) = self.is_ltm_empty_node(later)?;
                    if empty {
                        bflags.has_cap_bounds |= cap_bounds;
                    } else if matches!(later, RxNode::Quant { mode: QuantMode::Lazy, .. }) {
                        bflags.has_tail = true; break;
                    } else if let RxNode::Anchor(a2) = later {
                        guard |= trailing_anchor_guard(*a2).ok_or(BuildAbort::FailClosed)?;
                    } else { return Err(BuildAbort::FailClosed); }
                }
                self.emit_accept_frontier(frontier, ctx.branch_idx, guard)?;
                return Ok(Vec::new());
            }
            let ti = tails[idx].ok_or(BuildAbort::FailClosed)?;
            let item_at_tail = ctx.at_tail && (ti.is_empty || ti.immediate_lazy);
            let item_outer_stop = if rest.is_empty() { ctx.outer_stop_first }
                else if !ti.is_empty && !ti.only_trailing_guards && !ti.immediate_lazy && !ti.nullable && !ti.has_anchor { Some(ti.first_mask) }
                else { None };
            if let RxNode::Quant { body, min, max, mode, sep, trailing_sep, .. } = item {
                let q_ctx = LowerCtx { at_tail: item_at_tail, outer_stop_first: if rest.is_empty() { ctx.outer_stop_first } else { None }, ..ctx };
                frontier = self.build_quant(body, *min, *max, *mode, sep.is_some(), *trailing_sep, frontier, q_ctx, (!ti.is_empty).then_some(ti), bflags)?;
            } else {
                let ident_rwb = matches!(item, RxNode::Builtin(BuiltinClass::Ident)) && !self.name_to_id.contains_key("ident")
                    && ctx.at_tail && ti.only_trailing_guards && ti.trailing_guards == GUARD_RIGHT_WORD_BOUNDARY;
                let item_ctx = LowerCtx { at_tail: ident_rwb || item_at_tail, in_seq: true, outer_stop_first: if ident_rwb { None } else { item_outer_stop }, ..ctx };
                frontier = self.build_node(item, frontier, item_ctx, bflags)?;
            }
            if frontier.is_empty() {
                if idx + 1 < eff_len {
                    if ti.immediate_lazy {
                        if !ctx.allow_barriers { return Err(BuildAbort::FailClosed); }
                        bflags.has_tail = true;
                    } else if !ti.is_empty {
                        bflags.has_tail = true;
                    }
                    bflags.has_cap_bounds |= ti.trailing_cap_bounds;
                }
                return Ok(frontier);
            }
        }
        Ok(frontier)
    }

    #[allow(clippy::too_many_arguments)]
    fn build_quant(
        &mut self, body: &RxNode, min: usize, max: Option<usize>, mode: QuantMode,
        has_sep: bool, trailing_sep: bool, frontier: Vec<(u16, LitState)>, ctx: LowerCtx,
        tail_info: Option<TailInfo>, bflags: &mut BranchFlags,
    ) -> BuildRes<Vec<(u16, LitState)>> {
        if mode == QuantMode::Lazy {
            if !ctx.allow_barriers { return Err(BuildAbort::FailClosed); }
            bflags.has_tail = true;
            self.emit_accept_frontier(frontier, ctx.branch_idx, GUARD_NONE)?;
            return Ok(Vec::new());
        }
        if has_sep || trailing_sep { return Err(BuildAbort::FailClosed); }
        let body_is_fixed_lit = matches!(body, RxNode::Literal(_)) && max == Some(min);
        if max == Some(0) {
            return if min > 0 { Ok(Vec::new()) } else if body_is_fixed_lit { self.compact_frontier(frontier) } else { self.freeze_frontier(frontier) };
        }
        if max.is_some_and(|m| m < min) { return Ok(Vec::new()); }
        if min > MAX_QUANT_UNROLL || max.is_some_and(|m| m > MAX_QUANT_UNROLL) { return Err(BuildAbort::FailClosed); }

        if max == Some(min) {
            let mut cur = if body_is_fixed_lit { self.compact_frontier(frontier)? } else { self.freeze_frontier(frontier)? };
            for rep in 0..min {
                let rep_at_tail = ctx.at_tail && rep + 1 == min;
                let rep_ctx = LowerCtx { at_tail: rep_at_tail, in_seq: false, forbid_ambiguous: ctx.forbid_ambiguous || !rep_at_tail, allow_barriers: false, outer_stop_first: None, ..ctx };
                cur = self.build_node(body, cur, rep_ctx, bflags)?;
            }
            return self.compact_frontier(cur);
        }

        let single_unit = self.classify_single_unit(body, ctx.flags);
        if ctx.forbid_ambiguous {
            let (Some((ascii_mask, non_ascii_all, unit_mask)), Some(outer_mask)) = (single_unit, ctx.outer_stop_first) else { return Err(BuildAbort::FailClosed); };
            if mode != QuantMode::Ratchet || !ctx.allow_barriers || ctx.at_tail || !unit_mask.disjoint(outer_mask) { return Err(BuildAbort::FailClosed); }
            let frozen = self.freeze_frontier(frontier)?;
            bflags.has_tail = true;
            let mut out = Vec::with_capacity(frozen.len());
            for (start_node, ls) in frozen {
                let mut cur = self.unroll_single_unit(start_node, min, ascii_mask, non_ascii_all, ctx.flags)?;
                out.push((cur, ls));
                let acc = DfaAccept { branch_idx: ctx.branch_idx, lit_prefix: ls.lit_prefix(), guard: GUARD_NONE };
                if let Some(m) = max {
                    for _ in min..m {
                        let nxt = self.alloc_node()?;
                        self.emit_single_unit(cur, nxt, ascii_mask, non_ascii_all, ctx.flags)?;
                        self.emit_accept(nxt, acc)?;
                        cur = nxt;
                    }
                } else {
                    let plus1 = self.alloc_node()?;
                    self.emit_single_unit(cur, plus1, ascii_mask, non_ascii_all, ctx.flags)?;
                    self.emit_accept(plus1, acc)?;
                    self.emit_single_unit(plus1, plus1, ascii_mask, non_ascii_all, ctx.flags)?;
                }
            }
            return self.compact_frontier(out);
        }

        if mode == QuantMode::Greedy { bflags.has_greedy_var_quant = true; }
        if let Some((ascii_mask, non_ascii_all, unit_mask)) = single_unit {
            if mode == QuantMode::Ratchet && !ctx.at_tail {
                let ti = tail_info.ok_or(BuildAbort::FailClosed)?;
                if ti.only_trailing_guards {
                    let word_mask = BUILTIN_ASCII_MASK[BuiltinClass::Word as usize];
                    if !(ti.trailing_guards == GUARD_RIGHT_WORD_BOUNDARY && !unit_mask.non_ascii && (unit_mask.ascii & !word_mask) == 0) {
                        return Err(BuildAbort::FailClosed);
                    }
                } else if !ti.immediate_lazy && (!unit_mask.disjoint(ti.first_mask) || (ti.nullable && ti.has_anchor)) {
                    return Err(BuildAbort::FailClosed);
                }
            }
            return self.build_single_unit_quant(frontier, ascii_mask, non_ascii_all, min, max, ctx.flags);
        }

        if ctx.at_tail && min == 0 && max == Some(1) {
            let frozen = self.freeze_frontier(frontier)?;
            let (mut out, mut body_in) = (Vec::with_capacity(frozen.len() * 2), Vec::with_capacity(frozen.len()));
            for &(src, ls) in &frozen {
                let (skip_end, b_entry) = (self.alloc_node()?, self.alloc_node()?);
                self.link_eps(src, skip_end)?;
                self.link_eps(src, b_entry)?;
                out.push((skip_end, ls));
                body_in.push((b_entry, ls));
            }
            let opt_ctx = LowerCtx { at_tail: true, in_seq: false, forbid_ambiguous: false, allow_barriers: false, outer_stop_first: None, ..ctx };
            out.extend(self.build_node(body, body_in, opt_ctx, bflags)?);
            return self.compact_frontier(out);
        }
        Err(BuildAbort::FailClosed)
    }

    fn build_single_unit_quant(
        &mut self, frontier: Vec<(u16, LitState)>, ascii_mask: u128, non_ascii_all: bool,
        min: usize, max: Option<usize>, flags: RegexFlags,
    ) -> BuildRes<Vec<(u16, LitState)>> {
        let frozen = self.freeze_frontier(frontier)?;
        let mut out = Vec::with_capacity(frozen.len());
        for (start_node, ls) in frozen {
            let mut cur = self.unroll_single_unit(start_node, min, ascii_mask, non_ascii_all, flags)?;
            match max {
                None => {
                    let (loop_split, body_entry, exit) = (self.alloc_node()?, self.alloc_node()?, self.alloc_node()?);
                    self.link_eps(cur, loop_split)?;
                    self.link_eps(loop_split, body_entry)?;
                    self.link_eps(loop_split, exit)?;
                    self.emit_single_unit(body_entry, loop_split, ascii_mask, non_ascii_all, flags)?;
                    out.push((exit, ls));
                }
                Some(m) => {
                    let exit = self.alloc_node()?;
                    self.link_eps(cur, exit)?;
                    for _ in min..m {
                        let nxt = self.alloc_node()?;
                        self.emit_single_unit(cur, nxt, ascii_mask, non_ascii_all, flags)?;
                        self.link_eps(nxt, exit)?;
                        cur = nxt;
                    }
                    out.push((exit, ls));
                }
            }
        }
        self.compact_frontier(out)
    }
}

type ByteClassTable = ([u8; 256], [u8; 256], [bool; 256], u16);

/// Step-metered byte equivalence-class partition over `0..=255`.
fn build_byte_classes(nodes: &[NfaNode], fallback_mask: ByteSet256, budget: &mut DfaSiteBudget<'_>) -> BuildRes<ByteClassTable> {
    let mut classes = [[0u64; 4]; 256];
    classes[0] = [u64::MAX; 4];
    let (mut num_classes, mut work) = (1usize, 0usize);

    let mut refine = |classes: &mut [[u64; 4]; 256], num_classes: &mut usize, mask: ByteSet256, budget: &mut DfaSiteBudget<'_>| -> BuildRes<()> {
        if mask.is_empty() || *num_classes >= 256 { return Ok(()); }
        let (m, cur_n) = (mask.0, *num_classes);
        for ci in 0..cur_n {
            work += 1;
            if (work & 63) == 0 { budget.step()?; }
            let c = classes[ci];
            let inter = [c[0] & m[0], c[1] & m[1], c[2] & m[2], c[3] & m[3]];
            if inter == [0; 4] || inter == c { continue; }
            classes[ci] = inter;
            classes[*num_classes] = [c[0] & !m[0], c[1] & !m[1], c[2] & !m[2], c[3] & !m[3]];
            *num_classes += 1;
            if *num_classes >= 256 { break; }
        }
        Ok(())
    };

    refine(&mut classes, &mut num_classes, fallback_mask, budget)?;
    for node in nodes {
        if let Some((mask, _)) = node.trans { refine(&mut classes, &mut num_classes, mask, budget)?; }
    }

    let (mut byte_classes, mut rep_bytes, mut class_is_fallback) = ([0u8; 256], [0u8; 256], [false; 256]);
    for ci in 0..num_classes {
        if (ci & 63) == 0 { budget.step()?; }
        let rep = ByteSet256(classes[ci]).first_byte().unwrap_or(0);
        rep_bytes[ci] = rep;
        class_is_fallback[ci] = fallback_mask.contains(rep);
        for (wi, &word) in classes[ci].iter().enumerate() {
            let mut w = word;
            while w != 0 {
                byte_classes[wi * 64 + w.trailing_zeros() as usize] = ci as u8;
                w &= w - 1;
            }
        }
    }
    Ok((byte_classes, rep_bytes, class_is_fallback, num_classes as u16))
}

fn eps_closure(
    nodes: &[NfaNode], seeds: &[u16], visited: &mut [u64], stack: &mut Vec<u16>, out: &mut Vec<u16>, budget: &mut DfaSiteBudget<'_>,
) -> BuildRes<()> {
    visited.fill(0);
    stack.clear();
    out.clear();
    for &s in seeds {
        let (idx, bit) = (s as usize, 1u64 << (s & 63));
        if (visited[idx >> 6] & bit) == 0 { visited[idx >> 6] |= bit; stack.push(s); }
    }
    let mut popped = 0usize;
    while let Some(nid) = stack.pop() {
        popped += 1;
        if (popped & 63) == 0 { budget.step()?; }
        let n = &nodes[nid as usize];
        if n.trans.is_some() || n.accept.is_some() { out.push(nid); }
        for next in [n.eps1, n.eps2].into_iter().flatten() {
            let (idx, bit) = (next as usize, 1u64 << (next & 63));
            if (visited[idx >> 6] & bit) == 0 { visited[idx >> 6] |= bit; stack.push(next); }
        }
    }
    out.sort_unstable();
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn subset_construct(
    nodes: &[NfaNode], start_node: u16, all_ascii_mode: bool, needs_non_ascii_fallback: bool,
    max_call_depth: u8, num_branches: u16, mut branch_meta: Vec<BranchMeta>, budget: &mut DfaSiteBudget<'_>,
) -> BuildRes<LtmDfa> {
    use core::mem::size_of;
    let fallback_mask = if !all_ascii_mode { UNICODE_FALLBACK_BYTES }
        else if needs_non_ascii_fallback { NON_ASCII_BYTES } else { ByteSet256::EMPTY };
    let (byte_classes, rep_bytes, class_is_fallback, num_classes) = build_byte_classes(nodes, fallback_mask, budget)?;
    let (stride, row_stride) = (num_classes as usize, num_classes as usize + 1);

    // `branch_meta` was pre-charged in `compile_dfa_site`.
    budget.charge(size_of::<LtmDfa>(), true)?;
    let (words, accept_nodes) = (nodes.len().div_ceil(64).max(1), nodes.iter().filter(|n| n.accept.is_some()).count());
    let scratch_init = words.saturating_mul(size_of::<u64>())
        .saturating_add(nodes.len().saturating_mul(size_of::<u16>()).saturating_mul(3))
        .saturating_add(accept_nodes.saturating_mul(size_of::<DfaAccept>()));
    budget.charge(scratch_init, false)?;

    let mut visited = vec![0u64; words];
    let (mut eps_stack, mut closure_buf, mut move_buf) = (Vec::with_capacity(nodes.len()), Vec::with_capacity(nodes.len()), Vec::with_capacity(nodes.len()));
    let mut acc_buf: Vec<DfaAccept> = Vec::with_capacity(accept_nodes);
    let (mut subset_to_id, mut worklist): (BTreeMap<Vec<u16>, u16>, Vec<Vec<u16>>) = (BTreeMap::new(), Vec::new());
    let (mut transitions, mut state_accepts, mut accept_pool): (Vec<u16>, Vec<(u32, u16)>, Vec<DfaAccept>) = (Vec::new(), Vec::new(), Vec::new());

    let intern_state = |subset: &[u16], map: &mut BTreeMap<Vec<u16>, u16>, wl: &mut Vec<Vec<u16>>, budget: &mut DfaSiteBudget<'_>| -> BuildRes<u16> {
        if let Some(&id) = map.get(subset) { return Ok(id); }
        let next_count = wl.len() + 1;
        if wl.len() >= MAX_DFA_STATES || next_count.checked_mul(row_stride).is_none_or(|n| n >= DFA_FALLBACK as usize) {
            return Err(BuildAbort::FailClosed);
        }
        let cost = subset.len().saturating_mul(size_of::<u16>()).saturating_mul(2)
            .saturating_add(size_of::<Vec<u16>>().saturating_mul(2)).saturating_add(32);
        budget.charge(cost, false)?;
        reserve_vec_billed(wl, 1, MAX_DFA_STATES, false, budget)?;
        let (id, vec) = (wl.len() as u16, subset.to_vec());
        map.insert(vec.clone(), id);
        wl.push(vec);
        Ok(id)
    };

    eps_closure(nodes, &[start_node], &mut visited, &mut eps_stack, &mut closure_buf, budget)?;
    intern_state(&closure_buf, &mut subset_to_id, &mut worklist, budget)?;

    let mut sid = 0usize;
    while sid < worklist.len() {
        budget.step()?;
        acc_buf.clear();
        let mut acc_work = 0usize;
        for &nid in &worklist[sid] {
            acc_work += 1;
            if let Some(acc) = nodes[nid as usize].accept {
                acc_work += acc_buf.len() >> 3;
                if let Some(ex) = acc_buf.iter_mut().find(|a| a.branch_idx == acc.branch_idx && a.guard == acc.guard) {
                    if acc.lit_prefix > ex.lit_prefix { ex.lit_prefix = acc.lit_prefix; }
                } else { acc_buf.push(acc); }
            }
            while acc_work >= 64 {
                acc_work -= 64;
                budget.step()?;
            }
        }
        if acc_buf.len() > 1 {
            acc_buf.sort_by(|a, b| b.lit_prefix.cmp(&a.lit_prefix).then_with(|| a.branch_idx.cmp(&b.branch_idx)).then_with(|| a.guard.cmp(&b.guard)));
        }
        let fast_acc = match acc_buf.first() {
            None => FAST_ACC_NONE,
            Some(first) if first.guard == GUARD_NONE => {
                first.branch_idx | (u16::from(acc_buf.iter().any(|a| a.branch_idx != first.branch_idx)) * FAST_ACC_MULTI_BIT)
            }
            Some(_) => FAST_ACC_CHECK_POOL,
        };
        let acc_start = u32::try_from(accept_pool.len()).map_err(|_| BuildAbort::FailClosed)?;
        let acc_len = u16::try_from(acc_buf.len()).map_err(|_| BuildAbort::FailClosed)?;
        if !acc_buf.is_empty() {
            reserve_vec_billed(&mut accept_pool, acc_buf.len(), usize::MAX, true, budget)?;
            accept_pool.extend_from_slice(&acc_buf);
        }
        reserve_vec_billed(&mut state_accepts, 1, MAX_DFA_STATES, true, budget)?;
        state_accepts.push((acc_start, acc_len));

        reserve_vec_billed(&mut transitions, row_stride, DFA_FALLBACK as usize, true, budget)?;
        transitions.push(fast_acc);
        let row_body = transitions.len();
        transitions.resize(row_body + stride, DFA_DEAD);

        let subset_len = worklist[sid].len();
        for ci in 0..stride {
            if subset_len >= 32 || (ci & 15) == 15 { budget.step()?; }
            if class_is_fallback[ci] { transitions[row_body + ci] = DFA_FALLBACK; continue; }
            let rep = rep_bytes[ci];
            move_buf.clear();
            for (ni, &nid) in worklist[sid].iter().enumerate() {
                if (ni & 63) == 63 { budget.step()?; }
                if let Some((mask, target)) = nodes[nid as usize].trans {
                    if mask.contains(rep) { move_buf.push(target); }
                }
            }
            if move_buf.is_empty() { continue; }
            eps_closure(nodes, &move_buf, &mut visited, &mut eps_stack, &mut closure_buf, budget)?;
            if closure_buf.is_empty() { continue; }
            let next_sid = intern_state(&closure_buf, &mut subset_to_id, &mut worklist, budget)?;
            transitions[row_body + ci] = (next_sid as usize * row_stride + 1) as u16;
        }
        sid += 1;
    }

    let (mut pure_single_byte_mask, mut pure_single_byte_mask_cst) = (0u128, 0u128);
    if all_ascii_mode && transitions[0] == FAST_ACC_NONE {
        for b in 0u8..128 {
            let r1 = transitions[1 + byte_classes[b as usize] as usize];
            if r1 < DFA_FALLBACK {
                let (r1_idx, fa1) = (r1 as usize, transitions[r1 as usize - 1]);
                if fa1 < FAST_ACC_CHECK_POOL && transitions[r1_idx..r1_idx + stride].iter().all(|&t| t == DFA_DEAD) {
                    let meta = branch_meta[(fa1 & FAST_ACC_BRANCH_MASK) as usize];
                    if meta.is_pure_flat() { pure_single_byte_mask |= 1u128 << b; }
                    if meta.is_pure_cst() { pure_single_byte_mask_cst |= 1u128 << b; }
                }
            }
        }
    }
    transitions.shrink_to_fit(); state_accepts.shrink_to_fit(); accept_pool.shrink_to_fit(); branch_meta.shrink_to_fit();
    Ok(LtmDfa {
        byte_classes, num_classes, transitions, state_accepts, accept_pool, branch_meta,
        pure_single_byte_mask, pure_single_byte_mask_cst, num_branches, all_ascii_mode, max_call_depth,
    })
}

enum DfaSiteKind<'a> { Proto(&'a [RuleId]), Alt { owner_rid: RuleId, active_flags: RegexFlags, branches: &'a [RxNode] } }

#[allow(clippy::too_many_arguments)]
fn compile_dfa_site(
    rules: &[CompiledRule], name_to_id: &BTreeMap<String, RuleId>, site: DfaSiteKind<'_>,
    dfa_bytes_used: usize, compiler_rem_alloc: Option<usize>, step_budget: &mut usize, tick_stride: usize,
) -> Result<Option<LtmDfa>, RegexRuntimeError> {
    let branch_count = match site { DfaSiteKind::Proto(c) => c.len(), DfaSiteKind::Alt { branches, .. } => branches.len() };
    if !(2..=MAX_DFA_BRANCHES).contains(&branch_count) { return Ok(None); }
    let mut budget = DfaSiteBudget::new(step_budget, tick_stride, dfa_bytes_used, compiler_rem_alloc);
    let res: BuildRes<LtmDfa> = (|| {
        budget.charge(branch_count.saturating_mul(core::mem::size_of::<BranchMeta>()), true)?;
        let mut branch_meta = Vec::with_capacity(branch_count);
        let base_depth = u8::from(matches!(site, DfaSiteKind::Proto(_)));
        let mut builder = NfaBuilder::new(rules, name_to_id, &mut budget, base_depth);
        let root = builder.alloc_node()?;
        for bi in 0..branch_count {
            let (visit_rid, branch_node, branch_flags, owner_has_backrefs, proto_cid) = match site {
                DfaSiteKind::Proto(cands) => {
                    let (cid, cr) = (cands[bi], &rules[cands[bi].0 as usize]);
                    if !cr.program.params.is_empty() { return Err(BuildAbort::FailClosed); }
                    (cid, &cr.program.root, cr.program.flags, cr.program.has_backrefs, Some(cid))
                }
                DfaSiteKind::Alt { owner_rid, active_flags, branches } =>
                    (owner_rid, &branches[bi], active_flags, rules[owner_rid.0 as usize].program.has_backrefs, None),
            };
            let entry = builder.alloc_node()?;
            builder.link_eps(root, entry)?;
            let mut bflags = BranchFlags::default();
            builder.visiting.clear();
            builder.visiting.push(visit_rid);
            let ctx = LowerCtx { flags: branch_flags, branch_idx: bi as u16, at_tail: true, in_seq: false, forbid_ambiguous: false, allow_barriers: true, outer_stop_first: None, inline_depth: base_depth };
            let exits = builder.build_node(branch_node, vec![(entry, LitState::StillLit(0))], ctx, &mut bflags)?;
            builder.emit_accept_frontier(exits, bi as u16, GUARD_NONE)?;

            let infallible = !bflags.has_tail && !bflags.has_greedy_var_quant && !bflags.has_non_ratchet_alt;
            let base_pure = infallible && bflags.non_silent_subrules == 0 && !bflags.has_cap_bounds;
            let mut flags = (u8::from(infallible) * BRANCH_INFALLIBLE)
                | (u8::from(base_pure && !(bflags.has_pos_cap && owner_has_backrefs)) * BRANCH_PURE_FLAT)
                | (u8::from(base_pure && !bflags.has_pos_cap && !bflags.has_named_cap) * BRANCH_PURE_CST);
            let emit_rule = if let Some(cid) = proto_cid {
                cid.0
            } else if infallible && bflags.non_silent_subrules == 1 && !bflags.has_cap_bounds {
                match single_root_subrule(branch_node, name_to_id) {
                    Some(tid) if !(bflags.has_pos_cap && (owner_has_backrefs || rules[tid.0 as usize].program.has_backrefs)) => {
                        flags |= BRANCH_SINGLE_RULE_SPAN; tid.0
                    }
                    _ => EMIT_RULE_NONE,
                }
            } else { EMIT_RULE_NONE };
            branch_meta.push(BranchMeta { flags, emit_rule });
        }
        let (nodes, all_ascii, needs_fb, max_call_depth) =
            (builder.nodes, builder.all_ascii_mode, builder.needs_non_ascii_fallback, builder.max_call_depth);
        subset_construct(&nodes, root, all_ascii, needs_fb, max_call_depth, branch_count as u16, branch_meta, &mut budget)
    })();
    match res { Ok(dfa) => Ok(Some(dfa)), Err(BuildAbort::FailClosed) => Ok(None), Err(BuildAbort::Fatal(e)) => Err(e) }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn compile_proto_dfa(
    rules: &[CompiledRule], name_to_id: &BTreeMap<String, RuleId>, candidates: &[RuleId],
    dfa_bytes_used: usize, compiler_rem_alloc: Option<usize>, step_budget: &mut usize, tick_stride: usize,
) -> Result<Option<LtmDfa>, RegexRuntimeError> {
    compile_dfa_site(rules, name_to_id, DfaSiteKind::Proto(candidates), dfa_bytes_used, compiler_rem_alloc, step_budget, tick_stride)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn compile_alt_dfa(
    rules: &[CompiledRule], name_to_id: &BTreeMap<String, RuleId>, owner_rid: RuleId, active_flags: RegexFlags,
    branches: &[RxNode], dfa_bytes_used: usize, compiler_rem_alloc: Option<usize>, step_budget: &mut usize, tick_stride: usize,
) -> Result<Option<LtmDfa>, RegexRuntimeError> {
    compile_dfa_site(rules, name_to_id, DfaSiteKind::Alt { owner_rid, active_flags, branches }, dfa_bytes_used, compiler_rem_alloc, step_budget, tick_stride)
}
