//! Declarative-prefix Longest-Token Matching (LTM) byte-transition DFA compiler
//! and zero-allocation runtime executor for Raku S05 `|` and `<*>` dispatch.
//!
//! Compiles eligible `ProtoDispatch` (`<*>`) and `AltLongest` (`|`) sites into
//! equivalence-class compressed, pre-multiplied byte-transition DFAs preserving
//! exact Raku S05 declarative prefix scoring, fixed-count literal quantifier
//! rules, barrier-compositional procedural cutoffs, per-branch frontier
//! fallbacks, exact Unicode UTF-8 / CRLF transitions, `<ws>` / non-tail
//! `<ident>` / `%` / `%%` lowering, and trailing zero-width anchor guards.
//!
//! Safety invariants: `#![forbid(unsafe_code)]`, `#![no_std]` + `alloc`, `Send + Sync`.
//! Every allocation and inner loop is pre-charged and step-metered; hard budget
//! or capacity overflows fail closed (`Ok(None)`) cleanly to the bytecode LTM prober.

use alloc::{collections::BTreeMap, rc::Rc, string::String, vec, vec::Vec};

use super::{
    exec::MAX_SUB_VM_DEPTH,
    ir::{
        builtin_ascii_mask, compute_charset_ascii_masks, compute_composite_ascii_masks, AsciiMask4,
        BUILTIN_ASCII_MASK,
    },
};
use crate::regex::{
    ast::{
        builtin_class_name,
        node_has_named_backref_budgeted as ast_node_has_named_backref_budgeted, Anchor,
        BuiltinClass, CharAtom, CharSet, CompositeCharClass, QuantMode, RegexFlags, RxNode,
    },
    compiled::{CompiledRule, FirstSet},
    types::{DfaFallbackReason, DfaRejectReason, RegexRuntimeError, RuleId, SliceContext},
};

pub const MAX_DFA_STATES: usize = 2_048;
pub const MAX_DFA_BYTES: usize = 512 * 1024;
pub const MAX_DFA_BRANCHES: usize = 256;
const MAX_NFA_STATES: usize = 4_096;
const MAX_QUANT_UNROLL: usize = 16;
const MAX_INLINE_DEPTH: u8 = 4;
const MAX_FIRST_DEPTH_DELTA: u8 = u8::MAX - MAX_INLINE_DEPTH - 2;
const MAX_LIT_FRONTIERS: usize = 4;
const MAX_SITE_WORK_STEPS: usize = 65_536;
const MAX_UNICODE_CLASS_RANGES: usize = 64;
const MAX_DFA_CACHE_BYTES: usize = 128 * 1024;
const MAX_CACHED_RULE_NODES: usize = 256;

const NFA_ID_MASK: u16 = 0x7FFF;
const NFA_FORBID_LF_BIT: u16 = 0x8000;

pub const DFA_DEAD: u16 = u16::MAX;
pub const DFA_FALLBACK: u16 = u16::MAX - 1;
pub const FAST_ACC_NONE: u16 = u16::MAX;
const FAST_ACC_CHECK_POOL: u16 = u16::MAX - 1;
const FAST_ACC_MULTI_BIT: u16 = 0x4000;
const FAST_ACC_BRANCH_MASK: u16 = 0x3FFF;

pub const GUARD_NONE: u16 = 0;
pub const GUARD_RIGHT_WORD_BOUNDARY: u16 = 1 << 0;
pub const GUARD_WORD_BOUNDARY: u16 = 1 << 1;
pub const GUARD_NON_WORD_BOUNDARY: u16 = 1 << 2;
pub const GUARD_END_OF_LINE: u16 = 1 << 3;
pub const GUARD_END_OF_STRING: u16 = 1 << 4;
pub const GUARD_LEFT_WORD_BOUNDARY: u16 = 1 << 5;
pub const GUARD_NOT_BEFORE_LF: u16 = 1 << 6;
pub const GUARD_NOT_WORD_INTERNAL: u16 = 1 << 7;
pub const GUARD_WORD_ASCII: u16 = 1 << 8;
const GUARD_WORD_MASK: u16 = GUARD_RIGHT_WORD_BOUNDARY
    | GUARD_WORD_BOUNDARY
    | GUARD_NON_WORD_BOUNDARY
    | GUARD_LEFT_WORD_BOUNDARY
    | GUARD_NOT_WORD_INTERNAL;
const GUARD_IDENT_SAFE_MASK: u16 = GUARD_RIGHT_WORD_BOUNDARY
    | GUARD_WORD_BOUNDARY
    | GUARD_END_OF_LINE
    | GUARD_END_OF_STRING;

#[inline]
const fn word_guard_with_mode(guard: u16, ascii: bool) -> u16 {
    if ascii && (guard & GUARD_WORD_MASK) != 0 {
        guard | GUARD_WORD_ASCII
    } else {
        guard
    }
}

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

/// Compact accept record stored in [`LtmDfa::accept_pool`] (6 bytes/record).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DfaAccept { pub branch_idx: u16, pub lit_prefix: u16, pub guard: u16 }
const _: () = assert!(core::mem::size_of::<DfaAccept>() <= 6);

/// Equivalence-class compressed, pre-multiplied byte-transition LTM-DFA.
/// Each state row has length `row_stride = num_classes + 1`: `transitions[row - 1]`
/// stores inline `fast_accept`, and `transitions[row + class]` holds the next
/// pre-multiplied row offset `next_state_id * row_stride + 1`, `DFA_FALLBACK`, or `DFA_DEAD`.
#[derive(Debug, Clone)]
pub struct LtmDfa {
    pub byte_classes: [u8; 256], pub num_classes: u16, pub row_stride_rcp: u16,
    pub transitions: Vec<u16>,
    pub state_accepts: Vec<(u32, u16)>, pub accept_pool: Vec<DfaAccept>, pub branch_meta: Vec<BranchMeta>,
    pub pure_single_byte_mask: u128, pub pure_single_byte_mask_cst: u128,
    pub num_branches: u16, pub all_ascii_mode: bool, pub has_unicode_icase: bool, pub max_call_depth: u8,
    pub uses_sub_vm: bool,
}

impl LtmDfa {
    #[inline(always)]
    pub const fn state_id_from_row(&self, row: usize) -> usize {
        (((row - 1) as u32 * self.row_stride_rcp as u32) >> 16) as usize
    }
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
pub(super) enum DfaExec {
    NoMatch { guard_rejected: bool },
    Single { branch: usize, decl_len: usize },
    Multi,
    FallbackToVm(DfaFallbackReason),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum DfaWinner {
    NoMatch,
    Winner { branch: usize, end: usize, unique: bool },
    FallbackToVm(DfaFallbackReason),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum DirectProtoExec {
    PureTerminal { cand_rid: RuleId, end: usize },
    SingleTail { cand_rid: RuleId },
    NoMatch,
    FallbackToVm,
}

/// Returns `true` when non-ASCII scalar `ch` is a guaranteed standalone NFC
/// starter with no canonical singleton decomposition and guaranteed UAX #29
/// grapheme break after ordinary bases (excluding combining marks, Extend,
/// ZWJ, SpacingMark, Prepend, Regional Indicators, Hangul, Indic Conjuncts,
/// Extended_Pictographic, and canonical singletons such as `K`, `;`, ```).
#[inline]
fn is_dfa_safe_non_ascii_char(ch: char) -> bool {
    use crate::unicode::{
        grapheme::is_guaranteed_grapheme_break,
        norm::{canon_decomp_1, canonical_combining_class, nfc_quick_check, NfcQuickCheck},
    };
    is_guaranteed_grapheme_break('a', ch)
        && canonical_combining_class(ch) == 0
        && nfc_quick_check(ch) == NfcQuickCheck::Yes
        && canon_decomp_1(ch).is_none()
}

#[inline]
fn word_neighbor_before(input: &str, cur: usize, prev_char: Option<char>, all_ascii: bool) -> Result<bool, ()> {
    let bytes = input.as_bytes();
    if cur > 0 {
        let b = bytes[cur - 1];
        if b < 0x80 {
            return Ok(b.is_ascii_alphanumeric() || b == b'_');
        }
        if all_ascii {
            return Ok(false);
        }
        let ch = input[..cur].chars().next_back().ok_or(())?;
        if !is_dfa_safe_non_ascii_char(ch) {
            return Err(());
        }
        let ch_start = cur - ch.len_utf8();
        if ch_start > 0 && bytes[ch_start - 1] >= 0x80 {
            let prev2 = input[..ch_start].chars().next_back().ok_or(())?;
            if !is_dfa_safe_non_ascii_char(prev2) {
                return Err(());
            }
        }
        Ok(ch.is_alphanumeric() || ch == '_')
    } else if let Some(ch) = prev_char {
        if all_ascii || ch.is_ascii() {
            Ok(ch.is_ascii_alphanumeric() || ch == '_')
        } else if is_dfa_safe_non_ascii_char(ch) {
            Ok(ch.is_alphanumeric() || ch == '_')
        } else {
            Err(())
        }
    } else {
        Ok(false)
    }
}

#[inline]
fn word_neighbor_after(input: &str, cur: usize, next_char: Option<char>, ascii_mode: bool) -> Result<bool, ()> {
    let bytes = input.as_bytes();
    if cur < bytes.len() {
        let b = bytes[cur];
        if b < 0x80 {
            return Ok(b.is_ascii_alphanumeric() || b == b'_');
        }
        if ascii_mode {
            return Ok(false);
        }
        let ch = input[cur..].chars().next().ok_or(())?;
        if !is_dfa_safe_non_ascii_char(ch) {
            return Err(());
        }
        Ok(ch.is_alphanumeric() || ch == '_')
    } else if let Some(ch) = next_char {
        if ascii_mode || ch.is_ascii() {
            Ok(ch.is_ascii_alphanumeric() || ch == '_')
        } else if is_dfa_safe_non_ascii_char(ch) {
            Ok(ch.is_alphanumeric() || ch == '_')
        } else {
            Err(())
        }
    } else {
        Ok(false)
    }
}

#[inline]
fn eval_dfa_guard(
    guard: u16, input: &str, match_end: usize, slice_ctx: SliceContext, cur: usize,
) -> Result<bool, ()> {
    let bytes = input.as_bytes();
    if (guard & GUARD_NOT_BEFORE_LF) != 0 && cur < match_end && bytes[cur] == b'\n' {
        return Ok(false);
    }
    if (guard & GUARD_END_OF_STRING) != 0 && !(cur == bytes.len() && slice_ctx.at_doc_end) {
        return Ok(false);
    }
    if (guard & GUARD_END_OF_LINE) != 0 {
        let eol = if cur == bytes.len() {
            slice_ctx.at_doc_end || matches!(slice_ctx.next_char, Some('\n' | '\r'))
        } else {
            bytes[cur] == b'\n'
                || (bytes[cur] == b'\r'
                    && (bytes.get(cur + 1) == Some(&b'\n')
                        || (cur + 1 == bytes.len() && slice_ctx.next_char == Some('\n'))))
        };
        if !eol { return Ok(false); }
    }
    if (guard & GUARD_WORD_MASK) != 0 {
        let word_ascii = (guard & GUARD_WORD_ASCII) != 0;
        let before = word_neighbor_before(input, cur, slice_ctx.prev_char, word_ascii)?;
        let after = word_neighbor_after(input, cur, slice_ctx.next_char, word_ascii)?;
        if ((guard & GUARD_RIGHT_WORD_BOUNDARY) != 0 && !(before && !after))
            || ((guard & GUARD_LEFT_WORD_BOUNDARY) != 0 && !(!before && after))
            || ((guard & GUARD_WORD_BOUNDARY) != 0 && before == after)
            || ((guard & GUARD_NON_WORD_BOUNDARY) != 0 && before != after)
            || ((guard & GUARD_NOT_WORD_INTERNAL) != 0 && before && after)
        {
            return Ok(false);
        }
    }
    Ok(true)
}

#[inline]
fn record_state_accepts(
    dfa: &LtmDfa,
    state: usize,
    pos: usize,
    cur: usize,
    inp: DfaInput<'_>,
    scratch: &mut DfaScratch,
    guard_rejected: &mut bool,
) -> Result<(), DfaFallbackReason> {
    let (acc_start, acc_len) = dfa.state_accepts[state];
    if acc_len == 0 { return Ok(()); }
    let (decl_len, start) = (cur - pos, acc_start as usize);
    for acc in &dfa.accept_pool[start..start + acc_len as usize] {
        if acc.guard != GUARD_NONE {
            match eval_dfa_guard(acc.guard, inp.input, inp.match_end, inp.slice_ctx, cur) {
                Ok(true) => {}
                Ok(false) => { *guard_rejected = true; continue; }
                Err(()) => return Err(DfaFallbackReason::WordGuardNonAscii),
            }
        }
        scratch.record(acc.branch_idx as usize, decl_len, acc.lit_prefix as usize);
    }
    Ok(())
}

#[cold]
#[inline(never)]
fn check_guarded_state_accepts(
    dfa: &LtmDfa, state: usize, cur: usize, inp: DfaInput<'_>,
) -> Result<(Option<u16>, bool), DfaFallbackReason> {
    let (acc_start, acc_len) = dfa.state_accepts[state];
    let (mut winner, mut multi) = (None, false);
    for acc in &dfa.accept_pool[acc_start as usize..acc_start as usize + acc_len as usize] {
        let passed = if acc.guard == GUARD_NONE {
            true
        } else {
            eval_dfa_guard(acc.guard, inp.input, inp.match_end, inp.slice_ctx, cur)
                .map_err(|()| DfaFallbackReason::WordGuardNonAscii)?
        };
        if passed {
            match winner {
                None => winner = Some(acc.branch_idx),
                Some(w) if w != acc.branch_idx => { multi = true; break; }
                Some(_) => {}
            }
        }
    }
    Ok((winner, multi))
}

/// Read-only input slice and depth bounds passed into LTM-DFA execution.
#[derive(Clone, Copy)]
pub(super) struct DfaInput<'a> {
    pub(super) input: &'a str,
    pub(super) match_end: usize,
    pub(super) slice_ctx: SliceContext,
    pub(super) rule_depth: usize,
    pub(super) max_depth: usize,
    pub(super) sub_vm_depth: usize,
}

#[inline]
fn can_run_dfa(dfa: &LtmDfa, inp: DfaInput<'_>) -> Result<(), DfaFallbackReason> {
    if inp.rule_depth.saturating_add(dfa.max_call_depth as usize) > inp.max_depth {
        return Err(DfaFallbackReason::RuleDepthLimit);
    }
    if dfa.uses_sub_vm && inp.sub_vm_depth >= MAX_SUB_VM_DEPTH {
        return Err(DfaFallbackReason::SubVmDepthLimit);
    }
    if !dfa.all_ascii_mode && inp.match_end != inp.input.len() {
        return Err(DfaFallbackReason::SliceNotAtEof);
    }
    Ok(())
}

#[inline]
fn next_scalar_requires_unicode_fallback(input: &str, after: usize, match_end: usize, has_uni_icase: bool) -> bool {
    if after >= match_end {
        return false;
    }
    let bytes = input.as_bytes();
    if bytes[after] < 0x80 {
        return false;
    }
    if has_uni_icase {
        return true;
    }
    match input[after..match_end].chars().next() {
        Some(ch) => !is_dfa_safe_non_ascii_char(ch),
        None => true,
    }
}

enum Utf8Step { Next { row: usize, next_cur: usize }, Dead { next_cur: usize }, Fallback(DfaFallbackReason) }

#[inline(always)]
fn step_utf8_scalar(
    input: &str, match_end: usize, cur: usize, row: usize,
    classes: &[u8; 256], transitions: &[u16], has_uni_icase: bool,
) -> Utf8Step {
    if has_uni_icase { return Utf8Step::Fallback(DfaFallbackReason::DfaFallbackTransition); }
    let Some(ch) = input[cur..match_end].chars().next() else {
        return Utf8Step::Fallback(DfaFallbackReason::CombiningMarkAfterDead);
    };
    if !is_dfa_safe_non_ascii_char(ch) {
        return Utf8Step::Fallback(DfaFallbackReason::CombiningMarkAfterDead);
    }
    let (bytes, next_cur) = (input.as_bytes(), cur + ch.len_utf8());
    let mut step_row = row;
    for &ub in &bytes[cur..next_cur] {
        let nr = transitions[step_row + classes[ub as usize] as usize];
        if nr == DFA_FALLBACK { return Utf8Step::Fallback(DfaFallbackReason::DfaFallbackTransition); }
        if nr == DFA_DEAD { return Utf8Step::Dead { next_cur }; }
        step_row = nr as usize;
    }
    Utf8Step::Next { row: step_row, next_cur }
}

/// Shared pre-multiplied byte scan kernel. Returns `Ok(None)` if scanning completed
/// normally, `Ok(Some(reason))` to fall back to the bytecode VM prober, or
/// `Err(StepBudgetExceeded)`.
#[inline(always)]
fn scan_dfa_bytes<F: FnMut(usize, usize, u16) -> Result<(), DfaFallbackReason>>(
    dfa: &LtmDfa, input: &str, match_end: usize, pos: usize, step_budget: &mut usize, mut on_state: F,
) -> Result<Option<DfaFallbackReason>, RegexRuntimeError> {
    if *step_budget == 0 { return Err(RegexRuntimeError::StepBudgetExceeded); }
    *step_budget -= 1;
    let (bytes, classes, transitions) = (input.as_bytes(), &dfa.byte_classes, dfa.transitions.as_slice());
    if let Err(reason) = on_state(1, pos, transitions[0]) { return Ok(Some(reason)); }

    let scan_limit = match_end.min(pos.saturating_add((*step_budget).saturating_mul(64).saturating_add(63)));
    let (mut row, mut cur) = (1usize, pos);

    if dfa.all_ascii_mode {
        for &b in &bytes[pos..scan_limit] {
            let next_row = transitions[row + classes[b as usize] as usize];
            if next_row >= DFA_FALLBACK {
                if next_row == DFA_FALLBACK { return Ok(Some(DfaFallbackReason::DfaFallbackTransition)); }
                break;
            }
            cur += 1;
            row = next_row as usize;
            if let Err(reason) = on_state(row, cur, transitions[row - 1]) { return Ok(Some(reason)); }
        }
        *step_budget = step_budget.saturating_sub((cur - pos) >> 6);
        if cur == scan_limit && scan_limit < match_end {
            let next_row = transitions[row + classes[bytes[cur] as usize] as usize];
            if next_row == DFA_FALLBACK { return Ok(Some(DfaFallbackReason::DfaFallbackTransition)); }
            if next_row != DFA_DEAD { *step_budget = 0; return Err(RegexRuntimeError::StepBudgetExceeded); }
        }
        return Ok(None);
    }

    let has_uni_icase = dfa.has_unicode_icase;
    while cur < scan_limit {
        let b = bytes[cur];
        if b < 0x80 {
            let next_row = transitions[row + classes[b as usize] as usize];
            if next_row >= DFA_FALLBACK {
                if next_row == DFA_FALLBACK { return Ok(Some(DfaFallbackReason::DfaFallbackTransition)); }
                if next_scalar_requires_unicode_fallback(input, cur + 1, match_end, has_uni_icase) {
                    return Ok(Some(DfaFallbackReason::CombiningMarkAfterDead));
                }
                break;
            }
            cur += 1;
            row = next_row as usize;
            if let Err(reason) = on_state(row, cur, transitions[row - 1]) { return Ok(Some(reason)); }
        } else {
            match step_utf8_scalar(input, match_end, cur, row, classes, transitions, has_uni_icase) {
                Utf8Step::Fallback(reason) => return Ok(Some(reason)),
                Utf8Step::Dead { next_cur } => {
                    if next_scalar_requires_unicode_fallback(input, next_cur, match_end, false) {
                        return Ok(Some(DfaFallbackReason::CombiningMarkAfterDead));
                    }
                    break;
                }
                Utf8Step::Next { row: next_row, next_cur } => {
                    if next_cur > scan_limit {
                        *step_budget = 0;
                        return Err(RegexRuntimeError::StepBudgetExceeded);
                    }
                    cur = next_cur;
                    row = next_row;
                    if let Err(reason) = on_state(row, cur, transitions[row - 1]) { return Ok(Some(reason)); }
                }
            }
        }
    }
    *step_budget = step_budget.saturating_sub((cur - pos) >> 6);
    if cur == scan_limit && scan_limit < match_end {
        let b = bytes[cur];
        if b < 0x80 {
            let next_row = transitions[row + classes[b as usize] as usize];
            if next_row == DFA_FALLBACK { return Ok(Some(DfaFallbackReason::DfaFallbackTransition)); }
            if next_row != DFA_DEAD { *step_budget = 0; return Err(RegexRuntimeError::StepBudgetExceeded); }
            if next_scalar_requires_unicode_fallback(input, cur + 1, match_end, has_uni_icase) {
                return Ok(Some(DfaFallbackReason::CombiningMarkAfterDead));
            }
        } else {
            match step_utf8_scalar(input, match_end, cur, row, classes, transitions, has_uni_icase) {
                Utf8Step::Fallback(reason) => return Ok(Some(reason)),
                Utf8Step::Next { .. } => { *step_budget = 0; return Err(RegexRuntimeError::StepBudgetExceeded); }
                Utf8Step::Dead { next_cur } => {
                    if next_scalar_requires_unicode_fallback(input, next_cur, match_end, false) {
                        return Ok(Some(DfaFallbackReason::CombiningMarkAfterDead));
                    }
                }
            }
        }
    }
    Ok(None)
}

/// Zero-scratch single-winner LTM-DFA hot loop for ratchet / direct-proto dispatch.
#[inline]
pub(super) fn run_ltm_dfa_winner(
    dfa: &LtmDfa, inp: DfaInput<'_>, pos: usize, step_budget: &mut usize,
) -> Result<DfaWinner, RegexRuntimeError> {
    if let Err(reason) = can_run_dfa(dfa, inp) { return Ok(DfaWinner::FallbackToVm(reason)); }
    let (mut best_branch, mut best_end, mut seen_multi) = (u16::MAX, pos, false);
    if let Some(reason) = scan_dfa_bytes(dfa, inp.input, inp.match_end, pos, step_budget, |row, cur, fa| {
        if fa < FAST_ACC_CHECK_POOL {
            let win_b = fa & FAST_ACC_BRANCH_MASK;
            seen_multi |= (fa >= FAST_ACC_MULTI_BIT) | (best_branch != u16::MAX && best_branch != win_b);
            (best_branch, best_end) = (win_b, cur);
        } else if fa == FAST_ACC_CHECK_POOL {
            if let (Some(win_b), state_multi) = check_guarded_state_accepts(
                dfa, dfa.state_id_from_row(row), cur, inp,
            )? {
                seen_multi |= state_multi | (best_branch != u16::MAX && best_branch != win_b);
                (best_branch, best_end) = (win_b, cur);
            }
        }
        Ok(())
    })? { return Ok(DfaWinner::FallbackToVm(reason)); }
    Ok(if best_branch == u16::MAX {
        DfaWinner::NoMatch
    } else {
        DfaWinner::Winner { branch: best_branch as usize, end: best_end, unique: !seen_multi }
    })
}

/// Multi-branch LTM-DFA scan recording all matching branches into `scratch`.
pub(super) fn run_ltm_dfa(
    dfa: &LtmDfa, inp: DfaInput<'_>, pos: usize, step_budget: &mut usize,
    alloc_used: &mut usize, alloc_budget: usize, scratch: &mut DfaScratch,
) -> Result<DfaExec, RegexRuntimeError> {
    if let Err(reason) = can_run_dfa(dfa, inp) { return Ok(DfaExec::FallbackToVm(reason)); }
    if !scratch.prepare(dfa.num_branches as usize, alloc_used, alloc_budget) {
        return Ok(DfaExec::FallbackToVm(DfaFallbackReason::DfaFallbackTransition));
    }
    let mut guard_rejected = false;
    if let Some(reason) = scan_dfa_bytes(dfa, inp.input, inp.match_end, pos, step_budget, |row, cur, fa| {
        if fa != FAST_ACC_NONE {
            record_state_accepts(
                dfa, dfa.state_id_from_row(row), pos, cur, inp, scratch, &mut guard_rejected,
            )?;
        }
        Ok(())
    })? { return Ok(DfaExec::FallbackToVm(reason)); }
    Ok(match scratch.touched.len() {
        0 => DfaExec::NoMatch { guard_rejected },
        1 => { let branch = scratch.touched[0] as usize; DfaExec::Single { branch, decl_len: scratch.best[branch].0 } }
        _ => DfaExec::Multi,
    })
}

// =============================================================================
// Compiler: Declarative Prefix NFA -> Equivalence-Class Compressed Byte DFA
// =============================================================================

enum BuildAbort { Rejected(DfaRejectReason), Fatal(RegexRuntimeError) }
type BuildRes<T> = Result<T, BuildAbort>;

#[derive(Clone, Copy, PartialEq, Eq, Default)]
struct ByteSet256([u64; 4]);

impl ByteSet256 {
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

const UNI_VSPACE_RANGES: &[(u32, u32)] = &[(0x0085, 0x0085), (0x2028, 0x2029)];
const UNI_HSPACE_RANGES: &[(u32, u32)] = &[
    (0x00A0, 0x00A0),
    (0x1680, 0x1680),
    (0x2000, 0x200A),
    (0x202F, 0x202F),
    (0x205F, 0x205F),
    (0x3000, 0x3000),
];
const UNI_SPACE_RANGES: &[(u32, u32)] = &[
    (0x0085, 0x0085),
    (0x00A0, 0x00A0),
    (0x1680, 0x1680),
    (0x2000, 0x200A),
    (0x2028, 0x2029),
    (0x202F, 0x202F),
    (0x205F, 0x205F),
    (0x3000, 0x3000),
];

#[derive(Clone, Copy, PartialEq, Eq)]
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
            LitState::StillLit(k) => u16::try_from(bytes)
                .ok()
                .and_then(|inc| k.checked_add(inc))
                .map(LitState::StillLit)
                .ok_or(BuildAbort::Rejected(DfaRejectReason::UnsupportedNode {
                    kind: "literal-prefix-u16-overflow",
                })),
            LitState::Frozen(k) => Ok(LitState::Frozen(k)),
        }
    }
    #[inline] fn compose(caller: Self, rel: Self) -> BuildRes<Self> {
        match caller {
            LitState::Frozen(base) => Ok(LitState::Frozen(base)),
            LitState::StillLit(base) => match rel {
                LitState::StillLit(d) => base.checked_add(d).map(LitState::StillLit).ok_or(
                    BuildAbort::Rejected(DfaRejectReason::UnsupportedNode {
                        kind: "literal-prefix-u16-overflow",
                    }),
                ),
                LitState::Frozen(d) => base.checked_add(d).map(LitState::Frozen).ok_or(
                    BuildAbort::Rejected(DfaRejectReason::UnsupportedNode {
                        kind: "literal-prefix-u16-overflow",
                    }),
                ),
            },
        }
    }
}

#[derive(Clone, Copy, Default)]
struct NfaNode {
    trans: Option<(ByteSet256, u16)>,
    eps1: Option<u16>,
    eps2: Option<u16>,
    accept: Option<DfaAccept>,
    forbid_lf: bool,
    fallback: bool,
}

#[derive(Clone)]
enum NonAsciiMatch {
    None,
    All,
    Ranges(Vec<(u32, u32)>),
    Fallback,
}

#[derive(Clone)]
struct SingleUnitSpec {
    ascii_mask: u128,
    matches_crlf: bool,
    standalone_cr_forbids_lf: bool,
    non_ascii: NonAsciiMatch,
    unit_mask: UnitMask,
    needs_unicode_icase: bool,
}

enum SepItemKind<'a> {
    Literal(&'a str),
    Single(SingleUnitSpec),
    Ident(SingleUnitSpec),
    SingleQuant { spec: SingleUnitSpec, min: usize, max: Option<usize> },
}

struct SepItemPlan<'a> {
    kind: SepItemKind<'a>,
    flags: RegexFlags,
    has_pos_cap: bool,
    has_named_cap: bool,
    has_greedy_var_quant: bool,
}

const ALL_NON_ASCII_RANGES: [(u32, u32); 2] = [(0x80, 0xD7FF), (0xE000, 0x10_FFFF)];
const IDENT_FIRST_ASCII: u128 = BUILTIN_ASCII_MASK[BuiltinClass::Alpha as usize] | (1u128 << b'_');

#[inline]
fn ident_first_spec(ascii: bool) -> SingleUnitSpec {
    SingleUnitSpec {
        ascii_mask: IDENT_FIRST_ASCII,
        matches_crlf: false,
        standalone_cr_forbids_lf: false,
        non_ascii: if ascii { NonAsciiMatch::None } else { NonAsciiMatch::Fallback },
        unit_mask: UnitMask { ascii: IDENT_FIRST_ASCII, non_ascii: !ascii },
        needs_unicode_icase: false,
    }
}

#[inline]
fn classify_non_ascii_ranges(ranges: Vec<(u32, u32)>) -> NonAsciiMatch {
    if ranges.is_empty() {
        NonAsciiMatch::None
    } else if ranges.as_slice() == ALL_NON_ASCII_RANGES {
        NonAsciiMatch::All
    } else if ranges.len() <= MAX_UNICODE_CLASS_RANGES {
        NonAsciiMatch::Ranges(ranges)
    } else {
        NonAsciiMatch::Fallback
    }
}

#[inline]
fn clone_ranges_billed(ranges: &[(u32, u32)], budget: &mut DfaSiteBudget<'_>) -> BuildRes<Vec<(u32, u32)>> {
    budget.charge(ranges.len().saturating_mul(core::mem::size_of::<(u32, u32)>()), false)?;
    Ok(ranges.to_vec())
}

#[inline]
fn push_range_billed(v: &mut Vec<(u32, u32)>, r: (u32, u32), budget: &mut DfaSiteBudget<'_>) -> BuildRes<()> {
    reserve_vec_billed(v, 1, usize::MAX, false, budget)?;
    v.push(r);
    Ok(())
}

/// Normalizes and merges sorted/unsorted codepoint ranges clamped to `0x80..=0x10FFFF`
/// while stripping UTF-16 surrogates (`0xD800..=0xDFFF`).
fn normalize_non_ascii_ranges(raw: &[(u32, u32)], budget: &mut DfaSiteBudget<'_>) -> BuildRes<Vec<(u32, u32)>> {
    let mut tmp: Vec<(u32, u32)> = Vec::new();
    reserve_vec_billed(&mut tmp, raw.len(), usize::MAX, false, budget)?;
    for (i, &(lo, hi)) in raw.iter().enumerate() {
        if (i & 63) == 63 { budget.step()?; }
        if lo > hi || hi < 0x80 { continue; }
        let (s, e) = (lo.max(0x80), hi.min(0x10_FFFF));
        if e < 0xD800 || s > 0xDFFF {
            push_range_billed(&mut tmp, (s, e), budget)?;
        } else {
            if s < 0xD800 { push_range_billed(&mut tmp, (s, 0xD7FF), budget)?; }
            if e > 0xDFFF { push_range_billed(&mut tmp, (0xE000, e), budget)?; }
        }
    }
    for _ in 0..(tmp.len() >> 6) { budget.step()?; }
    tmp.sort_unstable();
    let mut write = 0usize;
    for i in 0..tmp.len() {
        if (i & 63) == 63 { budget.step()?; }
        let (s, e) = tmp[i];
        if write > 0 && s <= tmp[write - 1].1.saturating_add(1) {
            if e > tmp[write - 1].1 { tmp[write - 1].1 = e; }
        } else {
            tmp[write] = (s, e);
            write += 1;
        }
    }
    tmp.truncate(write);
    Ok(tmp)
}

fn complement_non_ascii_ranges(sorted: &[(u32, u32)], budget: &mut DfaSiteBudget<'_>) -> BuildRes<Vec<(u32, u32)>> {
    let mut out = Vec::new();
    reserve_vec_billed(&mut out, sorted.len().saturating_add(2), usize::MAX, false, budget)?;
    let mut cur = 0x80u32;
    for (i, &(lo, hi)) in sorted.iter().enumerate() {
        if (i & 63) == 63 { budget.step()?; }
        if cur < lo {
            out.push((cur, lo - 1));
        }
        cur = hi.saturating_add(1);
    }
    if cur <= 0x10_FFFF {
        out.push((cur, 0x10_FFFF));
    }
    normalize_non_ascii_ranges(&out, budget)
}

fn union_non_ascii_ranges(a: &[(u32, u32)], b: &[(u32, u32)], budget: &mut DfaSiteBudget<'_>) -> BuildRes<Vec<(u32, u32)>> {
    let total = a.len().saturating_add(b.len());
    budget.charge(total.saturating_mul(core::mem::size_of::<(u32, u32)>()), false)?;
    let mut merged = Vec::with_capacity(total);
    merged.extend_from_slice(a);
    merged.extend_from_slice(b);
    normalize_non_ascii_ranges(&merged, budget)
}

fn subtract_non_ascii_ranges(base: &[(u32, u32)], sub: &[(u32, u32)], budget: &mut DfaSiteBudget<'_>) -> BuildRes<Vec<(u32, u32)>> {
    if base.is_empty() || sub.is_empty() {
        return clone_ranges_billed(base, budget);
    }
    let mut out = Vec::new();
    reserve_vec_billed(&mut out, base.len(), usize::MAX, false, budget)?;
    let (mut si, mut work) = (0usize, 0usize);
    for &(blo, bhi) in base {
        work += 1;
        if (work & 63) == 0 { budget.step()?; }
        let mut cur = blo;
        while si < sub.len() && sub[si].1 < cur {
            si += 1;
            work += 1;
            if (work & 63) == 0 { budget.step()?; }
        }
        let mut sj = si;
        while sj < sub.len() && sub[sj].0 <= bhi {
            work += 1;
            if (work & 63) == 0 { budget.step()?; }
            let (slo, shi) = sub[sj];
            if slo > cur { push_range_billed(&mut out, (cur, slo - 1), budget)?; }
            if shi >= bhi {
                cur = bhi.saturating_add(1);
                break;
            }
            cur = shi.saturating_add(1);
            sj += 1;
        }
        if cur <= bhi { push_range_billed(&mut out, (cur, bhi), budget)?; }
    }
    Ok(out)
}

/// Decomposes a single UTF-8 byte-length codepoint range `[a..=b]` (same length
/// `len` in `2..=4`) into rectangular byte boxes `([lo; 4], [hi; 4], len)`.
#[allow(clippy::too_many_arguments)]
fn split_utf8_box(
    a: &[u8],
    b: &[u8],
    prefix_lo: &mut [u8; 4],
    prefix_hi: &mut [u8; 4],
    depth: usize,
    total_len: u8,
    out: &mut Vec<([u8; 4], [u8; 4], u8)>,
    budget: &mut DfaSiteBudget<'_>,
) -> BuildRes<()> {
    debug_assert_eq!(a.len(), b.len());
    let push_box = |out: &mut Vec<([u8; 4], [u8; 4], u8)>, lo: [u8; 4], hi: [u8; 4], budget: &mut DfaSiteBudget<'_>| -> BuildRes<()> {
        if (out.len() & 63) == 63 { budget.step()?; }
        reserve_vec_billed(out, 1, MAX_NFA_STATES, false, budget)?;
        out.push((lo, hi, total_len));
        Ok(())
    };
    if a.len() == 1 {
        prefix_lo[depth] = a[0];
        prefix_hi[depth] = b[0];
        return push_box(out, *prefix_lo, *prefix_hi, budget);
    }
    if a[0] == b[0] {
        prefix_lo[depth] = a[0];
        prefix_hi[depth] = a[0];
        return split_utf8_box(&a[1..], &b[1..], prefix_lo, prefix_hi, depth + 1, total_len, out, budget);
    }
    let lo_is_min = a[1..].iter().all(|&x| x == 0x80);
    let hi_is_max = b[1..].iter().all(|&x| x == 0xBF);
    if lo_is_min && hi_is_max {
        prefix_lo[depth] = a[0];
        prefix_hi[depth] = b[0];
        for k in (depth + 1)..(total_len as usize) {
            prefix_lo[k] = 0x80;
            prefix_hi[k] = 0xBF;
        }
        return push_box(out, *prefix_lo, *prefix_hi, budget);
    }
    let mut mid_lo = a[0];
    let mut mid_hi = b[0];
    if !lo_is_min {
        let mut hi_tail = [0xBFu8; 4];
        hi_tail[0] = a[0];
        prefix_lo[depth] = a[0];
        prefix_hi[depth] = a[0];
        split_utf8_box(
            &a[1..],
            &hi_tail[1..a.len()],
            prefix_lo,
            prefix_hi,
            depth + 1,
            total_len,
            out,
            budget,
        )?;
        mid_lo = a[0] + 1;
    }
    if !hi_is_max {
        mid_hi = b[0] - 1;
    }
    if mid_lo <= mid_hi {
        prefix_lo[depth] = mid_lo;
        prefix_hi[depth] = mid_hi;
        for k in (depth + 1)..(total_len as usize) {
            prefix_lo[k] = 0x80;
            prefix_hi[k] = 0xBF;
        }
        push_box(out, *prefix_lo, *prefix_hi, budget)?;
    }
    if !hi_is_max {
        let mut lo_tail = [0x80u8; 4];
        lo_tail[0] = b[0];
        prefix_lo[depth] = b[0];
        prefix_hi[depth] = b[0];
        split_utf8_box(
            &lo_tail[1..b.len()],
            &b[1..],
            prefix_lo,
            prefix_hi,
            depth + 1,
            total_len,
            out,
            budget,
        )?;
    }
    Ok(())
}

fn codepoint_range_to_utf8_boxes(
    lo: u32, hi: u32, out: &mut Vec<([u8; 4], [u8; 4], u8)>, budget: &mut DfaSiteBudget<'_>,
) -> BuildRes<()> {
    const UTF8_SEGMENTS: [(u32, u32); 4] = [
        (0x0080, 0x07FF),
        (0x0800, 0xD7FF),
        (0xE000, 0xFFFF),
        (0x10000, 0x10_FFFF),
    ];
    for (seg_lo, seg_hi) in UTF8_SEGMENTS {
        let s = lo.max(seg_lo);
        let e = hi.min(seg_hi);
        if s > e { continue; }
        let (Some(cs), Some(ce)) = (char::from_u32(s), char::from_u32(e)) else { continue; };
        let mut abuf = [0u8; 4];
        let mut bbuf = [0u8; 4];
        let a = cs.encode_utf8(&mut abuf).as_bytes();
        let b = ce.encode_utf8(&mut bbuf).as_bytes();
        let mut plo = [0u8; 4];
        let mut phi = [0u8; 4];
        split_utf8_box(a, b, &mut plo, &mut phi, 0, a.len() as u8, out, budget)?;
    }
    Ok(())
}

fn non_ascii_for_builtin(
    cls: BuiltinClass, negated: bool, ascii: bool, budget: &mut DfaSiteBudget<'_>,
) -> BuildRes<NonAsciiMatch> {
    if ascii {
        return Ok(if negated { NonAsciiMatch::All } else { NonAsciiMatch::None });
    }
    let slice = match cls {
        BuiltinClass::XDigit => return Ok(if negated { NonAsciiMatch::All } else { NonAsciiMatch::None }),
        BuiltinClass::VSpace => UNI_VSPACE_RANGES,
        BuiltinClass::HSpace | BuiltinClass::Blank => UNI_HSPACE_RANGES,
        BuiltinClass::Space => UNI_SPACE_RANGES,
        _ => return Ok(NonAsciiMatch::Fallback),
    };
    Ok(NonAsciiMatch::Ranges(if negated {
        complement_non_ascii_ranges(slice, budget)?
    } else {
        clone_ranges_billed(slice, budget)?
    }))
}

fn non_ascii_for_charset(
    cs: &CharSet, flags: RegexFlags, budget: &mut DfaSiteBudget<'_>,
) -> BuildRes<NonAsciiMatch> {
    if flags.ignore_case {
        if flags.ascii && charset_is_ascii_only(cs, budget)? {
            return Ok(if cs.negated { NonAsciiMatch::All } else { NonAsciiMatch::None });
        }
        return Ok(NonAsciiMatch::Fallback);
    }
    let raw_cap = cs.chars.len().saturating_add(cs.ranges.len());
    budget.charge(raw_cap.saturating_mul(core::mem::size_of::<(u32, u32)>()), false)?;
    let mut raw: Vec<(u32, u32)> = Vec::with_capacity(raw_cap);
    for (i, &c) in cs.chars.iter().enumerate() {
        if (i & 63) == 63 { budget.step()?; }
        let ch = if flags.ascii { c } else { crate::unicode::norm::canon_decomp_1(c).unwrap_or(c) };
        if !ch.is_ascii() {
            let u = ch as u32;
            raw.push((u, u));
        }
    }
    for (i, &(lo, hi)) in cs.ranges.iter().enumerate() {
        if (i & 63) == 63 { budget.step()?; }
        let (l, h) = if flags.ascii {
            (lo, hi)
        } else {
            (
                crate::unicode::norm::canon_decomp_1(lo).unwrap_or(lo),
                crate::unicode::norm::canon_decomp_1(hi).unwrap_or(hi),
            )
        };
        if l <= h && !h.is_ascii() {
            raw.push(((l as u32).max(0x80), h as u32));
        }
    }
    let merged = normalize_non_ascii_ranges(&raw, budget)?;
    let final_ranges = if cs.negated {
        complement_non_ascii_ranges(&merged, budget)?
    } else {
        merged
    };
    Ok(classify_non_ascii_ranges(final_ranges))
}

fn non_ascii_for_composite(
    cc: &CompositeCharClass, flags: RegexFlags, budget: &mut DfaSiteBudget<'_>,
) -> BuildRes<NonAsciiMatch> {
    if flags.ignore_case {
        if flags.ascii && composite_is_ascii_only(cc, budget)? {
            let matches_na = cc.matches('\u{00E9}', true, true);
            return Ok(if matches_na { NonAsciiMatch::All } else { NonAsciiMatch::None });
        }
        return Ok(NonAsciiMatch::Fallback);
    }
    let mut acc: Vec<(u32, u32)> = Vec::new();
    for (i, (is_add, atom)) in cc.terms.iter().enumerate() {
        if (i & 63) == 63 { budget.step()?; }
        let term = match atom {
            CharAtom::Builtin(cls) => non_ascii_for_builtin(*cls, false, flags.ascii, budget)?,
            CharAtom::Set(cs) => non_ascii_for_charset(cs, flags, budget)?,
        };
        let owned;
        let term_slice: &[(u32, u32)] = match term {
            NonAsciiMatch::None => &[],
            NonAsciiMatch::All => &ALL_NON_ASCII_RANGES,
            NonAsciiMatch::Ranges(r) => { owned = r; &owned }
            NonAsciiMatch::Fallback => return Ok(NonAsciiMatch::Fallback),
        };
        acc = if *is_add {
            union_non_ascii_ranges(&acc, term_slice, budget)?
        } else {
            subtract_non_ascii_ranges(&acc, term_slice, budget)?
        };
        if acc.len() > MAX_UNICODE_CLASS_RANGES {
            return Ok(NonAsciiMatch::Fallback);
        }
    }
    if cc.negated {
        acc = complement_non_ascii_ranges(&acc, budget)?;
    }
    Ok(classify_non_ascii_ranges(acc))
}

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
    fn remaining_cap(&self) -> usize {
        self.site_cap.saturating_sub(self.scratch_bytes.saturating_add(self.retained_bytes))
    }

    #[inline]
    fn step(&mut self) -> BuildRes<()> {
        if self.site_ticks >= MAX_SITE_WORK_STEPS {
            return Err(BuildAbort::Rejected(DfaRejectReason::WorkStepLimit {
                limit: MAX_SITE_WORK_STEPS,
            }));
        }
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
        let needed = self.scratch_bytes.saturating_add(self.retained_bytes).saturating_add(bytes);
        if needed > self.site_cap {
            return Err(BuildAbort::Rejected(DfaRejectReason::DfaByteBudget {
                needed,
                limit: self.site_cap,
            }));
        }
        if retained { self.retained_bytes += bytes; } else { self.scratch_bytes += bytes; }
        Ok(())
    }
}

#[inline]
fn reserve_vec_billed<T>(v: &mut Vec<T>, additional: usize, cap_max: usize, retained: bool, budget: &mut DfaSiteBudget<'_>) -> BuildRes<()> {
    let needed = v.len().saturating_add(additional);
    if needed > cap_max {
        let reason = if cap_max == MAX_NFA_STATES {
            DfaRejectReason::NfaStateLimit { limit: MAX_NFA_STATES }
        } else {
            DfaRejectReason::DfaStateLimit { limit: MAX_DFA_STATES }
        };
        return Err(BuildAbort::Rejected(reason));
    }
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

impl BranchFlags {
    #[inline]
    fn merge_from(&mut self, other: BranchFlags) {
        self.has_tail |= other.has_tail;
        self.non_silent_subrules = self.non_silent_subrules.saturating_add(other.non_silent_subrules);
        self.has_pos_cap |= other.has_pos_cap;
        self.has_named_cap |= other.has_named_cap;
        self.has_cap_bounds |= other.has_cap_bounds;
        self.has_greedy_var_quant |= other.has_greedy_var_quant;
        self.has_non_ratchet_alt |= other.has_non_ratchet_alt;
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PrevWordClass { Unknown, Word, NonWord }

#[derive(Clone, Copy)]
struct StopInfo {
    mask: UnitMask,
    min_call_depth: u8,
    uses_sub_vm: bool,
    all_ascii: bool,
}

#[derive(Clone, Copy)]
struct FirstAnalysis {
    mask: UnitMask,
    nullable: bool,
    has_anchor: bool,
    barrier_at_zero: bool,
    max_depth_delta: u8,
    uses_sub_vm: bool,
    all_ascii: bool,
}

impl FirstAnalysis {
    #[inline]
    const fn pure(mask: UnitMask, nullable: bool, has_anchor: bool, all_ascii: bool) -> Self {
        FirstAnalysis {
            mask,
            nullable,
            has_anchor,
            barrier_at_zero: false,
            max_depth_delta: 0,
            uses_sub_vm: false,
            all_ascii,
        }
    }

    #[inline]
    const fn barrier(all_ascii: bool) -> Self {
        FirstAnalysis {
            mask: UnitMask::EMPTY,
            nullable: true,
            has_anchor: false,
            barrier_at_zero: true,
            max_depth_delta: 0,
            uses_sub_vm: false,
            all_ascii,
        }
    }
}

#[derive(Clone, Copy)]
struct LowerCtx {
    flags: RegexFlags, branch_idx: u16, at_tail: bool, in_seq: bool,
    forbid_ambiguous: bool, allow_barriers: bool, forbid_cut_alt: bool, forbid_cut_rule: bool,
    outer_stop_first: Option<StopInfo>, inline_depth: u8, prev_word: PrevWordClass,
}

#[derive(Clone, Copy)]
struct TailInfo {
    is_empty: bool, only_trailing_guards: bool, trailing_guards: u16, immediate_lazy: bool,
    trailing_cap_bounds: bool, first_mask: UnitMask, nullable: bool, has_anchor: bool,
    min_call_depth: u8, uses_sub_vm: bool, all_ascii: bool,
}

impl TailInfo {
    const EMPTY: Self = TailInfo { is_empty: true, only_trailing_guards: false, trailing_guards: GUARD_NONE, immediate_lazy: false, trailing_cap_bounds: false, first_mask: UnitMask::EMPTY, nullable: true, has_anchor: false, min_call_depth: 0, uses_sub_vm: false, all_ascii: true };
    const IMMEDIATE_LAZY: Self = TailInfo { is_empty: false, only_trailing_guards: false, trailing_guards: GUARD_NONE, immediate_lazy: true, trailing_cap_bounds: false, first_mask: UnitMask::EMPTY, nullable: true, has_anchor: false, min_call_depth: 0, uses_sub_vm: false, all_ascii: true };
    #[inline] const fn trailing_guard(guards: u16, trailing_cap_bounds: bool) -> Self { TailInfo { is_empty: false, only_trailing_guards: true, trailing_guards: guards, immediate_lazy: false, trailing_cap_bounds, first_mask: UnitMask::EMPTY, nullable: true, has_anchor: true, min_call_depth: 0, uses_sub_vm: false, all_ascii: true } }
    #[inline] const fn prepend(fi: FirstAnalysis, inline_depth: u8, next: Self) -> Option<Self> {
        if fi.barrier_at_zero || (fi.nullable && next.immediate_lazy) {
            return None;
        }
        let item_min_depth = if fi.max_depth_delta > 0 {
            match inline_depth.checked_add(fi.max_depth_delta) {
                Some(d) => d,
                None => return None,
            }
        } else {
            0
        };
        let min_call_depth = if fi.nullable {
            if item_min_depth > next.min_call_depth { item_min_depth } else { next.min_call_depth }
        } else {
            item_min_depth
        };
        let uses_sub_vm = if fi.nullable { fi.uses_sub_vm || next.uses_sub_vm } else { fi.uses_sub_vm };
        let all_ascii = if fi.nullable { fi.all_ascii && next.all_ascii } else { fi.all_ascii };
        Some(TailInfo {
            is_empty: false, only_trailing_guards: false, trailing_guards: GUARD_NONE, immediate_lazy: false,
            trailing_cap_bounds: next.trailing_cap_bounds,
            first_mask: if fi.nullable { fi.mask.union(next.first_mask) } else { fi.mask },
            nullable: fi.nullable && next.nullable,
            has_anchor: fi.has_anchor || next.has_anchor,
            min_call_depth,
            uses_sub_vm,
            all_ascii,
        })
    }
}

fn literal_is_dfa_safe_budgeted(s: &str, budget: &mut DfaSiteBudget<'_>) -> BuildRes<bool> {
    for (i, ch) in s.chars().enumerate() {
        if (i & 63) == 63 { budget.step()?; }
        if !ch.is_ascii() && !is_dfa_safe_non_ascii_char(ch) {
            return Ok(false);
        }
    }
    Ok(true)
}

fn charset_is_ascii_only(cs: &CharSet, budget: &mut DfaSiteBudget<'_>) -> BuildRes<bool> {
    for (i, c) in cs.chars.iter().enumerate() {
        if (i & 63) == 63 { budget.step()?; }
        if !c.is_ascii() { return Ok(false); }
    }
    for (i, &(lo, hi)) in cs.ranges.iter().enumerate() {
        if (i & 63) == 63 { budget.step()?; }
        if lo <= hi && !(lo.is_ascii() && hi.is_ascii()) { return Ok(false); }
    }
    Ok(true)
}

fn composite_is_ascii_only(cc: &CompositeCharClass, budget: &mut DfaSiteBudget<'_>) -> BuildRes<bool> {
    for (i, (_, atom)) in cc.terms.iter().enumerate() {
        if (i & 63) == 63 { budget.step()?; }
        if let CharAtom::Set(cs) = atom {
            if !charset_is_ascii_only(cs, budget)? { return Ok(false); }
        }
    }
    Ok(true)
}

#[inline]
fn trailing_anchor_guard(a: Anchor) -> Option<u16> {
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

#[inline]
fn node_has_named_backref_budgeted(
    node: &RxNode,
    budget: &mut DfaSiteBudget<'_>,
) -> BuildRes<bool> {
    ast_node_has_named_backref_budgeted(node, &mut || budget.step())
}

fn compute_overridden_builtin_mask(name_to_id: &BTreeMap<String, RuleId>) -> u32 {
    let mut mask = 0u32;
    for cls in BuiltinClass::ALL {
        if name_to_id.contains_key(builtin_class_name(cls)) {
            mask |= 1u32 << (cls as u32);
        }
    }
    mask
}

/// Reports whether `node` contains any rule invocation, proto dispatch,
/// overridden built-in / custom `<ws>` call, or nested lookaround that could
/// raise `MaxDepthExceeded` inside a lookaround body.
fn node_has_call_or_lookbehind_budgeted(
    node: &RxNode,
    overridden_builtin_mask: u32,
    budget: &mut DfaSiteBudget<'_>,
) -> BuildRes<bool> {
    budget.step()?;
    match node {
        RxNode::Subrule { .. }
        | RxNode::ProtoDispatch
        | RxNode::Lookbehind { .. }
        | RxNode::Lookahead { .. } => Ok(true),
        RxNode::Builtin(cls) => Ok((overridden_builtin_mask & (1u32 << (*cls as u32))) != 0),
        RxNode::SigSpace => Ok((overridden_builtin_mask & (1u32 << (BuiltinClass::Ws as u32))) != 0),
        RxNode::Seq(xs)
        | RxNode::AltOrdered(xs)
        | RxNode::AltLongest(xs)
        | RxNode::ConjOrdered { branches: xs, .. }
        | RxNode::ConjLongest { branches: xs, .. } => {
            for x in xs {
                if node_has_call_or_lookbehind_budgeted(x, overridden_builtin_mask, budget)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        RxNode::Goal { open, goal, inner, sigspace, .. } => Ok(
            (*sigspace && (overridden_builtin_mask & (1u32 << (BuiltinClass::Ws as u32))) != 0)
                || node_has_call_or_lookbehind_budgeted(open, overridden_builtin_mask, budget)?
                || node_has_call_or_lookbehind_budgeted(goal, overridden_builtin_mask, budget)?
                || node_has_call_or_lookbehind_budgeted(inner, overridden_builtin_mask, budget)?,
        ),
        RxNode::Quant { body, sep, .. } => Ok(
            node_has_call_or_lookbehind_budgeted(body, overridden_builtin_mask, budget)?
                || match sep.as_deref() {
                    Some(s) => node_has_call_or_lookbehind_budgeted(s, overridden_builtin_mask, budget)?,
                    None => false,
                },
        ),
        RxNode::PosCapture(_, inner)
        | RxNode::NamedCapture(_, inner)
        | RxNode::WithFlags { body: inner, .. } => {
            node_has_call_or_lookbehind_budgeted(inner, overridden_builtin_mask, budget)
        }
        _ => Ok(false),
    }
}

/// Reports whether a call-and-lookaround-free rule AST executes strictly in `:a`
/// (ASCII) mode across all inline `WithFlags` scopes.
fn node_all_ascii_budgeted(
    node: &RxNode,
    flags: RegexFlags,
    budget: &mut DfaSiteBudget<'_>,
) -> BuildRes<bool> {
    budget.step()?;
    match node {
        RxNode::WithFlags { flags: f2, body } => node_all_ascii_budgeted(body, *f2, budget),
        RxNode::PosCapture(_, inner)
        | RxNode::NamedCapture(_, inner)
        | RxNode::Lookahead { body: inner, .. }
        | RxNode::Lookbehind { body: inner, .. } => node_all_ascii_budgeted(inner, flags, budget),
        RxNode::Seq(xs)
        | RxNode::AltOrdered(xs)
        | RxNode::AltLongest(xs)
        | RxNode::ConjOrdered { branches: xs, .. }
        | RxNode::ConjLongest { branches: xs, .. } => {
            if xs.is_empty() {
                return Ok(flags.ascii);
            }
            for x in xs {
                if !node_all_ascii_budgeted(x, flags, budget)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        RxNode::Goal { open, goal, inner, sigspace, .. } => {
            if *sigspace && !flags.ascii {
                return Ok(false);
            }
            Ok(
                node_all_ascii_budgeted(open, flags, budget)?
                    && node_all_ascii_budgeted(goal, flags, budget)?
                    && node_all_ascii_budgeted(inner, flags, budget)?,
            )
        }
        RxNode::Quant { body, sep, .. } => Ok(
            node_all_ascii_budgeted(body, flags, budget)?
                && match sep.as_deref() {
                    Some(s) => node_all_ascii_budgeted(s, flags, budget)?,
                    None => true,
                },
        ),
        _ => Ok(flags.ascii),
    }
}

/// Checks if an `AltLongest` branch root (modulo transparent wrappers) is a single
/// non-silent zero-arg subrule call, returning its target `RuleId`.
fn single_root_subrule(
    mut node: &RxNode,
    name_to_id: &BTreeMap<String, RuleId>,
    budget: &mut DfaSiteBudget<'_>,
) -> BuildRes<Option<RuleId>> {
    loop {
        budget.step()?;
        match node {
            RxNode::PosCapture(_, inner) | RxNode::NamedCapture(_, inner) | RxNode::WithFlags { body: inner, .. } => node = inner,
            RxNode::AltLongest(bs) if bs.len() == 1 => node = &bs[0],
            RxNode::Seq(xs) => {
                let mut found: Option<&RxNode> = None;
                for x in xs {
                    budget.step()?;
                    match x {
                        RxNode::Empty => continue,
                        RxNode::Literal(s) if s.is_empty() => continue,
                        RxNode::CaptureStart | RxNode::CaptureEnd => return Ok(None),
                        other => { if found.is_some() { return Ok(None); } found = Some(other); }
                    }
                }
                let Some(next) = found else { return Ok(None); };
                node = next;
            }
            RxNode::Subrule { name, silent: false, zero_width: false, negated: false, args } if args.is_empty() => {
                return Ok(name_to_id.get(name.as_str()).copied());
            }
            RxNode::Builtin(cls) => {
                if *cls == BuiltinClass::Ws { return Ok(None); }
                return Ok(name_to_id.get(builtin_class_name(*cls)).copied());
            }
            _ => return Ok(None),
        }
    }
}

/// Reports whether `node` directly invokes any non-overridden built-in class
/// referenced by a `$<builtin>` named backreference in the enclosing rule.
fn node_has_captured_builtin(
    node: &RxNode,
    name_to_id: &BTreeMap<String, RuleId>,
    builtin_br_mask: u32,
    budget: &mut DfaSiteBudget<'_>,
) -> BuildRes<bool> {
    if builtin_br_mask == 0 {
        return Ok(false);
    }
    budget.step()?;
    match node {
        RxNode::Builtin(cls) => Ok(
            *cls != BuiltinClass::Ws
                && (builtin_br_mask & (1u32 << (*cls as u32))) != 0
                && !name_to_id.contains_key(builtin_class_name(*cls)),
        ),
        RxNode::Seq(xs)
        | RxNode::AltOrdered(xs)
        | RxNode::AltLongest(xs)
        | RxNode::ConjOrdered { branches: xs, .. }
        | RxNode::ConjLongest { branches: xs, .. } => {
            for x in xs {
                if node_has_captured_builtin(x, name_to_id, builtin_br_mask, budget)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        RxNode::Goal { open, goal, inner, .. } => Ok(
            node_has_captured_builtin(open, name_to_id, builtin_br_mask, budget)?
                || node_has_captured_builtin(goal, name_to_id, builtin_br_mask, budget)?
                || node_has_captured_builtin(inner, name_to_id, builtin_br_mask, budget)?,
        ),
        RxNode::Quant { body, sep, .. } => Ok(
            node_has_captured_builtin(body, name_to_id, builtin_br_mask, budget)?
                || match sep.as_deref() {
                    Some(s) => node_has_captured_builtin(s, name_to_id, builtin_br_mask, budget)?,
                    None => false,
                },
        ),
        RxNode::PosCapture(_, inner)
        | RxNode::NamedCapture(_, inner)
        | RxNode::WithFlags { body: inner, .. }
        | RxNode::Lookahead { body: inner, .. }
        | RxNode::Lookbehind { body: inner, .. } => {
            node_has_captured_builtin(inner, name_to_id, builtin_br_mask, budget)
        }
        _ => Ok(false),
    }
}

/// Static check verifying a custom `ws` rule body is purely declarative,
/// deterministic, and ratchet-atomic (matching `run_subrule_from_ltm` exactly).
fn is_deterministic_atomic_ws(
    node: &RxNode,
    flags: RegexFlags,
    name_to_id: &BTreeMap<String, RuleId>,
    depth: usize,
    budget: &mut DfaSiteBudget<'_>,
) -> BuildRes<bool> {
    budget.step()?;
    if depth > 8 { return Ok(false); }
    match node {
        RxNode::Empty
        | RxNode::Literal(_)
        | RxNode::AnyChar
        | RxNode::LogicalNewline
        | RxNode::NotNewline
        | RxNode::CharBuiltin(_)
        | RxNode::NegBuiltin(_)
        | RxNode::Class(_)
        | RxNode::CompositeClass(_) => Ok(true),
        RxNode::Builtin(cls) => Ok(
            cls.is_single_char() && !name_to_id.contains_key(builtin_class_name(*cls)),
        ),
        RxNode::PosCapture(_, inner) | RxNode::NamedCapture(_, inner) => {
            is_deterministic_atomic_ws(inner, flags, name_to_id, depth + 1, budget)
        }
        RxNode::WithFlags { flags: f2, body } => {
            is_deterministic_atomic_ws(body, *f2, name_to_id, depth + 1, budget)
        }
        RxNode::Seq(xs) => {
            for x in xs {
                if !is_deterministic_atomic_ws(x, flags, name_to_id, depth + 1, budget)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        RxNode::AltLongest(bs) => {
            if !flags.ratchet && bs.len() > 1 {
                return Ok(false);
            }
            for b in bs {
                if !is_deterministic_atomic_ws(b, flags, name_to_id, depth + 1, budget)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        RxNode::Quant { body, min, max, mode, sep: None, trailing_sep: false, .. } => {
            if *mode != QuantMode::Ratchet && *max != Some(*min) {
                return Ok(false);
            }
            is_deterministic_atomic_ws(body, flags, name_to_id, depth + 1, budget)
        }
        _ => Ok(false),
    }
}

/// Conservatively reports whether `node` can establish a backtracking choice
/// point that a subsequent `::` or `:::` cut barrier would prune.
fn node_has_backtrack_choice(
    node: &RxNode,
    flags: RegexFlags,
    depth: usize,
    budget: &mut DfaSiteBudget<'_>,
) -> BuildRes<bool> {
    budget.step()?;
    if depth > 64 { return Ok(true); }
    match node {
        RxNode::PosCapture(_, inner) | RxNode::NamedCapture(_, inner) => {
            node_has_backtrack_choice(inner, flags, depth + 1, budget)
        }
        RxNode::WithFlags { flags: f2, body } => {
            node_has_backtrack_choice(body, *f2, depth + 1, budget)
        }
        RxNode::Seq(xs) => {
            for x in xs {
                if node_has_backtrack_choice(x, flags, depth + 1, budget)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        RxNode::AltLongest(bs) => {
            if bs.len() > 1 && !flags.ratchet {
                return Ok(true);
            }
            for b in bs {
                if node_has_backtrack_choice(b, flags, depth + 1, budget)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        RxNode::AltOrdered(bs) => {
            if bs.len() > 1 {
                return Ok(true);
            }
            for b in bs {
                if node_has_backtrack_choice(b, flags, depth + 1, budget)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        RxNode::Quant { body, min, max, mode, sep, trailing_sep, .. } => {
            if *mode == QuantMode::Lazy
                || (*mode == QuantMode::Greedy && (*max != Some(*min) || *trailing_sep))
            {
                return Ok(true);
            }
            if *max == Some(0) {
                return Ok(false);
            }
            if node_has_backtrack_choice(body, flags, depth + 1, budget)? {
                return Ok(true);
            }
            match sep.as_deref() {
                Some(s) => node_has_backtrack_choice(s, flags, depth + 1, budget),
                None => Ok(false),
            }
        }
        _ => Ok(false),
    }
}

fn infer_prev_word_class(
    node: &RxNode,
    flags: RegexFlags,
    name_to_id: &BTreeMap<String, RuleId>,
    budget: &mut DfaSiteBudget<'_>,
) -> BuildRes<PrevWordClass> {
    budget.step()?;
    let word_mask = BUILTIN_ASCII_MASK[BuiltinClass::Word as usize];
    match node {
        RxNode::Literal(s) => Ok(match s.chars().next_back() {
            None => PrevWordClass::Unknown,
            Some(ch) if ch.is_ascii() => {
                if ((word_mask >> (ch as u8)) & 1) != 0 { PrevWordClass::Word } else { PrevWordClass::NonWord }
            }
            Some(ch) => {
                if flags.ascii {
                    PrevWordClass::NonWord
                } else if is_dfa_safe_non_ascii_char(ch) {
                    if ch.is_alphanumeric() || ch == '_' { PrevWordClass::Word } else { PrevWordClass::NonWord }
                } else {
                    PrevWordClass::Unknown
                }
            }
        }),
        RxNode::Builtin(BuiltinClass::Ident) if !name_to_id.contains_key("ident") => Ok(PrevWordClass::Word),
        RxNode::CharBuiltin(cls) | RxNode::Builtin(cls)
            if cls.is_single_char() && (matches!(node, RxNode::CharBuiltin(_)) || !name_to_id.contains_key(builtin_class_name(*cls))) =>
        {
            Ok(match cls {
                BuiltinClass::Alpha | BuiltinClass::Digit | BuiltinClass::Alnum | BuiltinClass::Word
                | BuiltinClass::Upper | BuiltinClass::Lower | BuiltinClass::XDigit => PrevWordClass::Word,
                BuiltinClass::Space | BuiltinClass::HSpace | BuiltinClass::VSpace | BuiltinClass::Blank
                | BuiltinClass::Cntrl => PrevWordClass::NonWord,
                _ => PrevWordClass::Unknown,
            })
        }
        RxNode::PosCapture(_, inner) | RxNode::NamedCapture(_, inner) => {
            infer_prev_word_class(inner, flags, name_to_id, budget)
        }
        RxNode::WithFlags { flags: f2, body } => {
            if f2.ascii == flags.ascii {
                infer_prev_word_class(body, *f2, name_to_id, budget)
            } else {
                Ok(PrevWordClass::Unknown)
            }
        }
        RxNode::Quant { body, min, sep, trailing_sep, .. } if *min >= 1 => {
            let b_cls = infer_prev_word_class(body, flags, name_to_id, budget)?;
            if !*trailing_sep {
                Ok(b_cls)
            } else if let Some(s) = sep.as_deref() {
                let s_cls = infer_prev_word_class(s, flags, name_to_id, budget)?;
                Ok(if b_cls == s_cls { b_cls } else { PrevWordClass::Unknown })
            } else {
                Ok(PrevWordClass::Unknown)
            }
        }
        RxNode::Seq(xs) => {
            for x in xs.iter().rev() {
                budget.step()?;
                if matches!(x, RxNode::Empty | RxNode::CaptureStart | RxNode::CaptureEnd) {
                    continue;
                }
                if let RxNode::Literal(s) = x {
                    if s.is_empty() { continue; }
                }
                return infer_prev_word_class(x, flags, name_to_id, budget);
            }
            Ok(PrevWordClass::Unknown)
        }
        _ => Ok(PrevWordClass::Unknown),
    }
}

/// Reusable bounded cache of per-rule first-set analyses and relocatable NFA
/// fragments shared across all LTM-DFA sites within one `CompiledGrammar::compile`.
struct CachedRuleNfa {
    nodes: Vec<NfaNode>,
    exits: Vec<(u16, LitState)>,
    bflags_delta: BranchFlags,
    sub_all_ascii: bool,
    sub_has_unicode_icase: bool,
    sub_max_depth_delta: u8,
    sub_uses_sub_vm: bool,
}

impl CachedRuleNfa {
    fn heap_bytes(&self) -> usize {
        use core::mem::size_of;
        size_of::<CachedRuleNfa>()
            .saturating_add(self.nodes.capacity().saturating_mul(size_of::<NfaNode>()))
            .saturating_add(self.exits.capacity().saturating_mul(size_of::<(u16, LitState)>()))
            .saturating_add(64)
    }
}

pub(super) struct DfaCompileCache {
    first_info: Vec<Option<Option<FirstAnalysis>>>,
    rule_nfas: BTreeMap<(RuleId, bool, bool), Option<CachedRuleNfa>>,
    ws_is_deterministic_atomic: Option<bool>,
    overridden_builtin_mask: u32,
    bytes_used: usize,
    bytes_cap: usize,
}

impl DfaCompileCache {
    pub(super) fn new(
        rule_count: usize,
        name_to_id: &BTreeMap<String, RuleId>,
        compiler_rem_alloc: Option<usize>,
    ) -> Self {
        let cap = compiler_rem_alloc
            .map_or(MAX_DFA_CACHE_BYTES, |rem| (rem / 4).min(MAX_DFA_CACHE_BYTES));
        let first_bytes = rule_count.saturating_mul(core::mem::size_of::<Option<Option<FirstAnalysis>>>());
        let (first_info, bytes_used) = if first_bytes <= cap {
            (vec![None; rule_count], first_bytes)
        } else {
            (Vec::new(), 0)
        };
        let overridden_builtin_mask = compute_overridden_builtin_mask(name_to_id);
        DfaCompileCache {
            first_info,
            rule_nfas: BTreeMap::new(),
            ws_is_deterministic_atomic: None,
            overridden_builtin_mask,
            bytes_used,
            bytes_cap: cap,
        }
    }

    #[inline]
    pub(super) fn bytes_used(&self) -> usize {
        self.bytes_used
    }

    #[inline]
    fn get_first_info(&self, rid: RuleId) -> Option<Option<FirstAnalysis>> {
        self.first_info.get(rid.0 as usize).copied().flatten()
    }

    #[inline]
    fn set_first_info(&mut self, rid: RuleId, val: Option<FirstAnalysis>) {
        if let Some(slot) = self.first_info.get_mut(rid.0 as usize) {
            *slot = Some(val);
        }
    }

    fn try_insert_nfa(&mut self, key: (RuleId, bool, bool), val: Option<CachedRuleNfa>, max_extra: usize) -> usize {
        let cost = val.as_ref().map_or(64, CachedRuleNfa::heap_bytes);
        if cost > max_extra || self.bytes_used.saturating_add(cost) > self.bytes_cap {
            return 0;
        }
        self.bytes_used = self.bytes_used.saturating_add(cost);
        self.rule_nfas.insert(key, val);
        cost
    }
}

struct NfaBuilder<'a, 'b, 'c, 'd> {
    rules: &'a [CompiledRule], name_to_id: &'a BTreeMap<String, RuleId>,
    nodes: Vec<NfaNode>, visiting: Vec<RuleId>,
    all_ascii_mode: bool, has_unicode_icase: bool, max_call_depth: u8, uses_sub_vm: bool,
    overridden_builtin_mask: u32,
    ws_is_deterministic_atomic: Option<bool>,
    first_fallback_reason: Option<DfaRejectReason>,
    budget: &'b mut DfaSiteBudget<'c>,
    cache: Option<&'d mut DfaCompileCache>,
}

impl<'a, 'b, 'c, 'd> NfaBuilder<'a, 'b, 'c, 'd> {
    fn new(
        rules: &'a [CompiledRule],
        name_to_id: &'a BTreeMap<String, RuleId>,
        budget: &'b mut DfaSiteBudget<'c>,
        cache: Option<&'d mut DfaCompileCache>,
        base_call_depth: u8,
        overridden_builtin_mask: u32,
    ) -> Self {
        let ws_is_deterministic_atomic = cache.as_deref().and_then(|c| c.ws_is_deterministic_atomic);
        NfaBuilder {
            rules, name_to_id, nodes: Vec::new(), visiting: Vec::new(),
            all_ascii_mode: true, has_unicode_icase: false, max_call_depth: base_call_depth,
            uses_sub_vm: false, overridden_builtin_mask,
            ws_is_deterministic_atomic, first_fallback_reason: None, budget, cache,
        }
    }

    #[inline]
    fn note_fallback_reason(&mut self, reason: DfaRejectReason) {
        if self.first_fallback_reason.is_none() {
            self.first_fallback_reason = Some(reason);
        }
    }

    #[inline]
    fn rule_is_call_and_lookaround_free(&self, rule: &CompiledRule) -> bool {
        !rule.program.has_subrules
            && !rule.program.has_proto_dispatch
            && !rule.program.has_lookbehind
            && !rule.program.has_lookahead
            && (rule.program.builtin_call_mask & self.overridden_builtin_mask) == 0
    }

    #[inline]
    fn note_first_analysis(&mut self, info: FirstAnalysis, inline_depth: u8) -> BuildRes<()> {
        if info.max_depth_delta > 0 {
            let depth = inline_depth
                .checked_add(info.max_depth_delta)
                .ok_or(BuildAbort::Rejected(DfaRejectReason::InlineDepthOrCycle))?;
            self.max_call_depth = self.max_call_depth.max(depth);
        }
        self.uses_sub_vm |= info.uses_sub_vm;
        self.all_ascii_mode &= info.all_ascii;
        Ok(())
    }

    fn alloc_node(&mut self) -> BuildRes<u16> {
        self.budget.step()?;
        if self.nodes.len() >= MAX_NFA_STATES {
            return Err(BuildAbort::Rejected(DfaRejectReason::NfaStateLimit {
                limit: MAX_NFA_STATES,
            }));
        }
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

    fn emit_accept_frontier(&mut self, frontier: Vec<(u16, LitState)>, branch_idx: u16, guard: u16) -> BuildRes<()> {
        for (node_id, ls) in frontier {
            self.emit_accept(node_id, DfaAccept { branch_idx, lit_prefix: ls.lit_prefix(), guard })?;
        }
        Ok(())
    }

    fn emit_fallback_frontier(&mut self, frontier: Vec<(u16, LitState)>, bflags: &mut BranchFlags) -> BuildRes<Vec<(u16, LitState)>> {
        bflags.has_tail = true;
        if frontier.is_empty() { return Ok(Vec::new()); }
        let fb = self.alloc_node()?;
        self.nodes[fb as usize].fallback = true;
        for (nid, _) in frontier {
            self.link_eps(nid, fb)?;
        }
        Ok(Vec::new())
    }

    fn emit_guarded_fallback_frontier(
        &mut self,
        frontier: Vec<(u16, LitState)>,
        fs: FirstSet,
        flags: RegexFlags,
        bflags: &mut BranchFlags,
    ) -> BuildRes<Vec<(u16, LitState)>> {
        bflags.has_tail = true;
        if frontier.is_empty() { return Ok(Vec::new()); }
        if fs.nullable {
            return self.emit_fallback_frontier(frontier, bflags);
        }
        let mut mask = ByteSet256::from_ascii_mask(fs.ascii_mask);
        if fs.matches_non_ascii {
            mask = mask.union(NON_ASCII_BYTES);
            if !flags.ascii {
                mask = mask.union(ByteSet256::single(b'\r'));
            }
        }
        if mask.is_empty() {
            return Ok(Vec::new());
        }
        let fb = self.alloc_node()?;
        self.nodes[fb as usize].fallback = true;
        for (nid, _) in frontier {
            let edge = self.alloc_node()?;
            self.nodes[edge as usize].trans = Some((mask, fb));
            self.link_eps(nid, edge)?;
        }
        Ok(Vec::new())
    }

    fn emit_tail_guarded_fallback(
        &mut self,
        frontier: Vec<(u16, LitState)>,
        tail_info: Option<TailInfo>,
        flags: RegexFlags,
        bflags: &mut BranchFlags,
    ) -> BuildRes<Vec<(u16, LitState)>> {
        if let Some(ti) = tail_info {
            if !ti.is_empty && !ti.only_trailing_guards && !ti.immediate_lazy && !ti.nullable {
                self.max_call_depth = self.max_call_depth.max(ti.min_call_depth);
                self.uses_sub_vm |= ti.uses_sub_vm;
                self.all_ascii_mode &= ti.all_ascii;
                let fs = FirstSet {
                    ascii_mask: ti.first_mask.ascii,
                    matches_non_ascii: ti.first_mask.non_ascii,
                    nullable: false,
                };
                let eff_flags = RegexFlags { ascii: flags.ascii && ti.all_ascii, ..flags };
                return self.emit_guarded_fallback_frontier(frontier, fs, eff_flags, bflags);
            }
        }
        self.emit_fallback_frontier(frontier, bflags)
    }

    fn branches_are_disjoint(&mut self, branches: &[RxNode], flags: RegexFlags) -> BuildRes<bool> {
        let mut seen_mask = UnitMask::EMPTY;
        for br in branches {
            let Some(info) = self.conservative_first_info(br, flags, 0)? else {
                return Ok(false);
            };
            if info.nullable || info.barrier_at_zero || !seen_mask.disjoint(info.mask) {
                return Ok(false);
            }
            seen_mask = seen_mask.union(info.mask);
        }
        Ok(true)
    }

    fn emit_utf8_all_non_ascii(&mut self, entry: u16, exit: u16) -> BuildRes<()> {
        let mut cont = exit;
        for lead in [UTF8_LEAD2, UTF8_LEAD3, UTF8_LEAD4] {
            let (c, l) = (self.alloc_node()?, self.alloc_node()?);
            self.nodes[c as usize].trans = Some((UTF8_CONT, cont));
            self.nodes[l as usize].trans = Some((lead, c));
            self.link_eps(entry, l)?;
            cont = c;
        }
        Ok(())
    }

    fn emit_utf8_ranges(&mut self, entry: u16, exit: u16, ranges: &[(u32, u32)]) -> BuildRes<()> {
        let mut boxes: Vec<([u8; 4], [u8; 4], u8)> = Vec::new();
        for (i, &(lo, hi)) in ranges.iter().enumerate() {
            if (i & 63) == 63 { self.budget.step()?; }
            codepoint_range_to_utf8_boxes(lo, hi, &mut boxes, self.budget)?;
        }
        if boxes.is_empty() { return Ok(()); }
        // Share full continuation tails `[0x80..=0xBF]` to keep NFA node count compact.
        let mut tails = [None::<u16>; 3];
        for (lo, hi, len_u8) in boxes {
            let len = len_u8 as usize;
            let mut full_cont_suffix = 0usize;
            for k in (1..len).rev() {
                if lo[k] == 0x80 && hi[k] == 0xBF {
                    full_cont_suffix += 1;
                } else {
                    break;
                }
            }
            let mut target = exit;
            for slot in &mut tails[..full_cont_suffix] {
                target = match *slot {
                    Some(n) => n,
                    None => {
                        let n = self.alloc_node()?;
                        self.nodes[n as usize].trans = Some((UTF8_CONT, target));
                        *slot = Some(n);
                        n
                    }
                };
            }
            let prefix_len = len - full_cont_suffix;
            for k in (0..prefix_len).rev() {
                let n = self.alloc_node()?;
                self.nodes[n as usize].trans = Some((ByteSet256::range(lo[k], hi[k]), target));
                target = n;
            }
            self.link_eps(entry, target)?;
        }
        Ok(())
    }

    fn emit_single_unit(&mut self, entry: u16, exit: u16, spec: &SingleUnitSpec) -> BuildRes<()> {
        self.has_unicode_icase |= spec.needs_unicode_icase;
        let ascii_no_cr = if spec.standalone_cr_forbids_lf {
            spec.ascii_mask & !(1u128 << b'\r')
        } else {
            spec.ascii_mask
        };
        let bs = ByteSet256::from_ascii_mask(ascii_no_cr);
        if !bs.is_empty() {
            let n = self.alloc_node()?;
            self.nodes[n as usize].trans = Some((bs, exit));
            self.link_eps(entry, n)?;
        }
        if spec.standalone_cr_forbids_lf && ((spec.ascii_mask >> b'\r') & 1) != 0 {
            let mid = self.alloc_node()?;
            self.nodes[mid as usize].forbid_lf = true;
            self.link_eps(mid, exit)?;
            let edge = self.alloc_node()?;
            self.nodes[edge as usize].trans = Some((ByteSet256::single(b'\r'), mid));
            self.link_eps(entry, edge)?;
        }
        if spec.matches_crlf {
            let lf = self.alloc_node()?;
            self.nodes[lf as usize].trans = Some((ByteSet256::single(b'\n'), exit));
            let cr = self.alloc_node()?;
            self.nodes[cr as usize].trans = Some((ByteSet256::single(b'\r'), lf));
            self.link_eps(entry, cr)?;
        }
        match &spec.non_ascii {
            NonAsciiMatch::None => {}
            NonAsciiMatch::All => self.emit_utf8_all_non_ascii(entry, exit)?,
            NonAsciiMatch::Ranges(ranges) => self.emit_utf8_ranges(entry, exit, ranges)?,
            NonAsciiMatch::Fallback => {
                let fb = self.alloc_node()?;
                self.nodes[fb as usize].fallback = true;
                let edge = self.alloc_node()?;
                self.nodes[edge as usize].trans = Some((NON_ASCII_BYTES, fb));
                self.link_eps(entry, edge)?;
            }
        }
        Ok(())
    }

    fn emit_single_unit_frontier(&mut self, frontier: Vec<(u16, LitState)>, spec: &SingleUnitSpec) -> BuildRes<Vec<(u16, LitState)>> {
        let mut out = Vec::with_capacity(frontier.len());
        for (start_node, ls) in frontier {
            let exit = self.alloc_node()?;
            self.emit_single_unit(start_node, exit, spec)?;
            out.push((exit, ls.freeze()));
        }
        self.compact_frontier(out)
    }

    fn unroll_single_unit(&mut self, mut cur: u16, count: usize, spec: &SingleUnitSpec) -> BuildRes<u16> {
        for _ in 0..count {
            let nxt = self.alloc_node()?;
            self.emit_single_unit(cur, nxt, spec)?;
            cur = nxt;
        }
        Ok(cur)
    }

    fn single_unit_for_builtin(&mut self, cls: BuiltinClass, negated: bool, flags: RegexFlags) -> BuildRes<SingleUnitSpec> {
        let raw_mask = builtin_ascii_mask(cls, flags.ignore_case);
        let ascii_mask = if negated { !raw_mask } else { raw_mask };
        let non_ascii = non_ascii_for_builtin(cls, negated, flags.ascii, self.budget)?;
        let matches_crlf = !flags.ascii && ((ascii_mask >> b'\r') & 1) != 0;
        let um_na = !matches!(non_ascii, NonAsciiMatch::None);
        Ok(SingleUnitSpec {
            ascii_mask,
            matches_crlf,
            standalone_cr_forbids_lf: !flags.ascii,
            non_ascii,
            unit_mask: UnitMask { ascii: ascii_mask, non_ascii: um_na },
            needs_unicode_icase: !flags.ascii && flags.ignore_case && !matches!(cls, BuiltinClass::Space | BuiltinClass::HSpace | BuiltinClass::VSpace | BuiltinClass::Blank | BuiltinClass::Digit | BuiltinClass::XDigit),
        })
    }

    fn union_single_unit_specs(
        a: SingleUnitSpec,
        b: SingleUnitSpec,
        budget: &mut DfaSiteBudget<'_>,
    ) -> BuildRes<Option<SingleUnitSpec>> {
        if a.standalone_cr_forbids_lf != b.standalone_cr_forbids_lf
            || a.matches_crlf != b.matches_crlf
        {
            return Ok(None);
        }
        let non_ascii = match (a.non_ascii, b.non_ascii) {
            (NonAsciiMatch::Fallback, _) | (_, NonAsciiMatch::Fallback) => NonAsciiMatch::Fallback,
            (NonAsciiMatch::All, _) | (_, NonAsciiMatch::All) => NonAsciiMatch::All,
            (NonAsciiMatch::None, other) | (other, NonAsciiMatch::None) => other,
            (NonAsciiMatch::Ranges(ra), NonAsciiMatch::Ranges(rb)) => {
                classify_non_ascii_ranges(union_non_ascii_ranges(&ra, &rb, budget)?)
            }
        };
        Ok(Some(SingleUnitSpec {
            ascii_mask: a.ascii_mask | b.ascii_mask,
            matches_crlf: a.matches_crlf,
            standalone_cr_forbids_lf: a.standalone_cr_forbids_lf,
            non_ascii,
            unit_mask: a.unit_mask.union(b.unit_mask),
            needs_unicode_icase: a.needs_unicode_icase || b.needs_unicode_icase,
        }))
    }

    /// Classifies a quantifier body as a single atomic unit, including capture-free
    /// `AltLongest` unions of single units (such as `[ <alnum> | '_' ]*`).
    fn classify_quant_unit(&mut self, node: &RxNode, flags: RegexFlags, bflags: &mut BranchFlags) -> BuildRes<Option<SingleUnitSpec>> {
        if let Some(spec) = self.classify_single_unit(node, flags)? {
            return Ok(Some(spec));
        }
        if let RxNode::AltLongest(bs) = node {
            if bs.is_empty() {
                return Ok(None);
            }
            let mut acc: Option<SingleUnitSpec> = None;
            for br in bs {
                self.budget.step()?;
                let Some(spec) = self.classify_single_unit(br, flags)? else { return Ok(None); };
                acc = Some(match acc {
                    None => spec,
                    Some(prev) => {
                        let Some(merged) = Self::union_single_unit_specs(prev, spec, self.budget)? else {
                            return Ok(None);
                        };
                        merged
                    }
                });
            }
            if bs.len() > 1 && !flags.ratchet {
                bflags.has_non_ratchet_alt = true;
            }
            return Ok(acc);
        }
        Ok(None)
    }

    /// Pure single-unit classification supporting ASCII, Unicode UTF-8 ranges,
    /// and exact `\r\n` vs standalone `\r` semantics.
    fn classify_single_unit(&mut self, node: &RxNode, flags: RegexFlags) -> BuildRes<Option<SingleUnitSpec>> {
        let res = match node {
            RxNode::Literal(s) if s.len() <= 4 && s.chars().count() == 1 => {
                let Some(ch) = s.chars().next() else { return Ok(None); };
                if ch.is_ascii() {
                    let b = ch as u8;
                    let mask = if flags.ignore_case {
                        (1u128 << b.to_ascii_lowercase()) | (1u128 << b.to_ascii_uppercase())
                    } else {
                        1u128 << b
                    };
                    let needs_uni_ic = !flags.ascii && flags.ignore_case;
                    let uni_non_ascii = !flags.ascii
                        && (flags.ignore_case || matches!(b, b';' | b'K' | b'`'));
                    Some(SingleUnitSpec {
                        ascii_mask: mask,
                        matches_crlf: false,
                        standalone_cr_forbids_lf: !flags.ascii,
                        non_ascii: NonAsciiMatch::None,
                        unit_mask: UnitMask { ascii: mask, non_ascii: uni_non_ascii },
                        needs_unicode_icase: needs_uni_ic,
                    })
                } else if flags.ascii || (!flags.ignore_case && is_dfa_safe_non_ascii_char(ch)) {
                    let u = ch as u32;
                    self.budget.charge(core::mem::size_of::<(u32, u32)>(), false)?;
                    Some(SingleUnitSpec {
                        ascii_mask: 0,
                        matches_crlf: false,
                        standalone_cr_forbids_lf: false,
                        non_ascii: NonAsciiMatch::Ranges(vec![(u, u)]),
                        unit_mask: UnitMask { ascii: 0, non_ascii: true },
                        needs_unicode_icase: false,
                    })
                } else {
                    None
                }
            }
            RxNode::Literal(s) if s == "\r\n" && !flags.ascii => Some(SingleUnitSpec {
                ascii_mask: 0,
                matches_crlf: true,
                standalone_cr_forbids_lf: true,
                non_ascii: NonAsciiMatch::None,
                unit_mask: UnitMask { ascii: 1u128 << b'\r', non_ascii: false },
                needs_unicode_icase: false,
            }),
            RxNode::AnyChar => Some(SingleUnitSpec {
                ascii_mask: u128::MAX,
                matches_crlf: !flags.ascii,
                standalone_cr_forbids_lf: !flags.ascii,
                non_ascii: NonAsciiMatch::All,
                unit_mask: UnitMask::ALL,
                needs_unicode_icase: false,
            }),
            RxNode::NotNewline => {
                let mask = !BUILTIN_ASCII_MASK[BuiltinClass::VSpace as usize];
                let non_ascii = if flags.ascii {
                    NonAsciiMatch::All
                } else {
                    NonAsciiMatch::Ranges(complement_non_ascii_ranges(UNI_VSPACE_RANGES, self.budget)?)
                };
                Some(SingleUnitSpec {
                    ascii_mask: mask,
                    matches_crlf: false,
                    standalone_cr_forbids_lf: false,
                    non_ascii,
                    unit_mask: UnitMask { ascii: mask, non_ascii: true },
                    needs_unicode_icase: false,
                })
            }
            RxNode::LogicalNewline => {
                let mask = BUILTIN_ASCII_MASK[BuiltinClass::VSpace as usize];
                let non_ascii = if flags.ascii {
                    NonAsciiMatch::None
                } else {
                    NonAsciiMatch::Ranges(clone_ranges_billed(UNI_VSPACE_RANGES, self.budget)?)
                };
                Some(SingleUnitSpec {
                    ascii_mask: mask,
                    matches_crlf: true,
                    standalone_cr_forbids_lf: true,
                    non_ascii,
                    unit_mask: UnitMask { ascii: mask, non_ascii: !flags.ascii },
                    needs_unicode_icase: false,
                })
            }
            RxNode::CharBuiltin(cls) | RxNode::Builtin(cls)
                if cls.is_single_char() && (matches!(node, RxNode::CharBuiltin(_)) || !self.name_to_id.contains_key(builtin_class_name(*cls))) =>
            {
                Some(self.single_unit_for_builtin(*cls, false, flags)?)
            }
            RxNode::NegBuiltin(cls) if cls.is_single_char() => {
                Some(self.single_unit_for_builtin(*cls, true, flags)?)
            }
            RxNode::Class(cs) => {
                let mask = AsciiMask4::from_tuple(compute_charset_ascii_masks(cs)).for_flags(flags);
                let non_ascii = non_ascii_for_charset(cs, flags, self.budget)?;
                let matches_crlf = !flags.ascii && cs.negated;
                let um_na = !matches!(non_ascii, NonAsciiMatch::None);
                Some(SingleUnitSpec {
                    ascii_mask: mask,
                    matches_crlf,
                    standalone_cr_forbids_lf: !flags.ascii,
                    non_ascii,
                    unit_mask: UnitMask {
                        ascii: mask | (u128::from(matches_crlf) << b'\r'),
                        non_ascii: um_na || (!flags.ascii && flags.ignore_case),
                    },
                    needs_unicode_icase: !flags.ascii && flags.ignore_case,
                })
            }
            RxNode::CompositeClass(cc) => {
                let mask = AsciiMask4::from_tuple(compute_composite_ascii_masks(cc)).for_flags(flags);
                let non_ascii = non_ascii_for_composite(cc, flags, self.budget)?;
                let matches_crlf = !flags.ascii && cc.matches_grapheme("\r\n", flags.ignore_case);
                let um_na = !matches!(non_ascii, NonAsciiMatch::None);
                Some(SingleUnitSpec {
                    ascii_mask: mask,
                    matches_crlf,
                    standalone_cr_forbids_lf: !flags.ascii,
                    non_ascii,
                    unit_mask: UnitMask {
                        ascii: mask | (u128::from(matches_crlf) << b'\r'),
                        non_ascii: um_na || (!flags.ascii && flags.ignore_case),
                    },
                    needs_unicode_icase: !flags.ascii && flags.ignore_case,
                })
            }
            _ => None,
        };
        Ok(res)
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

    fn conservative_rule_first_info(&mut self, rid: RuleId, depth: usize) -> BuildRes<Option<FirstAnalysis>> {
        let r = &self.rules[rid.0 as usize];
        if !r.program.params.is_empty() {
            return Ok(None);
        }
        if let Some(cached) = self.cache.as_deref().and_then(|c| c.get_first_info(rid)) {
            return Ok(cached);
        }
        let computed = self
            .conservative_first_info(&r.program.root, r.program.flags, depth + 1)?
            .and_then(|mut info| {
                let next_delta = info.max_depth_delta.checked_add(1)?;
                if next_delta > MAX_FIRST_DEPTH_DELTA {
                    return None;
                }
                info.max_depth_delta = next_delta;
                info.all_ascii &= r.program.flags.ascii;
                Some(info)
            });
        if depth == 0 {
            if let Some(c) = self.cache.as_deref_mut() {
                c.set_first_info(rid, computed);
            }
        }
        Ok(computed)
    }

    fn conservative_first_info(&mut self, node: &RxNode, flags: RegexFlags, depth: usize) -> BuildRes<Option<FirstAnalysis>> {
        self.budget.step()?;
        if depth > MAX_INLINE_DEPTH as usize + 4 { return Ok(None); }
        if let Some(spec) = self.classify_single_unit(node, flags)? {
            return Ok(Some(FirstAnalysis::pure(spec.unit_mask, false, false, flags.ascii)));
        }
        let res = match node {
            RxNode::Empty | RxNode::CaptureStart | RxNode::CaptureEnd => Some(FirstAnalysis::pure(UnitMask::EMPTY, true, false, flags.ascii)),
            RxNode::Anchor(_) => Some(FirstAnalysis::pure(UnitMask::EMPTY, true, true, flags.ascii)),
            RxNode::Commit | RxNode::CommitRule => Some(FirstAnalysis::barrier(flags.ascii)),
            RxNode::Literal(s) => match s.chars().next() {
                None => Some(FirstAnalysis::pure(UnitMask::EMPTY, true, false, flags.ascii)),
                Some(ch) if ch.is_ascii() => {
                    let b = ch as u8;
                    let ascii = if flags.ignore_case { (1u128 << b.to_ascii_lowercase()) | (1u128 << b.to_ascii_uppercase()) } else { 1u128 << b };
                    let uni_non_ascii = !flags.ascii
                        && (flags.ignore_case
                            || matches!(b, b';' | b'K' | b'`')
                            || s.as_bytes().get(1).is_some_and(|&nb| nb >= 0x80));
                    Some(FirstAnalysis::pure(UnitMask { ascii, non_ascii: uni_non_ascii }, false, false, flags.ascii))
                }
                Some(ch) if flags.ascii || (!flags.ignore_case && is_dfa_safe_non_ascii_char(ch)) => {
                    Some(FirstAnalysis::pure(UnitMask { ascii: 0, non_ascii: true }, false, false, flags.ascii))
                }
                Some(_) => None,
            },
            RxNode::SigSpace | RxNode::Builtin(BuiltinClass::Ws) => {
                if let Some(&ws_rid) = self.name_to_id.get("ws") {
                    return Ok(self.conservative_rule_first_info(ws_rid, depth)?.map(|mut fi| {
                        fi.has_anchor = true;
                        fi.uses_sub_vm = true;
                        fi
                    }));
                } else {
                    Some(FirstAnalysis::pure(
                        UnitMask { ascii: BUILTIN_ASCII_MASK[BuiltinClass::Space as usize], non_ascii: !flags.ascii },
                        true,
                        true,
                        flags.ascii,
                    ))
                }
            }
            RxNode::Builtin(c) => {
                if let Some(&rid) = self.name_to_id.get(builtin_class_name(*c)) {
                    return Ok(self.conservative_rule_first_info(rid, depth)?.map(|mut fi| {
                        fi.has_anchor = true;
                        fi
                    }));
                } else if *c == BuiltinClass::Ident {
                    Some(FirstAnalysis::pure(UnitMask { ascii: IDENT_FIRST_ASCII, non_ascii: !flags.ascii }, false, false, flags.ascii))
                } else {
                    None
                }
            }
            RxNode::PosCapture(_, inner) | RxNode::NamedCapture(_, inner) => return self.conservative_first_info(inner, flags, depth + 1),
            RxNode::WithFlags { flags: f2, body } => {
                return Ok(self.conservative_first_info(body, *f2, depth + 1)?.map(|mut fi| {
                    fi.all_ascii &= f2.ascii;
                    fi
                }));
            }
            RxNode::Seq(xs) => {
                let (mut mask, mut nullable, mut has_anchor, mut barrier_at_zero, mut max_depth_delta, mut uses_sub_vm, mut all_ascii) =
                    (UnitMask::EMPTY, true, false, false, 0u8, false, flags.ascii);
                for x in xs {
                    if matches!(x, RxNode::Quant { mode: QuantMode::Lazy, .. } | RxNode::Commit | RxNode::CommitRule) {
                        if nullable {
                            barrier_at_zero = true;
                        }
                        break;
                    }
                    let Some(fi) = self.conservative_first_info(x, flags, depth + 1)? else { return Ok(None) };
                    if nullable {
                        mask = mask.union(fi.mask);
                        max_depth_delta = max_depth_delta.max(fi.max_depth_delta);
                        uses_sub_vm |= fi.uses_sub_vm;
                        all_ascii &= fi.all_ascii;
                        if fi.barrier_at_zero {
                            barrier_at_zero = true;
                            has_anchor |= fi.has_anchor;
                            break;
                        }
                    }
                    nullable &= fi.nullable;
                    has_anchor |= fi.has_anchor;
                }
                Some(FirstAnalysis { mask, nullable, has_anchor, barrier_at_zero, max_depth_delta, uses_sub_vm, all_ascii })
            }
            RxNode::AltOrdered(bs) => {
                let (mut mask, mut nullable, mut has_anchor, mut barrier_at_zero, mut max_depth_delta, mut uses_sub_vm, mut all_ascii) =
                    (UnitMask::EMPTY, false, false, false, 0u8, false, flags.ascii);
                for b in bs {
                    let Some(fi) = self.conservative_first_info(b, flags, depth + 1)? else { return Ok(None) };
                    mask = mask.union(fi.mask);
                    nullable |= fi.nullable;
                    has_anchor |= fi.has_anchor;
                    barrier_at_zero |= fi.barrier_at_zero;
                    max_depth_delta = max_depth_delta.max(fi.max_depth_delta);
                    uses_sub_vm |= fi.uses_sub_vm;
                    all_ascii &= fi.all_ascii;
                }
                if nullable {
                    barrier_at_zero = true;
                }
                Some(FirstAnalysis { mask, nullable, has_anchor, barrier_at_zero, max_depth_delta, uses_sub_vm, all_ascii })
            }
            RxNode::AltLongest(bs) => {
                let (mut mask, mut nullable, mut has_anchor, mut barrier_at_zero, mut max_depth_delta, mut uses_sub_vm, mut all_ascii) =
                    (UnitMask::EMPTY, false, false, false, 0u8, false, flags.ascii);
                let mut nullable_branches = 0usize;
                for b in bs {
                    let Some(fi) = self.conservative_first_info(b, flags, depth + 1)? else { return Ok(None) };
                    if fi.nullable {
                        nullable_branches += 1;
                    }
                    mask = mask.union(fi.mask);
                    nullable |= fi.nullable;
                    has_anchor |= fi.has_anchor;
                    barrier_at_zero |= fi.barrier_at_zero;
                    max_depth_delta = max_depth_delta.max(fi.max_depth_delta);
                    uses_sub_vm |= fi.uses_sub_vm;
                    all_ascii &= fi.all_ascii;
                }
                if nullable_branches >= 2 {
                    barrier_at_zero = true;
                    nullable = true;
                }
                Some(FirstAnalysis { mask, nullable, has_anchor, barrier_at_zero, max_depth_delta, uses_sub_vm, all_ascii })
            }
            RxNode::Quant { body, min, max, mode, sep, trailing_sep, .. } => {
                if *mode == QuantMode::Lazy {
                    Some(FirstAnalysis::barrier(flags.ascii))
                } else if *max == Some(0) {
                    Some(FirstAnalysis::pure(UnitMask::EMPTY, *min == 0, false, flags.ascii))
                } else if max.is_some_and(|m| m < *min) {
                    Some(FirstAnalysis::pure(UnitMask::EMPTY, false, false, flags.ascii))
                } else {
                    let Some(mut bi) = self.conservative_first_info(body, flags, depth + 1)? else { return Ok(None) };
                    let body_nullable = bi.nullable;
                    if *min == 0 {
                        bi.nullable = true;
                        if body_nullable || bi.barrier_at_zero {
                            bi.barrier_at_zero = true;
                        }
                    }
                    if !bi.barrier_at_zero && body_nullable {
                        if let Some(s) = sep.as_deref() {
                            if *min >= 2 {
                                let Some(si) = self.conservative_first_info(s, flags, depth + 1)? else { return Ok(None) };
                                bi.mask = bi.mask.union(si.mask);
                                bi.has_anchor |= si.has_anchor;
                                bi.max_depth_delta = bi.max_depth_delta.max(si.max_depth_delta);
                                bi.uses_sub_vm |= si.uses_sub_vm;
                                bi.all_ascii &= si.all_ascii;
                                if si.barrier_at_zero {
                                    bi.barrier_at_zero = true;
                                    bi.nullable = true;
                                } else {
                                    bi.nullable &= si.nullable;
                                    if *trailing_sep && si.nullable {
                                        bi.barrier_at_zero = true;
                                    }
                                }
                            } else if *trailing_sep {
                                let Some(si) = self.conservative_first_info(s, flags, depth + 1)? else { return Ok(None) };
                                bi.mask = bi.mask.union(si.mask);
                                bi.has_anchor |= si.has_anchor;
                                bi.max_depth_delta = bi.max_depth_delta.max(si.max_depth_delta);
                                bi.uses_sub_vm |= si.uses_sub_vm;
                                bi.all_ascii &= si.all_ascii;
                                if si.barrier_at_zero || si.nullable {
                                    bi.barrier_at_zero = true;
                                }
                                bi.nullable = true;
                            }
                        }
                    }
                    Some(bi)
                }
            }
            RxNode::Goal { open, .. } => {
                let Some(open_fi) = self.conservative_first_info(open, flags, depth + 1)? else {
                    return Ok(None);
                };
                if open_fi.nullable || open_fi.barrier_at_zero {
                    return Ok(None);
                }
                return Ok(Some(open_fi));
            }
            RxNode::Subrule { name, zero_width: false, negated: false, args, .. } if args.is_empty() => {
                let Some(&rid) = self.name_to_id.get(name.as_str()) else { return Ok(None) };
                return self.conservative_rule_first_info(rid, depth);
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
                if grouped.len() >= MAX_LIT_FRONTIERS {
                    return Err(BuildAbort::Rejected(DfaRejectReason::AmbiguousNonTail {
                        detail: "literal-prefix-frontier-limit",
                    }));
                }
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

    fn emit_literal_frontier(
        &mut self,
        s: &str,
        frontier: Vec<(u16, LitState)>,
        flags: RegexFlags,
        bflags: &mut BranchFlags,
    ) -> BuildRes<Vec<(u16, LitState)>> {
        if s.is_empty() { return Ok(frontier); }
        if !flags.ascii {
            if flags.ignore_case {
                self.has_unicode_icase = true;
                if !s.is_ascii() {
                    return self.emit_fallback_frontier(frontier, bflags);
                }
            } else if !literal_is_dfa_safe_budgeted(s, self.budget)? {
                let first_ch = s.chars().next().unwrap();
                let mut fs = FirstSet {
                    ascii_mask: 0,
                    matches_non_ascii: true,
                    nullable: false,
                };
                if first_ch.is_ascii() {
                    fs.ascii_mask |= 1u128 << (first_ch as u8);
                } else if let Some(canon) = crate::unicode::norm::canon_decomp_1(first_ch) {
                    if canon.is_ascii() {
                        fs.ascii_mask |= 1u128 << (canon as u8);
                    }
                }
                return self.emit_guarded_fallback_frontier(frontier, fs, flags, bflags);
            }
        }
        let bytes = s.as_bytes();
        let mut out = Vec::with_capacity(frontier.len());
        for (start_node, ls) in frontier {
            let next_ls = ls.add_lit(bytes.len())?;
            let mut cur = start_node;
            let mut i = 0usize;
            while i < bytes.len() {
                let b = bytes[i];
                if !flags.ascii && b == b'\r' {
                    if bytes.get(i + 1) == Some(&b'\n') {
                        let (e_cr, e_lf, nxt) = (self.alloc_node()?, self.alloc_node()?, self.alloc_node()?);
                        self.nodes[e_lf as usize].trans = Some((ByteSet256::single(b'\n'), nxt));
                        self.nodes[e_cr as usize].trans = Some((ByteSet256::single(b'\r'), e_lf));
                        self.link_eps(cur, e_cr)?;
                        cur = nxt;
                        i += 2;
                        continue;
                    }
                    let (edge, nxt) = (self.alloc_node()?, self.alloc_node()?);
                    self.nodes[nxt as usize].forbid_lf = true;
                    self.nodes[edge as usize].trans = Some((ByteSet256::single(b'\r'), nxt));
                    self.link_eps(cur, edge)?;
                    cur = nxt;
                    i += 1;
                    continue;
                }
                let (nxt, edge) = (self.alloc_node()?, self.alloc_node()?);
                let bs = if flags.ignore_case && b.is_ascii_alphabetic() {
                    ByteSet256::single(b.to_ascii_lowercase()).union(ByteSet256::single(b.to_ascii_uppercase()))
                } else {
                    ByteSet256::single(b)
                };
                self.nodes[edge as usize].trans = Some((bs, nxt));
                self.link_eps(cur, edge)?;
                cur = nxt;
                i += 1;
            }
            out.push((cur, next_ls));
        }
        Ok(out)
    }

    fn build_node(
        &mut self,
        node: &RxNode,
        frontier: Vec<(u16, LitState)>,
        ctx: LowerCtx,
        tail_info: Option<TailInfo>,
        bflags: &mut BranchFlags,
    ) -> BuildRes<Vec<(u16, LitState)>> {
        self.budget.step()?;
        if frontier.is_empty() { return Ok(frontier); }
        self.all_ascii_mode &= ctx.flags.ascii;

        match node {
            RxNode::Empty => Ok(frontier),
            RxNode::CaptureStart | RxNode::CaptureEnd => { bflags.has_cap_bounds = true; Ok(frontier) }
            RxNode::Commit => {
                if ctx.allow_barriers && ctx.inline_depth >= 1 && !ctx.forbid_cut_alt {
                    bflags.has_tail = true;
                    self.emit_accept_frontier(frontier, ctx.branch_idx, GUARD_NONE)?;
                    Ok(Vec::new())
                } else {
                    self.emit_fallback_frontier(frontier, bflags)
                }
            }
            RxNode::CommitRule => {
                if ctx.allow_barriers && ctx.inline_depth >= 1 && !ctx.forbid_cut_rule {
                    bflags.has_tail = true;
                    self.emit_accept_frontier(frontier, ctx.branch_idx, GUARD_NONE)?;
                    Ok(Vec::new())
                } else {
                    self.emit_fallback_frontier(frontier, bflags)
                }
            }
            RxNode::Backref(_) => {
                if ctx.allow_barriers && ctx.inline_depth >= 1 && !bflags.has_pos_cap {
                    bflags.has_tail = true;
                    self.emit_accept_frontier(frontier, ctx.branch_idx, GUARD_NONE)?;
                    Ok(Vec::new())
                } else {
                    self.emit_fallback_frontier(frontier, bflags)
                }
            }
            RxNode::NamedBackref(_) => {
                if ctx.allow_barriers {
                    bflags.has_tail = true;
                    self.emit_accept_frontier(frontier, ctx.branch_idx, GUARD_NONE)?;
                    Ok(Vec::new())
                } else {
                    self.emit_fallback_frontier(frontier, bflags)
                }
            }
            RxNode::Literal(s) => self.emit_literal_frontier(s, frontier, ctx.flags, bflags),
            RxNode::AnyChar | RxNode::NotNewline | RxNode::LogicalNewline
            | RxNode::CharBuiltin(_) | RxNode::NegBuiltin(_)
            | RxNode::Class(_) | RxNode::CompositeClass(_) => {
                let Some(spec) = self.classify_single_unit(node, ctx.flags)? else {
                    return self.emit_fallback_frontier(frontier, bflags);
                };
                self.emit_single_unit_frontier(frontier, &spec)
            }
            RxNode::SigSpace | RxNode::Builtin(BuiltinClass::Ws) => {
                self.build_ws(frontier, ctx, tail_info, bflags)
            }
            RxNode::Builtin(cls) => {
                if let Some(&rid) = self.name_to_id.get(builtin_class_name(*cls)) {
                    bflags.non_silent_subrules = bflags.non_silent_subrules.saturating_add(1);
                    return self.build_inlined_subrule(rid, frontier, ctx, bflags);
                }
                if *cls == BuiltinClass::Ident {
                    return self.build_ident(frontier, ctx, tail_info, bflags);
                }
                if !cls.is_single_char() {
                    return self.emit_fallback_frontier(frontier, bflags);
                }
                let spec = self.single_unit_for_builtin(*cls, false, ctx.flags)?;
                self.emit_single_unit_frontier(frontier, &spec)
            }
            RxNode::Anchor(a) => {
                if ctx.at_tail && ctx.allow_barriers {
                    if let Some(g) = trailing_anchor_guard(*a) {
                        self.emit_accept_frontier(frontier, ctx.branch_idx, word_guard_with_mode(g, ctx.flags.ascii))?;
                        return Ok(Vec::new());
                    }
                }
                self.emit_tail_guarded_fallback(frontier, tail_info, ctx.flags, bflags)
            }
            RxNode::PosCapture(_, inner) | RxNode::NamedCapture(_, inner) | RxNode::WithFlags { body: inner, .. } => {
                let mut next_ctx = LowerCtx { in_seq: false, forbid_ambiguous: ctx.forbid_ambiguous || !ctx.at_tail, ..ctx };
                if let RxNode::WithFlags { flags: f2, .. } = node {
                    if f2.ascii != ctx.flags.ascii {
                        next_ctx.prev_word = PrevWordClass::Unknown;
                    }
                    next_ctx.flags = *f2;
                } else if matches!(node, RxNode::PosCapture(_, _)) {
                    bflags.has_pos_cap = true;
                } else {
                    bflags.has_named_cap = true;
                }
                self.build_node(inner, frontier, next_ctx, tail_info, bflags)
            }
            RxNode::Subrule { name, silent, zero_width, negated, args } => {
                if *zero_width || *negated || !args.is_empty() {
                    let safe_ti = if (*zero_width || *negated) && args.is_empty() {
                        self.name_to_id.get(name.as_str()).and_then(|&rid| {
                            let r = &self.rules[rid.0 as usize];
                            self.rule_is_call_and_lookaround_free(r)
                                .then_some(tail_info)
                                .flatten()
                        })
                    } else {
                        None
                    };
                    if *zero_width || *negated {
                        self.max_call_depth = self.max_call_depth.max(ctx.inline_depth.saturating_add(1));
                        self.uses_sub_vm = true;
                    }
                    return self.emit_tail_guarded_fallback(frontier, safe_ti, ctx.flags, bflags);
                }
                if !*silent { bflags.non_silent_subrules = bflags.non_silent_subrules.saturating_add(1); }
                let Some(&rid) = self.name_to_id.get(name.as_str()) else {
                    return self.emit_fallback_frontier(frontier, bflags);
                };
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
                    return self.build_node(&branches[0], frontier, LowerCtx { in_seq: false, forbid_ambiguous, ..ctx }, tail_info, bflags);
                }
                if !ctx.flags.ratchet { bflags.has_non_ratchet_alt = true; }
                if (!ctx.at_tail || ctx.forbid_ambiguous) && !self.branches_are_disjoint(branches, ctx.flags)? {
                    return self.emit_fallback_frontier(frontier, bflags);
                }
                let br_ctx = LowerCtx {
                    in_seq: false, forbid_ambiguous, forbid_cut_alt: false, outer_stop_first: None, ..ctx
                };
                let mut all_exits = Vec::new();
                for br in branches {
                    let mut br_in = Vec::with_capacity(frontier.len());
                    for &(src, ls) in &frontier {
                        let entry = self.alloc_node()?;
                        self.link_eps(src, entry)?;
                        br_in.push((entry, ls));
                    }
                    all_exits.extend(self.build_node(br, br_in, br_ctx, None, bflags)?);
                    if all_exits.len() > MAX_LIT_FRONTIERS { all_exits = self.compact_frontier(all_exits)?; }
                }
                self.compact_frontier(all_exits)
            }
            RxNode::AltOrdered(branches) => {
                if branches.is_empty() { return Ok(Vec::new()); }
                if !ctx.allow_barriers {
                    return self.emit_fallback_frontier(frontier, bflags);
                }
                if branches.len() > 1 && !self.branches_are_disjoint(branches, ctx.flags)? {
                    if let Some(info) = self.conservative_first_info(node, ctx.flags, 0)? {
                        if !info.nullable && !info.barrier_at_zero {
                            self.note_first_analysis(info, ctx.inline_depth)?;
                            let fs = FirstSet { ascii_mask: info.mask.ascii, matches_non_ascii: info.mask.non_ascii, nullable: false };
                            let eff_flags = RegexFlags { ascii: ctx.flags.ascii && info.all_ascii, ..ctx.flags };
                            return self.emit_guarded_fallback_frontier(frontier, fs, eff_flags, bflags);
                        }
                    }
                    return self.emit_fallback_frontier(frontier, bflags);
                }
                bflags.has_tail = true;
                let br_ctx = LowerCtx {
                    at_tail: true, in_seq: false, forbid_ambiguous: false, allow_barriers: true,
                    forbid_cut_alt: false, outer_stop_first: None, ..ctx
                };
                for br in branches {
                    let mut br_in = Vec::with_capacity(frontier.len());
                    for &(src, ls) in &frontier {
                        let entry = self.alloc_node()?;
                        self.link_eps(src, entry)?;
                        br_in.push((entry, ls));
                    }
                    let exits = self.build_node(br, br_in, br_ctx, None, bflags)?;
                    self.emit_accept_frontier(exits, ctx.branch_idx, GUARD_NONE)?;
                }
                Ok(Vec::new())
            }
            RxNode::Goal { open, .. } => {
                if !ctx.allow_barriers {
                    return self.emit_fallback_frontier(frontier, bflags);
                }
                bflags.has_tail = true;
                let open_ctx = LowerCtx { at_tail: true, in_seq: false, forbid_ambiguous: false, allow_barriers: false, outer_stop_first: None, ..ctx };
                let open_out = self.build_node(open, frontier, open_ctx, None, bflags)?;
                self.emit_accept_frontier(open_out, ctx.branch_idx, GUARD_NONE)?;
                Ok(Vec::new())
            }
            RxNode::Quant { .. } => self.build_quant(node, frontier, ctx, tail_info, bflags),
            RxNode::Lookahead { body, .. } | RxNode::Lookbehind { body, .. } => {
                if node_has_named_backref_budgeted(body, self.budget)? {
                    if ctx.allow_barriers {
                        bflags.has_tail = true;
                        self.emit_accept_frontier(frontier, ctx.branch_idx, GUARD_NONE)?;
                        return Ok(Vec::new());
                    }
                    return self.emit_fallback_frontier(frontier, bflags);
                }
                let is_lookbehind = matches!(node, RxNode::Lookbehind { .. });
                let safe_ti = match tail_info {
                    Some(ti)
                        if !node_has_call_or_lookbehind_budgeted(
                            body,
                            self.overridden_builtin_mask,
                            self.budget,
                        )? =>
                    {
                        Some(ti)
                    }
                    _ => None,
                };
                self.uses_sub_vm = true;
                if is_lookbehind {
                    self.max_call_depth = self.max_call_depth.max(ctx.inline_depth.saturating_add(2));
                }
                self.emit_tail_guarded_fallback(frontier, safe_ti, ctx.flags, bflags)
            }
            RxNode::ParamRef(_) | RxNode::ParamEq { .. } | RxNode::ProtoDispatch
            | RxNode::ConjOrdered { .. } | RxNode::ConjLongest { .. } => {
                let kind = match node {
                    RxNode::ParamRef(_) => "param-ref",
                    RxNode::ParamEq { .. } => "param-eq",
                    RxNode::ProtoDispatch => "nested-proto",
                    RxNode::ConjOrdered { .. } => "conj-ordered",
                    RxNode::ConjLongest { .. } => "conj-longest",
                    _ => "unsupported",
                };
                self.note_fallback_reason(DfaRejectReason::UnsupportedNode { kind });
                self.emit_fallback_frontier(frontier, bflags)
            }
        }
    }

    fn ws_is_deterministic_atomic(&mut self, ws_rid: RuleId) -> BuildRes<bool> {
        if let Some(cached) = self.ws_is_deterministic_atomic {
            return Ok(cached);
        }
        if let Some(cached) = self.cache.as_deref().and_then(|c| c.ws_is_deterministic_atomic) {
            self.ws_is_deterministic_atomic = Some(cached);
            return Ok(cached);
        }
        let ws_rule = &self.rules[ws_rid.0 as usize];
        let start_ticks = self.budget.site_ticks;
        match is_deterministic_atomic_ws(
            &ws_rule.program.root,
            ws_rule.program.flags,
            self.name_to_id,
            0,
            self.budget,
        ) {
            Ok(det) => {
                self.ws_is_deterministic_atomic = Some(det);
                if let Some(c) = self.cache.as_deref_mut() {
                    c.ws_is_deterministic_atomic = Some(det);
                }
                Ok(det)
            }
            Err(BuildAbort::Rejected(reason)) => {
                if self.budget.site_ticks.saturating_sub(start_ticks) >= MAX_SITE_WORK_STEPS / 2 {
                    self.ws_is_deterministic_atomic = Some(false);
                    if let Some(c) = self.cache.as_deref_mut() {
                        c.ws_is_deterministic_atomic = Some(false);
                    }
                }
                Err(BuildAbort::Rejected(reason))
            }
            Err(BuildAbort::Fatal(e)) => Err(BuildAbort::Fatal(e)),
        }
    }

    fn build_ws(
        &mut self,
        frontier: Vec<(u16, LitState)>,
        ctx: LowerCtx,
        tail_info: Option<TailInfo>,
        bflags: &mut BranchFlags,
    ) -> BuildRes<Vec<(u16, LitState)>> {
        // Custom grammar `ws` rule override (silent, non-literal, atomic in LTM).
        if let Some(&ws_rid) = self.name_to_id.get("ws") {
            let (ws_has_params, ws_first_set, ws_flags, ws_safe_to_guard) = {
                let ws_rule = &self.rules[ws_rid.0 as usize];
                (
                    !ws_rule.program.params.is_empty(),
                    ws_rule.first_set,
                    ws_rule.program.flags,
                    self.rule_is_call_and_lookaround_free(ws_rule),
                )
            };
            self.uses_sub_vm = true;
            if ctx.inline_depth >= MAX_INLINE_DEPTH
                || self.visiting.contains(&ws_rid)
                || ws_has_params
                || !self.ws_is_deterministic_atomic(ws_rid)?
            {
                self.max_call_depth = self.max_call_depth.max(ctx.inline_depth.saturating_add(1));
                if ws_safe_to_guard {
                    let ws_root = &self.rules[ws_rid.0 as usize].program.root;
                    let ws_all_ascii = node_all_ascii_budgeted(ws_root, ws_flags, self.budget)?;
                    self.all_ascii_mode &= ws_all_ascii;
                    let eff_flags = RegexFlags { ascii: ws_all_ascii, ..ws_flags };
                    return self.emit_guarded_fallback_frontier(frontier, ws_first_set, eff_flags, bflags);
                }
                return self.emit_fallback_frontier(frontier, bflags);
            }
            let ws_rule = &self.rules[ws_rid.0 as usize];
            // Freeze LitState before inlining because `Op::SigSpace` is always NonLiteral.
            let frozen = self.freeze_frontier(frontier)?;
            let ws_stop = if !ctx.at_tail {
                match tail_info {
                    Some(ti) if !ti.is_empty && !ti.only_trailing_guards && !ti.immediate_lazy && !ti.nullable && !ti.has_anchor => {
                        Some(StopInfo {
                            mask: ti.first_mask,
                            min_call_depth: ti.min_call_depth,
                            uses_sub_vm: ti.uses_sub_vm,
                            all_ascii: ti.all_ascii,
                        })
                    }
                    None => ctx.outer_stop_first,
                    _ => None,
                }
            } else {
                None
            };
            let next_depth = ctx.inline_depth + 1;
            self.max_call_depth = self.max_call_depth.max(next_depth);
            self.visiting.push(ws_rid);
            let mut ws_bflags = BranchFlags::default();
            let ws_ctx = LowerCtx {
                flags: ws_rule.program.flags,
                at_tail: ctx.at_tail,
                in_seq: false,
                forbid_ambiguous: false,
                allow_barriers: false,
                forbid_cut_alt: false,
                forbid_cut_rule: false,
                outer_stop_first: ws_stop,
                inline_depth: next_depth,
                prev_word: if ws_rule.program.flags.ascii == ctx.flags.ascii { ctx.prev_word } else { PrevWordClass::Unknown },
                ..ctx
            };
            let res = self.build_node(&ws_rule.program.root, frozen, ws_ctx, None, &mut ws_bflags);
            self.visiting.pop();
            let out = res?;
            // Preserve silence (do not increment non_silent_subrules), propagate tail/fallback.
            bflags.has_tail |= ws_bflags.has_tail;
            bflags.has_greedy_var_quant |= ws_bflags.has_greedy_var_quant;
            bflags.has_non_ratchet_alt |= ws_bflags.has_non_ratchet_alt;
            return self.freeze_frontier(out);
        }

        // Default Raku `<ws>`: `!(before && after)` if 0 spaces, else `\s+`.
        let space_spec = self.single_unit_for_builtin(BuiltinClass::Space, false, ctx.flags)?;
        let frozen = self.freeze_frontier(frontier)?;
        if ctx.at_tail && ctx.allow_barriers {
            self.emit_accept_frontier(
                frozen.clone(),
                ctx.branch_idx,
                word_guard_with_mode(GUARD_NOT_WORD_INTERNAL, ctx.flags.ascii),
            )?;
            let plus_out = self.build_single_unit_quant(frozen, &space_spec, 1, None)?;
            self.emit_accept_frontier(plus_out, ctx.branch_idx, GUARD_NONE)?;
            return Ok(Vec::new());
        }
        if !ctx.at_tail {
            if let Some(ti) = tail_info {
                if !ti.is_empty && !ti.only_trailing_guards && !ti.immediate_lazy && !ti.nullable
                    && !ti.has_anchor && space_spec.unit_mask.disjoint(ti.first_mask)
                {
                    self.max_call_depth = self.max_call_depth.max(ti.min_call_depth);
                    self.uses_sub_vm |= ti.uses_sub_vm;
                    self.all_ascii_mode &= ti.all_ascii;
                    let word_mask = BUILTIN_ASCII_MASK[BuiltinClass::Word as usize];
                    let after_non_word = !ti.first_mask.non_ascii && (ti.first_mask.ascii & word_mask) == 0;
                    let after_word = !ti.first_mask.non_ascii && ti.first_mask.ascii != 0 && (ti.first_mask.ascii & !word_mask) == 0;
                    if ctx.prev_word == PrevWordClass::NonWord || after_non_word {
                        return self.build_single_unit_quant(frozen, &space_spec, 0, None);
                    }
                    if ctx.prev_word == PrevWordClass::Word && after_word {
                        return self.build_single_unit_quant(frozen, &space_spec, 1, None);
                    }
                    let combined = space_spec.unit_mask.union(ti.first_mask);
                    let fs = FirstSet { ascii_mask: combined.ascii, matches_non_ascii: combined.non_ascii, nullable: false };
                    let eff_flags = RegexFlags { ascii: ctx.flags.ascii && ti.all_ascii, ..ctx.flags };
                    return self.emit_guarded_fallback_frontier(frozen, fs, eff_flags, bflags);
                }
            }
        }
        self.emit_fallback_frontier(frozen, bflags)
    }

    fn build_ident(
        &mut self,
        frontier: Vec<(u16, LitState)>,
        ctx: LowerCtx,
        tail_info: Option<TailInfo>,
        bflags: &mut BranchFlags,
    ) -> BuildRes<Vec<(u16, LitState)>> {
        let word_spec = self.single_unit_for_builtin(BuiltinClass::Word, false, ctx.flags)?;
        let first_spec = ident_first_spec(ctx.flags.ascii);
        if !ctx.at_tail {
            let safe_non_tail = match tail_info {
                Some(ti) if ti.only_trailing_guards => {
                    (ti.trailing_guards & !GUARD_IDENT_SAFE_MASK) == 0
                }
                Some(ti) if !ti.is_empty && !ti.immediate_lazy && !ti.nullable && !ti.has_anchor => {
                    word_spec.unit_mask.disjoint(ti.first_mask)
                }
                None => ctx.outer_stop_first.is_some_and(|stop| word_spec.unit_mask.disjoint(stop.mask)),
                _ => false,
            };
            if !safe_non_tail {
                let fs = FirstSet { ascii_mask: IDENT_FIRST_ASCII, matches_non_ascii: !ctx.flags.ascii, nullable: false };
                return self.emit_guarded_fallback_frontier(frontier, fs, ctx.flags, bflags);
            }
        }
        let after = self.emit_single_unit_frontier(frontier, &first_spec)?;
        self.build_single_unit_quant(after, &word_spec, 0, None)
    }

    fn instantiate_cached_rule(
        &mut self,
        cached: &CachedRuleNfa,
        frontier: Vec<(u16, LitState)>,
        ctx: LowerCtx,
        bflags: &mut BranchFlags,
    ) -> BuildRes<Vec<(u16, LitState)>> {
        self.all_ascii_mode &= cached.sub_all_ascii;
        self.has_unicode_icase |= cached.sub_has_unicode_icase;
        let depth = ctx
            .inline_depth
            .checked_add(cached.sub_max_depth_delta)
            .ok_or(BuildAbort::Rejected(DfaRejectReason::InlineDepthOrCycle))?;
        self.max_call_depth = self.max_call_depth.max(depth);
        self.uses_sub_vm |= cached.sub_uses_sub_vm;
        bflags.merge_from(cached.bflags_delta);
        let mut out = Vec::with_capacity(frontier.len().saturating_mul(cached.exits.len()));
        let nlen = cached.nodes.len();
        for (src_node, caller_ls) in frontier {
            self.budget.step()?;
            if self.nodes.len().saturating_add(nlen) > MAX_NFA_STATES {
                return Err(BuildAbort::Rejected(DfaRejectReason::NfaStateLimit {
                    limit: MAX_NFA_STATES,
                }));
            }
            reserve_vec_billed(&mut self.nodes, nlen, MAX_NFA_STATES, false, self.budget)?;
            let offset = self.nodes.len() as u16;
            for node in &cached.nodes {
                self.nodes.push(NfaNode {
                    trans: node.trans.map(|(m, t)| (m, t + offset)),
                    eps1: node.eps1.map(|t| t + offset),
                    eps2: node.eps2.map(|t| t + offset),
                    accept: node.accept,
                    forbid_lf: node.forbid_lf,
                    fallback: node.fallback,
                });
            }
            self.link_eps(src_node, offset)?;
            for &(rel_exit, rel_ls) in &cached.exits {
                let composed = LitState::compose(caller_ls, rel_ls)?;
                out.push((rel_exit + offset, composed));
            }
        }
        self.compact_frontier(out)
    }

    #[inline]
    fn record_cache_entry(&mut self, key: (RuleId, bool, bool), val: Option<CachedRuleNfa>) {
        let max_extra = self.budget.remaining_cap();
        if let Some(c) = self.cache.as_deref_mut() {
            let added = c.try_insert_nfa(key, val, max_extra);
            self.budget.site_cap = self.budget.site_cap.saturating_sub(added);
        }
    }

    fn build_inlined_subrule(&mut self, rid: RuleId, frontier: Vec<(u16, LitState)>, ctx: LowerCtx, bflags: &mut BranchFlags) -> BuildRes<Vec<(u16, LitState)>> {
        let rule = &self.rules[rid.0 as usize];
        if ctx.inline_depth >= MAX_INLINE_DEPTH || self.visiting.contains(&rid) || !rule.program.params.is_empty() {
            if !rule.program.params.is_empty() {
                self.note_fallback_reason(DfaRejectReason::ParameterizedCandidate {
                    rule: rule.name.clone(),
                });
            } else {
                self.note_fallback_reason(DfaRejectReason::InlineDepthOrCycle);
            }
            self.max_call_depth = self.max_call_depth.max(ctx.inline_depth.saturating_add(1));
            if self.rule_is_call_and_lookaround_free(rule) {
                let callee_flags = rule.program.flags;
                let callee_all_ascii = node_all_ascii_budgeted(&rule.program.root, callee_flags, self.budget)?;
                self.all_ascii_mode &= callee_all_ascii;
                let eff_flags = RegexFlags { ascii: callee_all_ascii, ..callee_flags };
                return self.emit_guarded_fallback_frontier(frontier, rule.first_set, eff_flags, bflags);
            }
            return self.emit_fallback_frontier(frontier, bflags);
        }
        let sub_forbid = ctx.forbid_ambiguous || !ctx.at_tail;
        let cache_key = (rid, ctx.at_tail, sub_forbid);

        // Fast path: zero-copy instantiation from per-grammar relocatable NFA cache when eligible.
        if ctx.outer_stop_first.is_none() {
            if let Some(cache) = self.cache.take() {
                if let Some(Some(tmpl)) = cache.rule_nfas.get(&cache_key) {
                    if ctx.inline_depth.checked_add(tmpl.sub_max_depth_delta).is_some_and(|d| d <= MAX_INLINE_DEPTH) {
                        let res = self.instantiate_cached_rule(tmpl, frontier, ctx, bflags);
                        self.cache = Some(cache);
                        return res;
                    }
                }
                self.cache = Some(cache);
            }
            // Populate cache entry on first encounter of a clean non-recursive rule.
            let should_populate = self
                .cache
                .as_deref()
                .is_some_and(|c| !c.rule_nfas.contains_key(&cache_key) && c.bytes_used < c.bytes_cap);
            if should_populate {
                let mut sub_builder = NfaBuilder::new(
                    self.rules,
                    self.name_to_id,
                    self.budget,
                    None,
                    1,
                    self.overridden_builtin_mask,
                );
                sub_builder.ws_is_deterministic_atomic = self.ws_is_deterministic_atomic;
                let sub_entry = sub_builder.alloc_node()?;
                sub_builder.visiting.push(rid);
                let mut sub_bflags = BranchFlags::default();
                let sub_ctx = LowerCtx {
                    flags: rule.program.flags,
                    branch_idx: 0,
                    at_tail: ctx.at_tail,
                    in_seq: false,
                    forbid_ambiguous: sub_forbid,
                    allow_barriers: false,
                    forbid_cut_alt: false,
                    forbid_cut_rule: false,
                    outer_stop_first: None,
                    inline_depth: 1,
                    prev_word: PrevWordClass::Unknown,
                };
                let sub_res = sub_builder.build_node(
                    &rule.program.root,
                    vec![(sub_entry, LitState::StillLit(0))],
                    sub_ctx,
                    None,
                    &mut sub_bflags,
                );
                let sub_ws_det = sub_builder.ws_is_deterministic_atomic;
                let mut sub_nodes = sub_builder.nodes;
                let sub_all_ascii = sub_builder.all_ascii_mode;
                let sub_has_unicode_icase = sub_builder.has_unicode_icase;
                let sub_max_depth_delta = sub_builder.max_call_depth;
                let sub_uses_sub_vm = sub_builder.uses_sub_vm;
                if let Some(det) = sub_ws_det {
                    self.ws_is_deterministic_atomic = Some(det);
                    if let Some(c) = self.cache.as_deref_mut() {
                        c.ws_is_deterministic_atomic = Some(det);
                    }
                }
                match sub_res {
                    Ok(mut sub_exits) => {
                        let has_accept_or_fb = sub_nodes.iter().any(|n| n.accept.is_some() || n.fallback);
                        let cacheable = !has_accept_or_fb
                            && !sub_bflags.has_tail
                            && sub_nodes.len() <= MAX_CACHED_RULE_NODES;
                        if cacheable {
                            sub_nodes.shrink_to_fit();
                            sub_exits.shrink_to_fit();
                            let tmpl = CachedRuleNfa {
                                nodes: sub_nodes,
                                exits: sub_exits,
                                bflags_delta: sub_bflags,
                                sub_all_ascii,
                                sub_has_unicode_icase,
                                sub_max_depth_delta,
                                sub_uses_sub_vm,
                            };
                            if ctx.inline_depth.checked_add(tmpl.sub_max_depth_delta).is_some_and(|d| d <= MAX_INLINE_DEPTH) {
                                let res = self.instantiate_cached_rule(&tmpl, frontier, ctx, bflags)?;
                                self.record_cache_entry(cache_key, Some(tmpl));
                                return Ok(res);
                            }
                            self.record_cache_entry(cache_key, Some(tmpl));
                        } else {
                            self.record_cache_entry(cache_key, None);
                        }
                    }
                    Err(BuildAbort::Rejected(_)) => {}
                    Err(BuildAbort::Fatal(e)) => return Err(BuildAbort::Fatal(e)),
                }
            }
        }

        let next_depth = ctx.inline_depth + 1;
        self.max_call_depth = self.max_call_depth.max(next_depth);
        self.visiting.push(rid);
        let sub_ctx = LowerCtx {
            flags: rule.program.flags,
            in_seq: false,
            forbid_ambiguous: sub_forbid,
            forbid_cut_alt: false,
            forbid_cut_rule: false,
            inline_depth: next_depth,
            prev_word: if rule.program.flags.ascii == ctx.flags.ascii { ctx.prev_word } else { PrevWordClass::Unknown },
            ..ctx
        };
        let res = self.build_node(&rule.program.root, frontier, sub_ctx, None, bflags);
        self.visiting.pop();
        res
    }

    /// Precomputes suffix `TailInfo` in a single O(L) backward pass and lowers each item.
    fn build_seq(&mut self, items: &[RxNode], mut frontier: Vec<(u16, LitState)>, ctx: LowerCtx, bflags: &mut BranchFlags) -> BuildRes<Vec<(u16, LitState)>> {
        if items.is_empty() || frontier.is_empty() { return Ok(frontier); }
        let mut first_greedy_idx = None;
        for (idx, x) in items.iter().enumerate() {
            if node_has_backtrack_choice(x, ctx.flags, 0, self.budget)? {
                first_greedy_idx = Some(idx);
                break;
            }
        }
        let forbid_cut_alt_at = |k: usize| -> bool {
            ctx.forbid_cut_alt || first_greedy_idx.is_some_and(|g| k > g)
        };
        let forbid_cut_rule_at = |k: usize| -> bool {
            ctx.forbid_cut_rule || first_greedy_idx.is_some_and(|g| k > g)
        };
        let is_immediate_barrier = |k: usize, x: &RxNode, budget: &mut DfaSiteBudget<'_>| -> BuildRes<bool> {
            Ok(match x {
                RxNode::Quant { mode: QuantMode::Lazy, .. } => true,
                RxNode::NamedBackref(_) => ctx.allow_barriers,
                RxNode::Lookahead { body, .. } | RxNode::Lookbehind { body, .. } => {
                    ctx.allow_barriers && node_has_named_backref_budgeted(body, budget)?
                }
                RxNode::Commit => ctx.allow_barriers && ctx.inline_depth >= 1 && !forbid_cut_alt_at(k),
                RxNode::CommitRule => ctx.allow_barriers && ctx.inline_depth >= 1 && !forbid_cut_rule_at(k),
                _ => false,
            })
        };
        let is_consuming_barrier = |x: &RxNode| -> bool {
            ctx.allow_barriers && matches!(x, RxNode::Goal { .. } | RxNode::AltOrdered(_))
        };
        let mut eff_len = items.len();
        let mut immediate_barrier_idx: Option<usize> = None;
        for (k, x) in items.iter().enumerate() {
            self.budget.step()?;
            if is_immediate_barrier(k, x, self.budget)? {
                immediate_barrier_idx = Some(k);
                eff_len = k + 1;
                break;
            }
            if is_consuming_barrier(x) {
                eff_len = k + 1;
                break;
            }
        }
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
            if immediate_barrier_idx == Some(k) {
                suffix_tail = Some(TailInfo::IMMEDIATE_LAZY);
                continue;
            }
            if let (RxNode::Anchor(a), Some(nt)) = (item, suffix_tail) {
                if let Some(g) = trailing_anchor_guard(*a) {
                    if nt.is_empty || nt.immediate_lazy || nt.only_trailing_guards {
                        suffix_tail = Some(TailInfo::trailing_guard(nt.trailing_guards | g, nt.trailing_cap_bounds));
                        continue;
                    }
                }
            }
            suffix_tail = match suffix_tail {
                Some(nt) => match self.conservative_first_info(item, ctx.flags, 0)? {
                    Some(fi) => TailInfo::prepend(fi, ctx.inline_depth, nt),
                    None => None,
                },
                None => None,
            };
        }

        let mut prev_word = ctx.prev_word;
        for idx in 0..eff_len {
            let (item, rest) = (&items[idx], &items[idx + 1..]);
            let (idx_forbid_cut_alt, idx_forbid_cut_rule) =
                (forbid_cut_alt_at(idx), forbid_cut_rule_at(idx));
            let ti_opt = tails[idx];
            // When this `Seq` is non-tail, a locally nullable suffix exposes the
            // caller's continuation (`ctx.outer_stop_first`). Merge `outer.mask`
            // into `first_mask` (clearing `nullable`) when caller continuation is
            // known and anchor-free, or fail closed (`None`) otherwise so no
            // non-tail ratchet quant, `<ws>`, or `<ident>` ignores caller follow.
            let mut eff_ti = ti_opt;
            if !ctx.at_tail {
                if let Some(ti) = eff_ti {
                    if !ti.is_empty && !ti.only_trailing_guards && !ti.immediate_lazy && ti.nullable {
                        eff_ti = (!ti.has_anchor)
                            .then_some(ctx.outer_stop_first)
                            .flatten()
                            .map(|outer| TailInfo {
                                first_mask: ti.first_mask.union(outer.mask),
                                nullable: false,
                                min_call_depth: ti.min_call_depth.max(outer.min_call_depth),
                                uses_sub_vm: ti.uses_sub_vm || outer.uses_sub_vm,
                                all_ascii: ti.all_ascii && outer.all_ascii,
                                ..ti
                            });
                    }
                }
            }
            if let RxNode::Anchor(a) = item {
                if ctx.at_tail && ctx.allow_barriers {
                    if let Some(mut guard) = trailing_anchor_guard(*a) {
                        let mut all_tail_ok = true;
                        for (off, later) in rest.iter().enumerate() {
                            let (empty, cap_bounds) = self.is_ltm_empty_node(later)?;
                            if empty {
                                bflags.has_cap_bounds |= cap_bounds;
                            } else if immediate_barrier_idx == Some(idx + 1 + off) {
                                bflags.has_tail = true;
                                break;
                            } else if let RxNode::Anchor(a2) = later {
                                if let Some(g2) = trailing_anchor_guard(*a2) {
                                    guard |= g2;
                                } else {
                                    all_tail_ok = false;
                                    break;
                                }
                            } else {
                                all_tail_ok = false;
                                break;
                            }
                        }
                        if all_tail_ok {
                            self.emit_accept_frontier(frontier, ctx.branch_idx, word_guard_with_mode(guard, ctx.flags.ascii))?;
                            return Ok(Vec::new());
                        }
                    }
                }
                return self.emit_tail_guarded_fallback(frontier, eff_ti, ctx.flags, bflags);
            }
            let ti_is_empty = ti_opt.is_some_and(|ti| ti.is_empty);
            let item_at_tail = ctx.at_tail && ti_opt.is_some_and(|ti| ti.is_empty || ti.immediate_lazy);
            let item_outer_stop = if ti_is_empty {
                ctx.outer_stop_first
            } else if let Some(ti) = eff_ti {
                if !ti.is_empty && !ti.only_trailing_guards && !ti.immediate_lazy && !ti.nullable && !ti.has_anchor {
                    Some(StopInfo {
                        mask: ti.first_mask,
                        min_call_depth: ti.min_call_depth,
                        uses_sub_vm: ti.uses_sub_vm,
                        all_ascii: ti.all_ascii,
                    })
                } else {
                    None
                }
            } else {
                None
            };
            let pass_ti = eff_ti.filter(|ti| !ti.is_empty);
            if matches!(item, RxNode::Quant { .. }) {
                let q_ctx = LowerCtx {
                    at_tail: item_at_tail,
                    forbid_cut_alt: idx_forbid_cut_alt,
                    forbid_cut_rule: idx_forbid_cut_rule,
                    outer_stop_first: if ti_is_empty { ctx.outer_stop_first } else { None },
                    prev_word,
                    ..ctx
                };
                frontier = self.build_quant(item, frontier, q_ctx, pass_ti, bflags)?;
            } else {
                let ident_safe_guard = matches!(item, RxNode::Builtin(BuiltinClass::Ident))
                    && !self.name_to_id.contains_key("ident")
                    && ctx.at_tail
                    && ti_opt.is_some_and(|ti| ti.only_trailing_guards && (ti.trailing_guards & !GUARD_IDENT_SAFE_MASK) == 0);
                let item_ctx = LowerCtx {
                    at_tail: ident_safe_guard || item_at_tail,
                    in_seq: true,
                    forbid_cut_alt: idx_forbid_cut_alt,
                    forbid_cut_rule: idx_forbid_cut_rule,
                    outer_stop_first: if ident_safe_guard { None } else { item_outer_stop },
                    prev_word,
                    ..ctx
                };
                frontier = self.build_node(item, frontier, item_ctx, pass_ti, bflags)?;
            }
            if frontier.is_empty() {
                if idx + 1 < eff_len {
                    if let Some(ti) = ti_opt {
                        if ti.immediate_lazy {
                            if !ctx.allow_barriers {
                                return Err(BuildAbort::Rejected(DfaRejectReason::AmbiguousNonTail {
                                    detail: "lazy-barrier-non-tail",
                                }));
                            }
                            bflags.has_tail = true;
                        } else if !ti.is_empty {
                            bflags.has_tail = true;
                        }
                        bflags.has_cap_bounds |= ti.trailing_cap_bounds;
                    } else {
                        bflags.has_tail = true;
                    }
                } else if eff_len < items.len() {
                    bflags.has_tail = true;
                }
                return Ok(frontier);
            }
            let (item_empty, _) = self.is_ltm_empty_node(item)?;
            if !item_empty {
                prev_word = infer_prev_word_class(item, ctx.flags, self.name_to_id, self.budget)?;
            }
        }
        Ok(frontier)
    }

    fn classify_sep_item<'n>(
        &mut self,
        mut node: &'n RxNode,
        mut flags: RegexFlags,
        stop_mask: UnitMask,
    ) -> BuildRes<Option<SepItemPlan<'n>>> {
        let (mut has_pos_cap, mut has_named_cap) = (false, false);
        for _ in 0..=6 {
            self.budget.step()?;
            match node {
                RxNode::PosCapture(_, inner) => { has_pos_cap = true; node = inner; }
                RxNode::NamedCapture(_, inner) => { has_named_cap = true; node = inner; }
                RxNode::WithFlags { flags: f2, body } => { flags = *f2; node = body; }
                RxNode::Seq(xs) if xs.len() == 1 => { node = &xs[0]; }
                _ => {
                    let (kind, has_greedy_var_quant) = match node {
                        RxNode::Literal(s) if !s.is_empty() => {
                            if !flags.ascii
                                && (flags.ignore_case || !literal_is_dfa_safe_budgeted(s, self.budget)?)
                            {
                                return Ok(None);
                            }
                            (SepItemKind::Literal(s.as_str()), false)
                        }
                        RxNode::AnyChar | RxNode::NotNewline | RxNode::LogicalNewline
                        | RxNode::CharBuiltin(_) | RxNode::NegBuiltin(_)
                        | RxNode::Class(_) | RxNode::CompositeClass(_) => {
                            let Some(spec) = self.classify_single_unit(node, flags)? else { return Ok(None); };
                            (SepItemKind::Single(spec), false)
                        }
                        RxNode::Builtin(cls) if !self.name_to_id.contains_key(builtin_class_name(*cls)) => {
                            if *cls == BuiltinClass::Ident {
                                let word_spec = self.single_unit_for_builtin(BuiltinClass::Word, false, flags)?;
                                if !word_spec.unit_mask.disjoint(stop_mask) { return Ok(None); }
                                (SepItemKind::Ident(word_spec), false)
                            } else if cls.is_single_char() {
                                (SepItemKind::Single(self.single_unit_for_builtin(*cls, false, flags)?), false)
                            } else {
                                return Ok(None);
                            }
                        }
                        RxNode::Quant { body, min, max, mode, sep: None, trailing_sep: false, .. }
                            if *mode != QuantMode::Lazy
                                && *min >= 1
                                && *min <= MAX_QUANT_UNROLL
                                && max.is_none_or(|m| m >= *min && m <= MAX_QUANT_UNROLL) =>
                        {
                            let Some(spec) = self.classify_single_unit(body, flags)? else { return Ok(None); };
                            if *max != Some(*min) && !spec.unit_mask.disjoint(stop_mask) {
                                return Ok(None);
                            }
                            (
                                SepItemKind::SingleQuant { spec, min: *min, max: *max },
                                *mode == QuantMode::Greedy && *max != Some(*min),
                            )
                        }
                        _ => return Ok(None),
                    };
                    return Ok(Some(SepItemPlan { kind, flags, has_pos_cap, has_named_cap, has_greedy_var_quant }));
                }
            }
        }
        Ok(None)
    }

    fn emit_sep_item(
        &mut self,
        plan: &SepItemPlan<'_>,
        frontier: Vec<(u16, LitState)>,
        bflags: &mut BranchFlags,
    ) -> BuildRes<Vec<(u16, LitState)>> {
        self.budget.step()?;
        self.all_ascii_mode &= plan.flags.ascii;
        bflags.has_pos_cap |= plan.has_pos_cap;
        bflags.has_named_cap |= plan.has_named_cap;
        bflags.has_greedy_var_quant |= plan.has_greedy_var_quant;
        match &plan.kind {
            SepItemKind::Literal(s) => {
                let out = self.emit_literal_frontier(s, frontier, plan.flags, bflags)?;
                if out.is_empty() {
                    Err(BuildAbort::Rejected(DfaRejectReason::UnsupportedNode {
                        kind: "separator-literal-fallback",
                    }))
                } else {
                    self.freeze_frontier(out)
                }
            }
            SepItemKind::Single(spec) => self.emit_single_unit_frontier(frontier, spec),
            SepItemKind::Ident(word_spec) => {
                let first_spec = ident_first_spec(plan.flags.ascii);
                let after = self.emit_single_unit_frontier(frontier, &first_spec)?;
                self.build_single_unit_quant(after, word_spec, 0, None)
            }
            SepItemKind::SingleQuant { spec, min, max } => {
                self.build_single_unit_quant(frontier, spec, *min, *max)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn build_sep_quant(
        &mut self,
        body: &RxNode,
        sep: &RxNode,
        min: usize,
        max: Option<usize>,
        mode: QuantMode,
        trailing_sep: bool,
        frontier: Vec<(u16, LitState)>,
        ctx: LowerCtx,
        tail_info: Option<TailInfo>,
        bflags: &mut BranchFlags,
    ) -> BuildRes<Vec<(u16, LitState)>> {
        if ctx.forbid_ambiguous || min > MAX_QUANT_UNROLL || max.is_some_and(|m| m > MAX_QUANT_UNROLL) {
            return self.emit_fallback_frontier(frontier, bflags);
        }
        let (Some(b_info), Some(s_info)) = (
            self.conservative_first_info(body, ctx.flags, 0)?,
            self.conservative_first_info(sep, ctx.flags, 0)?,
        ) else {
            return self.emit_fallback_frontier(frontier, bflags);
        };
        let (b_mask, s_mask) = (b_info.mask, s_info.mask);
        if b_info.nullable
            || s_info.nullable
            || b_info.barrier_at_zero
            || s_info.barrier_at_zero
            || b_info.has_anchor
            || s_info.has_anchor
            || !b_mask.disjoint(s_mask)
        {
            return self.emit_fallback_frontier(frontier, bflags);
        }
        let tail_stop = if ctx.at_tail {
            UnitMask::EMPTY
        } else {
            match tail_info {
                Some(ti) if !ti.is_empty && !ti.only_trailing_guards && !ti.immediate_lazy && !ti.nullable && !ti.has_anchor
                    && b_mask.disjoint(ti.first_mask) && s_mask.disjoint(ti.first_mask) =>
                {
                    ti.first_mask
                }
                _ => {
                    if min >= 1 {
                        self.note_first_analysis(b_info, ctx.inline_depth)?;
                    }
                    let fs = FirstSet { ascii_mask: b_mask.ascii, matches_non_ascii: b_mask.non_ascii, nullable: min == 0 };
                    let eff_flags = RegexFlags { ascii: ctx.flags.ascii && b_info.all_ascii, ..ctx.flags };
                    return self.emit_guarded_fallback_frontier(frontier, fs, eff_flags, bflags);
                }
            }
        };
        let body_stop = s_mask.union(tail_stop);
        let sep_stop = b_mask.union(tail_stop);
        let (Some(body_plan), Some(sep_plan)) = (
            self.classify_sep_item(body, ctx.flags, body_stop)?,
            self.classify_sep_item(sep, ctx.flags, sep_stop)?,
        ) else {
            if min >= 1 {
                self.note_first_analysis(b_info, ctx.inline_depth)?;
            }
            let fs = FirstSet { ascii_mask: b_mask.ascii, matches_non_ascii: b_mask.non_ascii, nullable: min == 0 };
            let eff_flags = RegexFlags { ascii: ctx.flags.ascii && b_info.all_ascii, ..ctx.flags };
            return self.emit_guarded_fallback_frontier(frontier, fs, eff_flags, bflags);
        };

        if mode == QuantMode::Greedy && (max != Some(min) || trailing_sep) {
            bflags.has_greedy_var_quant = true;
        }
        let frozen = self.freeze_frontier(frontier)?;
        let mut all_out: Vec<(u16, LitState)> = Vec::new();
        for (start_node, ls) in frozen {
            let exit = self.alloc_node()?;
            if min == 0 {
                // Count 0 path (never allows trailing separator under `%%`).
                self.link_eps(start_node, exit)?;
            }
            // Build mandatory first body (`count = 1`).
            let first_entry = self.alloc_node()?;
            self.link_eps(start_node, first_entry)?;
            let mut cur_fr = self.emit_sep_item(&body_plan, vec![(first_entry, ls)], bflags)?;
            match max {
                None => {
                    // Unroll `min - 1` additional `(sep body)` pairs when `min >= 2`.
                    for _ in 1..min {
                        let after_s = self.emit_sep_item(&sep_plan, cur_fr, bflags)?;
                        cur_fr = self.emit_sep_item(&body_plan, after_s, bflags)?;
                    }
                    // Loop `(sep body)*` with optional trailing `sep` on exit (`count >= 1`).
                    let loop_head = self.alloc_node()?;
                    for (n, _) in cur_fr {
                        self.link_eps(n, loop_head)?;
                    }
                    self.link_eps(loop_head, exit)?;
                    let step_entry = self.alloc_node()?;
                    self.link_eps(loop_head, step_entry)?;
                    let after_s = self.emit_sep_item(&sep_plan, vec![(step_entry, ls)], bflags)?;
                    if trailing_sep {
                        for &(n, _) in &after_s {
                            self.link_eps(n, exit)?;
                        }
                    }
                    let after_b = self.emit_sep_item(&body_plan, after_s, bflags)?;
                    for (n, _) in after_b {
                        self.link_eps(n, loop_head)?;
                    }
                }
                Some(m) => {
                    // `m >= 1` because `max == Some(0)` was already handled before `build_sep_quant`.
                    for k in 1..=m {
                        if k >= min {
                            for &(n, _) in &cur_fr {
                                self.link_eps(n, exit)?;
                            }
                            if trailing_sep && k == m {
                                let t_entry = self.alloc_node()?;
                                for &(n, _) in &cur_fr {
                                    self.link_eps(n, t_entry)?;
                                }
                                let after_ts = self.emit_sep_item(&sep_plan, vec![(t_entry, ls)], bflags)?;
                                for (n, _) in after_ts {
                                    self.link_eps(n, exit)?;
                                }
                            }
                        }
                        if k < m {
                            let after_s = self.emit_sep_item(&sep_plan, cur_fr, bflags)?;
                            if trailing_sep && k >= min {
                                for &(n, _) in &after_s {
                                    self.link_eps(n, exit)?;
                                }
                            }
                            cur_fr = self.emit_sep_item(&body_plan, after_s, bflags)?;
                        }
                    }
                }
            }
            all_out.push((exit, ls));
        }
        self.compact_frontier(all_out)
    }

    fn build_quant(
        &mut self, node: &RxNode, frontier: Vec<(u16, LitState)>, ctx: LowerCtx,
        tail_info: Option<TailInfo>, bflags: &mut BranchFlags,
    ) -> BuildRes<Vec<(u16, LitState)>> {
        let RxNode::Quant { body, min, max, mode, sep, trailing_sep, .. } = node else { unreachable!() };
        let (body, min, max, mode, sep_ref, trailing_sep) = (body.as_ref(), *min, *max, *mode, sep.as_deref(), *trailing_sep);
        if mode == QuantMode::Lazy {
            if !ctx.allow_barriers {
                return self.emit_fallback_frontier(frontier, bflags);
            }
            bflags.has_tail = true;
            self.emit_accept_frontier(frontier, ctx.branch_idx, GUARD_NONE)?;
            return Ok(Vec::new());
        }
        let body_is_fixed_lit = sep_ref.is_none() && !trailing_sep && matches!(body, RxNode::Literal(_)) && max == Some(min);
        if max == Some(0) {
            return if min > 0 { Ok(Vec::new()) } else if body_is_fixed_lit { self.compact_frontier(frontier) } else { self.freeze_frontier(frontier) };
        }
        if max.is_some_and(|m| m < min) { return Ok(Vec::new()); }
        if let Some(s) = sep_ref {
            return self.build_sep_quant(body, s, min, max, mode, trailing_sep, frontier, ctx, tail_info, bflags);
        }
        if trailing_sep {
            return self.emit_fallback_frontier(frontier, bflags);
        }
        if min > MAX_QUANT_UNROLL || max.is_some_and(|m| m > MAX_QUANT_UNROLL) {
            self.note_fallback_reason(DfaRejectReason::QuantUnrollLimit {
                limit: MAX_QUANT_UNROLL,
            });
            if min >= 1 {
                if let Some(bi) = self.conservative_first_info(body, ctx.flags, 0)? {
                    if !bi.nullable && !bi.barrier_at_zero {
                        self.note_first_analysis(bi, ctx.inline_depth)?;
                        let fs = FirstSet { ascii_mask: bi.mask.ascii, matches_non_ascii: bi.mask.non_ascii, nullable: false };
                        let eff_flags = RegexFlags { ascii: ctx.flags.ascii && bi.all_ascii, ..ctx.flags };
                        return self.emit_guarded_fallback_frontier(frontier, fs, eff_flags, bflags);
                    }
                }
            }
            return self.emit_fallback_frontier(frontier, bflags);
        }

        if max == Some(min) {
            let mut cur = if body_is_fixed_lit { self.compact_frontier(frontier)? } else { self.freeze_frontier(frontier)? };
            for rep in 0..min {
                let rep_at_tail = ctx.at_tail && rep + 1 == min;
                let rep_ctx = LowerCtx { at_tail: rep_at_tail, in_seq: false, forbid_ambiguous: ctx.forbid_ambiguous || !rep_at_tail, allow_barriers: false, outer_stop_first: None, ..ctx };
                cur = self.build_node(body, cur, rep_ctx, None, bflags)?;
            }
            return self.compact_frontier(cur);
        }

        let single_unit = self.classify_quant_unit(body, ctx.flags, bflags)?;
        if ctx.forbid_ambiguous {
            let (Some(spec), Some(outer_stop)) = (single_unit, ctx.outer_stop_first) else {
                return self.emit_fallback_frontier(frontier, bflags);
            };
            if mode != QuantMode::Ratchet || !ctx.allow_barriers || ctx.at_tail || !spec.unit_mask.disjoint(outer_stop.mask) {
                return self.emit_fallback_frontier(frontier, bflags);
            }
            self.max_call_depth = self.max_call_depth.max(outer_stop.min_call_depth);
            self.uses_sub_vm |= outer_stop.uses_sub_vm;
            self.all_ascii_mode &= outer_stop.all_ascii;
            let frozen = self.freeze_frontier(frontier)?;
            bflags.has_tail = true;
            let mut out = Vec::with_capacity(frozen.len());
            for (start_node, ls) in frozen {
                let mut cur = self.unroll_single_unit(start_node, min, &spec)?;
                out.push((cur, ls));
                let acc = DfaAccept { branch_idx: ctx.branch_idx, lit_prefix: ls.lit_prefix(), guard: GUARD_NONE };
                if let Some(m) = max {
                    for _ in min..m {
                        let nxt = self.alloc_node()?;
                        self.emit_single_unit(cur, nxt, &spec)?;
                        self.emit_accept(nxt, acc)?;
                        cur = nxt;
                    }
                } else {
                    let plus1 = self.alloc_node()?;
                    self.emit_single_unit(cur, plus1, &spec)?;
                    self.emit_accept(plus1, acc)?;
                    self.emit_single_unit(plus1, plus1, &spec)?;
                }
            }
            return self.compact_frontier(out);
        }

        if mode == QuantMode::Greedy { bflags.has_greedy_var_quant = true; }
        if let Some(spec) = single_unit {
            if mode == QuantMode::Ratchet && !ctx.at_tail {
                let ok_non_tail = match tail_info {
                    Some(ti) if ti.only_trailing_guards => {
                        let word_mask = BUILTIN_ASCII_MASK[BuiltinClass::Word as usize];
                        ti.trailing_guards == GUARD_RIGHT_WORD_BOUNDARY
                            && !spec.unit_mask.non_ascii
                            && (spec.unit_mask.ascii & !word_mask) == 0
                    }
                    Some(ti) => ti.immediate_lazy || (spec.unit_mask.disjoint(ti.first_mask) && !(ti.nullable && ti.has_anchor)),
                    None => ctx.outer_stop_first.is_some_and(|stop| spec.unit_mask.disjoint(stop.mask)),
                };
                if !ok_non_tail {
                    return self.emit_fallback_frontier(frontier, bflags);
                }
            }
            return self.build_single_unit_quant(frontier, &spec, min, max);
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
            out.extend(self.build_node(body, body_in, opt_ctx, None, bflags)?);
            return self.compact_frontier(out);
        }
        if min >= 1 {
            if let Some(bi) = self.conservative_first_info(body, ctx.flags, 0)? {
                if !bi.nullable && !bi.barrier_at_zero {
                    self.note_first_analysis(bi, ctx.inline_depth)?;
                    let fs = FirstSet { ascii_mask: bi.mask.ascii, matches_non_ascii: bi.mask.non_ascii, nullable: false };
                    let eff_flags = RegexFlags { ascii: ctx.flags.ascii && bi.all_ascii, ..ctx.flags };
                    return self.emit_guarded_fallback_frontier(frontier, fs, eff_flags, bflags);
                }
            }
        }
        self.emit_fallback_frontier(frontier, bflags)
    }

    fn build_single_unit_quant(
        &mut self, frontier: Vec<(u16, LitState)>, spec: &SingleUnitSpec,
        min: usize, max: Option<usize>,
    ) -> BuildRes<Vec<(u16, LitState)>> {
        let frozen = self.freeze_frontier(frontier)?;
        let mut out = Vec::with_capacity(frozen.len());
        for (start_node, ls) in frozen {
            let mut cur = self.unroll_single_unit(start_node, min, spec)?;
            match max {
                None => {
                    let (loop_split, body_entry, exit) = (self.alloc_node()?, self.alloc_node()?, self.alloc_node()?);
                    self.link_eps(cur, loop_split)?;
                    self.link_eps(loop_split, body_entry)?;
                    self.link_eps(loop_split, exit)?;
                    self.emit_single_unit(body_entry, loop_split, spec)?;
                    out.push((exit, ls));
                }
                Some(m) => {
                    let exit = self.alloc_node()?;
                    self.link_eps(cur, exit)?;
                    for _ in min..m {
                        let nxt = self.alloc_node()?;
                        self.emit_single_unit(cur, nxt, spec)?;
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

type ByteClassTable = ([u8; 256], [u8; 256], u16);

/// Step-metered byte equivalence-class partition over `0..=255`.
fn build_byte_classes(nodes: &[NfaNode], refine_lf: bool, budget: &mut DfaSiteBudget<'_>) -> BuildRes<ByteClassTable> {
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

    if refine_lf {
        refine(&mut classes, &mut num_classes, ByteSet256::single(b'\n'), budget)?;
    }
    for node in nodes {
        if let Some((mask, _)) = node.trans { refine(&mut classes, &mut num_classes, mask, budget)?; }
    }

    let (mut byte_classes, mut rep_bytes) = ([0u8; 256], [0u8; 256]);
    for ci in 0..num_classes {
        if (ci & 63) == 0 { budget.step()?; }
        let rep = ByteSet256(classes[ci]).first_byte().unwrap_or(0);
        rep_bytes[ci] = rep;
        for (wi, &word) in classes[ci].iter().enumerate() {
            let mut w = word;
            while w != 0 {
                byte_classes[wi * 64 + w.trailing_zeros() as usize] = ci as u8;
                w &= w - 1;
            }
        }
    }
    Ok((byte_classes, rep_bytes, num_classes as u16))
}

/// Computes the epsilon closure of `seeds`, tracking the `forbid_lf` bit in
/// bit 15 of each entry (`NFA_FORBID_LF_BIT`). Returns `Ok(true)` if any
/// reachable NFA node is marked `fallback = true`.
fn eps_closure(
    nodes: &[NfaNode], seeds: &[u16], visited: &mut [u64], stack: &mut Vec<u16>,
    out: &mut Vec<u16>, budget: &mut DfaSiteBudget<'_>,
) -> BuildRes<bool> {
    visited.fill(0);
    stack.clear();
    out.clear();
    let mut has_fallback = false;
    for &raw in seeds {
        let nid = raw & NFA_ID_MASK;
        let flf = ((raw & NFA_FORBID_LF_BIT) != 0) || nodes[nid as usize].forbid_lf;
        let entry = nid | (u16::from(flf) << 15);
        let key = ((nid as usize) << 1) | usize::from(flf);
        let bit = 1u64 << (key & 63);
        if (visited[key >> 6] & bit) == 0 {
            visited[key >> 6] |= bit;
            stack.push(entry);
        }
    }
    let mut popped = 0usize;
    while let Some(entry) = stack.pop() {
        popped += 1;
        if (popped & 63) == 0 { budget.step()?; }
        let nid = entry & NFA_ID_MASK;
        let flf = (entry & NFA_FORBID_LF_BIT) != 0;
        let n = &nodes[nid as usize];
        if n.fallback {
            has_fallback = true;
            continue;
        }
        if n.trans.is_some() || n.accept.is_some() {
            out.push(entry);
        }
        for next in [n.eps1, n.eps2].into_iter().flatten() {
            let next_flf = flf || nodes[next as usize].forbid_lf;
            let next_entry = next | (u16::from(next_flf) << 15);
            let key = ((next as usize) << 1) | usize::from(next_flf);
            let bit = 1u64 << (key & 63);
            if (visited[key >> 6] & bit) == 0 {
                visited[key >> 6] |= bit;
                stack.push(next_entry);
            }
        }
    }
    out.sort_unstable();
    Ok(has_fallback)
}

impl NfaBuilder<'_, '_, '_, '_> {
    fn into_dfa(self, start_node: u16, num_branches: u16, mut branch_meta: Vec<BranchMeta>) -> BuildRes<LtmDfa> {
        use core::mem::size_of;
        let (nodes, all_ascii_mode, has_unicode_icase, max_call_depth, uses_sub_vm, budget) = (
            self.nodes.as_slice(), self.all_ascii_mode, self.has_unicode_icase,
            self.max_call_depth, self.uses_sub_vm, self.budget,
        );
        let any_forbid_lf = nodes.iter().any(|n| n.forbid_lf);
        let (byte_classes, rep_bytes, num_classes) = build_byte_classes(nodes, any_forbid_lf, budget)?;
        let (stride, row_stride) = (num_classes as usize, num_classes as usize + 1);
        debug_assert!((2..=257).contains(&row_stride));
        let row_stride_rcp = 65536u32.div_ceil(row_stride as u32) as u16;

        // `branch_meta` was pre-charged in `compile_dfa_site`.
        budget.charge(size_of::<LtmDfa>(), true)?;
        let (words, accept_nodes) = (
            nodes.len().saturating_mul(2).div_ceil(64).max(1),
            nodes.iter().filter(|n| n.accept.is_some()).count(),
        );
        let acc_buf_cap = accept_nodes.saturating_mul(if any_forbid_lf { 2 } else { 1 });
        let scratch_init = words.saturating_mul(size_of::<u64>())
            .saturating_add(nodes.len().saturating_mul(size_of::<u16>()).saturating_mul(6))
            .saturating_add(acc_buf_cap.saturating_mul(size_of::<DfaAccept>()));
        budget.charge(scratch_init, false)?;

        let mut visited = vec![0u64; words];
        let (mut eps_stack, mut closure_buf, mut move_buf) = (
            Vec::with_capacity(nodes.len().saturating_mul(2)),
            Vec::with_capacity(nodes.len().saturating_mul(2)),
            Vec::with_capacity(nodes.len().saturating_mul(2)),
        );
        let mut acc_buf: Vec<DfaAccept> = Vec::with_capacity(acc_buf_cap);
        type SubsetKey = Rc<[u16]>;
        let mut subset_to_id: BTreeMap<SubsetKey, u16> = BTreeMap::new();
        let mut worklist: Vec<SubsetKey> = Vec::new();
        let (mut transitions, mut state_accepts, mut accept_pool): (Vec<u16>, Vec<(u32, u16)>, Vec<DfaAccept>) = (Vec::new(), Vec::new(), Vec::new());

        let intern_state = |subset: &[u16], map: &mut BTreeMap<SubsetKey, u16>, wl: &mut Vec<SubsetKey>, budget: &mut DfaSiteBudget<'_>| -> BuildRes<u16> {
            if let Some(&id) = map.get(subset) { return Ok(id); }
            let next_count = wl.len() + 1;
            if wl.len() >= MAX_DFA_STATES || next_count.checked_mul(row_stride).is_none_or(|n| n >= DFA_FALLBACK as usize) {
                return Err(BuildAbort::Rejected(DfaRejectReason::DfaStateLimit {
                    limit: MAX_DFA_STATES,
                }));
            }
            let cost = subset.len().saturating_mul(size_of::<u16>())
                .saturating_add(size_of::<SubsetKey>().saturating_mul(2))
                .saturating_add(size_of::<usize>().saturating_mul(2))
                .saturating_add(32);
            budget.charge(cost, false)?;
            reserve_vec_billed(wl, 1, MAX_DFA_STATES, false, budget)?;
            let (id, shared): (u16, SubsetKey) = (wl.len() as u16, Rc::from(subset));
            map.insert(Rc::clone(&shared), id);
            wl.push(shared);
            Ok(id)
        };

        let start_has_fb = eps_closure(nodes, &[start_node], &mut visited, &mut eps_stack, &mut closure_buf, budget)?;
        if start_has_fb {
            return Err(BuildAbort::Rejected(
                self.first_fallback_reason.unwrap_or(DfaRejectReason::AmbiguousNonTail {
                    detail: "start-state-reaches-fallback",
                }),
            ));
        }
        intern_state(&closure_buf, &mut subset_to_id, &mut worklist, budget)?;

        let mut sid = 0usize;
        while sid < worklist.len() {
            budget.step()?;
            acc_buf.clear();
            let mut acc_work = 0usize;
            for &entry in worklist[sid].iter() {
                acc_work += 1;
                let nid = entry & NFA_ID_MASK;
                let flf = (entry & NFA_FORBID_LF_BIT) != 0;
                if let Some(mut acc) = nodes[nid as usize].accept {
                    if flf { acc.guard |= GUARD_NOT_BEFORE_LF; }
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
            let acc_start = u32::try_from(accept_pool.len())
                .map_err(|_| BuildAbort::Rejected(DfaRejectReason::DfaStateLimit { limit: MAX_DFA_STATES }))?;
            let acc_len = u16::try_from(acc_buf.len())
                .map_err(|_| BuildAbort::Rejected(DfaRejectReason::DfaStateLimit { limit: MAX_DFA_STATES }))?;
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
                let rep = rep_bytes[ci];
                move_buf.clear();
                for (ni, &entry) in worklist[sid].iter().enumerate() {
                    if (ni & 63) == 63 { budget.step()?; }
                    let nid = entry & NFA_ID_MASK;
                    let flf = (entry & NFA_FORBID_LF_BIT) != 0;
                    if flf && rep == b'\n' { continue; }
                    if let Some((mask, target)) = nodes[nid as usize].trans {
                        if mask.contains(rep) { move_buf.push(target); }
                    }
                }
                if move_buf.is_empty() { continue; }
                let next_has_fb = eps_closure(nodes, &move_buf, &mut visited, &mut eps_stack, &mut closure_buf, budget)?;
                if next_has_fb {
                    transitions[row_body + ci] = DFA_FALLBACK;
                    continue;
                }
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
            byte_classes, num_classes, row_stride_rcp, transitions, state_accepts, accept_pool, branch_meta,
            pure_single_byte_mask, pure_single_byte_mask_cst, num_branches, all_ascii_mode,
            has_unicode_icase, max_call_depth, uses_sub_vm,
        })
    }
}

pub(super) enum DfaSiteKind<'a> {
    Proto(&'a [RuleId]),
    Alt { owner_rid: RuleId, active_flags: RegexFlags, branches: &'a [RxNode] },
}

#[allow(clippy::too_many_arguments)]
pub(super) fn compile_dfa_site(
    rules: &[CompiledRule], name_to_id: &BTreeMap<String, RuleId>, site: DfaSiteKind<'_>,
    dfa_bytes_used: usize, compiler_rem_alloc: Option<usize>, step_budget: &mut usize, tick_stride: usize,
    cache: &mut DfaCompileCache,
) -> Result<Result<LtmDfa, DfaRejectReason>, RegexRuntimeError> {
    let branch_count = match site { DfaSiteKind::Proto(c) => c.len(), DfaSiteKind::Alt { branches, .. } => branches.len() };
    if !(2..=MAX_DFA_BRANCHES).contains(&branch_count) {
        return Ok(Err(DfaRejectReason::BranchCountOutOfRange { count: branch_count }));
    }
    let mut budget = DfaSiteBudget::new(step_budget, tick_stride, dfa_bytes_used, compiler_rem_alloc);
    let res: BuildRes<LtmDfa> = (|| {
        budget.charge(branch_count.saturating_mul(core::mem::size_of::<BranchMeta>()), true)?;
        let mut branch_meta = Vec::with_capacity(branch_count);
        let base_depth = u8::from(matches!(site, DfaSiteKind::Proto(_)));
        let overridden_builtin_mask = cache.overridden_builtin_mask;
        let mut builder = NfaBuilder::new(
            rules,
            name_to_id,
            &mut budget,
            Some(cache),
            base_depth,
            overridden_builtin_mask,
        );
        let root = builder.alloc_node()?;
        for bi in 0..branch_count {
            let (visit_rid, branch_node, branch_flags, owner_has_backrefs, owner_has_named_backrefs, owner_builtin_br_mask, proto_cid) = match site {
                DfaSiteKind::Proto(cands) => {
                    let (cid, cr) = (cands[bi], &rules[cands[bi].0 as usize]);
                    if !cr.program.params.is_empty() {
                        return Err(BuildAbort::Rejected(DfaRejectReason::ParameterizedCandidate {
                            rule: cr.name.clone(),
                        }));
                    }
                    (cid, &cr.program.root, cr.program.flags, cr.program.has_backrefs, cr.program.has_named_backrefs, cr.program.builtin_br_mask, Some(cid))
                }
                DfaSiteKind::Alt { owner_rid, active_flags, branches } => {
                    let owner = &rules[owner_rid.0 as usize];
                    (owner_rid, &branches[bi], active_flags, owner.program.has_backrefs, owner.program.has_named_backrefs, owner.program.builtin_br_mask, None)
                }
            };
            let entry = builder.alloc_node()?;
            builder.link_eps(root, entry)?;
            let mut bflags = BranchFlags::default();
            if node_has_captured_builtin(branch_node, name_to_id, owner_builtin_br_mask, builder.budget)? {
                bflags.has_named_cap = true;
            }
            builder.visiting.clear();
            builder.visiting.push(visit_rid);
            let ctx = LowerCtx {
                flags: branch_flags, branch_idx: bi as u16, at_tail: true, in_seq: false,
                forbid_ambiguous: false, allow_barriers: true, forbid_cut_alt: false,
                forbid_cut_rule: false, outer_stop_first: None, inline_depth: base_depth,
                prev_word: PrevWordClass::Unknown,
            };
            let exits = builder.build_node(branch_node, vec![(entry, LitState::StillLit(0))], ctx, None, &mut bflags)?;
            builder.emit_accept_frontier(exits, bi as u16, GUARD_NONE)?;

            let infallible = !bflags.has_tail && !bflags.has_greedy_var_quant && !bflags.has_non_ratchet_alt;
            let base_pure = infallible && bflags.non_silent_subrules == 0 && !bflags.has_cap_bounds;
            let pure_flat = base_pure
                && !(bflags.has_pos_cap && owner_has_backrefs)
                && !(bflags.has_named_cap && owner_has_named_backrefs);
            let mut flags = (u8::from(infallible) * BRANCH_INFALLIBLE)
                | (u8::from(pure_flat) * BRANCH_PURE_FLAT)
                | (u8::from(base_pure && !bflags.has_pos_cap && !bflags.has_named_cap) * BRANCH_PURE_CST);
            let emit_rule = if let Some(cid) = proto_cid {
                cid.0
            } else if infallible && bflags.non_silent_subrules == 1 && !bflags.has_cap_bounds {
                match single_root_subrule(branch_node, name_to_id, builder.budget)? {
                    Some(tid)
                        if !owner_has_named_backrefs
                            && !(bflags.has_pos_cap && (owner_has_backrefs || rules[tid.0 as usize].program.has_backrefs))
                            && !(bflags.has_named_cap && rules[tid.0 as usize].program.has_named_backrefs) =>
                    {
                        flags |= BRANCH_SINGLE_RULE_SPAN;
                        tid.0
                    }
                    _ => EMIT_RULE_NONE,
                }
            } else { EMIT_RULE_NONE };
            branch_meta.push(BranchMeta { flags, emit_rule });
        }
        builder.into_dfa(root, branch_count as u16, branch_meta)
    })();
    match res {
        Ok(dfa) => Ok(Ok(dfa)),
        Err(BuildAbort::Rejected(reason)) => Ok(Err(reason)),
        Err(BuildAbort::Fatal(e)) => Err(e),
    }
}
