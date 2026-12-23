//! Zero-dependency, `no_std`-compatible Unicode 17.0.0 UAX #15 normalization
//! (`NFC`, `NFD`, `NFKC`, `NFKD`), canonical equivalence/ordering, and
//! Unicode §3.13 canonical caseless folding (`toNFC(toCasefold(toNFD(x)))`).
//!
//! Security & performance design:
//! - Uses a 32-scalar stack buffer per combining cluster with metered heap spill
//!   for pathological combining sequences (Zalgo / Unicode 16.0 Tulu-Tigalari /
//!   Gurung Khema / Kirat Rai `NFC_QC=Maybe` chains).
//! - Canonical reordering uses in-place insertion sort for small clusters
//!   (`<= 32` scalars, zero heap alloc) and strictly O(N + 256) stable counting
//!   sort over `CCC` (`1..=255`) for spilled clusters (zero O(N^2) DoS).
//! - Composition is single-pass O(N) with zero multi-pass quadratic blowup.
//! - Every scalar step and heap allocation is metered against caller budgets.

use alloc::{string::String, vec, vec::Vec};
use core::cmp::Ordering;

use super::norm_tables::{
    CANON_COMP_BMP, CANON_COMP_FULL, CANON_DECOMP_1_BMP, CANON_DECOMP_1_FULL, CANON_DECOMP_2_BMP,
    CANON_DECOMP_2_FULL, CCC_BMP_RUNS, CCC_SMP_RUNS, COMPAT_IDX_BMP, COMPAT_IDX_FULL,
    COMPAT_POOL_BMP, COMPAT_POOL_FULL, NFC_QC_RUNS,
};
use crate::regex::FoldedChars;

const S_BASE: u32 = 0xAC00;
const L_BASE: u32 = 0x1100;
const V_BASE: u32 = 0x1161;
const T_BASE: u32 = 0x11A7;
const L_COUNT: u32 = 19;
const V_COUNT: u32 = 21;
const T_COUNT: u32 = 28;
const N_COUNT: u32 = V_COUNT * T_COUNT; // 588
const S_COUNT: u32 = L_COUNT * N_COUNT; // 11172

/// Resource budget failure during bounded Unicode normalization.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NormError {
    StepBudgetExceeded,
    MemoryBudgetExceeded,
}

/// Official Unicode 17.0 `NFC_Quick_Check` (`NFC_QC`) property value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NfcQuickCheck {
    Yes,
    No,
    Maybe,
}

/// Returns the Unicode 17.0 Canonical Combining Class (`CCC`, `0..=255`) of `ch`.
#[inline]
pub fn canonical_combining_class(ch: char) -> u8 {
    let cp = ch as u32;
    if cp < 0x0300 {
        return 0;
    }
    if cp <= 0xFFFF {
        let key = cp as u16;
        match CCC_BMP_RUNS.binary_search_by(|&(lo, hi, _)| {
            if key < lo {
                Ordering::Greater
            } else if key > hi {
                Ordering::Less
            } else {
                Ordering::Equal
            }
        }) {
            Ok(i) => CCC_BMP_RUNS[i].2,
            Err(_) => 0,
        }
    } else {
        match CCC_SMP_RUNS.binary_search_by(|&(lo, hi, _)| {
            if cp < lo {
                Ordering::Greater
            } else if cp > hi {
                Ordering::Less
            } else {
                Ordering::Equal
            }
        }) {
            Ok(i) => CCC_SMP_RUNS[i].2,
            Err(_) => 0,
        }
    }
}

/// Returns the official Unicode 17.0 `NFC_Quick_Check` value for `ch`.
#[inline]
pub fn nfc_quick_check(ch: char) -> NfcQuickCheck {
    let cp = ch as u32;
    if cp < 0x0300 {
        return NfcQuickCheck::Yes;
    }
    match NFC_QC_RUNS.binary_search_by(|&(lo, hi, _)| {
        if cp < lo {
            Ordering::Greater
        } else if cp > hi {
            Ordering::Less
        } else {
            Ordering::Equal
        }
    }) {
        Ok(i) => {
            if NFC_QC_RUNS[i].2 == 0 {
                NfcQuickCheck::No
            } else {
                NfcQuickCheck::Maybe
            }
        }
        Err(_) => NfcQuickCheck::Yes,
    }
}

#[inline]
fn is_hangul_syllable(cp: u32) -> bool {
    (S_BASE..S_BASE + S_COUNT).contains(&cp)
}

#[inline]
pub fn canon_decomp_1(ch: char) -> Option<char> {
    let cp = ch as u32;
    if cp < 0x0080 {
        return None;
    }
    if cp <= 0xFFFF {
        let key = cp as u16;
        if let Ok(i) = CANON_DECOMP_1_BMP.binary_search_by_key(&key, |&(k, _)| k) {
            return char::from_u32(CANON_DECOMP_1_BMP[i].1 as u32);
        }
    }
    if let Ok(i) = CANON_DECOMP_1_FULL.binary_search_by_key(&cp, |&(k, _)| k) {
        return char::from_u32(CANON_DECOMP_1_FULL[i].1);
    }
    None
}

#[inline]
pub fn canon_decomp_2(ch: char) -> Option<(char, char)> {
    let cp = ch as u32;
    if cp < 0x0080 {
        return None;
    }
    if cp <= 0xFFFF {
        let key = cp as u16;
        if let Ok(i) = CANON_DECOMP_2_BMP.binary_search_by_key(&key, |&(k, _, _)| k) {
            let (_, a, b) = CANON_DECOMP_2_BMP[i];
            return Some((char::from_u32(a as u32)?, char::from_u32(b as u32)?));
        }
    }
    if let Ok(i) = CANON_DECOMP_2_FULL.binary_search_by_key(&cp, |&(k, _, _)| k) {
        let (_, a, b) = CANON_DECOMP_2_FULL[i];
        return Some((char::from_u32(a)?, char::from_u32(b)?));
    }
    None
}

/// Composes a canonical primary composite `(a, b) -> composed` (including Hangul L+V and LV+T).
#[inline]
pub fn compose_pair(a: char, b: char) -> Option<char> {
    let ac = a as u32;
    let bc = b as u32;
    // Hangul L + V -> LV
    if (L_BASE..L_BASE + L_COUNT).contains(&ac) && (V_BASE..V_BASE + V_COUNT).contains(&bc) {
        let s = S_BASE + ((ac - L_BASE) * V_COUNT + (bc - V_BASE)) * T_COUNT;
        return char::from_u32(s);
    }
    // Hangul LV + T -> LVT
    if is_hangul_syllable(ac)
        && (ac - S_BASE) % T_COUNT == 0
        && bc > T_BASE
        && bc < T_BASE + T_COUNT
    {
        return char::from_u32(ac + (bc - T_BASE));
    }
    if ac <= 0xFFFF && bc <= 0xFFFF {
        let key = (ac as u16, bc as u16);
        if let Ok(i) = CANON_COMP_BMP.binary_search_by_key(&key, |&(k0, k1, _)| (k0, k1)) {
            return char::from_u32(CANON_COMP_BMP[i].2 as u32);
        }
    }
    let key = (ac, bc);
    if let Ok(i) = CANON_COMP_FULL.binary_search_by_key(&key, |&(k0, k1, _)| (k0, k1)) {
        return char::from_u32(CANON_COMP_FULL[i].2);
    }
    None
}

/// Decomposes a single scalar into a caller-supplied 20-char stack buffer
/// (max NFKD expansion in Unicode 17.0 is 18 scalars; max NFD is 6).
#[inline]
fn decompose_scalar(ch: char, compat: bool, out: &mut [char; 20], len: &mut usize) {
    let cp = ch as u32;
    if cp < 0x0080 {
        if *len < out.len() {
            out[*len] = ch;
            *len += 1;
        }
        return;
    }
    if is_hangul_syllable(cp) {
        let s_idx = cp - S_BASE;
        let l = L_BASE + s_idx / N_COUNT;
        let v = V_BASE + (s_idx % N_COUNT) / T_COUNT;
        let t = T_BASE + (s_idx % T_COUNT);
        if let (Some(lc), Some(vc)) = (char::from_u32(l), char::from_u32(v)) {
            if *len + 2 <= out.len() {
                out[*len] = lc;
                out[*len + 1] = vc;
                *len += 2;
            }
            if t != T_BASE {
                if let Some(tc) = char::from_u32(t) {
                    if *len < out.len() {
                        out[*len] = tc;
                        *len += 1;
                    }
                }
            }
        }
        return;
    }
    if let Some(target) = canon_decomp_1(ch) {
        decompose_scalar(target, compat, out, len);
        return;
    }
    if let Some((a, b)) = canon_decomp_2(ch) {
        decompose_scalar(a, compat, out, len);
        decompose_scalar(b, compat, out, len);
        return;
    }
    if compat {
        if cp <= 0xFFFF {
            let key = cp as u16;
            if let Ok(i) = COMPAT_IDX_BMP.binary_search_by_key(&key, |&(k, _, _)| k) {
                let (_, off, cnt) = COMPAT_IDX_BMP[i];
                let slice = &COMPAT_POOL_BMP[off as usize..off as usize + cnt as usize];
                for &u in slice {
                    if let Some(c) = char::from_u32(u as u32) {
                        if *len < out.len() {
                            out[*len] = c;
                            *len += 1;
                        }
                    }
                }
                return;
            }
        }
        if let Ok(i) = COMPAT_IDX_FULL.binary_search_by_key(&cp, |&(k, _, _)| k) {
            let (_, off, cnt) = COMPAT_IDX_FULL[i];
            let slice = &COMPAT_POOL_FULL[off as usize..off as usize + cnt as usize];
            for &u in slice {
                if let Some(c) = char::from_u32(u) {
                    if *len < out.len() {
                        out[*len] = c;
                        *len += 1;
                    }
                }
            }
            return;
        }
    }
    if *len < out.len() {
        out[*len] = ch;
        *len += 1;
    }
}

/// 32-scalar stack buffer with metered heap spill for combining clusters.
struct ClusterBuf {
    stack: [(char, u8); 32],
    stack_len: usize,
    heap: Option<Vec<(char, u8)>>,
}

impl ClusterBuf {
    #[inline]
    fn new() -> Self {
        ClusterBuf {
            stack: [('\0', 0); 32],
            stack_len: 0,
            heap: None,
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        match &self.heap {
            Some(v) => v.is_empty(),
            None => self.stack_len == 0,
        }
    }

    #[inline]
    fn clear(&mut self) {
        self.stack_len = 0;
        if let Some(v) = &mut self.heap {
            v.clear();
        }
    }

    #[inline]
    fn as_mut_slice(&mut self) -> &mut [(char, u8)] {
        match &mut self.heap {
            Some(v) => v.as_mut_slice(),
            None => &mut self.stack[..self.stack_len],
        }
    }

    #[inline]
    fn push(
        &mut self,
        ch: char,
        ccc: u8,
        max_bytes: usize,
        used_bytes: usize,
    ) -> Result<(), NormError> {
        if let Some(v) = &mut self.heap {
            let needed = (v.len() + 1).saturating_mul(core::mem::size_of::<(char, u8)>());
            if used_bytes.saturating_add(needed) > max_bytes {
                return Err(NormError::MemoryBudgetExceeded);
            }
            v.push((ch, ccc));
            return Ok(());
        }
        if self.stack_len < self.stack.len() {
            self.stack[self.stack_len] = (ch, ccc);
            self.stack_len += 1;
            return Ok(());
        }
        // Spill cleanly to metered heap buffer.
        let initial_bytes = 64usize.saturating_mul(core::mem::size_of::<(char, u8)>());
        if used_bytes.saturating_add(initial_bytes) > max_bytes {
            return Err(NormError::MemoryBudgetExceeded);
        }
        let mut v = Vec::with_capacity(64);
        v.extend_from_slice(&self.stack[..self.stack_len]);
        v.push((ch, ccc));
        self.stack_len = 0;
        self.heap = Some(v);
        Ok(())
    }

    /// Canonically sorts runs of non-zero CCC scalars stably.
    /// Small runs (`<= 32`) use zero-alloc insertion sort; large spilled runs
    /// use O(N + 256) stable counting sort to prevent O(N^2) Zalgo DoS.
    fn canonical_sort(
        &mut self,
        step_budget: &mut usize,
        max_bytes: usize,
        used_bytes: usize,
    ) -> Result<(), NormError> {
        let slice = self.as_mut_slice();
        let n = slice.len();
        let mut i = 0usize;
        while i < n {
            // Skip starters (`ccc == 0`).
            if slice[i].1 == 0 {
                i += 1;
                continue;
            }
            let run_start = i;
            let mut already_sorted = true;
            let mut prev_ccc = slice[i].1;
            i += 1;
            while i < n && slice[i].1 != 0 {
                let c = slice[i].1;
                if c < prev_ccc {
                    already_sorted = false;
                }
                prev_ccc = c;
                i += 1;
            }
            if already_sorted {
                continue;
            }
            let run = &mut slice[run_start..i];
            let run_len = run.len();
            let steps = (run_len / 16).max(1);
            if *step_budget < steps {
                *step_budget = 0;
                return Err(NormError::StepBudgetExceeded);
            }
            *step_budget -= steps;

            if run_len <= 32 {
                // Zero-allocation stable insertion sort for normal runs.
                for k in 1..run_len {
                    let cur = run[k];
                    let mut j = k;
                    while j > 0 && run[j - 1].1 > cur.1 {
                        run[j] = run[j - 1];
                        j -= 1;
                    }
                    run[j] = cur;
                }
            } else {
                // Strictly O(N + 256) stable counting sort over CCC (1..=255).
                let tmp_bytes = run_len.saturating_mul(core::mem::size_of::<(char, u8)>());
                if used_bytes.saturating_add(tmp_bytes) > max_bytes {
                    return Err(NormError::MemoryBudgetExceeded);
                }
                let mut counts = [0usize; 256];
                for &(_, c) in run.iter() {
                    counts[c as usize] += 1;
                }
                let mut offsets = [0usize; 256];
                let mut acc = 0usize;
                for b in 0..256 {
                    offsets[b] = acc;
                    acc += counts[b];
                }
                let mut sorted = vec![('\0', 0u8); run_len];
                for &item in run.iter() {
                    let dst = offsets[item.1 as usize];
                    sorted[dst] = item;
                    offsets[item.1 as usize] = dst + 1;
                }
                run.copy_from_slice(&sorted);
            }
        }
        Ok(())
    }

    /// Single-pass O(N) canonical composition in place over the sorted cluster.
    fn compose_in_place(&mut self, step_budget: &mut usize) -> Result<(), NormError> {
        let slice = self.as_mut_slice();
        let n = slice.len();
        if n < 2 {
            return Ok(());
        }
        let steps = (n / 32).max(1);
        if *step_budget < steps {
            *step_budget = 0;
            return Err(NormError::StepBudgetExceeded);
        }
        *step_budget -= steps;

        let mut write = 0usize;
        let mut starter_idx: Option<usize> = None;
        let mut last_ccc: i16 = -1;
        for read in 0..n {
            let (ch, ccc) = slice[read];
            if let Some(s_idx) = starter_idx {
                if last_ccc == 0 || last_ccc < ccc as i16 {
                    if let Some(comp) = compose_pair(slice[s_idx].0, ch) {
                        slice[s_idx].0 = comp;
                        continue;
                    }
                }
            }
            if ccc == 0 {
                starter_idx = Some(write);
            }
            slice[write] = (ch, ccc);
            write += 1;
            last_ccc = ccc as i16;
        }
        match &mut self.heap {
            Some(v) => v.truncate(write),
            None => self.stack_len = write,
        }
        Ok(())
    }

    #[inline]
    fn as_slice(&self) -> &[(char, u8)] {
        match &self.heap {
            Some(v) => v.as_slice(),
            None => &self.stack[..self.stack_len],
        }
    }
}

#[inline]
fn charge_step(step_budget: &mut usize, counter: &mut usize) -> Result<(), NormError> {
    *counter += 1;
    if (*counter & 31) == 0 {
        if *step_budget == 0 {
            return Err(NormError::StepBudgetExceeded);
        }
        *step_budget -= 1;
    }
    Ok(())
}

#[inline]
fn push_char_bounded(out: &mut String, ch: char, max_bytes: usize) -> Result<(), NormError> {
    let next = out.len().saturating_add(ch.len_utf8());
    if next > max_bytes {
        return Err(NormError::MemoryBudgetExceeded);
    }
    out.push(ch);
    Ok(())
}

/// Fast O(N) UAX #15 §9 `NFC_Quick_Check` scan (zero allocation).
/// Returns `Yes` (guaranteed NFC), `No` (guaranteed not NFC), or `Maybe`.
pub fn is_nfc_quick(s: &str) -> NfcQuickCheck {
    if s.is_ascii() {
        return NfcQuickCheck::Yes;
    }
    let mut last_ccc = 0u8;
    let mut saw_maybe = false;
    for ch in s.chars() {
        if (ch as u32) < 0x0300 {
            last_ccc = 0;
            continue;
        }
        let ccc = canonical_combining_class(ch);
        if last_ccc > ccc && ccc != 0 {
            return NfcQuickCheck::No;
        }
        match nfc_quick_check(ch) {
            NfcQuickCheck::No => return NfcQuickCheck::No,
            NfcQuickCheck::Maybe => saw_maybe = true,
            NfcQuickCheck::Yes => {}
        }
        last_ccc = ccc;
    }
    if saw_maybe {
        NfcQuickCheck::Maybe
    } else {
        NfcQuickCheck::Yes
    }
}

/// Budgeted 64-byte-chunked ASCII check charging 1 step per full 64-byte chunk
/// before scanning the chunk.
#[inline]
pub(crate) fn bytes_is_ascii_budgeted(bytes: &[u8], step_budget: &mut usize) -> Result<bool, NormError> {
    for chunk in bytes.chunks(64) {
        if chunk.len() == 64 {
            if *step_budget == 0 {
                return Err(NormError::StepBudgetExceeded);
            }
            *step_budget -= 1;
        }
        if !chunk.is_ascii() {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Budgeted 64-byte-chunked byte-slice equality check charging 1 step per full
/// 64-byte chunk before comparing the chunk.
#[inline]
pub(crate) fn bytes_eq_budgeted(a: &[u8], b: &[u8], step_budget: &mut usize) -> Result<bool, NormError> {
    if a.len() != b.len() {
        return Ok(false);
    }
    for (ca, cb) in a.chunks(64).zip(b.chunks(64)) {
        if ca.len() == 64 {
            if *step_budget == 0 {
                return Err(NormError::StepBudgetExceeded);
            }
            *step_budget -= 1;
        }
        if ca != cb {
            return Ok(false);
        }
    }
    Ok(true)
}

fn is_nfc_quick_chars_budgeted(
    s: &str,
    step_budget: &mut usize,
) -> Result<NfcQuickCheck, NormError> {
    let mut last_ccc = 0u8;
    let mut saw_maybe = false;
    let mut count = 0usize;
    for ch in s.chars() {
        charge_step(step_budget, &mut count)?;
        if (ch as u32) < 0x0300 {
            last_ccc = 0;
            continue;
        }
        let ccc = canonical_combining_class(ch);
        if last_ccc > ccc && ccc != 0 {
            return Ok(NfcQuickCheck::No);
        }
        match nfc_quick_check(ch) {
            NfcQuickCheck::No => return Ok(NfcQuickCheck::No),
            NfcQuickCheck::Maybe => saw_maybe = true,
            NfcQuickCheck::Yes => {}
        }
        last_ccc = ccc;
    }
    Ok(if saw_maybe {
        NfcQuickCheck::Maybe
    } else {
        NfcQuickCheck::Yes
    })
}

/// Budgeted UAX #15 §9 `NFC_Quick_Check` scan (zero allocation).
pub fn is_nfc_quick_budgeted(
    s: &str,
    step_budget: &mut usize,
) -> Result<NfcQuickCheck, NormError> {
    if bytes_is_ascii_budgeted(s.as_bytes(), step_budget)? {
        return Ok(NfcQuickCheck::Yes);
    }
    is_nfc_quick_chars_budgeted(s, step_budget)
}

fn flush_cluster(
    buf: &mut ClusterBuf,
    compose: bool,
    out: &mut String,
    step_budget: &mut usize,
    max_bytes: usize,
) -> Result<(), NormError> {
    if buf.is_empty() {
        return Ok(());
    }
    buf.canonical_sort(step_budget, max_bytes, out.len())?;
    if compose {
        buf.compose_in_place(step_budget)?;
    }
    for &(c, _) in buf.as_slice() {
        push_char_bounded(out, c, max_bytes)?;
    }
    buf.clear();
    Ok(())
}

fn normalize_core_budgeted(
    s: &str,
    compat: bool,
    compose: bool,
    step_budget: &mut usize,
    max_bytes: usize,
) -> Result<String, NormError> {
    if bytes_is_ascii_budgeted(s.as_bytes(), step_budget)? {
        if s.len() > max_bytes {
            return Err(NormError::MemoryBudgetExceeded);
        }
        return Ok(String::from(s));
    }
    if !compat && compose && is_nfc_quick_chars_budgeted(s, step_budget)? == NfcQuickCheck::Yes {
        if s.len() > max_bytes {
            return Err(NormError::MemoryBudgetExceeded);
        }
        return Ok(String::from(s));
    }
    let cap = s.len().min(max_bytes).min(4096);
    let mut out = String::with_capacity(cap);
    let mut buf = ClusterBuf::new();
    let mut tmp = ['\0'; 20];
    let mut count = 0usize;

    for ch in s.chars() {
        charge_step(step_budget, &mut count)?;
        let mut tlen = 0usize;
        decompose_scalar(ch, compat, &mut tmp, &mut tlen);
        if tlen == 0 {
            continue;
        }
        let first = tmp[0];
        let first_ccc = canonical_combining_class(first);
        let safe_boundary =
            first_ccc == 0 && (!compose || nfc_quick_check(first) == NfcQuickCheck::Yes);
        if safe_boundary && !buf.is_empty() {
            flush_cluster(&mut buf, compose, &mut out, step_budget, max_bytes)?;
        }
        for &d in &tmp[..tlen] {
            let d_ccc = canonical_combining_class(d);
            buf.push(d, d_ccc, max_bytes, out.len())?;
        }
    }
    flush_cluster(&mut buf, compose, &mut out, step_budget, max_bytes)?;
    Ok(out)
}

/// Normalizes `s` to Unicode 17.0 `NFC` within `step_budget` and `max_bytes`.
pub fn normalize_nfc_budgeted(
    s: &str,
    step_budget: &mut usize,
    max_bytes: usize,
) -> Result<String, NormError> {
    normalize_core_budgeted(s, false, true, step_budget, max_bytes)
}

/// Normalizes `s` to Unicode 17.0 `NFD` within `step_budget` and `max_bytes`.
pub fn normalize_nfd_budgeted(
    s: &str,
    step_budget: &mut usize,
    max_bytes: usize,
) -> Result<String, NormError> {
    normalize_core_budgeted(s, false, false, step_budget, max_bytes)
}

/// Normalizes `s` to Unicode 17.0 `NFKC` within `step_budget` and `max_bytes`.
pub fn normalize_nfkc_budgeted(
    s: &str,
    step_budget: &mut usize,
    max_bytes: usize,
) -> Result<String, NormError> {
    normalize_core_budgeted(s, true, true, step_budget, max_bytes)
}

/// Normalizes `s` to Unicode 17.0 `NFKD` within `step_budget` and `max_bytes`.
pub fn normalize_nfkd_budgeted(
    s: &str,
    step_budget: &mut usize,
    max_bytes: usize,
) -> Result<String, NormError> {
    normalize_core_budgeted(s, true, false, step_budget, max_bytes)
}

/// Exact Unicode 17.0 `is_nfc` check within `step_budget` and `max_bytes`.
/// Zero-allocation fast path when `NFC_QC` resolves to `Yes` or `No`;
/// streams cluster-by-cluster when `Maybe` without allocating a full copy of `s`.
pub fn is_nfc_budgeted(
    s: &str,
    step_budget: &mut usize,
    max_bytes: usize,
) -> Result<bool, NormError> {
    match is_nfc_quick_budgeted(s, step_budget)? {
        NfcQuickCheck::Yes => Ok(true),
        NfcQuickCheck::No => Ok(false),
        NfcQuickCheck::Maybe => {
            let mut buf = ClusterBuf::new();
            let mut tmp = ['\0'; 20];
            let mut count = 0usize;
            let mut verify_chars = s.chars();

            let flush_and_check = |buf: &mut ClusterBuf,
                                   verify: &mut core::str::Chars<'_>,
                                   step_budget: &mut usize|
             -> Result<bool, NormError> {
                if buf.is_empty() {
                    return Ok(true);
                }
                buf.canonical_sort(step_budget, max_bytes, 0)?;
                buf.compose_in_place(step_budget)?;
                for &(c, _) in buf.as_slice() {
                    if verify.next() != Some(c) {
                        return Ok(false);
                    }
                }
                buf.clear();
                Ok(true)
            };

            for ch in s.chars() {
                charge_step(step_budget, &mut count)?;
                let mut tlen = 0usize;
                decompose_scalar(ch, false, &mut tmp, &mut tlen);
                if tlen == 0 {
                    continue;
                }
                let first = tmp[0];
                let first_ccc = canonical_combining_class(first);
                if first_ccc == 0
                    && nfc_quick_check(first) == NfcQuickCheck::Yes
                    && !buf.is_empty()
                    && !flush_and_check(&mut buf, &mut verify_chars, step_budget)?
                {
                    return Ok(false);
                }
                for &d in &tmp[..tlen] {
                    buf.push(d, canonical_combining_class(d), max_bytes, 0)?;
                }
            }
            if !flush_and_check(&mut buf, &mut verify_chars, step_budget)? {
                return Ok(false);
            }
            Ok(verify_chars.next().is_none())
        }
    }
}

/// Unicode 17.0 canonical equivalence (`NFC(a) == NFC(b)`), metered.
pub fn canon_eq_budgeted(
    a: &str,
    b: &str,
    step_budget: &mut usize,
    max_bytes: usize,
) -> Result<bool, NormError> {
    if bytes_eq_budgeted(a.as_bytes(), b.as_bytes(), step_budget)? {
        return Ok(true);
    }
    let qa = is_nfc_quick_budgeted(a, step_budget)?;
    let qb = is_nfc_quick_budgeted(b, step_budget)?;
    if qa == NfcQuickCheck::Yes && qb == NfcQuickCheck::Yes {
        return Ok(false);
    }
    let na = normalize_nfc_budgeted(a, step_budget, max_bytes)?;
    let rem = max_bytes.saturating_sub(na.len());
    let nb = normalize_nfc_budgeted(b, step_budget, rem)?;
    Ok(na == nb)
}

/// Unicode 17.0 canonical lexicographic ordering (`NFC(a).cmp(NFC(b))`), metered.
pub fn canon_cmp_budgeted(
    a: &str,
    b: &str,
    step_budget: &mut usize,
    max_bytes: usize,
) -> Result<Ordering, NormError> {
    if bytes_eq_budgeted(a.as_bytes(), b.as_bytes(), step_budget)? {
        return Ok(Ordering::Equal);
    }
    let qa = is_nfc_quick_budgeted(a, step_budget)?;
    let qb = is_nfc_quick_budgeted(b, step_budget)?;
    if qa == NfcQuickCheck::Yes && qb == NfcQuickCheck::Yes {
        return Ok(a.cmp(b));
    }
    let na = normalize_nfc_budgeted(a, step_budget, max_bytes)?;
    let rem = max_bytes.saturating_sub(na.len());
    let nb = normalize_nfc_budgeted(b, step_budget, rem)?;
    Ok(na.cmp(&nb))
}

/// Unicode 17.0 §3.13 Canonical Caseless Folding: `toNFC(toCasefold(toNFD(s)))`.
///
/// Guarantees canonical equivalence under case folding (e.g. `U+0390` == `"\u{03AA}\u{0301}"`
/// and `U+1F80` == `"\u{03B1}\u{0345}\u{0313}"`), while keeping fast ASCII lowering on
/// ASCII inputs and metering both step and memory budgets.
pub fn canonical_casefold_budgeted(
    s: &str,
    step_budget: &mut usize,
    max_bytes: usize,
) -> Result<String, NormError> {
    if bytes_is_ascii_budgeted(s.as_bytes(), step_budget)? {
        if s.len() > max_bytes {
            return Err(NormError::MemoryBudgetExceeded);
        }
        return Ok(s.to_ascii_lowercase());
    }
    let nfd = normalize_nfd_budgeted(s, step_budget, max_bytes)?;
    let rem = max_bytes.saturating_sub(nfd.len());
    let mut folded = String::with_capacity(nfd.len().min(rem).min(4096));
    let mut count = 0usize;
    for ch in nfd.chars() {
        charge_step(step_budget, &mut count)?;
        let mut fc = FoldedChars::of(ch);
        while let Some(c) = fc.next_char() {
            push_char_bounded(&mut folded, c, rem)?;
        }
    }
    drop(nfd);
    normalize_nfc_budgeted(&folded, step_budget, max_bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn nfc(s: &str) -> String {
        let mut b = 1_000_000;
        normalize_nfc_budgeted(s, &mut b, 4 * 1024 * 1024).unwrap()
    }

    fn nfd(s: &str) -> String {
        let mut b = 1_000_000;
        normalize_nfd_budgeted(s, &mut b, 4 * 1024 * 1024).unwrap()
    }

    fn nfkc(s: &str) -> String {
        let mut b = 1_000_000;
        normalize_nfkc_budgeted(s, &mut b, 4 * 1024 * 1024).unwrap()
    }

    fn nfkd(s: &str) -> String {
        let mut b = 1_000_000;
        normalize_nfkd_budgeted(s, &mut b, 4 * 1024 * 1024).unwrap()
    }

    fn cf(s: &str) -> String {
        let mut b = 1_000_000;
        canonical_casefold_budgeted(s, &mut b, 4 * 1024 * 1024).unwrap()
    }

    #[test]
    fn uax15_nfc_nfd_nfkc_nfkd_and_adversarial_vectors() {
        // Basic Latin composition & canonical ordering
        assert_eq!(nfc("e\u{0301}"), "\u{00E9}");
        assert_eq!(nfd("\u{00E9}"), "e\u{0301}");
        assert_eq!(nfc("e\u{0301}\u{0323}"), "\u{1EB9}\u{0301}");
        assert_eq!(nfc("e\u{0323}\u{0301}"), "\u{1EB9}\u{0301}");
        assert_eq!(nfd("\u{1EB9}\u{0301}"), "e\u{0323}\u{0301}");

        // Compatibility decompositions
        assert_eq!(nfkc("\u{FB01}le"), "file");
        assert_eq!(nfkd("\u{212B}"), "A\u{030A}");
        assert_eq!(nfc("\u{212B}"), "\u{00C5}");
        assert_eq!(nfc("\u{212A}"), "K");
        assert_eq!(nfc("\u{037E}"), ";");
        assert_eq!(nfc("\u{1FEF}"), "`");

        // Hangul algorithmic L/V/T composition & decomposition
        assert_eq!(nfc("\u{1100}\u{1161}\u{11A8}"), "\u{AC01}");
        assert_eq!(nfd("\u{AC01}"), "\u{1100}\u{1161}\u{11A8}");
        // Intervening combining mark blocks LV + T composition
        assert_eq!(nfc("\u{1100}\u{1161}\u{0301}\u{11A8}"), "\u{AC00}\u{0301}\u{11A8}");

        // Bengali non-CCC=0 starter+starter composition
        assert_eq!(nfc("\u{09C7}\u{09BE}"), "\u{09CB}");

        // Tibetan U+0F73 / U+0F75 / U+0F81 & Greek U+0344 (composition exclusions)
        assert_eq!(nfc("\u{0F73}"), "\u{0F71}\u{0F72}");
        assert_eq!(nfc("\u{0F75}"), "\u{0F71}\u{0F74}");
        assert_eq!(nfc("\u{0F81}"), "\u{0F71}\u{0F80}");
        assert_eq!(nfc("\u{0344}"), "\u{0308}\u{0301}");
        let mut b = 100_000;
        assert!(!is_nfc_budgeted("\u{0F73}", &mut b, 1024 * 1024).unwrap());
        assert!(is_nfc_budgeted("\u{0F71}\u{0F72}", &mut b, 1024 * 1024).unwrap());

        // Unicode 16.0 NFC_QC=Maybe starter composites (Tulu-Tigalari, Gurung Khema, Kirat Rai)
        assert_eq!(nfc_quick_check('\u{113C5}'), NfcQuickCheck::Maybe);
        let tulu = alloc::format!("\u{1138B}{}", "\u{113C5}".repeat(10));
        assert_eq!(is_nfc_quick(&tulu), NfcQuickCheck::Maybe);
        assert!(!is_nfc_budgeted(&tulu, &mut b, 1024 * 1024).unwrap());
        let tulu_nfc = nfc(&tulu);
        assert!(is_nfc_budgeted(&tulu_nfc, &mut b, 1024 * 1024).unwrap());
        assert_eq!(nfc(&tulu_nfc), tulu_nfc);

        let gurung = alloc::format!("\u{1611E}{}\u{1611F}", "\u{16121}".repeat(10));
        let gurung_nfc = nfc(&gurung);
        assert!(is_nfc_budgeted(&gurung_nfc, &mut b, 1024 * 1024).unwrap());
        assert_eq!(nfc(&gurung_nfc), gurung_nfc);

        let kirat = alloc::format!("\u{16D63}{}", "\u{16D68}".repeat(10));
        let kirat_nfc = nfc(&kirat);
        assert!(is_nfc_budgeted(&kirat_nfc, &mut b, 1024 * 1024).unwrap());
        assert_eq!(nfc(&kirat_nfc), kirat_nfc);

        // Long combining-mark spill (>32 scalars) with lower-CCC mark at the end
        // Tests O(N) counting sort + single-pass composition absorption into starter.
        let zalgo = alloc::format!("\u{00E2}{}\u{0323}", "\u{0301}".repeat(40));
        let expected_zalgo = alloc::format!("\u{1EAD}{}", "\u{0301}".repeat(40));
        assert_eq!(nfc(&zalgo), expected_zalgo);
        assert!(is_nfc_budgeted(&expected_zalgo, &mut b, 1024 * 1024).unwrap());
        assert!(!is_nfc_budgeted(&zalgo, &mut b, 1024 * 1024).unwrap());

        // Greek Extended cross-mark composition (CCC=1 does not block CCC=240)
        // and ypogegrammeni ordering
        assert_eq!(nfc("\u{03B1}\u{0334}\u{0345}"), "\u{1FB3}\u{0334}");
        assert!(!is_nfc_budgeted("\u{03B1}\u{0334}\u{0345}", &mut b, 1024 * 1024).unwrap());
        assert!(is_nfc_budgeted("\u{1FB3}\u{0334}", &mut b, 1024 * 1024).unwrap());
        assert_eq!(nfc("\u{1F82}"), "\u{1F82}");
        assert_eq!(nfc("\u{03B1}\u{0345}\u{0313}"), "\u{1F80}");
    }

    #[test]
    fn canonical_caseless_folding_and_budget_enforcement() {
        // Unicode §3.13 canonical caseless equivalences
        assert_eq!(cf("\u{0390}"), cf("\u{03AA}\u{0301}"));
        assert_eq!(cf("\u{1F80}"), cf("\u{03B1}\u{0345}\u{0313}"));
        assert_eq!(cf("\u{1F80}"), cf("\u{1F88}"));
        assert_eq!(cf("Stra\u{00DF}e \u{FB01}le"), "strasse file");
        assert_eq!(cf("\u{1F48}\u{0394}\u{03A5}\u{03A3}\u{03A3}\u{0395}\u{038E}\u{03A3}"), "\u{1F40}\u{03B4}\u{03C5}\u{03C3}\u{03C3}\u{03B5}\u{03CD}\u{03C3}");
        assert_eq!(cf("\u{212A}"), "k");
        assert_eq!(cf("\u{212B}"), "\u{00E5}");

        // Canonical equality & ordering
        let mut b = 100_000;
        assert!(canon_eq_budgeted("caf\u{00E9}", "cafe\u{0301}", &mut b, 1024).unwrap());
        assert_eq!(
            canon_cmp_budgeted("caf\u{00E9}", "cafe\u{0301}", &mut b, 1024).unwrap(),
            Ordering::Equal
        );
        assert_eq!(
            canon_cmp_budgeted("a", "b", &mut b, 1024).unwrap(),
            Ordering::Less
        );

        // Tight memory and step budgets halt cleanly
        let big = "\u{0301}\u{0323}".repeat(500);
        let mut tiny_steps = 5;
        assert_eq!(
            normalize_nfc_budgeted(&big, &mut tiny_steps, 1024 * 1024),
            Err(NormError::StepBudgetExceeded)
        );
        let mut plenty_steps = 1_000_000;
        assert_eq!(
            normalize_nfc_budgeted(&big, &mut plenty_steps, 64),
            Err(NormError::MemoryBudgetExceeded)
        );
    }

    #[test]
    fn r4_m2_budgeted_norm_meters_10mb_ascii_and_eq_prescans() {
        let ten_mb = "a".repeat(10_000_000);
        let mut ten_mb_tail_non_ascii = ten_mb.clone();
        ten_mb_tail_non_ascii.push('\u{00E9}');
        let mut ten_mb_diff_end = "a".repeat(9_999_999);
        ten_mb_diff_end.push('b');

        for input in [ten_mb.as_str(), ten_mb_tail_non_ascii.as_str()] {
            let mut b = 1usize;
            assert_eq!(
                is_nfc_quick_budgeted(input, &mut b),
                Err(NormError::StepBudgetExceeded)
            );
            assert_eq!(b, 0);

            let mut b = 1usize;
            assert_eq!(
                normalize_nfc_budgeted(input, &mut b, 20_000_000),
                Err(NormError::StepBudgetExceeded)
            );
            assert_eq!(b, 0);

            let mut b = 1usize;
            assert_eq!(
                normalize_nfd_budgeted(input, &mut b, 20_000_000),
                Err(NormError::StepBudgetExceeded)
            );
            assert_eq!(b, 0);

            let mut b = 1usize;
            assert_eq!(
                canonical_casefold_budgeted(input, &mut b, 20_000_000),
                Err(NormError::StepBudgetExceeded)
            );
            assert_eq!(b, 0);
        }

        for (lhs, rhs) in [
            (ten_mb.as_str(), ten_mb.as_str()),
            (ten_mb.as_str(), ten_mb_diff_end.as_str()),
        ] {
            let mut b = 1usize;
            assert_eq!(
                canon_eq_budgeted(lhs, rhs, &mut b, 20_000_000),
                Err(NormError::StepBudgetExceeded)
            );
            assert_eq!(b, 0);

            let mut b = 1usize;
            assert_eq!(
                canon_cmp_budgeted(lhs, rhs, &mut b, 20_000_000),
                Err(NormError::StepBudgetExceeded)
            );
            assert_eq!(b, 0);
        }
    }
}
