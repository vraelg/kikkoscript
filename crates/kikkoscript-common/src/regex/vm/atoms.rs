use alloc::{borrow::Cow, format, string::{String, ToString}, vec::Vec};

use super::ir::{
    builtin_ascii_mask, AsciiMask4, BytecodeModule, CompiledCharSet, CompiledCompositeClass, Op,
    RepeatAtom, BUILTIN_ASCII_MASK,
};
use crate::{
    regex::{
        ast::{builtin_class_name, sanitize_display_snippet, Anchor, BuiltinClass, RegexFlags},
        compiled::FirstSet,
        types::{RegexRuntimeError, SliceContext},
        unicode::{eq_char, is_word_char, is_ws_char},
    },
    unicode::{
        grapheme::{is_guaranteed_grapheme_break, next_grapheme_end_budgeted, next_grapheme_end_up_to_budgeted, GraphemeStep},
        norm::{canon_decomp_1, canon_eq_budgeted, canonical_casefold_budgeted, is_nfc_quick_budgeted, normalize_nfc_budgeted, NfcQuickCheck, NormError},
    },
};

#[inline]
pub fn tick_budget(step_budget: &mut usize) -> Result<(), RegexRuntimeError> {
    if *step_budget == 0 { return Err(RegexRuntimeError::StepBudgetExceeded); }
    *step_budget -= 1;
    Ok(())
}

#[inline]
fn tick_budget_n(step_budget: &mut usize, steps: usize) -> Result<(), RegexRuntimeError> {
    if steps > 0 {
        if *step_budget < steps { *step_budget = 0; return Err(RegexRuntimeError::StepBudgetExceeded); }
        *step_budget -= steps;
    }
    Ok(())
}

#[inline]
pub fn norm_err_to_regex(e: NormError, alloc_budget: usize) -> RegexRuntimeError {
    match e {
        NormError::StepBudgetExceeded => RegexRuntimeError::StepBudgetExceeded,
        NormError::MemoryBudgetExceeded => RegexRuntimeError::OutputLimitExceeded(alloc_budget),
    }
}

#[inline]
fn is_flat_ascii_unit(bytes: &[u8], pos: usize, match_end: usize, ascii: bool) -> bool {
    let b = bytes[pos];
    b < 0x80 && (ascii || pos + 1 >= match_end || (bytes[pos + 1] < 0x80 && !(b == b'\r' && bytes[pos + 1] == b'\n')))
}

#[inline]
fn bytes_is_ascii_budgeted(bytes: &[u8], step_budget: &mut usize) -> Result<bool, RegexRuntimeError> {
    for (idx, chunk) in bytes.chunks(64).enumerate() {
        if idx > 0 { tick_budget(step_budget)?; }
        if !chunk.is_ascii() { return Ok(false); }
    }
    Ok(true)
}

#[inline]
pub fn bytes_eq_budgeted(a: &[u8], b: &[u8], step_budget: &mut usize) -> Result<bool, RegexRuntimeError> {
    for (idx, (ac, bc)) in a.chunks(64).zip(b.chunks(64)).enumerate() {
        if idx > 0 { tick_budget(step_budget)?; }
        if ac != bc { return Ok(false); }
    }
    Ok(true)
}

/// Scans backward from `end` down to `floor` until a guaranteed UAX #29 grapheme break
/// is found, charging `step_budget` every 64 bytes scanned.
pub fn resync_grapheme_start_budgeted(s: &str, floor: usize, end: usize, step_budget: &mut usize) -> Result<usize, RegexRuntimeError> {
    let (mut scan, mut back_bytes, mut next_ch) = (end, 0usize, s[end..].chars().next());
    while scan > floor {
        let Some(prev_ch) = s[floor..scan].chars().next_back() else { break };
        if next_ch.is_some_and(|cur_ch| is_guaranteed_grapheme_break(prev_ch, cur_ch)) { break; }
        let next_scan = scan - prev_ch.len_utf8();
        if next_scan < floor { break; }
        back_bytes += prev_ch.len_utf8();
        if back_bytes >= 64 {
            tick_budget_n(step_budget, back_bytes / 64)?;
            back_bytes %= 64;
        }
        next_ch = Some(prev_ch);
        scan = next_scan;
    }
    Ok(scan)
}

/// Advances one atomic matching unit from `pos` within `input[..match_end]`:
/// one UTF-8 scalar under `:a`, or one UAX #29 extended grapheme cluster in Unicode mode.
#[inline]
pub fn next_unit_end_budgeted(
    input: &str, pos: usize, match_end: usize, ascii: bool, step_budget: &mut usize,
) -> Result<Option<usize>, RegexRuntimeError> {
    if pos >= match_end { return Ok(None); }
    if is_flat_ascii_unit(&input.as_bytes()[..match_end], pos, match_end, ascii) { return Ok(Some(pos + 1)); }
    if ascii { return Ok(input[pos..match_end].chars().next().map(|c| pos + c.len_utf8())); }
    let mut fwd_bytes = 0usize;
    next_grapheme_end_budgeted(&input[..match_end], pos, &mut fwd_bytes, step_budget)
        .map_err(|_| RegexRuntimeError::StepBudgetExceeded)
}

/// Returns `true` if `end` is a UAX #29 extended grapheme cluster boundary inside `s`.
#[inline]
pub fn is_grapheme_boundary_after(s: &str, start: usize, end: usize, step_budget: &mut usize) -> Result<bool, RegexRuntimeError> {
    if end >= s.len() { return Ok(true); }
    let bytes = s.as_bytes();
    if bytes[end - 1] < 0x80 && bytes[end - 1] != b'\r' && bytes[end] < 0x80 { return Ok(true); }
    if let (Some(p), Some(n)) = (s[start..end].chars().next_back(), s[end..].chars().next()) {
        if is_guaranteed_grapheme_break(p, n) { return Ok(true); }
    }
    let mut cur = match s[start..end].chars().next_back() {
        Some(last_ch) => resync_grapheme_start_budgeted(s, start, end - last_ch.len_utf8(), step_budget)?,
        None => end,
    };
    let mut fwd_bytes = 0usize;
    while cur < end {
        match next_grapheme_end_up_to_budgeted(s, cur, Some(end), &mut fwd_bytes, step_budget)
            .map_err(|_| RegexRuntimeError::StepBudgetExceeded)?
        {
            GraphemeStep::End(next) => cur = next,
            GraphemeStep::CrossedLimit | GraphemeStep::Eof => return Ok(false),
        }
    }
    Ok(cur == end)
}

/// Step-budgeted string equality honoring `:i`, `:a`, and Unicode 17.0 canonical equivalence.
pub fn eq_param_strings_budgeted(lhs: &str, rhs: &str, flags: RegexFlags, step_budget: &mut usize) -> Result<bool, RegexRuntimeError> {
    const PARAM_NORM_LIMIT: usize = 4 * 1024 * 1024;
    if flags.ascii {
        if lhs.len() != rhs.len() { return Ok(false); }
        if !flags.ignore_case { return bytes_eq_budgeted(lhs.as_bytes(), rhs.as_bytes(), step_budget); }
        let (mut lc, mut rc, mut checked) = (lhs.chars(), rhs.chars(), 0usize);
        loop {
            match (lc.next(), rc.next()) {
                (None, None) => return Ok(true),
                (Some(a), Some(b)) => {
                    checked += 1;
                    if (checked & 63) == 0 { tick_budget(step_budget)?; }
                    if !eq_char(a, b, true, true) { return Ok(false); }
                }
                _ => return Ok(false),
            }
        }
    }
    if !flags.ignore_case {
        return canon_eq_budgeted(lhs, rhs, step_budget, PARAM_NORM_LIMIT).map_err(|e| norm_err_to_regex(e, PARAM_NORM_LIMIT));
    }
    if lhs.len() == rhs.len() {
        let (mut all_ascii, mut ascii_eq) = (true, true);
        for (i, (&a, &b)) in lhs.as_bytes().iter().zip(rhs.as_bytes().iter()).enumerate() {
            if (i & 63) == 63 { tick_budget(step_budget)?; }
            if a >= 0x80 || b >= 0x80 { all_ascii = false; break; }
            ascii_eq &= a.eq_ignore_ascii_case(&b);
        }
        if all_ascii { return Ok(ascii_eq); }
    }
    let lf = canonical_casefold_budgeted(lhs, step_budget, PARAM_NORM_LIMIT).map_err(|e| norm_err_to_regex(e, PARAM_NORM_LIMIT))?;
    let rf = canonical_casefold_budgeted(rhs, step_budget, PARAM_NORM_LIMIT).map_err(|e| norm_err_to_regex(e, PARAM_NORM_LIMIT))?;
    Ok(lf == rf)
}

/// Hot single-ASCII-byte literal matcher honoring `:a`, `:i`, Unicode singletons, and grapheme atomicity.
#[inline]
#[allow(clippy::too_many_arguments)]
pub fn match_ascii_byte_budgeted(
    input: &str, match_end: usize, b: u8, pos: usize, flags: RegexFlags,
    step_budget: &mut usize, alloc_budget: usize, alloc_used: usize,
) -> Result<Option<usize>, RegexRuntimeError> {
    let bytes = &input.as_bytes()[..match_end];
    let Some(&rb) = bytes.get(pos) else { return Ok(None) };
    let byte_hit = if flags.ignore_case { rb.eq_ignore_ascii_case(&b) } else { rb == b };
    if flags.ascii { return Ok(byte_hit.then_some(pos + 1)); }
    if rb < 0x80 {
        if !byte_hit { return Ok(None); }
        let ok = (b != b'\r' && bytes.get(pos + 1).is_none_or(|&nb| nb < 0x80))
            || is_grapheme_boundary_after(&input[..match_end], pos, pos + 1, step_budget)?;
        return Ok(ok.then_some(pos + 1));
    }
    if flags.ignore_case || matches!(b, b';' | b'K' | b'`') {
        let buf = [b];
        return match_literal_budgeted(input, match_end, core::str::from_utf8(&buf).unwrap_or(""), pos, flags, step_budget, alloc_budget, alloc_used);
    }
    Ok(None)
}

/// Budgeted literal matcher supporting `:a`, `:i`, Unicode NFC, canonical casefolding, and grapheme atomicity.
#[inline]
#[allow(clippy::too_many_arguments)]
pub fn match_literal_budgeted(
    input: &str, match_end: usize, lit: &str, pos: usize, flags: RegexFlags,
    step_budget: &mut usize, alloc_budget: usize, alloc_used: usize,
) -> Result<Option<usize>, RegexRuntimeError> {
    if lit.is_empty() { return Ok(Some(pos)); }
    let rest = if pos >= match_end { "" } else { &input[pos..match_end] };
    let (lb, rb) = (lit.as_bytes(), rest.as_bytes());
    if flags.ascii {
        if !flags.ignore_case {
            if rb.len() < lb.len() { return Ok(None); }
            let hit = if lb.len() <= 64 { rb.starts_with(lb) } else { bytes_eq_budgeted(&rb[..lb.len()], lb, step_budget)? };
            return Ok(hit.then_some(pos + lb.len()));
        }
        let (mut r_chars, mut consumed, mut checked) = (rest.chars(), 0usize, 0usize);
        for lc in lit.chars() {
            checked += 1;
            if (checked & 63) == 0 { tick_budget(step_budget)?; }
            let Some(rc) = r_chars.next() else { return Ok(None) };
            if !eq_char(rc, lc, true, true) { return Ok(None); }
            consumed += rc.len_utf8();
        }
        return Ok(Some(pos + consumed));
    }

    let bounded = &input[..match_end];
    let rem_alloc = alloc_budget.saturating_sub(alloc_used).max(4096);
    if !flags.ignore_case {
        if lb.len() <= 64 {
            if rb.starts_with(lb) {
                let (end, last_b) = (pos + lb.len(), lb[lb.len() - 1]);
                let ok = (last_b < 0x80 && last_b != b'\r' && rb.get(lb.len()).is_none_or(|&nb| nb < 0x80))
                    || is_grapheme_boundary_after(bounded, pos, end, step_budget)?;
                return Ok(ok.then_some(end));
            }
            if lb.is_ascii() {
                if rb.is_empty() || (rb.len() < lb.len() && rb.is_ascii()) { return Ok(None); }
                if rb.len() >= lb.len() {
                    let mm = lb.iter().zip(rb.iter()).position(|(&a, &b)| a != b).unwrap_or(0);
                    if rb[mm] < 0x80 && rb.get(mm + 1).is_none_or(|&nb| nb < 0x80) { return Ok(None); }
                }
            }
        } else if rb.len() >= lb.len() {
            let (mut exact, mut prefix_ascii, mut i) = (true, true, 0usize);
            while i < lb.len() {
                if (i & 63) == 0 && i > 0 { tick_budget(step_budget)?; }
                prefix_ascii &= lb[i] < 0x80;
                if rb[i] != lb[i] { exact = false; break; }
                i += 1;
            }
            if exact {
                let end = pos + lit.len();
                return Ok(is_grapheme_boundary_after(bounded, pos, end, step_budget)?.then_some(end));
            }
            if prefix_ascii && rb[i] < 0x80 && rb.get(i + 1).is_none_or(|&nb| nb < 0x80) && bytes_is_ascii_budgeted(&lb[i..], step_budget)? {
                return Ok(None);
            }
        } else if bytes_is_ascii_budgeted(rb, step_budget)? && bytes_is_ascii_budgeted(lb, step_budget)? {
            return Ok(None);
        }

        let (mut l_pos, mut r_pos, mut l_fwd, mut r_fwd, mut checked) = (0usize, pos, 0usize, 0usize, 0usize);
        while l_pos < lit.len() {
            checked += 1;
            if (checked & 15) == 0 { tick_budget(step_budget)?; }
            let Some(l_end) = next_grapheme_end_budgeted(lit, l_pos, &mut l_fwd, step_budget)
                .map_err(|_| RegexRuntimeError::StepBudgetExceeded)? else { break };
            let Some(r_end) = next_grapheme_end_budgeted(bounded, r_pos, &mut r_fwd, step_budget)
                .map_err(|_| RegexRuntimeError::StepBudgetExceeded)? else { return Ok(None) };
            if !canon_eq_budgeted(&lit[l_pos..l_end], &bounded[r_pos..r_end], step_budget, rem_alloc)
                .map_err(|e| norm_err_to_regex(e, alloc_budget))?
            {
                return Ok(None);
            }
            l_pos = l_end;
            r_pos = r_end;
        }
        return Ok(Some(r_pos));
    }

    if rb.len() >= lb.len() {
        let (mut all_ascii_match, mut saw_non_ascii, mut mm_idx) = (true, false, 0usize);
        for i in 0..lb.len() {
            if (i & 63) == 0 && i > 0 { tick_budget(step_budget)?; }
            if lb[i] >= 0x80 || rb[i] >= 0x80 { saw_non_ascii = true; all_ascii_match = false; break; }
            if !rb[i].eq_ignore_ascii_case(&lb[i]) { all_ascii_match = false; mm_idx = i; break; }
        }
        if all_ascii_match {
            let end = pos + lit.len();
            return Ok(is_grapheme_boundary_after(bounded, pos, end, step_budget)?.then_some(end));
        }
        if !saw_non_ascii && rb.get(lb.len()).is_none_or(|&b| b < 0x80)
            && bytes_is_ascii_budgeted(&lb[mm_idx + 1..], step_budget)?
            && bytes_is_ascii_budgeted(&rb[mm_idx + 1..lb.len()], step_budget)?
        {
            return Ok(None);
        }
    }

    let lit_folded = canonical_casefold_budgeted(lit, step_budget, rem_alloc).map_err(|e| norm_err_to_regex(e, alloc_budget))?;
    let (mut matched_bytes, mut cur, mut checked) = (0usize, pos, 0usize);
    while matched_bytes < lit_folded.len() {
        checked += 1;
        if (checked & 15) == 0 { tick_budget(step_budget)?; }
        let Some(g_end) = next_unit_end_budgeted(input, cur, match_end, false, step_budget)? else { return Ok(None) };
        let rg = canonical_casefold_budgeted(&bounded[cur..g_end], step_budget, rem_alloc).map_err(|e| norm_err_to_regex(e, alloc_budget))?;
        if !lit_folded[matched_bytes..].starts_with(rg.as_str()) { return Ok(None); }
        matched_bytes += rg.len();
        cur = g_end;
    }
    Ok(Some(cur))
}

#[inline]
fn grapheme_nfc<'b>(g: &'b str, step_budget: &mut usize, alloc_budget: usize, alloc_used: usize) -> Result<Cow<'b, str>, RegexRuntimeError> {
    if g.len() <= 1 || is_nfc_quick_budgeted(g, step_budget).map_err(|e| norm_err_to_regex(e, alloc_budget))? == NfcQuickCheck::Yes {
        return Ok(Cow::Borrowed(g));
    }
    let rem = alloc_budget.saturating_sub(alloc_used).max(256);
    Ok(Cow::Owned(normalize_nfc_budgeted(g, step_budget, rem).map_err(|e| norm_err_to_regex(e, alloc_budget))?))
}

#[inline] fn char_before(input: &str, slice_ctx: SliceContext, pos: usize) -> Option<char> { if pos > 0 { input[..pos].chars().next_back() } else { slice_ctx.prev_char } }
#[inline] fn char_after(input: &str, slice_ctx: SliceContext, pos: usize) -> Option<char> { if pos < input.len() { input[pos..].chars().next() } else { slice_ctx.next_char } }

/// Base scalar of the unit immediately before `pos`.
#[inline]
fn unit_base_before(input: &str, slice_ctx: SliceContext, pos: usize, ascii: bool, step_budget: &mut usize) -> Result<Option<char>, RegexRuntimeError> {
    if ascii { return Ok(char_before(input, slice_ctx, pos)); }
    if pos == 0 { return Ok(slice_ctx.prev_char); }
    if input.as_bytes()[pos - 1] < 0x80 { return Ok(Some(input.as_bytes()[pos - 1] as char)); }
    let scan = match input[..pos].chars().next_back() {
        Some(last_ch) => resync_grapheme_start_budgeted(&input[..pos], 0, pos - last_ch.len_utf8(), step_budget)?,
        None => pos,
    };
    let (mut cur, mut last_start, mut fwd) = (scan, scan, 0usize);
    while cur < pos {
        last_start = cur;
        match next_grapheme_end_budgeted(&input[..pos], cur, &mut fwd, step_budget).map_err(|_| RegexRuntimeError::StepBudgetExceeded)? {
            Some(next) => cur = next,
            None => break,
        }
    }
    Ok(input[last_start..pos].chars().next().map(|c| canon_decomp_1(c).unwrap_or(c)))
}

#[inline]
fn unit_base_after(input: &str, slice_ctx: SliceContext, pos: usize, ascii: bool) -> Option<char> {
    let ch = char_after(input, slice_ctx, pos)?;
    Some(if ascii { ch } else { canon_decomp_1(ch).unwrap_or(ch) })
}

pub fn check_anchor(
    input: &str, slice_ctx: SliceContext, anchor: Anchor, pos: usize, ascii: bool, step_budget: &mut usize,
) -> Result<bool, RegexRuntimeError> {
    Ok(match anchor {
        Anchor::StartOfString => pos == 0 && slice_ctx.at_doc_start,
        Anchor::EndOfString => pos == input.len() && slice_ctx.at_doc_end,
        Anchor::StartOfLine => if pos == 0 { slice_ctx.at_doc_start || slice_ctx.prev_char == Some('\n') } else { input.as_bytes()[pos - 1] == b'\n' },
        Anchor::EndOfLine => {
            let b = input.as_bytes();
            if pos == b.len() { slice_ctx.at_doc_end || matches!(slice_ctx.next_char, Some('\n' | '\r')) }
            else { b[pos] == b'\n' || (b[pos] == b'\r' && (b.get(pos + 1) == Some(&b'\n') || (pos + 1 == b.len() && slice_ctx.next_char == Some('\n')))) }
        }
        Anchor::WordBoundary | Anchor::NonWordBoundary | Anchor::LeftWordBoundary | Anchor::RightWordBoundary => {
            let before = unit_base_before(input, slice_ctx, pos, ascii, step_budget)?.is_some_and(|c| is_word_char(c, ascii));
            let after = unit_base_after(input, slice_ctx, pos, ascii).is_some_and(|c| is_word_char(c, ascii));
            match anchor {
                Anchor::WordBoundary => before != after,
                Anchor::NonWordBoundary => before == after,
                Anchor::LeftWordBoundary => !before && after,
                Anchor::RightWordBoundary => before && !after,
                _ => unreachable!(),
            }
        }
    })
}

/// Scans a greedy run of units matching `ascii_mask` (fast path) or `pred_char` (Unicode fallback).
#[inline]
#[allow(clippy::too_many_arguments)]
fn scan_char_pred_run(
    input: &str, match_end: usize, mut cur: usize, ascii: bool, ascii_mask: u128,
    decomp: bool, pred_char: fn(char, bool) -> bool, step_budget: &mut usize,
) -> Result<usize, RegexRuntimeError> {
    let (bytes, mut scanned) = (&input.as_bytes()[..match_end], 0usize);
    while cur < match_end {
        if is_flat_ascii_unit(bytes, cur, match_end, ascii) {
            if ((ascii_mask >> bytes[cur]) & 1) == 0 { break; }
            cur += 1;
        } else {
            let Some(next_end) = next_unit_end_budgeted(input, cur, match_end, ascii, step_budget)? else { break };
            let Some(raw) = input[cur..next_end].chars().next() else { break };
            let ch = if !ascii && decomp { canon_decomp_1(raw).unwrap_or(raw) } else { raw };
            if !pred_char(ch, ascii) { break; }
            cur = next_end;
        }
        scanned += 1;
        if (scanned & 63) == 0 { tick_budget(step_budget)?; }
    }
    Ok(cur)
}

pub fn match_default_ws(
    input: &str, match_end: usize, slice_ctx: SliceContext, pos: usize, ascii: bool, step_budget: &mut usize,
) -> Result<Option<usize>, RegexRuntimeError> {
    let before = unit_base_before(input, slice_ctx, pos, ascii, step_budget)?.is_some_and(|c| is_word_char(c, ascii));
    let after = unit_base_after(input, slice_ctx, pos, ascii).is_some_and(|c| is_word_char(c, ascii));
    if before && after { return Ok(None); }
    Ok(Some(scan_char_pred_run(input, match_end, pos, ascii, BUILTIN_ASCII_MASK[BuiltinClass::Space as usize], false, is_ws_char, step_budget)?))
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn match_single_builtin(
    input: &str, match_end: usize, cls: BuiltinClass, pos: usize,
    ignore_case: bool, ascii: bool, negated: bool, decomp: bool, step_budget: &mut usize,
) -> Result<Option<usize>, RegexRuntimeError> {
    let Some(end) = next_unit_end_budgeted(input, pos, match_end, ascii, step_budget)? else { return Ok(None) };
    let hit = if end == pos + 1 {
        ((builtin_ascii_mask(cls, ignore_case) >> input.as_bytes()[pos]) & 1) != 0
    } else {
        let raw = input[pos..end].chars().next().unwrap();
        cls.matches_char(if !ascii && decomp { canon_decomp_1(raw).unwrap_or(raw) } else { raw }, ignore_case, ascii)
    };
    Ok((hit != negated).then_some(end))
}

#[inline]
pub fn match_builtin(
    input: &str, match_end: usize, slice_ctx: SliceContext, cls: BuiltinClass,
    pos: usize, flags: RegexFlags, step_budget: &mut usize,
) -> Result<Option<usize>, RegexRuntimeError> {
    let ascii = flags.ascii;
    match cls {
        BuiltinClass::Ws => match_default_ws(input, match_end, slice_ctx, pos, ascii, step_budget),
        BuiltinClass::Ident => {
            let Some(first_end) = next_unit_end_budgeted(input, pos, match_end, ascii, step_budget)? else { return Ok(None) };
            let valid_first = if first_end == pos + 1 {
                const IDENT_FIRST: u128 = BUILTIN_ASCII_MASK[BuiltinClass::Alpha as usize] | (1u128 << b'_');
                ((IDENT_FIRST >> input.as_bytes()[pos]) & 1) != 0
            } else {
                let raw = input[pos..first_end].chars().next().unwrap();
                let ch = if ascii { raw } else { canon_decomp_1(raw).unwrap_or(raw) };
                (if ascii { ch.is_ascii_alphabetic() } else { ch.is_alphabetic() }) || ch == '_'
            };
            if !valid_first { return Ok(None); }
            Ok(Some(scan_char_pred_run(input, match_end, first_end, ascii, BUILTIN_ASCII_MASK[BuiltinClass::Word as usize], true, is_word_char, step_budget)?))
        }
        other => match_single_builtin(input, match_end, other, pos, flags.ignore_case, ascii, false, true, step_budget),
    }
}

#[inline]
pub fn match_neg_builtin(input: &str, match_end: usize, cls: BuiltinClass, pos: usize, flags: RegexFlags, step_budget: &mut usize) -> Result<Option<usize>, RegexRuntimeError> {
    match_single_builtin(input, match_end, cls, pos, flags.ignore_case, flags.ascii, true, true, step_budget)
}

#[inline]
pub fn match_logical_newline(input: &str, match_end: usize, pos: usize, ascii: bool) -> Option<usize> {
    let rest = if pos >= match_end { "" } else { &input[pos..match_end] };
    if rest.starts_with("\r\n") { Some(pos + 2) }
    else { rest.chars().next().filter(|&ch| BuiltinClass::VSpace.matches_char(ch, false, ascii)).map(|ch| pos + ch.len_utf8()) }
}

#[inline]
pub fn match_not_newline(input: &str, match_end: usize, pos: usize, ascii: bool, step_budget: &mut usize) -> Result<Option<usize>, RegexRuntimeError> {
    match_single_builtin(input, match_end, BuiltinClass::VSpace, pos, false, ascii, true, false, step_budget)
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn match_compiled_class(
    input: &str, match_end: usize, masks: AsciiMask4, pos: usize, flags: RegexFlags,
    step_budget: &mut usize, alloc_budget: usize, alloc_used: usize,
    match_char: impl FnOnce(char, bool) -> bool, match_grapheme: impl FnOnce(&str, bool) -> bool,
) -> Result<Option<usize>, RegexRuntimeError> {
    let Some(end) = next_unit_end_budgeted(input, pos, match_end, flags.ascii, step_budget)? else { return Ok(None) };
    let hit = if end == pos + 1 {
        ((masks.for_flags(flags) >> input.as_bytes()[pos]) & 1) != 0
    } else if flags.ascii {
        match_char(input[pos..end].chars().next().unwrap(), flags.ignore_case)
    } else {
        match_grapheme(&grapheme_nfc(&input[pos..end], step_budget, alloc_budget, alloc_used)?, flags.ignore_case)
    };
    Ok(hit.then_some(end))
}

#[inline]
#[allow(clippy::too_many_arguments)]
pub fn match_char_set(
    input: &str, match_end: usize, cs: &CompiledCharSet, pos: usize, flags: RegexFlags,
    step_budget: &mut usize, alloc_budget: usize, alloc_used: usize,
) -> Result<Option<usize>, RegexRuntimeError> {
    match_compiled_class(
        input, match_end, cs.masks, pos, flags, step_budget, alloc_budget, alloc_used,
        |ch, ic| cs.set.matches(ch, ic, true), |g, ic| cs.set.matches_grapheme(g, ic),
    )
}

#[inline]
#[allow(clippy::too_many_arguments)]
pub fn match_composite_class(
    input: &str, match_end: usize, cc: &CompiledCompositeClass, pos: usize, flags: RegexFlags,
    step_budget: &mut usize, alloc_budget: usize, alloc_used: usize,
) -> Result<Option<usize>, RegexRuntimeError> {
    match_compiled_class(
        input, match_end, cc.masks, pos, flags, step_budget, alloc_budget, alloc_used,
        |ch, ic| cc.class.matches(ch, ic, true), |g, ic| cc.class.matches_grapheme(g, ic),
    )
}

/// Matches a single unit of a [`RepeatAtom`] (fallback for non-ASCII / `\r\n` units).
#[inline]
#[allow(clippy::too_many_arguments)]
fn match_repeat_atom_one(
    module: &BytecodeModule, atom: RepeatAtom, input: &str, match_end: usize, pos: usize,
    flags: RegexFlags, step_budget: &mut usize, alloc_budget: usize, alloc_used: usize,
) -> Result<Option<usize>, RegexRuntimeError> {
    match atom {
        RepeatAtom::LitAsciiByte(b) => match_ascii_byte_budgeted(input, match_end, b, pos, flags, step_budget, alloc_budget, alloc_used),
        RepeatAtom::AnyChar => next_unit_end_budgeted(input, pos, match_end, flags.ascii, step_budget),
        RepeatAtom::NotNewline => match_not_newline(input, match_end, pos, flags.ascii, step_budget),
        RepeatAtom::CharBuiltin(cls) => match_builtin(input, match_end, SliceContext::full_document(), cls, pos, flags, step_budget),
        RepeatAtom::NegBuiltin(cls) => match_neg_builtin(input, match_end, cls, pos, flags, step_budget),
        RepeatAtom::Class(id) => match_char_set(input, match_end, &module.char_sets[id as usize], pos, flags, step_budget, alloc_budget, alloc_used),
        RepeatAtom::CompositeClass(id) => match_composite_class(input, match_end, &module.composite_classes[id as usize], pos, flags, step_budget, alloc_budget, alloc_used),
    }
}

#[derive(Debug, Clone, Copy)]
pub struct RepeatScanResult { pub end_pos: usize, pub count: usize, pub stopped_by_mismatch: bool, pub all_single_byte: bool }

/// Tight inline byte-scanning loop for pure single-atom repetitions (both `:a` and
/// flat-ASCII runs inside Unicode mode), ticking `step_budget` every 64 units.
#[inline]
#[allow(clippy::too_many_arguments)]
pub fn scan_repeat_atom(
    module: &BytecodeModule, atom: RepeatAtom, input: &str, match_end: usize, start_pos: usize,
    max: Option<usize>, flags: RegexFlags, step_budget: &mut usize, alloc_budget: usize, alloc_used: usize,
) -> Result<RepeatScanResult, RegexRuntimeError> {
    let (bytes, mask, max_reps) = (&input.as_bytes()[..match_end], atom.ascii_mask(module, flags), max.unwrap_or(usize::MAX));
    let (mut cur, mut count, mut all_single_byte) = (start_pos, 0usize, true);
    while count < max_reps {
        if cur >= match_end {
            return Ok(RepeatScanResult { end_pos: cur, count, stopped_by_mismatch: true, all_single_byte });
        }
        if is_flat_ascii_unit(bytes, cur, match_end, flags.ascii) {
            if ((mask >> bytes[cur]) & 1) == 0 {
                return Ok(RepeatScanResult { end_pos: cur, count, stopped_by_mismatch: true, all_single_byte });
            }
            cur += 1;
        } else {
            let Some(next) = match_repeat_atom_one(module, atom, input, match_end, cur, flags, step_budget, alloc_budget, alloc_used)? else {
                return Ok(RepeatScanResult { end_pos: cur, count, stopped_by_mismatch: true, all_single_byte });
            };
            all_single_byte &= next - cur == 1;
            cur = next;
        }
        count += 1;
        if (count & 63) == 0 { tick_budget(step_budget)?; }
    }
    Ok(RepeatScanResult { end_pos: cur, count, stopped_by_mismatch: false, all_single_byte })
}

/// Re-scans exact unit end offsets for a multi-byte `RepeatAtom` match of `target_count` units.
#[allow(clippy::too_many_arguments)]
pub fn collect_repeat_atom_offsets(
    module: &BytecodeModule, atom: RepeatAtom, input: &str, match_end: usize, start_pos: usize,
    target_count: usize, flags: RegexFlags, step_budget: &mut usize, alloc_budget: usize, alloc_used: &mut usize,
) -> Result<Vec<usize>, RegexRuntimeError> {
    let bytes = &input.as_bytes()[..match_end];
    let needed = target_count.saturating_add(1);
    let next_used = alloc_used.saturating_add(needed.saturating_mul(core::mem::size_of::<usize>()));
    if next_used > alloc_budget { return Err(RegexRuntimeError::OutputLimitExceeded(alloc_budget)); }
    *alloc_used = next_used;
    let mut offsets = Vec::with_capacity(needed);
    offsets.push(start_pos);
    let mut cur = start_pos;
    for i in 1..=target_count {
        if is_flat_ascii_unit(bytes, cur, match_end, flags.ascii) { cur += 1; }
        else { cur = match_repeat_atom_one(module, atom, input, match_end, cur, flags, step_budget, alloc_budget, *alloc_used)?.unwrap_or(cur); }
        offsets.push(cur);
        if (i & 63) == 0 { tick_budget(step_budget)?; }
    }
    Ok(offsets)
}

#[inline]
pub fn first_set_may_match_at(input: &str, match_end: usize, fs: FirstSet, pos: usize) -> bool {
    if fs.nullable { return true; }
    let bytes = &input.as_bytes()[..match_end];
    let Some(&b) = bytes.get(pos) else { return false };
    if b < 128 {
        ((fs.ascii_mask >> b) & 1) != 0
            || (fs.matches_non_ascii && bytes.get(pos + 1).is_some_and(|&nb| nb >= 128 || (b == b'\r' && nb == b'\n')))
    } else {
        fs.matches_non_ascii
    }
}

/// Formats an expected-token diagnostic label for an atomic VM instruction.
pub fn describe_op_expected(module: &BytecodeModule, op: Op) -> Option<String> {
    Some(match op {
        Op::Lit(id) => format!("'{}'", sanitize_display_snippet(module.lit(id))),
        Op::LitAsciiByte(b) => format!("'{}'", sanitize_display_snippet(core::str::from_utf8(&[b]).unwrap_or(""))),
        Op::AnyChar => ".".to_string(),
        Op::LogicalNewline => "\\R".to_string(),
        Op::NotNewline => "\\N".to_string(),
        Op::Anchor(a) => match a {
            Anchor::StartOfString => "^", Anchor::EndOfString => "$", Anchor::StartOfLine => "^^",
            Anchor::EndOfLine => "$$", Anchor::WordBoundary => "\\b", Anchor::NonWordBoundary => "\\B",
            Anchor::LeftWordBoundary => "<<", Anchor::RightWordBoundary => ">>",
        }.to_string(),
        Op::CharBuiltin(c) | Op::BuiltinOrRule { class: c, .. } => format!("<{}>", builtin_class_name(c)),
        Op::NegBuiltin(c) => format!("<-{}>", builtin_class_name(c)),
        Op::Class(id) => if module.char_sets[id as usize].set.negated { "<-[...]>" } else { "<[...]>" }.to_string(),
        Op::CompositeClass(id) => if module.composite_classes[id as usize].class.negated { "<-[...]>" } else { "<[...]>" }.to_string(),
        Op::SigSpace { .. } => "<ws>".to_string(),
        Op::Backref(idx) => format!("${}", idx),
        _ => return None,
    })
}
