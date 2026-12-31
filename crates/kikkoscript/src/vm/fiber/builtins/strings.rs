use core::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};

use crate::{
    common::{
        Builtin, Data,
        Span,
    },
    compat::*,
    vm::trace::Trace,
};

static NEXT_OPAQUE_SCOPE_ID: AtomicU64 = AtomicU64::new(1);

use super::{
    helpers::{expect_int, expect_kk_str_ref, expect_str_ref, expect_tuple2, expect_tuple3, type_err},
    BuiltinOutcome,
};
use crate::vm::fiber::Fiber;

impl Fiber {
    /// Budget-metered UTF-8 substring search from `offset` (caller guarantees
    /// `offset <= hay.len() && hay.is_char_boundary(offset)`). Caps scanned
    /// bytes to the active step budget before scanning so a tiny budget fails
    /// fast, while billing only the bytes actually scanned on hit so repeated
    /// sequential scans (e.g. `make-line-index`) stay strictly O(N).
    fn find_str_from_budgeted(
        &mut self,
        needle: &str,
        offset: usize,
        hay: &str,
        op: &str,
        span: &Span,
    ) -> Result<Option<usize>, Trace> {
        let rem_slice = &hay[offset..];
        if needle.is_empty() {
            return Ok(Some(offset));
        }
        if needle.len() > rem_slice.len() {
            return Ok(None);
        }
        if self.remaining_step_budget().is_some() {
            let (_, init_budget) = self.take_op_step_budget(usize::MAX);
            let max_scan_bytes = init_budget.saturating_mul(64).saturating_add(63);
            if rem_slice.len() <= max_scan_bytes {
                let found = rem_slice.find(needle);
                let scanned = match found {
                    Some(rel) => rel.saturating_add(needle.len()),
                    None => rem_slice.len(),
                };
                let spent = scanned / 64;
                self.commit_op_step_budget(init_budget, init_budget.saturating_sub(spent));
                return Ok(found.map(|rel| offset + rel));
            }
            let mut end = max_scan_bytes;
            while end > 0 && !rem_slice.is_char_boundary(end) {
                end -= 1;
            }
            if let Some(rel) = rem_slice[..end].find(needle) {
                let spent = rel.saturating_add(needle.len()) / 64;
                self.commit_op_step_budget(init_budget, init_budget.saturating_sub(spent));
                return Ok(Some(offset + rel));
            }
            self.commit_op_step_budget(init_budget, 0);
            return Err(Trace::error(
                "Budget",
                &format!("`{}` exceeded VM step budget", op),
                vec![span.clone()],
            ));
        }
        Ok(rem_slice.find(needle).map(|rel| offset + rel))
    }

    /// Budget-metered reverse UTF-8 byte search over `&hay.as_bytes()[..window_end]`
    /// using O(N + M) reverse Two-Way search so `window_end` need not fall on a
    /// UTF-8 character boundary while every match of valid UTF-8 `needle` is
    /// guaranteed to lie on valid UTF-8 boundaries.
    fn rfind_str_in_window_budgeted(
        &mut self,
        needle: &str,
        window_end: usize,
        hay: &str,
        op: &str,
        span: &Span,
    ) -> Result<Option<usize>, Trace> {
        let hay_window = &hay.as_bytes()[..window_end.min(hay.len())];
        if self.remaining_step_budget().is_some() {
            let (_, init_budget) = self.take_op_step_budget(usize::MAX);
            let mut budget = init_budget;
            let res = crate::common::unicode::grapheme::rfind_bytes_budgeted(
                hay_window,
                needle.as_bytes(),
                &mut budget,
            );
            self.commit_op_step_budget(init_budget, budget);
            match res {
                Ok(found) => Ok(found),
                Err(_) => Err(Trace::error(
                    "Budget",
                    &format!("`{}` exceeded VM step budget", op),
                    vec![span.clone()],
                )),
            }
        } else {
            let mut unlimited = usize::MAX;
            let res = crate::common::unicode::grapheme::rfind_bytes_budgeted(
                hay_window,
                needle.as_bytes(),
                &mut unlimited,
            );
            Ok(res.expect("unlimited reverse search cannot exceed budget"))
        }
    }

    /// Legacy bytecode compatibility handler for `Builtin::StrByteSlice` (`.kkb`
    /// artifacts compiled before `str-byte-slice` moved to a prelude wrapper over
    /// `str-byte-slice-opt`). Raises `:std/invalid-utf8-boundary` on invalid bounds
    /// or mid-codepoint offsets instead of silently returning `""`.
    pub(super) fn call_builtin_str_byte_slice_tick(
        &mut self,
        arg: Data,
        span: &Span,
    ) -> Result<BuiltinOutcome, Trace> {
        let (start_data, end_data, s_data) = expect_tuple3(span, arg, "str-byte-slice")?;
        let start = expect_int(span, start_data, "str-byte-slice")?;
        let end = expect_int(span, end_data, "str-byte-slice")?;
        let kk = expect_kk_str_ref(span, &s_data, "str-byte-slice")?;
        let byte_len = kk.len();
        let valid_slice = if start < 0 || end < start {
            None
        } else {
            usize::try_from(start)
                .ok()
                .zip(usize::try_from(end).ok())
                .filter(|&(_, hi)| hi <= byte_len)
                .and_then(|(lo, hi)| kk.slice_bytes_with_alloc(lo, hi))
        };
        if let Some((sliced, alloc_b)) = valid_slice {
            if alloc_b > 0 {
                self.charge_bytes(alloc_b)?;
            }
            Ok(BuiltinOutcome::Value(Data::String(sliced)))
        } else {
            let mut fields = BTreeMap::new();
            fields.insert("start".into(), Data::Integer(start));
            fields.insert("end".into(), Data::Integer(end));
            fields.insert("byte-len".into(), Data::Integer(byte_len as i64));
            fields.insert(
                "message".into(),
                Data::string(format!(
                    "Invalid UTF-8 byte slice bounds [{}..{}] for string of byte length {}",
                    start, end, byte_len
                )),
            );
            Ok(BuiltinOutcome::Condition(
                crate::common::effect::Effect::condition(Data::tuple(vec![
                    Data::keyword("std/invalid-utf8-boundary"),
                    Data::record(fields),
                ])),
            ))
        }
    }

    pub(super) fn call_builtin_strings(
        &mut self,
        builtin: Builtin,
        arg: Data,
        span: &Span,
    ) -> Result<Data, Trace> {
        match builtin {
            Builtin::StrLen => {
                let kk = expect_kk_str_ref(span, &arg, "str-len")?;
                if kk.is_flat_ascii() {
                    return Ok(Data::Integer(kk.len() as i64));
                }
                let s = kk.as_str();
                self.charge_work_steps(s.len())?;
                Ok(Data::Integer(
                    crate::common::unicode::grapheme::grapheme_len(s) as i64,
                ))
            }
            Builtin::StrScalarLen => {
                let kk = expect_kk_str_ref(span, &arg, "str-scalar-len")?;
                if kk.is_flat_ascii() {
                    return Ok(Data::Integer(kk.len() as i64));
                }
                let s = kk.as_str();
                self.charge_work_steps(s.len())?;
                Ok(Data::Integer(s.chars().count() as i64))
            }
            Builtin::StrSplit => {
                let (delim_data, s_data) = expect_tuple2(span, arg, "str-split")?;
                let delim = expect_str_ref(span, &delim_data, "str-split")?;
                let kk = expect_kk_str_ref(span, &s_data, "str-split")?;
                let s = kk.as_str();
                self.charge_work_steps(s.len())?;
                if delim.is_empty() {
                    let count = s.chars().count();
                    self.charge_bytes(count.saturating_mul(core::mem::size_of::<Data>()))?;
                    let mut parts = Vec::with_capacity(count);
                    for (bi, ch) in s.char_indices() {
                        let (sl, alloc_b) = kk
                            .slice_bytes_with_alloc(bi, bi + ch.len_utf8())
                            .expect("valid char slice");
                        if alloc_b > 0 {
                            self.charge_bytes(alloc_b)?;
                        }
                        parts.push(Data::String(sl));
                    }
                    Ok(Data::list(parts))
                } else {
                    let count = s.matches(delim).count() + 1;
                    self.charge_bytes(count.saturating_mul(core::mem::size_of::<Data>()))?;
                    let mut parts = Vec::with_capacity(count);
                    let mut cursor = 0usize;
                    for (pos, m) in s.match_indices(delim) {
                        let (sl, alloc_b) = kk
                            .slice_bytes_with_alloc(cursor, pos)
                            .expect("valid split slice");
                        if alloc_b > 0 {
                            self.charge_bytes(alloc_b)?;
                        }
                        parts.push(Data::String(sl));
                        cursor = pos + m.len();
                    }
                    let (tail, alloc_b) = kk
                        .slice_bytes_with_alloc(cursor, s.len())
                        .expect("valid split tail slice");
                    if alloc_b > 0 {
                        self.charge_bytes(alloc_b)?;
                    }
                    parts.push(Data::String(tail));
                    Ok(Data::list(parts))
                }
            }
            Builtin::StrJoin => {
                let (sep_data, list_data) = expect_tuple2(span, arg, "str-join")?;
                let sep = expect_str_ref(span, &sep_data, "str-join")?;
                let items = match list_data {
                    Data::List(items) => items,
                    other => {
                        return Err(type_err(span, &format!(
                            "`str-join` expects a List of Strings, found '{}'",
                            other.format_preview(256)
                        )))
                    }
                };
                self.charge_work_steps(items.len())?;
                self.charge_bytes(items.len().saturating_mul(core::mem::size_of::<&str>()))?;
                let mut parts = Vec::with_capacity(items.len());
                let mut total_bytes: usize = 0;
                for item in items.iter() {
                    match item {
                        Data::String(s) => {
                            total_bytes = total_bytes.saturating_add(s.len());
                            parts.push(s.as_str());
                        }
                        other => {
                            return Err(type_err(span, &format!(
                                "`str-join` expects a List of Strings, found element '{}'",
                                other.format_preview(256)
                            )))
                        }
                    }
                }
                if parts.len() > 1 {
                    total_bytes =
                        total_bytes.saturating_add(sep.len().saturating_mul(parts.len() - 1));
                }
                self.charge_work_steps(total_bytes)?;
                self.charge_bytes(total_bytes)?;
                Ok(Data::string(parts.join(sep)))
            }
            Builtin::StrTrim => {
                let kk = expect_kk_str_ref(span, &arg, "str-trim")?;
                let s = kk.as_str();
                self.charge_work_steps(s.len())?;
                let lo = s.len() - s.trim_start().len();
                let hi = s.trim_end().len();
                if lo >= hi {
                    Ok(Data::string(""))
                } else {
                    let (sliced, alloc_b) = kk
                        .slice_bytes_with_alloc(lo, hi)
                        .expect("valid trim slice");
                    if alloc_b > 0 {
                        self.charge_bytes(alloc_b)?;
                    }
                    Ok(Data::String(sliced))
                }
            }
            Builtin::StrContains => {
                let (sub_data, s_data) = expect_tuple2(span, arg, "str-contains")?;
                let sub = expect_str_ref(span, &sub_data, "str-contains")?;
                let s = expect_str_ref(span, &s_data, "str-contains")?;
                self.charge_work_steps(s.len())?;
                Ok(Data::Boolean(s.contains(sub)))
            }
            Builtin::StrCompare => {
                let (a_data, b_data) = expect_tuple2(span, arg, "str-compare")?;
                let a = expect_str_ref(span, &a_data, "str-compare")?;
                let b = expect_str_ref(span, &b_data, "str-compare")?;
                self.charge_work_steps(a.len().min(b.len()))?;
                let ord = match a.cmp(b) {
                    core::cmp::Ordering::Less => -1,
                    core::cmp::Ordering::Equal => 0,
                    core::cmp::Ordering::Greater => 1,
                };
                Ok(Data::Integer(ord))
            }
            Builtin::StrStartsWith => {
                let (pre_data, s_data) = expect_tuple2(span, arg, "str-starts-with")?;
                let pre = expect_str_ref(span, &pre_data, "str-starts-with")?;
                let s = expect_str_ref(span, &s_data, "str-starts-with")?;
                self.charge_work_steps(pre.len().min(s.len()))?;
                Ok(Data::Boolean(s.starts_with(pre)))
            }
            Builtin::StrEndsWith => {
                let (suf_data, s_data) = expect_tuple2(span, arg, "str-ends-with")?;
                let suf = expect_str_ref(span, &suf_data, "str-ends-with")?;
                let s = expect_str_ref(span, &s_data, "str-ends-with")?;
                self.charge_work_steps(suf.len().min(s.len()))?;
                Ok(Data::Boolean(s.ends_with(suf)))
            }
            Builtin::StrReplace => {
                let (from_data, to_data, s_data) = expect_tuple3(span, arg, "str-replace")?;
                let from = expect_str_ref(span, &from_data, "str-replace")?;
                let to = expect_str_ref(span, &to_data, "str-replace")?;
                let s = expect_str_ref(span, &s_data, "str-replace")?;
                self.charge_work_steps(s.len())?;
                let matches = if from.is_empty() {
                    s.chars().count().saturating_add(1)
                } else {
                    s.matches(from).count()
                };
                let out_bytes = s
                    .len()
                    .saturating_sub(matches.saturating_mul(from.len()))
                    .saturating_add(matches.saturating_mul(to.len()));
                self.charge_work_steps(out_bytes)?;
                self.charge_bytes(out_bytes)?;
                Ok(Data::string(s.replace(from, to)))
            }
            Builtin::StrUpper => {
                let s = expect_str_ref(span, &arg, "str-upper")?;
                self.charge_work_steps(s.len())?;
                self.charge_bytes(s.len())?;
                let out = s.to_uppercase();
                if out.len() > s.len() {
                    self.charge_bytes(out.len() - s.len())?;
                }
                Ok(Data::string(out))
            }
            Builtin::StrLower => {
                let s = expect_str_ref(span, &arg, "str-lower")?;
                self.charge_work_steps(s.len())?;
                self.charge_bytes(s.len())?;
                let out = s.to_lowercase();
                if out.len() > s.len() {
                    self.charge_bytes(out.len() - s.len())?;
                }
                Ok(Data::string(out))
            }
            Builtin::StrScalars => {
                let s = expect_str_ref(span, &arg, "str-scalars")?;
                self.charge_work_steps(s.len())?;
                let n = s.chars().count();
                self.charge_bytes(s.len().saturating_add(n.saturating_mul(core::mem::size_of::<Data>())))?;
                let chars: Vec<Data> = s.chars().map(|c| Data::string(c.to_string())).collect();
                Ok(Data::list(chars))
            }
            Builtin::StrGraphemes => {
                let kk = expect_kk_str_ref(span, &arg, "str-graphemes")?;
                let s = kk.as_str();
                self.charge_work_steps(s.len())?;
                let mut clusters = Vec::new();
                for (off, g) in crate::common::unicode::grapheme::GraphemeIndices::new(s) {
                    let (sl, alloc_b) = kk
                        .slice_bytes_with_alloc(off, off + g.len())
                        .expect("valid grapheme slice");
                    self.charge_bytes(core::mem::size_of::<Data>().saturating_add(alloc_b))?;
                    clusters.push(Data::String(sl));
                }
                Ok(Data::list(clusters))
            }
            Builtin::StrSlice => {
                let (start_data, end_data, s_data) = expect_tuple3(span, arg, "str-slice")?;
                let start = expect_int(span, start_data, "str-slice")?;
                let end = expect_int(span, end_data, "str-slice")?;
                let kk = expect_kk_str_ref(span, &s_data, "str-slice")?;
                let lo = usize::try_from(start.max(0)).unwrap_or(usize::MAX);
                let hi = usize::try_from(end.max(0)).unwrap_or(usize::MAX);
                let (blo, bhi) = if kk.is_flat_ascii() {
                    let n = kk.len();
                    (lo.min(n), hi.min(n))
                } else {
                    let s = kk.as_str();
                    self.charge_work_steps(s.len())?;
                    crate::common::unicode::grapheme::grapheme_slice_bytes(s, lo, hi)
                };
                if blo >= bhi {
                    Ok(Data::string(""))
                } else {
                    let (sliced, alloc_b) = kk
                        .slice_bytes_with_alloc(blo, bhi)
                        .expect("valid grapheme slice");
                    if alloc_b > 0 {
                        self.charge_bytes(alloc_b)?;
                    }
                    Ok(Data::String(sliced))
                }
            }
            Builtin::StrScalarSlice => {
                let (start_data, end_data, s_data) =
                    expect_tuple3(span, arg, "str-scalar-slice")?;
                let start = expect_int(span, start_data, "str-scalar-slice")?;
                let end = expect_int(span, end_data, "str-scalar-slice")?;
                let kk = expect_kk_str_ref(span, &s_data, "str-scalar-slice")?;
                let lo = usize::try_from(start.max(0)).unwrap_or(usize::MAX);
                let hi = usize::try_from(end.max(0)).unwrap_or(usize::MAX);
                if lo >= hi {
                    Ok(Data::string(""))
                } else if kk.is_flat_ascii() {
                    let n = kk.len();
                    let blo = lo.min(n);
                    let bhi = hi.min(n);
                    if blo >= bhi {
                        Ok(Data::string(""))
                    } else {
                        let (sliced, alloc_b) = kk
                            .slice_bytes_with_alloc(blo, bhi)
                            .expect("valid flat ASCII slice");
                        if alloc_b > 0 {
                            self.charge_bytes(alloc_b)?;
                        }
                        Ok(Data::String(sliced))
                    }
                } else {
                    let s = kk.as_str();
                    self.charge_work_steps(s.len())?;
                    let mut byte_lo = s.len();
                    let mut byte_hi = s.len();
                    let mut found_lo = false;
                    for (ci, (bi, _)) in s.char_indices().enumerate() {
                        if ci == lo {
                            byte_lo = bi;
                            found_lo = true;
                        }
                        if ci == hi {
                            byte_hi = bi;
                            break;
                        }
                    }
                    if !found_lo || byte_lo >= byte_hi {
                        Ok(Data::string(""))
                    } else {
                        let (sliced, alloc_b) = kk
                            .slice_bytes_with_alloc(byte_lo, byte_hi)
                            .expect("valid char-boundary slice");
                        if alloc_b > 0 {
                            self.charge_bytes(alloc_b)?;
                        }
                        Ok(Data::String(sliced))
                    }
                }
            }
            Builtin::StrByteSliceOpt => {
                let (start_data, end_data, s_data) =
                    expect_tuple3(span, arg, "str-byte-slice-opt")?;
                let start = expect_int(span, start_data, "str-byte-slice-opt")?;
                let end = expect_int(span, end_data, "str-byte-slice-opt")?;
                let kk = expect_kk_str_ref(span, &s_data, "str-byte-slice-opt")?;
                if start < 0 || end < start {
                    return Ok(Data::label("None", Data::Unit));
                }
                let Ok(lo) = usize::try_from(start) else {
                    return Ok(Data::label("None", Data::Unit));
                };
                let Ok(hi) = usize::try_from(end) else {
                    return Ok(Data::label("None", Data::Unit));
                };
                if hi > kk.len() {
                    return Ok(Data::label("None", Data::Unit));
                }
                if let Some((sliced, alloc_b)) = kk.slice_bytes_with_alloc(lo, hi) {
                    if alloc_b > 0 {
                        self.charge_bytes(alloc_b)?;
                    }
                    Ok(Data::label("Some", Data::String(sliced)))
                } else {
                    Ok(Data::label("None", Data::Unit))
                }
            }
            Builtin::StrByteLen => {
                let s = expect_str_ref(span, &arg, "str-byte-len")?;
                Ok(Data::Integer(s.len() as i64))
            }
            Builtin::StrGraphemeAt => {
                let (idx_data, s_data) = expect_tuple2(span, arg, "str-grapheme-at")?;
                let idx = expect_int(span, idx_data, "str-grapheme-at")?;
                let kk = expect_kk_str_ref(span, &s_data, "str-grapheme-at")?;
                if idx < 0 {
                    Ok(Data::label("None", Data::Unit))
                } else if kk.is_flat_ascii() {
                    let i = idx as usize;
                    if i < kk.len() {
                        let (sliced, alloc_b) = kk
                            .slice_bytes_with_alloc(i, i + 1)
                            .expect("valid flat ASCII index");
                        if alloc_b > 0 {
                            self.charge_bytes(alloc_b)?;
                        }
                        Ok(Data::label("Some", Data::String(sliced)))
                    } else {
                        Ok(Data::label("None", Data::Unit))
                    }
                } else {
                    let s = kk.as_str();
                    self.charge_work_steps(s.len())?;
                    match crate::common::unicode::grapheme::grapheme_at_bytes(s, idx as usize) {
                        Some((lo, hi)) => {
                            let (sliced, alloc_b) = kk
                                .slice_bytes_with_alloc(lo, hi)
                                .expect("valid grapheme slice");
                            if alloc_b > 0 {
                                self.charge_bytes(alloc_b)?;
                            }
                            Ok(Data::label("Some", Data::String(sliced)))
                        }
                        None => Ok(Data::label("None", Data::Unit)),
                    }
                }
            }
            Builtin::StrDisplayWidth => {
                let s = expect_str_ref(span, &arg, "str-display-width")?;
                self.charge_work_steps(s.len())?;
                if s.as_bytes().contains(&0x1B) {
                    self.charge_bytes(s.len())?;
                }
                Ok(Data::Integer(
                    crate::common::unicode::grapheme::display_width(s) as i64,
                ))
            }
            Builtin::StrIndexOf => {
                let (needle_data, hay_data) = expect_tuple2(span, arg, "str-index-of")?;
                let needle = expect_str_ref(span, &needle_data, "str-index-of")?;
                let hay_kk = expect_kk_str_ref(span, &hay_data, "str-index-of")?;
                let hay = hay_kk.as_str();
                if hay_kk.is_flat_ascii() {
                    match self.find_str_from_budgeted(needle, 0, hay, "str-index-of", span)? {
                        Some(b_idx) => Ok(Data::label("Some", Data::Integer(b_idx as i64))),
                        None => Ok(Data::none_shared()),
                    }
                } else if self.remaining_step_budget().is_some() {
                    let (_, init_budget) = self.take_op_step_budget(usize::MAX);
                    let mut budget = init_budget;
                    let res = crate::common::unicode::grapheme::grapheme_index_of_budgeted(
                        hay,
                        needle,
                        &mut budget,
                    );
                    self.commit_op_step_budget(init_budget, budget);
                    match res {
                        Ok(Some(g_idx)) => Ok(Data::label("Some", Data::Integer(g_idx as i64))),
                        Ok(None) => Ok(Data::none_shared()),
                        Err(_) => Err(Trace::error(
                            "Budget",
                            "`str-index-of` exceeded VM step budget",
                            vec![span.clone()],
                        )),
                    }
                } else {
                    match crate::common::unicode::grapheme::grapheme_index_of(hay, needle) {
                        Some(g_idx) => Ok(Data::label("Some", Data::Integer(g_idx as i64))),
                        None => Ok(Data::none_shared()),
                    }
                }
            }
            Builtin::StrIndexOfFrom => {
                let (needle_data, from_data, hay_data) =
                    expect_tuple3(span, arg, "str-index-of-from")?;
                let needle = expect_str_ref(span, &needle_data, "str-index-of-from")?;
                let from = expect_int(span, from_data, "str-index-of-from")?;
                let hay_kk = expect_kk_str_ref(span, &hay_data, "str-index-of-from")?;
                let Ok(from_gi) = usize::try_from(from) else {
                    return Ok(Data::none_shared());
                };
                let hay = hay_kk.as_str();
                if hay_kk.is_flat_ascii() {
                    if from_gi > hay.len() {
                        return Ok(Data::none_shared());
                    }
                    match self.find_str_from_budgeted(
                        needle,
                        from_gi,
                        hay,
                        "str-index-of-from",
                        span,
                    )? {
                        Some(b_idx) => Ok(Data::label("Some", Data::Integer(b_idx as i64))),
                        None => Ok(Data::none_shared()),
                    }
                } else if self.remaining_step_budget().is_some() {
                    let (_, init_budget) = self.take_op_step_budget(usize::MAX);
                    let mut budget = init_budget;
                    let res = crate::common::unicode::grapheme::grapheme_index_of_from_budgeted(
                        hay,
                        needle,
                        from_gi,
                        &mut budget,
                    );
                    self.commit_op_step_budget(init_budget, budget);
                    match res {
                        Ok(Some(g_idx)) => Ok(Data::label("Some", Data::Integer(g_idx as i64))),
                        Ok(None) => Ok(Data::none_shared()),
                        Err(_) => Err(Trace::error(
                            "Budget",
                            "`str-index-of-from` exceeded VM step budget",
                            vec![span.clone()],
                        )),
                    }
                } else {
                    match crate::common::unicode::grapheme::grapheme_index_of_from(
                        hay, needle, from_gi,
                    ) {
                        Some(g_idx) => Ok(Data::label("Some", Data::Integer(g_idx as i64))),
                        None => Ok(Data::none_shared()),
                    }
                }
            }
            Builtin::StrByteIndexOf => {
                let (needle_data, hay_data) = expect_tuple2(span, arg, "str-byte-index-of")?;
                let needle = expect_str_ref(span, &needle_data, "str-byte-index-of")?;
                let hay = expect_str_ref(span, &hay_data, "str-byte-index-of")?;
                match self.find_str_from_budgeted(needle, 0, hay, "str-byte-index-of", span)? {
                    Some(pos) => Ok(Data::label("Some", Data::Integer(pos as i64))),
                    None => Ok(Data::none_shared()),
                }
            }
            Builtin::StrByteIndexOfFrom => {
                let (needle_data, off_data, hay_data) =
                    expect_tuple3(span, arg, "str-byte-index-of-from")?;
                let needle = expect_str_ref(span, &needle_data, "str-byte-index-of-from")?;
                let off = expect_int(span, off_data, "str-byte-index-of-from")?;
                let hay = expect_str_ref(span, &hay_data, "str-byte-index-of-from")?;
                let Ok(offset) = usize::try_from(off) else {
                    return Ok(Data::none_shared());
                };
                if offset > hay.len() || !hay.is_char_boundary(offset) {
                    return Ok(Data::none_shared());
                }
                match self.find_str_from_budgeted(
                    needle,
                    offset,
                    hay,
                    "str-byte-index-of-from",
                    span,
                )? {
                    Some(pos) => Ok(Data::label("Some", Data::Integer(pos as i64))),
                    None => Ok(Data::none_shared()),
                }
            }
            Builtin::StrLastIndexOf => {
                let (needle_data, hay_data) = expect_tuple2(span, arg, "str-last-index-of")?;
                let needle = expect_str_ref(span, &needle_data, "str-last-index-of")?;
                let hay_kk = expect_kk_str_ref(span, &hay_data, "str-last-index-of")?;
                let hay = hay_kk.as_str();
                if hay_kk.is_flat_ascii() {
                    match self.rfind_str_in_window_budgeted(
                        needle,
                        hay.len(),
                        hay,
                        "str-last-index-of",
                        span,
                    )? {
                        Some(b_idx) => Ok(Data::label("Some", Data::Integer(b_idx as i64))),
                        None => Ok(Data::none_shared()),
                    }
                } else if self.remaining_step_budget().is_some() {
                    let (_, init_budget) = self.take_op_step_budget(usize::MAX);
                    let mut budget = init_budget;
                    let res = crate::common::unicode::grapheme::grapheme_last_index_of_budgeted(
                        hay,
                        needle,
                        &mut budget,
                    );
                    self.commit_op_step_budget(init_budget, budget);
                    match res {
                        Ok(Some(g_idx)) => Ok(Data::label("Some", Data::Integer(g_idx as i64))),
                        Ok(None) => Ok(Data::none_shared()),
                        Err(_) => Err(Trace::error(
                            "Budget",
                            "`str-last-index-of` exceeded VM step budget",
                            vec![span.clone()],
                        )),
                    }
                } else {
                    match crate::common::unicode::grapheme::grapheme_last_index_of(hay, needle) {
                        Some(g_idx) => Ok(Data::label("Some", Data::Integer(g_idx as i64))),
                        None => Ok(Data::none_shared()),
                    }
                }
            }
            Builtin::StrLastIndexOfFrom => {
                let (needle_data, from_data, hay_data) =
                    expect_tuple3(span, arg, "str-last-index-of-from")?;
                let needle = expect_str_ref(span, &needle_data, "str-last-index-of-from")?;
                let from = expect_int(span, from_data, "str-last-index-of-from")?;
                let hay_kk = expect_kk_str_ref(span, &hay_data, "str-last-index-of-from")?;
                let Ok(max_gi) = usize::try_from(from) else {
                    return Ok(Data::none_shared());
                };
                let hay = hay_kk.as_str();
                if hay_kk.is_flat_ascii() {
                    if max_gi > hay.len() {
                        return Ok(Data::none_shared());
                    }
                    if needle.is_empty() {
                        return Ok(Data::label("Some", Data::Integer(max_gi as i64)));
                    }
                    let window_end = hay.len().min(max_gi.saturating_add(needle.len()));
                    match self.rfind_str_in_window_budgeted(
                        needle,
                        window_end,
                        hay,
                        "str-last-index-of-from",
                        span,
                    )? {
                        Some(b_idx) => Ok(Data::label("Some", Data::Integer(b_idx as i64))),
                        None => Ok(Data::none_shared()),
                    }
                } else if self.remaining_step_budget().is_some() {
                    let (_, init_budget) = self.take_op_step_budget(usize::MAX);
                    let mut budget = init_budget;
                    let res =
                        crate::common::unicode::grapheme::grapheme_last_index_of_from_budgeted(
                            hay,
                            needle,
                            max_gi,
                            &mut budget,
                        );
                    self.commit_op_step_budget(init_budget, budget);
                    match res {
                        Ok(Some(g_idx)) => Ok(Data::label("Some", Data::Integer(g_idx as i64))),
                        Ok(None) => Ok(Data::none_shared()),
                        Err(_) => Err(Trace::error(
                            "Budget",
                            "`str-last-index-of-from` exceeded VM step budget",
                            vec![span.clone()],
                        )),
                    }
                } else {
                    match crate::common::unicode::grapheme::grapheme_last_index_of_from(
                        hay, needle, max_gi,
                    ) {
                        Some(g_idx) => Ok(Data::label("Some", Data::Integer(g_idx as i64))),
                        None => Ok(Data::none_shared()),
                    }
                }
            }
            Builtin::StrByteLastIndexOf => {
                let (needle_data, hay_data) = expect_tuple2(span, arg, "str-byte-last-index-of")?;
                let needle = expect_str_ref(span, &needle_data, "str-byte-last-index-of")?;
                let hay = expect_str_ref(span, &hay_data, "str-byte-last-index-of")?;
                match self.rfind_str_in_window_budgeted(
                    needle,
                    hay.len(),
                    hay,
                    "str-byte-last-index-of",
                    span,
                )? {
                    Some(pos) => Ok(Data::label("Some", Data::Integer(pos as i64))),
                    None => Ok(Data::none_shared()),
                }
            }
            Builtin::StrByteLastIndexOfFrom => {
                let (needle_data, off_data, hay_data) =
                    expect_tuple3(span, arg, "str-byte-last-index-of-from")?;
                let needle = expect_str_ref(span, &needle_data, "str-byte-last-index-of-from")?;
                let off = expect_int(span, off_data, "str-byte-last-index-of-from")?;
                let hay = expect_str_ref(span, &hay_data, "str-byte-last-index-of-from")?;
                let Ok(offset) = usize::try_from(off) else {
                    return Ok(Data::none_shared());
                };
                if offset > hay.len() || !hay.is_char_boundary(offset) {
                    return Ok(Data::none_shared());
                }
                if needle.is_empty() {
                    return Ok(Data::label("Some", Data::Integer(offset as i64)));
                }
                let window_end = hay.len().min(offset.saturating_add(needle.len()));
                match self.rfind_str_in_window_budgeted(
                    needle,
                    window_end,
                    hay,
                    "str-byte-last-index-of-from",
                    span,
                )? {
                    Some(pos) => Ok(Data::label("Some", Data::Integer(pos as i64))),
                    None => Ok(Data::none_shared()),
                }
            }
            Builtin::StrStripPrefix => {
                let (pre_data, s_data) = expect_tuple2(span, arg, "str-strip-prefix")?;
                let pre = expect_str_ref(span, &pre_data, "str-strip-prefix")?;
                let kk = expect_kk_str_ref(span, &s_data, "str-strip-prefix")?;
                let s = kk.as_str();
                self.charge_work_steps(pre.len().min(s.len()))?;
                if s.starts_with(pre) {
                    let alloc_b = kk
                        .slice_bytes_alloc_cost(pre.len(), s.len())
                        .expect("valid strip-prefix UTF-8 slice");
                    if alloc_b > 0 {
                        self.charge_bytes(alloc_b)?;
                    }
                    let (sliced, actual_b) = kk
                        .slice_bytes_with_alloc(pre.len(), s.len())
                        .expect("valid strip-prefix UTF-8 slice");
                    debug_assert_eq!(actual_b, alloc_b);
                    Ok(Data::String(sliced))
                } else {
                    Ok(s_data)
                }
            }
            Builtin::StrStripSuffix => {
                let (suf_data, s_data) = expect_tuple2(span, arg, "str-strip-suffix")?;
                let suf = expect_str_ref(span, &suf_data, "str-strip-suffix")?;
                let kk = expect_kk_str_ref(span, &s_data, "str-strip-suffix")?;
                let s = kk.as_str();
                self.charge_work_steps(suf.len().min(s.len()))?;
                if s.ends_with(suf) {
                    let end = s.len() - suf.len();
                    let alloc_b = kk
                        .slice_bytes_alloc_cost(0, end)
                        .expect("valid strip-suffix UTF-8 slice");
                    if alloc_b > 0 {
                        self.charge_bytes(alloc_b)?;
                    }
                    let (sliced, actual_b) = kk
                        .slice_bytes_with_alloc(0, end)
                        .expect("valid strip-suffix UTF-8 slice");
                    debug_assert_eq!(actual_b, alloc_b);
                    Ok(Data::String(sliced))
                } else {
                    Ok(s_data)
                }
            }
            Builtin::StrSplitOnce => {
                let (delim_data, s_data) = expect_tuple2(span, arg, "str-split-once")?;
                let delim = expect_str_ref(span, &delim_data, "str-split-once")?;
                let kk = expect_kk_str_ref(span, &s_data, "str-split-once")?;
                let s = kk.as_str();
                if delim.is_empty() {
                    self.charge_bytes(core::mem::size_of::<Data>().saturating_mul(2))?;
                    return Ok(Data::label(
                        "Some",
                        Data::tuple(vec![Data::string(""), Data::String(kk.clone())]),
                    ));
                }
                match self.find_str_from_budgeted(delim, 0, s, "str-split-once", span)? {
                    Some(pos) => {
                        let rhs_start = pos + delim.len();
                        let alloc_l = kk
                            .slice_bytes_alloc_cost(0, pos)
                            .expect("valid split-once lhs UTF-8 slice");
                        let alloc_r = kk
                            .slice_bytes_alloc_cost(rhs_start, s.len())
                            .expect("valid split-once rhs UTF-8 slice");
                        self.charge_bytes(
                            alloc_l
                                .saturating_add(alloc_r)
                                .saturating_add(core::mem::size_of::<Data>().saturating_mul(2)),
                        )?;
                        let (lhs, actual_l) = kk
                            .slice_bytes_with_alloc(0, pos)
                            .expect("valid split-once lhs UTF-8 slice");
                        let (rhs, actual_r) = kk
                            .slice_bytes_with_alloc(rhs_start, s.len())
                            .expect("valid split-once rhs UTF-8 slice");
                        debug_assert_eq!(actual_l, alloc_l);
                        debug_assert_eq!(actual_r, alloc_r);
                        Ok(Data::label(
                            "Some",
                            Data::tuple(vec![Data::String(lhs), Data::String(rhs)]),
                        ))
                    }
                    None => Ok(Data::none_shared()),
                }
            }
            Builtin::StrRsplitOnce => {
                let (delim_data, s_data) = expect_tuple2(span, arg, "str-rsplit-once")?;
                let delim = expect_str_ref(span, &delim_data, "str-rsplit-once")?;
                let kk = expect_kk_str_ref(span, &s_data, "str-rsplit-once")?;
                let s = kk.as_str();
                if delim.is_empty() {
                    self.charge_bytes(core::mem::size_of::<Data>().saturating_mul(2))?;
                    return Ok(Data::label(
                        "Some",
                        Data::tuple(vec![Data::String(kk.clone()), Data::string("")]),
                    ));
                }
                self.charge_work_steps(s.len())?;
                match s.rfind(delim) {
                    Some(pos) => {
                        let rhs_start = pos + delim.len();
                        let alloc_l = kk
                            .slice_bytes_alloc_cost(0, pos)
                            .expect("valid rsplit-once lhs UTF-8 slice");
                        let alloc_r = kk
                            .slice_bytes_alloc_cost(rhs_start, s.len())
                            .expect("valid rsplit-once rhs UTF-8 slice");
                        self.charge_bytes(
                            alloc_l
                                .saturating_add(alloc_r)
                                .saturating_add(core::mem::size_of::<Data>().saturating_mul(2)),
                        )?;
                        let (lhs, actual_l) = kk
                            .slice_bytes_with_alloc(0, pos)
                            .expect("valid rsplit-once lhs UTF-8 slice");
                        let (rhs, actual_r) = kk
                            .slice_bytes_with_alloc(rhs_start, s.len())
                            .expect("valid rsplit-once rhs UTF-8 slice");
                        debug_assert_eq!(actual_l, alloc_l);
                        debug_assert_eq!(actual_r, alloc_r);
                        Ok(Data::label(
                            "Some",
                            Data::tuple(vec![Data::String(lhs), Data::String(rhs)]),
                        ))
                    }
                    None => Ok(Data::none_shared()),
                }
            }
            Builtin::StrTrimStart => {
                let kk = expect_kk_str_ref(span, &arg, "str-trim-start")?;
                let s = kk.as_str();
                self.charge_work_steps(s.len())?;
                let lo = s.len() - s.trim_start().len();
                let (sliced, alloc_b) = kk
                    .slice_bytes_with_alloc(lo, s.len())
                    .expect("valid trim-start slice");
                if alloc_b > 0 {
                    self.charge_bytes(alloc_b)?;
                }
                Ok(Data::String(sliced))
            }
            Builtin::StrTrimEnd => {
                let kk = expect_kk_str_ref(span, &arg, "str-trim-end")?;
                let s = kk.as_str();
                self.charge_work_steps(s.len())?;
                let hi = s.trim_end().len();
                let (sliced, alloc_b) = kk
                    .slice_bytes_with_alloc(0, hi)
                    .expect("valid trim-end slice");
                if alloc_b > 0 {
                    self.charge_bytes(alloc_b)?;
                }
                Ok(Data::String(sliced))
            }
            Builtin::StrCodepoints => {
                let s = expect_str_ref(span, &arg, "str-codepoints")?;
                self.charge_work_steps(s.len())?;
                let n = s.chars().count();
                self.charge_bytes(n.saturating_mul(core::mem::size_of::<Data>()))?;
                let cps: Vec<Data> = s.chars().map(|c| Data::Integer(c as u32 as i64)).collect();
                Ok(Data::list(cps))
            }
            Builtin::StrFromCodepoints => {
                let items = match arg {
                    Data::List(items) => items,
                    other => {
                        return Err(type_err(span, &format!(
                            "`str-from-codepoints` expects a List of Ints, found '{}'",
                            other.format_preview(256)
                        )))
                    }
                };
                self.charge_work_steps(items.len())?;
                // Worst-case 4 UTF-8 bytes per scalar value; pre-charge exact needed bytes.
                let mut total_utf8 = 0usize;
                for item in items.iter() {
                    let Data::Integer(n) = item else {
                        return Err(type_err(span, &format!(
                            "`str-from-codepoints` expects Int elements, found '{}'",
                            item.format_preview(256)
                        )));
                    };
                    if *n < 0 || *n > 0x10FFFF {
                        return Ok(Data::label(
                            "Err",
                            Data::string(format!("Invalid Unicode code point: {}", n)),
                        ));
                    }
                    match char::from_u32(*n as u32) {
                        Some(ch) => total_utf8 = total_utf8.saturating_add(ch.len_utf8()),
                        None => {
                            return Ok(Data::label(
                                "Err",
                                Data::string(format!("Invalid Unicode surrogate code point: 0x{:X}", n)),
                            ));
                        }
                    }
                }
                self.charge_bytes(total_utf8)?;
                let mut out = String::with_capacity(total_utf8);
                for item in items.iter() {
                    if let Data::Integer(n) = item {
                        if let Some(ch) = char::from_u32(*n as u32) {
                            out.push(ch);
                        }
                    }
                }
                Ok(Data::label("Ok", Data::string(out)))
            }
            Builtin::StrFoldCase => {
                let s = expect_str_ref(span, &arg, "str-fold-case")?;
                let (_, init_budget) = self.take_op_step_budget(5_000_000);
                let mut budget = init_budget;
                let max_bytes = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                let res = crate::common::unicode::norm::canonical_casefold_budgeted(
                    s,
                    &mut budget,
                    max_bytes,
                );
                self.commit_op_step_budget(init_budget, budget);
                match res {
                    Ok(folded) => {
                        self.charge_bytes(folded.len())?;
                        Ok(Data::string(folded))
                    }
                    Err(e) => Err(self.norm_err_to_trace(e, "str-fold-case", max_bytes, span)),
                }
            }
            Builtin::StrNfc | Builtin::StrNfd | Builtin::StrNfkc | Builtin::StrNfkd => {
                let op_name = builtin.name();
                let kk = expect_kk_str_ref(span, &arg, op_name)?;
                if kk.is_flat_ascii() {
                    return Ok(Data::String(kk.clone()));
                }
                let s = kk.as_str();
                let (_, init_budget) = self.take_op_step_budget(5_000_000);
                let mut budget = init_budget;
                let max_bytes = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                let res = match builtin {
                    Builtin::StrNfc => crate::common::unicode::norm::normalize_nfc_budgeted(
                        s,
                        &mut budget,
                        max_bytes,
                    ),
                    Builtin::StrNfd => crate::common::unicode::norm::normalize_nfd_budgeted(
                        s,
                        &mut budget,
                        max_bytes,
                    ),
                    Builtin::StrNfkc => crate::common::unicode::norm::normalize_nfkc_budgeted(
                        s,
                        &mut budget,
                        max_bytes,
                    ),
                    _ => crate::common::unicode::norm::normalize_nfkd_budgeted(
                        s,
                        &mut budget,
                        max_bytes,
                    ),
                };
                self.commit_op_step_budget(init_budget, budget);
                match res {
                    Ok(out) => {
                        self.charge_bytes(out.len())?;
                        Ok(Data::string(out))
                    }
                    Err(e) => Err(self.norm_err_to_trace(e, op_name, max_bytes, span)),
                }
            }
            Builtin::StrIsNfc => {
                let kk = expect_kk_str_ref(span, &arg, "str-is-nfc")?;
                if kk.is_flat_ascii() {
                    return Ok(Data::Boolean(true));
                }
                let s = kk.as_str();
                let (_, init_budget) = self.take_op_step_budget(5_000_000);
                let mut budget = init_budget;
                let max_bytes = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                let res = crate::common::unicode::norm::is_nfc_budgeted(s, &mut budget, max_bytes);
                self.commit_op_step_budget(init_budget, budget);
                match res {
                    Ok(flag) => Ok(Data::Boolean(flag)),
                    Err(e) => Err(self.norm_err_to_trace(e, "str-is-nfc", max_bytes, span)),
                }
            }
            Builtin::StrCanonEq => {
                let (a_data, b_data) = expect_tuple2(span, arg, "str-canon-eq")?;
                let a = expect_str_ref(span, &a_data, "str-canon-eq")?;
                let b = expect_str_ref(span, &b_data, "str-canon-eq")?;
                let (_, init_budget) = self.take_op_step_budget(5_000_000);
                let mut budget = init_budget;
                let max_bytes = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                let res =
                    crate::common::unicode::norm::canon_eq_budgeted(a, b, &mut budget, max_bytes);
                self.commit_op_step_budget(init_budget, budget);
                match res {
                    Ok(flag) => Ok(Data::Boolean(flag)),
                    Err(e) => Err(self.norm_err_to_trace(e, "str-canon-eq", max_bytes, span)),
                }
            }
            Builtin::StrCanonCmp => {
                let (a_data, b_data) = expect_tuple2(span, arg, "str-canon-cmp")?;
                let a = expect_str_ref(span, &a_data, "str-canon-cmp")?;
                let b = expect_str_ref(span, &b_data, "str-canon-cmp")?;
                let (_, init_budget) = self.take_op_step_budget(5_000_000);
                let mut budget = init_budget;
                let max_bytes = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                let res =
                    crate::common::unicode::norm::canon_cmp_budgeted(a, b, &mut budget, max_bytes);
                self.commit_op_step_budget(init_budget, budget);
                match res {
                    Ok(core::cmp::Ordering::Less) => Ok(Data::Integer(-1)),
                    Ok(core::cmp::Ordering::Equal) => Ok(Data::Integer(0)),
                    Ok(core::cmp::Ordering::Greater) => Ok(Data::Integer(1)),
                    Err(e) => Err(self.norm_err_to_trace(e, "str-canon-cmp", max_bytes, span)),
                }
            }
            Builtin::StrRepeat => {
                let (count_data, s_data) = expect_tuple2(span, arg, "str-repeat")?;
                let count = expect_int(span, count_data, "str-repeat")?;
                let s = expect_str_ref(span, &s_data, "str-repeat")?;
                if count <= 0 || s.is_empty() {
                    Ok(Data::string(""))
                } else {
                    let count_usize = usize::try_from(count).unwrap_or(usize::MAX);
                    let max_bytes = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                    let total_bytes = count_usize.checked_mul(s.len());
                    match total_bytes {
                        Some(n) if n <= max_bytes => {
                            self.charge_work_steps(n)?;
                            self.charge_bytes(n)?;
                            Ok(Data::string(s.repeat(count_usize)))
                        }
                        _ => {
                            if let Some(limit) = self.budgets.memory_budget {
                                self.charge_bytes(limit.saturating_add(1))?;
                            }
                            Err(Trace::error(
                                "Resource",
                                &format!(
                                    "`str-repeat` result size exceeds maximum memory limit ({} bytes)",
                                    max_bytes
                                ),
                                vec![span.clone()],
                            ))
                        }
                    }
                }
            }
            Builtin::ParseIntRadix => {
                let (radix_data, s_data) = expect_tuple2(span, arg, "parse-int-radix")?;
                let radix = expect_int(span, radix_data, "parse-int-radix")?;
                let s = expect_str_ref(span, &s_data, "parse-int-radix")?;
                self.charge_work_steps(s.len())?;
                if !(2..=36).contains(&radix) {
                    return Ok(Data::label(
                        "Err",
                        Data::string(format!(
                            "parse-int-radix expects radix between 2 and 36, got {}",
                            radix
                        )),
                    ));
                }
                match i64::from_str_radix(s.trim(), radix as u32) {
                    Ok(n) => Ok(Data::label("Ok", Data::Integer(n))),
                    Err(e) => Ok(Data::label("Err", Data::string(e.to_string()))),
                }
            }
            Builtin::StrConcat => {
                let xs = match arg {
                    Data::List(items) => items,
                    other => {
                        return Err(type_err(span, &format!(
                            "`str-concat` expects a list of strings, found '{}'",
                            other.kind_name()
                        )));
                    }
                };
                let slice = xs.as_slice();
                self.charge_work_steps(slice.len())?;
                let mut total_bytes: usize = 0;
                for item in slice {
                    let Data::String(s) = item else {
                        return Err(type_err(span, &format!(
                            "`str-concat` expects string elements, found '{}'",
                            item.kind_name()
                        )));
                    };
                    total_bytes = total_bytes.checked_add(s.len()).ok_or_else(|| {
                        Trace::error(
                            "Resource",
                            "`str-concat` result length overflow",
                            vec![span.clone()],
                        )
                    })?;
                }
                self.charge_work_steps(total_bytes)?;
                self.charge_bytes(total_bytes)?;
                let mut out = String::with_capacity(total_bytes);
                for item in slice {
                    if let Data::String(s) = item {
                        out.push_str(s.as_str());
                    }
                }
                Ok(Data::string(out))
            }
            Builtin::Inspect => {
                // Format with a hard byte bound derived from BOTH remaining
                // memory and step budgets BEFORE allocating output so shared
                // DAG bombs cannot OOM or stall the host.
                let (max_bytes, step_limited) = self.format_max_bytes_budget(1);
                match arg.format_inspect_bounded(max_bytes) {
                    Ok(rendered) => {
                        self.charge_work_steps(rendered.len())?;
                        self.charge_bytes(rendered.len())?;
                        Ok(Data::string(rendered))
                    }
                    Err(_) => Err(self.format_budget_exceeded_err(
                        "inspect",
                        max_bytes,
                        1,
                        step_limited,
                        span,
                    )),
                }
            }
            Builtin::OpaqueScopeNew => {
                let id = NEXT_OPAQUE_SCOPE_ID.fetch_add(1, AtomicOrdering::Relaxed);
                Ok(Data::Integer(id as i64))
            }
            Builtin::SealOpaqueRecord => {
                let (ty_data, scope_data, val_data) =
                    expect_tuple3(span, arg, "__seal-opaque-record")?;
                self.seal_opaque_direct(builtin, ty_data, scope_data, val_data, span)
            }
            Builtin::SealOpaqueLabel => {
                let (ty_data, scope_data, val_data) =
                    expect_tuple3(span, arg, "__seal-opaque-label")?;
                self.seal_opaque_direct(builtin, ty_data, scope_data, val_data, span)
            }
            Builtin::InspectScoped => {
                let (scopes_data, val_data) = expect_tuple2(span, arg, "__inspect-scoped")?;
                let scope_items = match scopes_data {
                    Data::List(items) => items,
                    other => {
                        return Err(type_err(
                            span,
                            &format!(
                                "`__inspect-scoped` expects a List of scope IDs, found '{}'",
                                other.format_preview(256)
                            ),
                        ));
                    }
                };
                let scope_len = scope_items.len();
                self.charge_work_steps(scope_len)?;
                if scope_len > 16 {
                    let sort_units = scope_len.saturating_mul(scope_len.ilog2() as usize + 1);
                    self.charge_work_steps(sort_units)?;
                }
                self.charge_bytes(scope_len.saturating_mul(core::mem::size_of::<u64>()))?;
                let mut active_scopes: Vec<u64> = Vec::with_capacity(scope_len);
                for item in scope_items.iter() {
                    match item {
                        Data::Integer(id) => active_scopes.push(*id as u64),
                        other => {
                            return Err(type_err(
                                span,
                                &format!(
                                    "`__inspect-scoped` expects Int scope IDs, found '{}'",
                                    other.format_preview(256)
                                ),
                            ));
                        }
                    }
                }
                if active_scopes.len() > 1 {
                    active_scopes.sort_unstable();
                    active_scopes.dedup();
                }
                let scope_factor = (active_scopes.len() / 16).max(1);
                let (max_bytes, step_limited) = self.format_max_bytes_budget(scope_factor);
                match val_data.format_inspect_bounded_in_scopes(max_bytes, &active_scopes) {
                    Ok(rendered) => {
                        self.charge_work_steps(rendered.len().saturating_mul(scope_factor))?;
                        self.charge_bytes(rendered.len())?;
                        Ok(Data::string(rendered))
                    }
                    Err(_) => Err(self.format_budget_exceeded_err(
                        "inspect",
                        max_bytes,
                        scope_factor,
                        step_limited,
                        span,
                    )),
                }
            }
            Builtin::PrimToString => match arg {
                Data::String(s) => Ok(Data::String(s)),
                other => {
                    // Format with a hard byte bound derived from BOTH remaining
                    // memory and step budgets BEFORE allocating output so shared
                    // DAG bombs cannot OOM or stall the host.
                    let (max_bytes, step_limited) = self.format_max_bytes_budget(1);
                    match other.format_bounded(max_bytes) {
                        Ok(rendered) => {
                            self.charge_work_steps(rendered.len())?;
                            self.charge_bytes(rendered.len())?;
                            Ok(Data::string(rendered))
                        }
                        Err(_) => Err(self.format_budget_exceeded_err(
                            "to-string",
                            max_bytes,
                            1,
                            step_limited,
                            span,
                        )),
                    }
                }
            },
            Builtin::PrimEq => {
                let (a, b) = expect_tuple2(span, arg, "__prim-eq")?;
                Ok(Data::Boolean(self.eq_bounded(&a, &b)?))
            }
            _ => unreachable!("non-string builtin routed to strings"),
        }
    }

    fn format_max_bytes_budget(&self, scope_factor: usize) -> (usize, bool) {
        let mem_cap = self.remaining_memory_budget().unwrap_or(16 * 1024 * 1024);
        if let Some(rem_steps) = self.remaining_step_budget() {
            let factor = scope_factor.max(1);
            let step_cap = rem_steps.saturating_mul(64).saturating_add(63) / factor;
            if step_cap < mem_cap {
                return (step_cap, true);
            }
        }
        (mem_cap, false)
    }

    fn format_budget_exceeded_err(
        &mut self,
        op_name: &str,
        max_bytes: usize,
        scope_factor: usize,
        step_limited: bool,
        span: &Span,
    ) -> Trace {
        if step_limited {
            let _ = self.charge_work_steps(
                max_bytes
                    .saturating_mul(scope_factor.max(1))
                    .saturating_add(64),
            );
            return Trace::error(
                "Budget",
                &format!("`{}` exceeded VM step budget", op_name),
                vec![span.clone()],
            );
        }
        if let Some(limit) = self.budgets.memory_budget {
            if let Err(t) = self.charge_bytes(limit.saturating_add(1)) {
                return t;
            }
        }
        Trace::error(
            "Resource",
            &format!(
                "`{}` output exceeded maximum formatting limit ({} bytes)",
                op_name, max_bytes
            ),
            vec![span.clone()],
        )
    }

    fn norm_err_to_trace(
        &mut self,
        err: crate::common::unicode::norm::NormError,
        op_name: &str,
        max_bytes: usize,
        span: &Span,
    ) -> Trace {
        match err {
            crate::common::unicode::norm::NormError::StepBudgetExceeded => Trace::error(
                "Budget",
                &format!("`{}` exceeded VM step budget", op_name),
                vec![span.clone()],
            ),
            crate::common::unicode::norm::NormError::MemoryBudgetExceeded => {
                if let Some(limit) = self.budgets.memory_budget {
                    let _ = self.charge_bytes(limit.saturating_add(1));
                }
                Trace::error(
                    "Resource",
                    &format!(
                        "`{}` exceeded maximum memory limit ({} bytes)",
                        op_name, max_bytes
                    ),
                    vec![span.clone()],
                )
            }
        }
    }

    pub(in crate::vm::fiber) fn seal_opaque_from_stack(
        &mut self,
        builtin: Builtin,
    ) -> Result<Data, Trace> {
        let ty_data = self.stack.pop_data();
        let scope_data = self.stack.pop_data();
        let val_data = self.stack.pop_data();
        let span = self.current_span();
        self.seal_opaque_direct(builtin, ty_data, scope_data, val_data, &span)
    }

    pub(in crate::vm::fiber) fn seal_opaque_from_args(
        &mut self,
        builtin: Builtin,
        mut args: Vec<Data>,
    ) -> Result<Data, Trace> {
        let val_data = args.pop().unwrap();
        let scope_data = args.pop().unwrap();
        let ty_data = args.pop().unwrap();
        let span = self.current_span();
        self.seal_opaque_direct(builtin, ty_data, scope_data, val_data, &span)
    }

    #[inline]
    pub(in crate::vm::fiber) fn seal_opaque_direct(
        &mut self,
        builtin: Builtin,
        ty_data: Data,
        scope_data: Data,
        val_data: Data,
        span: &Span,
    ) -> Result<Data, Trace> {
        let op_name = if builtin == Builtin::SealOpaqueRecord {
            "__seal-opaque-record"
        } else {
            "__seal-opaque-label"
        };
        let ty_name = expect_str_ref(span, &ty_data, op_name)?;
        let scope_id = expect_int(span, scope_data, op_name)? as u64;
        if builtin == Builtin::SealOpaqueRecord {
            match val_data {
                Data::Record(mut rec) => {
                    if let Some(tag) = rec.opaque() {
                        if tag.scope_id == scope_id && tag.type_name.len() == ty_name.len() {
                            if core::ptr::eq(tag.type_name.as_ptr(), ty_name.as_ptr()) {
                                return Ok(Data::Record(rec));
                            }
                            self.charge_work_steps(ty_name.len())?;
                            if tag.type_name.as_ref() == ty_name {
                                return Ok(Data::Record(rec));
                            }
                        }
                    }
                    let tag_bytes = core::mem::size_of::<crate::common::OpaqueTag>()
                        .saturating_add(ty_name.len())
                        .saturating_add(16);
                    if Arc::strong_count(&rec) > 1 {
                        let n = rec.len();
                        self.charge_work_steps(n.saturating_add(ty_name.len()))?;
                        let clone_bytes = core::mem::size_of::<crate::common::RecordData>()
                            .saturating_add(
                                n.saturating_mul(core::mem::size_of::<(String, Data)>()),
                            )
                            .saturating_add(tag_bytes);
                        self.charge_bytes(clone_bytes)?;
                    } else {
                        self.charge_work_steps(ty_name.len())?;
                        self.charge_bytes(tag_bytes)?;
                    }
                    let tag = crate::common::OpaqueTag::new(ty_name, scope_id);
                    Arc::make_mut(&mut rec).set_opaque(Some(tag));
                    Ok(Data::Record(rec))
                }
                other => Err(type_err(
                    span,
                    &format!(
                        "`__seal-opaque-record` expects a Record, found '{}'",
                        other.format_preview(256)
                    ),
                )),
            }
        } else {
            match val_data {
                Data::Label(lbl) => {
                    if let Some(tag) = lbl.opaque() {
                        if tag.scope_id == scope_id && tag.type_name.len() == ty_name.len() {
                            if core::ptr::eq(tag.type_name.as_ptr(), ty_name.as_ptr()) {
                                return Ok(Data::Label(lbl));
                            }
                            self.charge_work_steps(ty_name.len())?;
                            if tag.type_name.as_ref() == ty_name {
                                return Ok(Data::Label(lbl));
                            }
                        }
                    }
                    let tag_bytes = core::mem::size_of::<crate::common::OpaqueTag>()
                        .saturating_add(ty_name.len())
                        .saturating_add(16);
                    let mut work_units = ty_name.len();
                    let mut alloc_bytes = tag_bytes;
                    if lbl.strong_count() > 1 {
                        work_units = work_units.saturating_add(lbl.0.len());
                        alloc_bytes = alloc_bytes
                            .saturating_add(core::mem::size_of::<(String, Data)>())
                            .saturating_add(lbl.0.len())
                            .saturating_add(16);
                    }
                    self.charge_work_steps(work_units)?;
                    self.charge_bytes(alloc_bytes)?;
                    let tag = crate::common::OpaqueTag::new(ty_name, scope_id);
                    Ok(Data::Label(lbl.into_opaque(tag)))
                }
                other => Err(type_err(
                    span,
                    &format!(
                        "`__seal-opaque-label` expects a Label, found '{}'",
                        other.format_preview(256)
                    ),
                )),
            }
        }
    }
}

#[cfg(test)]
mod seal_opaque_tests {
    use super::*;
    use crate::common::{lambda::Lambda, Closure, OpaqueTag, RecordData, Source};

    #[test]
    fn r13_a_high_1_idempotent_seal_opaque_pre_charges_work_steps_before_memcmp() {
        let span = Span::point(&Source::source(""), 0);
        let scope_id = 42u64;
        let big_name = format!("R{}", "a".repeat(65_535));
        let expected_step_cost = big_name.len() / 64;

        // 1. Idempotent `SealOpaqueRecord` with distinct pointer and 65_536-byte name
        //    charges `ty_name.len() / 64` steps and exhausts tight step_budget.
        let mut rec_data = RecordData::from_pairs(vec![("n".to_string(), Data::Integer(1))]);
        rec_data.set_opaque(Some(OpaqueTag::new(big_name.as_str(), scope_id)));
        let sealed_rec = Data::Record(Arc::new(rec_data));

        let mut fiber = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
            .with_step_budget(expected_step_cost + 5);
        let res = fiber
            .seal_opaque_direct(
                Builtin::SealOpaqueRecord,
                Data::string(big_name.as_str()),
                Data::Integer(scope_id as i64),
                sealed_rec.clone(),
                &span,
            )
            .expect("single idempotent record seal within budget must succeed");
        assert!(matches!(res, Data::Record(_)));
        assert_eq!(
            fiber.remaining_step_budget(),
            Some(5),
            "idempotent SealOpaqueRecord must charge ty_name.len() / 64 work steps"
        );
        let err = fiber
            .seal_opaque_direct(
                Builtin::SealOpaqueRecord,
                Data::string(big_name.as_str()),
                Data::Integer(scope_id as i64),
                sealed_rec,
                &span,
            )
            .expect_err("second idempotent SealOpaqueRecord exceeding remaining budget must fail");
        assert!(
            err.to_string().contains("budget") || err.to_string().contains("Budget"),
            "expected budget exhaustion error, got {}",
            err
        );

        // 2. Idempotent `SealOpaqueLabel` with distinct pointer and 65_536-byte name
        //    charges `ty_name.len() / 64` steps and exhausts tight step_budget.
        let Data::Label(lbl) = Data::label("Tag", Data::Integer(7)) else {
            unreachable!()
        };
        let sealed_lbl = Data::Label(lbl.into_opaque(OpaqueTag::new(big_name.as_str(), scope_id)));

        let mut lbl_fiber = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
            .with_step_budget(expected_step_cost + 3);
        let lbl_res = lbl_fiber
            .seal_opaque_direct(
                Builtin::SealOpaqueLabel,
                Data::string(big_name.as_str()),
                Data::Integer(scope_id as i64),
                sealed_lbl.clone(),
                &span,
            )
            .expect("single idempotent label seal within budget must succeed");
        assert!(matches!(lbl_res, Data::Label(_)));
        assert_eq!(
            lbl_fiber.remaining_step_budget(),
            Some(3),
            "idempotent SealOpaqueLabel must charge ty_name.len() / 64 work steps"
        );
        let lbl_err = lbl_fiber
            .seal_opaque_direct(
                Builtin::SealOpaqueLabel,
                Data::string(big_name.as_str()),
                Data::Integer(scope_id as i64),
                sealed_lbl,
                &span,
            )
            .expect_err("second idempotent SealOpaqueLabel exceeding remaining budget must fail");
        assert!(
            lbl_err.to_string().contains("budget") || lbl_err.to_string().contains("Budget"),
            "expected budget exhaustion error, got {}",
            lbl_err
        );

        // 3. Short type names (< 64 bytes) on idempotent fast paths charge 0 extra work steps.
        let short_name = "Queue";
        let mut short_rec = RecordData::from_pairs(vec![("n".to_string(), Data::Integer(1))]);
        short_rec.set_opaque(Some(OpaqueTag::new(short_name, scope_id)));
        let Data::Label(short_lbl) = Data::label("Item", Data::Integer(1)) else {
            unreachable!()
        };
        let short_lbl = Data::Label(short_lbl.into_opaque(OpaqueTag::new(short_name, scope_id)));
        let mut short_fiber =
            Fiber::init(Closure::wrap(Arc::new(Lambda::empty()))).with_step_budget(10);
        short_fiber
            .seal_opaque_direct(
                Builtin::SealOpaqueRecord,
                Data::string(short_name),
                Data::Integer(scope_id as i64),
                Data::Record(Arc::new(short_rec)),
                &span,
            )
            .expect("short idempotent record seal must succeed");
        short_fiber
            .seal_opaque_direct(
                Builtin::SealOpaqueLabel,
                Data::string(short_name),
                Data::Integer(scope_id as i64),
                short_lbl,
                &span,
            )
            .expect("short idempotent label seal must succeed");
        assert_eq!(
            short_fiber.remaining_step_budget(),
            Some(10),
            "short opaque names (< 64 bytes) must charge 0 extra work steps"
        );
    }
}
