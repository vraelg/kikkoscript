#![no_main]
// Note: `libfuzzer_sys::fuzz_target!` expands an `unsafe extern "C"` FFI entry point;
// the `kikkoscript` library itself remains strictly `#![forbid(unsafe_code)]`.

use std::{collections::BTreeMap, sync::Arc};

use kikkoscript_common::{
    regex::{
        check_grammar_left_recursion_budgeted, flatten_non_overlapping, parse_grammar,
        parse_grammar_spans, scan_grammar_highlights_prechecked, CompiledGrammar, FlatScanResult,
        GrammarOptions, IncrementalHighlighter, ParseError, ParseErrorKind, RegexFlags,
        RegexProgram, RegexRuntimeError, RuleId, SliceContext, SpanNode, TraceEvent,
        TraceEventKind,
    },
    unicode::{
        grapheme::{grapheme_len, is_flat_ascii},
        norm::{
            canon_cmp_budgeted, canon_eq_budgeted, canonical_casefold_budgeted, is_nfc_budgeted,
            normalize_nfc_budgeted, normalize_nfd_budgeted, normalize_nfkc_budgeted,
            normalize_nfkd_budgeted,
        },
    },
    KkStr,
};
use libfuzzer_sys::fuzz_target;

fn is_rt_limit(err: &RegexRuntimeError) -> bool {
    matches!(
        err,
        RegexRuntimeError::StepBudgetExceeded | RegexRuntimeError::OutputLimitExceeded(_)
    )
}

fn is_parse_limit(kind: ParseErrorKind) -> bool {
    matches!(kind, ParseErrorKind::StepBudget | ParseErrorKind::OutputLimit)
}

type TraceKey<'a> = (
    TraceEventKind,
    &'a str,
    usize,
    usize,
    usize,
    &'a str,
    &'a BTreeMap<String, String>,
);

fn trace_keys(events: &[TraceEvent]) -> Vec<TraceKey<'_>> {
    events
        .iter()
        .map(|e| {
            (
                e.kind,
                e.rule.as_str(),
                e.depth,
                e.offset,
                e.end,
                e.detail.as_str(),
                &e.captures,
            )
        })
        .collect()
}

/// Cross-checks `parse_spans` results (and optional full unmasked `TraceEvent` logs)
/// with strict `MaxDepth` parity and strict `ParseError` detail parity.
fn assert_parse_spans_oracle_parity(
    label: &str,
    lhs: &Result<SpanNode, ParseError>,
    rhs: &Result<SpanNode, ParseError>,
    lhs_trace: Option<&[TraceEvent]>,
    rhs_trace: Option<&[TraceEvent]>,
) {
    match (lhs, rhs) {
        (Ok(v), Ok(l)) => {
            assert_eq!(v, l, "{label}: SpanNode mismatch");
            if let (Some(vt), Some(lt)) = (lhs_trace, rhs_trace) {
                assert_eq!(
                    trace_keys(vt),
                    trace_keys(lt),
                    "{label}: Match TraceEvent mismatch"
                );
            }
        }
        (Ok(_), Err(le)) if is_parse_limit(le.kind) => {}
        (Err(ve), Ok(_)) if is_parse_limit(ve.kind) => {}
        (Err(ve), Err(le)) => {
            if !is_parse_limit(ve.kind) && !is_parse_limit(le.kind) {
                assert_eq!(
                    ve.kind, le.kind,
                    "{label}: ParseErrorKind diverged: lhs={ve:?} vs rhs={le:?}"
                );
                assert_eq!(
                    ve.offset, le.offset,
                    "{label}: ParseError offset diverged: lhs={ve:?} vs rhs={le:?}"
                );
                assert_eq!(
                    ve.rule, le.rule,
                    "{label}: ParseError rule diverged: lhs={ve:?} vs rhs={le:?}"
                );
                assert_eq!(
                    ve.committed, le.committed,
                    "{label}: ParseError committed diverged: lhs={ve:?} vs rhs={le:?}"
                );
                assert_eq!(
                    ve.expected, le.expected,
                    "{label}: ParseError expected diverged: lhs={ve:?} vs rhs={le:?}"
                );
                assert_eq!(
                    ve.message, le.message,
                    "{label}: ParseError message diverged: lhs={ve:?} vs rhs={le:?}"
                );
                if let (Some(vt), Some(lt)) = (lhs_trace, rhs_trace) {
                    assert_eq!(
                        trace_keys(vt),
                        trace_keys(lt),
                        "{label}: Fail TraceEvent mismatch"
                    );
                }
            }
        }
        (v, l) => panic!("{label}: parse_spans diverged: lhs={v:?} vs rhs={l:?}"),
    }
}

/// Cross-checks `FlatScanResult` highlight scans with strict `MaxDepth` parity.
fn assert_flat_scan_oracle_parity(
    label: &str,
    lhs: &Result<FlatScanResult, RegexRuntimeError>,
    rhs: &Result<FlatScanResult, RegexRuntimeError>,
) {
    match (lhs, rhs) {
        (Ok(v), Ok(l)) => {
            let v_lim = v.truncated_by.as_ref().is_some_and(is_rt_limit);
            let l_lim = l.truncated_by.as_ref().is_some_and(is_rt_limit);
            if !v_lim && !l_lim {
                assert_eq!(
                    v.truncated_by, l.truncated_by,
                    "{label}: truncated_by diverged"
                );
            }
            if v.truncated_by.is_none() && l.truncated_by.is_none() {
                assert_eq!(v.spans, l.spans, "{label}: HighlightSpan mismatch");
                assert_eq!(v.skipped, l.skipped, "{label}: skipped mismatch");
                assert_eq!(v.end_offset, l.end_offset, "{label}: end_offset mismatch");
            }
        }
        (Ok(_), Err(le)) if is_rt_limit(le) => {}
        (Err(ve), Ok(_)) if is_rt_limit(ve) => {}
        (Err(ve), Err(le)) => {
            if !is_rt_limit(ve) && !is_rt_limit(le) {
                assert_eq!(ve, le, "{label}: scan Err diverged");
            }
        }
        (v, l) => panic!("{label}: scan diverged: lhs={v:?} vs rhs={l:?}"),
    }
}

fn fuzz_unicode_and_kkstr(text: &str, extra: &str, seed_byte: u8) {
    let max_bytes = 32 * 1024;
    let mut b_nfc = 20_000usize;
    let mut b_nfd = 20_000usize;
    let mut b_nfkc = 20_000usize;
    let mut b_nfkd = 20_000usize;
    let mut b_is = 20_000usize;
    let mut b_cf = 20_000usize;

    let nfc = normalize_nfc_budgeted(text, &mut b_nfc, max_bytes);
    let nfd = normalize_nfd_budgeted(text, &mut b_nfd, max_bytes);
    let nfkc = normalize_nfkc_budgeted(text, &mut b_nfkc, max_bytes);
    let nfkd = normalize_nfkd_budgeted(text, &mut b_nfkd, max_bytes);
    let is_nfc = is_nfc_budgeted(text, &mut b_is, max_bytes);
    let cf = canonical_casefold_budgeted(text, &mut b_cf, max_bytes);

    if let Ok(ref nfc_s) = nfc {
        if let Ok(is_nfc_flag) = is_nfc {
            assert_eq!(
                is_nfc_flag,
                nfc_s == text,
                "is_nfc_budgeted disagreed with NFC(text) == text"
            );
        }
        let mut b2 = 20_000usize;
        if let Ok(nfc2) = normalize_nfc_budgeted(nfc_s, &mut b2, max_bytes) {
            assert_eq!(nfc2, *nfc_s, "NFC must be idempotent");
        }
        let mut b_is2 = 20_000usize;
        if let Ok(is2) = is_nfc_budgeted(nfc_s, &mut b_is2, max_bytes) {
            assert!(is2, "is_nfc(NFC(s)) must be true");
        }
        let mut b_cmp = 20_000usize;
        if let Ok(ord) = canon_cmp_budgeted(text, nfc_s, &mut b_cmp, max_bytes) {
            assert_eq!(
                ord,
                core::cmp::Ordering::Equal,
                "canon_cmp(text, NFC(text)) must be Equal"
            );
        }
    }
    if let Ok(ref nfd_s) = nfd {
        let mut b2 = 20_000usize;
        if let Ok(nfd2) = normalize_nfd_budgeted(nfd_s, &mut b2, max_bytes) {
            assert_eq!(nfd2, *nfd_s, "NFD must be idempotent");
        }
        if let Ok(ref nfc_s) = nfc {
            let mut b3 = 20_000usize;
            if let Ok(recomp) = normalize_nfc_budgeted(nfd_s, &mut b3, max_bytes) {
                assert_eq!(recomp, *nfc_s, "NFC(NFD(s)) must equal NFC(s)");
            }
        }
        let mut b_eq = 20_000usize;
        if let Ok(eq) = canon_eq_budgeted(text, nfd_s, &mut b_eq, max_bytes) {
            assert!(eq, "canon_eq(text, NFD(text)) must be true");
        }
        if let Ok(ref cf_s) = cf {
            let mut b_cf_nfd = 20_000usize;
            if let Ok(cf_nfd) = canonical_casefold_budgeted(nfd_s, &mut b_cf_nfd, max_bytes) {
                assert_eq!(
                    cf_nfd, *cf_s,
                    "canonical_casefold must be canonically invariant under NFD"
                );
            }
        }
    }
    if let Ok(ref nfkc_s) = nfkc {
        let mut b2 = 20_000usize;
        if let Ok(nfkc2) = normalize_nfkc_budgeted(nfkc_s, &mut b2, max_bytes) {
            assert_eq!(nfkc2, *nfkc_s, "NFKC must be idempotent");
        }
    }
    if let Ok(ref nfkd_s) = nfkd {
        let mut b2 = 20_000usize;
        if let Ok(nfkd2) = normalize_nfkd_budgeted(nfkd_s, &mut b2, max_bytes) {
            assert_eq!(nfkd2, *nfkd_s, "NFKD must be idempotent");
        }
        if let Ok(ref nfkc_s) = nfkc {
            let mut b3 = 20_000usize;
            if let Ok(recomp) = normalize_nfkc_budgeted(nfkd_s, &mut b3, max_bytes) {
                assert_eq!(recomp, *nfkc_s, "NFKC(NFKD(s)) must equal NFKC(s)");
            }
        }
    }
    if let Ok(ref cf_s) = cf {
        let mut b2 = 20_000usize;
        if let Ok(cf2) = canonical_casefold_budgeted(cf_s, &mut b2, max_bytes) {
            assert_eq!(cf2, *cf_s, "canonical_casefold must be idempotent");
        }
    }

    // Verify 16-byte KkStr flat-ASCII metadata soundness across construction,
    // zero-copy slicing, and concatenation. Under UAX #29 GB3, strict ASCII
    // without `\r\n` guarantees 1 byte == 1 scalar == 1 grapheme == NFC.
    let exact_flat = |s: &str| s.is_ascii() && !s.as_bytes().windows(2).any(|w| w == b"\r\n");
    let flat_expected = exact_flat(text);
    let mut ks = KkStr::from_str_slice(text);
    assert_eq!(ks.is_flat_ascii(), flat_expected);
    if is_flat_ascii(text) {
        assert!(ks.is_flat_ascii());
    }
    if ks.is_flat_ascii() {
        assert_eq!(grapheme_len(text), text.len());
        assert_eq!(text.chars().count(), text.len());
        if let Ok(is_nfc_flag) = is_nfc {
            assert!(is_nfc_flag, "flat ASCII string must always be NFC");
        }
    }
    let char_bounds: Vec<usize> = text
        .char_indices()
        .map(|(i, _)| i)
        .chain(core::iter::once(text.len()))
        .collect();
    if char_bounds.len() >= 2 {
        let i0 = (seed_byte as usize) % char_bounds.len();
        let i1 = i0 + ((seed_byte.rotate_left(3) as usize) % (char_bounds.len() - i0));
        let lo = char_bounds[i0];
        let hi = char_bounds[i1];
        if let Some(sub) = ks.slice_bytes(lo, hi) {
            assert_eq!(sub.as_str(), &text[lo..hi]);
            if sub.is_flat_ascii() {
                assert!(
                    exact_flat(sub.as_str()),
                    "KkStr slice claimed flat_ascii=true on non-flat slice"
                );
                assert_eq!(grapheme_len(sub.as_str()), sub.len());
            }
            if flat_expected {
                assert!(
                    sub.is_flat_ascii(),
                    "slice of flat-ASCII KkStr must preserve flat_ascii=true"
                );
            }
        }
    }
    ks.push_str(extra);
    if ks.is_flat_ascii() {
        assert!(
            exact_flat(ks.as_str()),
            "KkStr push_str claimed flat_ascii=true on non-flat result"
        );
        assert_eq!(grapheme_len(ks.as_str()), ks.len());
    }
    if flat_expected && exact_flat(extra) && !(text.ends_with('\r') && extra.starts_with('\n')) {
        assert!(
            ks.is_flat_ascii(),
            "flat ASCII + flat ASCII without CRLF boundary must stay flat_ascii=true"
        );
    }
}

fuzz_target!(|data: &[u8]| {
    if data.is_empty() || data.len() > 4_096 {
        return;
    }
    let flag_bits = data[0];
    let flags = RegexFlags {
        ignore_case: (flag_bits & 1) != 0,
        ratchet: (flag_bits & 2) != 0,
        sigspace: (flag_bits & 4) != 0,
        ascii: (flag_bits & 8) != 0,
    };
    let include_sym_and_params = (flag_bits & 0x10) != 0;
    let Ok(s) = core::str::from_utf8(&data[1..]) else {
        return;
    };
    let parts: Vec<&str> = s.split('\0').collect();
    let (top_pat, sub_pat, text, rep) = match parts.as_slice() {
        [p] => (*p, "<alpha>+", "abc 123 (foo_bar)", "$0"),
        [p, t] => (*p, "<alpha>+", *t, "$0"),
        [p, t, r] => (*p, "<alpha>+", *t, *r),
        [p, sub, t, r, ..] => (*p, *sub, *t, *r),
        [] => return,
    };

    fuzz_unicode_and_kkstr(text, rep, flag_bits);

    // Exercise runtime inline-adverb compiler and opposite :a / NFC-default mode.
    let _ = RegexProgram::compile_with_inline_adverbs(top_pat);
    let flipped_ascii = RegexFlags {
        ascii: !flags.ascii,
        ..flags
    };
    if let Ok(rx_alt) = RegexProgram::compile(top_pat, flipped_ascii) {
        let mut b_alt = 10_000usize;
        if let Ok(Some(m)) = rx_alt.find_first_bounded(text, &mut b_alt, 64 * 1024) {
            assert!(m.start <= m.end && m.end <= text.len());
            assert!(text.is_char_boundary(m.start) && text.is_char_boundary(m.end));
        }
    }

    if let Ok(rx) = RegexProgram::compile(top_pat, flags) {
        let off = (flag_bits as usize) % text.len().saturating_add(1);

        // Standalone RegexProgram APIs and span/boundary invariants.
        let mut b_ff = 20_000usize;
        let ff_res = rx.find_first_bounded(text, &mut b_ff, 64 * 1024);
        if let Ok(Some(ref m)) = ff_res {
            assert!(m.start <= m.end && m.end <= text.len());
            assert!(text.is_char_boundary(m.start) && text.is_char_boundary(m.end));
        }

        let mut b_at = 20_000usize;
        if let Ok(Some(m)) = rx.match_at_bounded(text, off, &mut b_at, 64 * 1024) {
            assert!(m.start <= m.end && m.end <= text.len());
            assert!(text.is_char_boundary(m.start) && text.is_char_boundary(m.end));
        }

        let mut b_from = 20_000usize;
        let from_res = rx.find_from_bounded(text, off, &mut b_from, 64 * 1024);
        if let Ok(Some(ref m)) = from_res {
            assert!(m.start <= m.end && m.end <= text.len());
            assert!(text.is_char_boundary(m.start) && text.is_char_boundary(m.end));
        }
        if off == 0 {
            if let (Ok(a), Ok(b)) = (&ff_res, &from_res) {
                assert_eq!(a, b, "find_first_bounded vs find_from_bounded(0) mismatch");
            }
        }

        let mut b_all = 20_000usize;
        if let Ok(all) = rx.find_all_bounded(text, &mut b_all, 64 * 1024) {
            for m in &all {
                assert!(m.start <= m.end && m.end <= text.len());
                assert!(text.is_char_boundary(m.start) && text.is_char_boundary(m.end));
            }
        }

        let mut b_rep = 20_000usize;
        let _ = rx.replace_all_bounded(text, rep, &mut b_rep, 64 * 1024);

        let mut g = BTreeMap::new();
        g.insert("top".to_string(), Arc::new(rx));
        if let Ok(sub_rx) = RegexProgram::compile(sub_pat, flags) {
            g.insert("sub".to_string(), Arc::new(sub_rx));
        }
        if include_sym_and_params {
            if let Ok(proto_rx) = RegexProgram::compile("<*>", flags) {
                g.insert("tok".to_string(), Arc::new(proto_rx));
            }
            if let Ok(sym_rx) = RegexProgram::compile_with_sym("<sym>", flags, Some("kw")) {
                g.insert("tok:sym<kw>".to_string(), Arc::new(sym_rx));
            }
            if let Ok(sym_op) = RegexProgram::compile_with_sym("<sym>", flags, Some("->")) {
                g.insert("tok:sym<->".to_string(), Arc::new(sym_op));
            }
            if let Ok(param_rx) =
                RegexProgram::compile_with_params("$delim <-[\n]>* $delim", flags, &["delim"])
            {
                g.insert("quoted".to_string(), Arc::new(param_rx));
            }
        }

        let mut lr_budget = 20_000usize;
        let _ = check_grammar_left_recursion_budgeted(&g, &mut lr_budget);

        // `parse_grammar` traced vs untraced parity.
        let mut b_pg_tr_vm = 20_000usize;
        let pg_tr_vm = parse_grammar(&g, "top", text, &mut b_pg_tr_vm, true);
        let mut b_pg_un_vm = 20_000usize;
        let pg_un_vm = parse_grammar(&g, "top", text, &mut b_pg_un_vm, false);
        match (&pg_tr_vm, &pg_un_vm) {
            (Ok((Some(t_node), _)), Ok((Some(u_node), _))) => {
                assert_eq!(t_node, u_node, "traced vs untraced VM ParseNode mismatch");
            }
            (Ok((None, _)), Ok((None, _))) => {}
            (Err(te), Err(ue)) => {
                if !is_rt_limit(te) && !is_rt_limit(ue) {
                    assert_eq!(te, ue, "traced vs untraced VM parse_grammar Err mismatch");
                }
            }
            (Err(e), Ok(_)) | (Ok(_), Err(e)) if is_rt_limit(e) => {}
            (t, u) => panic!("traced vs untraced VM parse_grammar diverged: {t:?} vs {u:?}"),
        }

        let opts = GrammarOptions {
            max_steps: 20_000,
            max_alloc_bytes: 64 * 1024,
            ..GrammarOptions::default()
        };

        // Uncompiled `parse_grammar_spans` traced vs untraced parity.
        let mut b_ps_tr_vm = 20_000usize;
        let (ps_tr_vm, ps_tr_vm_trace) =
            parse_grammar_spans(&g, "top", text, opts, &mut b_ps_tr_vm, true);
        let mut b_ps_un_vm = 20_000usize;
        let (ps_un_vm, _) = parse_grammar_spans(&g, "top", text, opts, &mut b_ps_un_vm, false);
        assert_parse_spans_oracle_parity(
            "parse_grammar_spans traced vs untraced",
            &ps_tr_vm,
            &ps_un_vm,
            None,
            None,
        );

        // Differential oracle: CompiledGrammar (DFA-enabled) vs CompiledGrammar::without_ltm_dfa
        // (DFA-disabled VM) vs uncompiled VM + flatten_non_overlapping
        // + partial-window SliceContext + IncrementalHighlighter.
        let mut compile_budget = 50_000usize;
        if let Ok(cg) = CompiledGrammar::compile_budgeted(g.clone(), &mut compile_budget) {
            let cg_no_dfa = cg.without_ltm_dfa();
            let mut b_cmp = 20_000usize;
            let cmp_res = cg
                .parse_spans("top", text, opts, &mut b_cmp)
                .map_err(|b| *b);
            let mut b_cmp_nodfa = 20_000usize;
            let cmp_nodfa_res = cg_no_dfa
                .parse_spans("top", text, opts, &mut b_cmp_nodfa)
                .map_err(|b| *b);
            let mut b_cmp_t = 20_000usize;
            let (cmp_tr_res, cmp_tr_trace) =
                cg.parse_spans_traced("top", text, opts, &mut b_cmp_t, true);
            let cmp_tr_res = cmp_tr_res.map_err(|b| *b);
            let mut b_cmp_nodfa_t = 20_000usize;
            let (cmp_nodfa_tr_res, cmp_nodfa_tr_trace) =
                cg_no_dfa.parse_spans_traced("top", text, opts, &mut b_cmp_nodfa_t, true);
            let cmp_nodfa_tr_res = cmp_nodfa_tr_res.map_err(|b| *b);
            assert_parse_spans_oracle_parity(
                "CompiledGrammar(DFA) vs CompiledGrammar(no-DFA) parse_spans",
                &cmp_res,
                &cmp_nodfa_res,
                None,
                None,
            );
            assert_parse_spans_oracle_parity(
                "CompiledGrammar(DFA) vs CompiledGrammar(no-DFA) parse_spans_traced",
                &cmp_tr_res,
                &cmp_nodfa_tr_res,
                Some(&cmp_tr_trace),
                Some(&cmp_nodfa_tr_trace),
            );
            assert_parse_spans_oracle_parity(
                "CompiledGrammar::parse_spans vs uncompiled VM",
                &cmp_res,
                &ps_un_vm,
                None,
                None,
            );
            assert_parse_spans_oracle_parity(
                "CompiledGrammar::parse_spans_traced vs uncompiled VM",
                &cmp_tr_res,
                &ps_tr_vm,
                Some(&cmp_tr_trace),
                Some(&ps_tr_vm_trace),
            );

            if let Some(top_id) = cg.rule_id("top") {
                let mut rule_ids: BTreeMap<String, RuleId> = BTreeMap::new();
                for i in 0..cg.rule_count() {
                    let rid = RuleId(i as u32);
                    if let Some(name) = cg.rule_name(rid) {
                        rule_ids.insert(name.to_string(), rid);
                    }
                }
                let mut b_scan_u = 20_000usize;
                let scan_u = scan_grammar_highlights_prechecked(
                    &g,
                    &rule_ids,
                    "top",
                    text,
                    0,
                    text.len(),
                    SliceContext::full_document(),
                    opts,
                    &mut b_scan_u,
                );
                let mut b_scan_c = 20_000usize;
                let scan_c = cg.scan_highlights(
                    top_id,
                    text,
                    0,
                    text.len(),
                    SliceContext::full_document(),
                    opts,
                    &mut b_scan_c,
                );
                let mut b_scan_nd = 20_000usize;
                let scan_nd = cg_no_dfa.scan_highlights(
                    top_id,
                    text,
                    0,
                    text.len(),
                    SliceContext::full_document(),
                    opts,
                    &mut b_scan_nd,
                );
                assert_flat_scan_oracle_parity(
                    "full CompiledGrammar::scan_highlights vs uncompiled VM",
                    &scan_c,
                    &scan_u,
                );
                assert_flat_scan_oracle_parity(
                    "full CompiledGrammar(DFA) vs CompiledGrammar(no-DFA) scan_highlights",
                    &scan_c,
                    &scan_nd,
                );
                // Transparent-rule filtered scan parity against unfiltered scan and no-DFA.
                let mut b_filt_c = 20_000usize;
                let filt_c = cg.scan_highlights_filtered(
                    top_id,
                    &[],
                    &[top_id],
                    text,
                    0,
                    text.len(),
                    SliceContext::full_document(),
                    opts,
                    &mut b_filt_c,
                );
                let mut b_filt_nd = 20_000usize;
                let filt_nd = cg_no_dfa.scan_highlights_filtered(
                    top_id,
                    &[],
                    &[top_id],
                    text,
                    0,
                    text.len(),
                    SliceContext::full_document(),
                    opts,
                    &mut b_filt_nd,
                );
                assert_flat_scan_oracle_parity(
                    "filtered CompiledGrammar(DFA) vs CompiledGrammar(no-DFA) scan_highlights_filtered",
                    &filt_c,
                    &filt_nd,
                );
                if let (Ok(ref raw_sc), Ok(ref f_sc)) = (&scan_c, &filt_c) {
                    if raw_sc.truncated_by.is_none() && f_sc.truncated_by.is_none() {
                        let expected_spans: Vec<_> = raw_sc
                            .spans
                            .iter()
                            .copied()
                            .filter(|sp| sp.rule_id != top_id)
                            .collect();
                        assert_eq!(
                            f_sc.spans, expected_spans,
                            "scan_highlights_filtered(&[top_id]) diverged from unfiltered scan"
                        );
                        assert_eq!(f_sc.skipped, raw_sc.skipped);
                    }
                }
                if let Some(tok_id) = cg.rule_id("tok") {
                    let mut b_tok_c = 20_000usize;
                    let tok_c = cg.scan_highlights(
                        tok_id,
                        text,
                        0,
                        text.len(),
                        SliceContext::full_document(),
                        opts,
                        &mut b_tok_c,
                    );
                    let mut b_tok_nd = 20_000usize;
                    let tok_nd = cg_no_dfa.scan_highlights(
                        tok_id,
                        text,
                        0,
                        text.len(),
                        SliceContext::full_document(),
                        opts,
                        &mut b_tok_nd,
                    );
                    assert_flat_scan_oracle_parity(
                        "full proto tok CompiledGrammar(DFA) vs CompiledGrammar(no-DFA)",
                        &tok_c,
                        &tok_nd,
                    );
                }
                if let Ok(ref sc) = scan_c {
                    let flat = flatten_non_overlapping(&sc.spans, |rid| Some(rid.0));
                    let mut prev: Option<(u32, usize)> = None;
                    for (scope, r) in flat {
                        assert!(r.start < r.end, "flattened span must be non-empty");
                        if let Some((prev_scope, prev_end)) = prev {
                            assert!(
                                r.start >= prev_end,
                                "flattened spans must be non-overlapping and sorted"
                            );
                            assert!(
                                prev_scope != scope || r.start > prev_end,
                                "adjacent flattened spans with same scope must coalesce"
                            );
                        }
                        assert!(r.end <= text.len(), "flattened span out of bounds");
                        assert!(text.is_char_boundary(r.start) && text.is_char_boundary(r.end));
                        prev = Some((scope, r.end));
                    }
                }

                // Non-full partial-window SliceContext parity check across DFA, no-DFA, and uncompiled VM.
                let bounds: Vec<usize> = text
                    .char_indices()
                    .map(|(i, _)| i)
                    .chain(core::iter::once(text.len()))
                    .collect();
                if bounds.len() >= 3 {
                    let win_start = bounds[bounds.len() / 3];
                    let win_end = bounds[(bounds.len() * 2) / 3];
                    let slice = &text[win_start..win_end];
                    let sctx = SliceContext {
                        doc_byte_offset: win_start,
                        at_doc_start: win_start == 0,
                        at_doc_end: win_end == text.len(),
                        prev_char: text[..win_start].chars().next_back(),
                        next_char: text[win_end..].chars().next(),
                    };
                    let mut b_pu = 20_000usize;
                    let pu = scan_grammar_highlights_prechecked(
                        &g,
                        &rule_ids,
                        "top",
                        slice,
                        0,
                        slice.len(),
                        sctx,
                        opts,
                        &mut b_pu,
                    );
                    let mut b_pc = 20_000usize;
                    let pc = cg.scan_highlights(
                        top_id,
                        slice,
                        0,
                        slice.len(),
                        sctx,
                        opts,
                        &mut b_pc,
                    );
                    let mut b_pnd = 20_000usize;
                    let pnd = cg_no_dfa.scan_highlights(
                        top_id,
                        slice,
                        0,
                        slice.len(),
                        sctx,
                        opts,
                        &mut b_pnd,
                    );
                    assert_flat_scan_oracle_parity(
                        "partial SliceContext CompiledGrammar vs uncompiled VM",
                        &pc,
                        &pu,
                    );
                    assert_flat_scan_oracle_parity(
                        "partial SliceContext CompiledGrammar(DFA) vs CompiledGrammar(no-DFA)",
                        &pc,
                        &pnd,
                    );
                }

                // Exercise IncrementalHighlighter on split lines + edit convergence
                // and cross-check DFA vs no-DFA viewport output.
                let cg_arc = Arc::new(cg);
                let cg_nd_arc = Arc::new(cg_no_dfa);
                let mut hl = IncrementalHighlighter::new(Arc::clone(&cg_arc), top_id, opts);
                let mut hl_nd = IncrementalHighlighter::new(cg_nd_arc, top_id, opts);
                let lines: Vec<&str> = text.split('\n').collect();
                let mut b_hl = 20_000usize;
                let mut b_hl_nd = 20_000usize;
                let vp_res =
                    hl.highlight_viewport(lines.len(), 0, lines.len(), |i| lines[i], &mut b_hl);
                let vp_nd_res = hl_nd.highlight_viewport(
                    lines.len(),
                    0,
                    lines.len(),
                    |i| lines[i],
                    &mut b_hl_nd,
                );
                if let Ok(ref vp) = vp_res {
                    if let Ok(ref vp_nd) = vp_nd_res {
                        if !vp.truncated && !vp_nd.truncated {
                            assert_eq!(
                                vp.lines, vp_nd.lines,
                                "IncrementalHighlighter DFA vs no-DFA viewport mismatch"
                            );
                        }
                    }
                    // Horizontal viewport clipping and transparent-rule filtering parity.
                    if !vp.truncated && !lines.is_empty() {
                        let max_line_len = lines.iter().map(|l| l.len()).max().unwrap_or(0);
                        let raw_s = (flag_bits as usize) % max_line_len.saturating_add(1);
                        let raw_e = raw_s.saturating_add((flag_bits.rotate_left(3) as usize) % 64 + 1);
                        let mut b_clip = 20_000usize;
                        if let Ok(vp_clip) = hl.highlight_viewport_clipped(
                            lines.len(),
                            0,
                            lines.len(),
                            Some((raw_s, raw_e)),
                            |i| lines[i],
                            &mut b_clip,
                        ) {
                            if !vp_clip.truncated {
                                assert_eq!(vp_clip.lines.len(), vp.lines.len());
                                for (full_lh, clip_lh) in vp.lines.iter().zip(vp_clip.lines.iter()) {
                                    let line = lines[full_lh.line_index];
                                    let mut s = raw_s.min(line.len());
                                    while s > 0 && !line.is_char_boundary(s) { s -= 1; }
                                    let mut e = raw_e.min(line.len());
                                    while e < line.len() && !line.is_char_boundary(e) { e += 1; }
                                    let expected: Vec<_> = full_lh
                                        .spans
                                        .iter()
                                        .filter_map(|&sp| {
                                            if sp.end <= s || sp.start >= e { return None; }
                                            let ns = sp.start.max(s);
                                            let ne = sp.end.min(e);
                                            (ns < ne).then_some(kikkoscript_common::regex::HighlightSpan {
                                                start: ns,
                                                end: ne,
                                                ..sp
                                            })
                                        })
                                        .collect();
                                    assert_eq!(
                                        clip_lh.spans, expected,
                                        "highlight_viewport_clipped diverged from full viewport"
                                    );
                                }
                            }
                        }

                        let mut hl_tr = IncrementalHighlighter::new(Arc::clone(&cg_arc), top_id, opts)
                            .with_transparent_rules(&[top_id]);
                        let mut b_tr = 20_000usize;
                        if let Ok(vp_tr) = hl_tr.highlight_viewport(
                            lines.len(),
                            0,
                            lines.len(),
                            |i| lines[i],
                            &mut b_tr,
                        ) {
                            if !vp_tr.truncated {
                                assert_eq!(vp_tr.lines.len(), vp.lines.len());
                                for (full_lh, tr_lh) in vp.lines.iter().zip(vp_tr.lines.iter()) {
                                    let expected: Vec<_> = full_lh
                                        .spans
                                        .iter()
                                        .copied()
                                        .filter(|sp| sp.rule_id != top_id)
                                        .collect();
                                    assert_eq!(
                                        tr_lh.spans, expected,
                                        "with_transparent_rules(&[top_id]) diverged from full viewport"
                                    );
                                }
                            }
                        }
                    }
                    for lh in &vp.lines {
                        let line = lines[lh.line_index];
                        let flat = flatten_non_overlapping(&lh.spans, |rid| Some(rid.0));
                        let mut prev: Option<(u32, usize)> = None;
                        for (scope, r) in flat {
                            assert!(r.start < r.end && r.end <= line.len());
                            if let Some((prev_scope, prev_end)) = prev {
                                assert!(r.start >= prev_end);
                                assert!(prev_scope != scope || r.start > prev_end);
                            }
                            assert!(line.is_char_boundary(r.start) && line.is_char_boundary(r.end));
                            prev = Some((scope, r.end));
                        }
                    }
                }
                if !lines.is_empty() {
                    let mid = lines.len() / 2;
                    let intra_off = (flag_bits as usize) % lines[mid].len().saturating_add(1);
                    hl.apply_intra_line_edit(mid, intra_off);
                    let mut b_intra = 20_000usize;
                    let _ = hl.highlight_viewport(lines.len(), mid, lines.len(), |i| lines[i], &mut b_intra);
                    hl.apply_line_edit(mid, 1, 1);
                    let mut b_ed = 20_000usize;
                    let _ = hl.update_from_edit(
                        lines.len(),
                        mid,
                        lines.len(),
                        |i| lines[i],
                        &mut b_ed,
                    );
                }
            }
        }
    }
});
