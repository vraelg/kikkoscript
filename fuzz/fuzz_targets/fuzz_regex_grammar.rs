#![no_main]
// Note: `libfuzzer_sys::fuzz_target!` expands an `unsafe extern "C"` FFI entry point;
// the `kikkoscript` library itself remains strictly `#![forbid(unsafe_code)]`.

use std::{collections::BTreeMap, sync::Arc};

use kikkoscript_common::{
    regex::{
        check_grammar_left_recursion_budgeted, flatten_non_overlapping, parse_grammar,
        parse_grammar_spans, scan_grammar_highlights_prechecked, CompiledGrammar, GrammarOptions,
        IncrementalHighlighter, RegexFlags, RegexProgram, RuleId, SliceContext,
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
        let _ = rx_alt.find_first(text, &mut b_alt);
    }

    if let Ok(rx) = RegexProgram::compile(top_pat, flags) {
        let mut b1 = 20_000usize;
        let _ = rx.find_first(text, &mut b1);
        let mut b_at = 20_000usize;
        let off = (flag_bits as usize) % text.len().saturating_add(1);
        let _ = rx.match_at_bounded(text, off, &mut b_at, 64 * 1024);
        let mut b_from = 20_000usize;
        let _ = rx.find_from_bounded(text, off, &mut b_from, 64 * 1024);
        let mut b2 = 20_000usize;
        let _ = rx.find_all(text, &mut b2);
        let mut b3 = 20_000usize;
        let _ = rx.replace_all_bounded(text, rep, &mut b3, 64 * 1024);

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

        let mut b4 = 20_000usize;
        let traced = parse_grammar(&g, "top", text, &mut b4, true);
        let mut b5 = 20_000usize;
        let untraced = parse_grammar(&g, "top", text, &mut b5, false);
        match (traced, untraced) {
            (Ok((Some(t_node), _)), Ok((Some(u_node), _))) => {
                assert_eq!(t_node.text, u_node.text, "traced vs untraced grammar match text");
                assert_eq!(t_node.start, u_node.start, "traced vs untraced grammar start");
                assert_eq!(t_node.end, u_node.end, "traced vs untraced grammar end");
                assert_eq!(
                    t_node.captures, u_node.captures,
                    "traced vs untraced grammar captures"
                );
            }
            (Ok((None, _)), Ok((None, _))) => {}
            (Err(_), Err(_)) => {}
            (Err(kikkoscript_common::regex::RegexRuntimeError::OutputLimitExceeded { .. }), Ok(_))
            | (Err(kikkoscript_common::regex::RegexRuntimeError::StepBudgetExceeded), Ok(_)) => {}
            (t, u) => panic!("traced vs untraced grammar diverged: {:?} vs {:?}", t, u),
        }

        // Differential oracle: CompiledGrammar vs uncompiled matcher + flatten_non_overlapping
        // + partial-window SliceContext + IncrementalHighlighter invariants.
        let mut compile_budget = 50_000usize;
        if let Ok(cg) = CompiledGrammar::compile_budgeted(g.clone(), &mut compile_budget) {
            let opts = GrammarOptions {
                max_steps: 20_000,
                max_alloc_bytes: 64 * 1024,
                ..GrammarOptions::default()
            };
            let mut b_unc = 20_000usize;
            let (unc_res, _) = parse_grammar_spans(&g, "top", text, opts, &mut b_unc, false);
            let mut b_cmp = 20_000usize;
            let cmp_res = cg.parse_spans("top", text, opts, &mut b_cmp);
            match (unc_res, cmp_res) {
                (Ok(u), Ok(c)) => {
                    assert_eq!(u.start, c.start, "compiled vs uncompiled parse start");
                    assert_eq!(u.end, c.end, "compiled vs uncompiled parse end");
                    assert_eq!(&u.captures, &c.captures, "compiled vs uncompiled parse captures");
                }
                (Err(u_err), Err(c_err)) => {
                    let is_limit = |k: kikkoscript_common::regex::ParseErrorKind| {
                        matches!(
                            k,
                            kikkoscript_common::regex::ParseErrorKind::StepBudget
                                | kikkoscript_common::regex::ParseErrorKind::OutputLimit
                        )
                    };
                    if !is_limit(u_err.kind) && !is_limit(c_err.kind) {
                        assert_eq!(
                            u_err.kind, c_err.kind,
                            "compiled vs uncompiled parse_spans error kind diverged: {:?} vs {:?}",
                            u_err, c_err
                        );
                    }
                }
                (Err(e), Ok(_))
                    if matches!(
                        e.kind,
                        kikkoscript_common::regex::ParseErrorKind::StepBudget
                            | kikkoscript_common::regex::ParseErrorKind::OutputLimit
                    ) => {}
                (Ok(_), Err(e))
                    if matches!(
                        e.kind,
                        kikkoscript_common::regex::ParseErrorKind::StepBudget
                            | kikkoscript_common::regex::ParseErrorKind::OutputLimit
                    ) => {}
                (u, c) => panic!("compiled vs uncompiled parse_spans diverged: {:?} vs {:?}", u, c),
            }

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
                if let (Ok(su), Ok(sc)) = (scan_u, scan_c) {
                    let is_limit_trunc = |t: &Option<kikkoscript_common::regex::RegexRuntimeError>| {
                        matches!(
                            t,
                            Some(
                                kikkoscript_common::regex::RegexRuntimeError::StepBudgetExceeded
                                    | kikkoscript_common::regex::RegexRuntimeError::OutputLimitExceeded(_)
                            )
                        )
                    };
                    if !is_limit_trunc(&su.truncated_by) && !is_limit_trunc(&sc.truncated_by) {
                        assert_eq!(
                            su.truncated_by, sc.truncated_by,
                            "compiled vs uncompiled highlight truncated_by diverged"
                        );
                    }
                    if su.truncated_by.is_none() && sc.truncated_by.is_none() {
                        assert_eq!(su.spans, sc.spans, "compiled vs uncompiled highlight spans");
                        assert_eq!(
                            su.skipped, sc.skipped,
                            "compiled vs uncompiled skipped ranges"
                        );
                        assert_eq!(su.end_offset, sc.end_offset, "compiled vs uncompiled end_offset");
                    }
                    let flat = flatten_non_overlapping(&sc.spans, |rid| Some(rid.0));
                    let mut prev_end = 0usize;
                    for (_, r) in flat {
                        assert!(r.start < r.end, "flattened span must be non-empty");
                        assert!(r.start >= prev_end, "flattened spans must be non-overlapping and sorted");
                        assert!(r.end <= text.len(), "flattened span out of bounds");
                        assert!(text.is_char_boundary(r.start) && text.is_char_boundary(r.end));
                        prev_end = r.end;
                    }
                }

                // Non-full partial-window SliceContext parity check.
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
                    if let (Ok(pu), Ok(pc)) = (pu, pc) {
                        let is_limit_trunc = |t: &Option<kikkoscript_common::regex::RegexRuntimeError>| {
                            matches!(
                                t,
                                Some(
                                    kikkoscript_common::regex::RegexRuntimeError::StepBudgetExceeded
                                        | kikkoscript_common::regex::RegexRuntimeError::OutputLimitExceeded(_)
                                )
                            )
                        };
                        if !is_limit_trunc(&pu.truncated_by) && !is_limit_trunc(&pc.truncated_by) {
                            assert_eq!(
                                pu.truncated_by, pc.truncated_by,
                                "partial SliceContext truncated_by diverged"
                            );
                        }
                        if pu.truncated_by.is_none() && pc.truncated_by.is_none() {
                            assert_eq!(pu.spans, pc.spans, "partial SliceContext spans diverged");
                            assert_eq!(pu.skipped, pc.skipped, "partial SliceContext skipped diverged");
                            assert_eq!(pu.end_offset, pc.end_offset, "partial SliceContext end_offset diverged");
                        }
                    }
                }

                // Exercise IncrementalHighlighter on split lines + edit convergence.
                let cg_arc = Arc::new(cg);
                let mut hl = IncrementalHighlighter::new(cg_arc, top_id, opts);
                let lines: Vec<&str> = text.split('\n').collect();
                let mut b_hl = 20_000usize;
                if let Ok(vp) = hl.highlight_viewport(lines.len(), 0, lines.len(), |i| lines[i], &mut b_hl) {
                    for lh in &vp.lines {
                        let line = lines[lh.line_index];
                        let flat = flatten_non_overlapping(&lh.spans, |rid| Some(rid.0));
                        let mut prev_end = 0usize;
                        for (_, r) in flat {
                            assert!(r.start < r.end && r.start >= prev_end && r.end <= line.len());
                            assert!(line.is_char_boundary(r.start) && line.is_char_boundary(r.end));
                            prev_end = r.end;
                        }
                    }
                }
                if !lines.is_empty() {
                    let mid = lines.len() / 2;
                    hl.apply_line_edit(mid, 1, 1);
                    let mut b_ed = 20_000usize;
                    let _ = hl.update_from_edit(lines.len(), mid, lines.len(), |i| lines[i], &mut b_ed);
                }
            }
        }
    }
});
