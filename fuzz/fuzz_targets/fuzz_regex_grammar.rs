#![no_main]
// Note: `libfuzzer_sys::fuzz_target!` expands an `unsafe extern "C"` FFI entry point;
// the `kikkoscript` library itself remains strictly `#![forbid(unsafe_code)]`.

use std::{collections::BTreeMap, sync::Arc};

use kikkoscript_common::regex::{
    check_grammar_left_recursion_budgeted, flatten_non_overlapping, parse_grammar,
    parse_grammar_spans, scan_grammar_highlights_prechecked, CompiledGrammar, GrammarOptions,
    IncrementalHighlighter, RegexFlags, RegexProgram, RuleId, SliceContext,
};
use libfuzzer_sys::fuzz_target;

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

    // Exercise runtime inline-adverb compiler and arbitrary byte-offset matchers.
    let _ = RegexProgram::compile_with_inline_adverbs(top_pat);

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
        // + IncrementalHighlighter invariants.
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
                (Err(_), Err(_)) => {}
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
