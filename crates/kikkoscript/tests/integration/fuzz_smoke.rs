//! Offline deterministic mirror of the 6 `fuzz/` `cargo-fuzz` targets.
//!
//! Runs inside every `cargo test --workspace` and `nix flake check` using
//! `proptest` so lexer, reader, expander, parser, type-checker, bytecode
//! verifier + VM, regex/grammar engine, and formatter invariants are
//! continuously fuzzed offline.

use std::{collections::BTreeMap, path::PathBuf, sync::Arc};

use kikkoscript::{
    common::{
        bytecode::{decode_lambda, encode_lambda},
        lambda::{Captured, Lambda},
        opcode::Opcode,
        regex::{
            flatten_non_overlapping, parse_grammar, parse_grammar_spans,
            scan_grammar_highlights_prechecked, CompiledGrammar, GrammarOptions,
            IncrementalHighlighter, ParseErrorKind, RegexFlags, RegexProgram, RuleId, SliceContext,
        },
        unicode::{
            grapheme::grapheme_len,
            norm::{
                canon_cmp_budgeted, canon_eq_budgeted, canonical_casefold_budgeted,
                is_nfc_budgeted, normalize_nfc_budgeted, normalize_nfd_budgeted,
                normalize_nfkc_budgeted, normalize_nfkd_budgeted,
            },
        },
        Closure, Data, KkBytes, KkStr, Source,
    },
    check_lex, check_read, compile_module_tree_checked, compile_module_with_prelude_cache,
    compile_module_with_prelude_checked, compile_source, format_source, format_token_stream,
    host::Host,
    ii, parse_syntax, typecheck_source, Fiber, HostBytecode, Module, ModuleCache,
};
use proptest::prelude::*;

fn kk_token_strategy() -> impl Strategy<Value = String> {
    let atoms = prop_oneof![
        Just("x".to_string()),
        Just("y".to_string()),
        Just("1".to_string()),
        Just("0.5".to_string()),
        Just("true".to_string()),
        Just("false".to_string()),
        Just("'a'".to_string()),
        Just("\"hi ${x}\"".to_string()),
        Just("/<digit>+/".to_string()),
        Just("'''hi'''".to_string()),
        Just("\"\"\"\n  hi ${= 1 =}\n  \"\"\"".to_string()),
        Just(":k".to_string()),
        Just(":ns/k".to_string()),
        Just("(".to_string()),
        Just(")".to_string()),
        Just("{".to_string()),
        Just("}".to_string()),
        Just("[".to_string()),
        Just("]".to_string()),
        Just("->".to_string()),
        Just("|>".to_string()),
        Just("|?>".to_string()),
        Just("~~".to_string()),
        Just("#_".to_string()),
        Just("#{".to_string()),
        Just("#:ns{".to_string()),
        Just("=".to_string()),
        Just("::".to_string()),
        Just("|".to_string()),
        Just("&".to_string()),
        Just("&&".to_string()),
        Just("+".to_string()),
        Just("-".to_string()),
        Just("~".to_string()),
        Just("++".to_string()),
        Just("trait".to_string()),
        Just("impl".to_string()),
        Just("Arith".to_string()),
        Just("Accepts".to_string()),
        Just("sum".to_string()),
        Just("std.ii".to_string()),
        Just("std.spec".to_string()),
        Just("zip-with".to_string()),
        Just("@pub".to_string()),
        Just("if".to_string()),
        Just("if-let".to_string()),
        Just("when-match".to_string()),
        Just("when-pipe".to_string()),
        Just("some-pipe".to_string()),
        Just("comment".to_string()),
        Just("then".to_string()),
        Just("else".to_string()),
        Just("match".to_string()),
        Just("handle".to_string()),
        Just("with".to_string()),
        Just("restart".to_string()),
        Just("handler".to_string()),
        Just("do".to_string()),
        Just("end".to_string()),
        Just("type".to_string()),
        Just("record".to_string()),
        Just("actions".to_string()),
        Just("for".to_string()),
        Just("has".to_string()),
        Just("defer".to_string()),
        Just(":=".to_string()),
        Just("..Base".to_string()),
        Just(":sym<int>".to_string()),
        Just(":sym('->')".to_string()),
        Just(".0".to_string()),
        Just("1_000".to_string()),
        Just("[a, ..]".to_string()),
        Just("(None)".to_string()),
        Just("is-record".to_string()),
        Just("div-euclid".to_string()),
        Just("str-nfc".to_string()),
        Just("str-fold-case".to_string()),
        Just("list-get".to_string()),
        Just("bytes-slice".to_string()),
        Just("grammar".to_string()),
        Just("rule".to_string()),
        Just("opaque".to_string()),
        Just("where".to_string()),
        Just("mod".to_string()),
        Just("use".to_string()),
        Just("as".to_string()),
        Just("raise".to_string()),
        Just("warn".to_string()),
        Just("Some".to_string()),
        Just("\n".to_string()),
        Just(" ".to_string()),
    ];
    prop::collection::vec(atoms, 1..40).prop_map(|parts| parts.join(" "))
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]

    #[test]
    fn fuzz_smoke_1_lex_read_never_panics(input in "\\PC{0,160}") {
        let _ = format_source(&input);
        let _ = compile_source(Source::source(&input));
    }

    #[test]
    fn fuzz_smoke_2_parse_expand_hoist_never_panics(src in kk_token_strategy()) {
        let _ = compile_source(Source::source(&src));
        let _ = typecheck_source(Source::source(&src));
    }

    #[test]
    fn fuzz_smoke_3_typecheck_and_sandbox_eval_never_panic(src in kk_token_strategy()) {
        let mut host = Host::sandbox(5_000)
            .with_memory_budget(512 * 1024)
            .with_macros(false);
        let _ = host.eval_str(&src);
    }

    #[test]
    fn fuzz_smoke_4_bytecode_verifier_and_vm_never_panic(
        decls in 0usize..8,
        ops in prop::collection::vec(0u8..92, 0..64),
    ) {
        let mut lambda = Lambda::empty();
        lambda.decls = decls;
        lambda.code = ops;
        lambda.constants = vec![
            Data::Unit,
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Integer(0),
            Data::Integer(1),
            Data::Integer(-1),
            Data::Float(1.5),
            Data::string("x"),
            Data::bytes(vec![1, 2]),
            Data::kind("Tag"),
            Data::list(vec![Data::Integer(1), Data::Integer(2)]),
            Data::tuple(vec![Data::Integer(1), Data::Integer(2)]),
            Data::record(BTreeMap::from([("x".to_string(), Data::Integer(3))])),
            Data::string("e\u{0301}\r\n"),
        ];
        if lambda.verify_detailed().is_ok() {
            prop_assert_eq!(
                lambda.verify_portable_core().is_ok(),
                !lambda.has_vm_superinstructions()
            );
            let mut fused = lambda.clone();
            fused.fuse_superinstructions();
            prop_assert!(fused.verify_detailed().is_ok());

            let mut fiber = Fiber::init(Closure::wrap(Arc::new(lambda.clone())))
                .with_max_frames(32)
                .with_step_budget(5_000)
                .with_memory_budget(256 * 1024);
            let _ = fiber.eval();

            if let Ok(encoded) = encode_lambda(&lambda) {
                let decoded = decode_lambda(&encoded).expect("verified lambda must decode");
                prop_assert!(decoded.verify_detailed().is_ok());
            }
        }
    }

    #[test]
    fn fuzz_smoke_5_regex_and_grammar_never_panic_or_hang(
        flag_bits in 0u8..16u8,
        pat in "[a-z0-9()\\[\\]{}<>*+?|^$\\\\:=.,;&~%' -]{0,48}",
        text in "[a-z0-9() _-]{0,48}",
    ) {
        let flags = RegexFlags {
            ignore_case: (flag_bits & 1) != 0,
            ratchet: (flag_bits & 2) != 0,
            sigspace: (flag_bits & 4) != 0,
            ascii: (flag_bits & 8) != 0,
        };
        if let Ok(rx) = RegexProgram::compile(&pat, flags) {
            let mut b1 = 10_000usize;
            let _ = rx.find_first(&text, &mut b1);
            let mut b2 = 10_000usize;
            let _ = rx.find_all(&text, &mut b2);
            let mut b3 = 10_000usize;
            let _ = rx.replace_all_bounded(&text, "$0", &mut b3, 16 * 1024);

            let mut g = BTreeMap::new();
            g.insert("top".to_string(), Arc::new(rx));
            if let Ok(sub) = RegexProgram::compile("<alpha>+", flags) {
                g.insert("sub".to_string(), Arc::new(sub));
            }
            let mut b4 = 10_000usize;
            let traced = parse_grammar(&g, "top", &text, &mut b4, true);
            let mut b5 = 10_000usize;
            let untraced = parse_grammar(&g, "top", &text, &mut b5, false);
            if let (Ok((Some(tn), _)), Ok((Some(un), _))) = (traced, untraced) {
                prop_assert_eq!(&tn.text, &un.text);
                prop_assert_eq!(tn.start, un.start);
                prop_assert_eq!(tn.end, un.end);
            }

            // Differential mirror: CompiledGrammar vs uncompiled matcher + flatten_non_overlapping
            // + IncrementalHighlighter invariants.
            let mut b_compile = 20_000usize;
            if let Ok(cg) = CompiledGrammar::compile_budgeted(g.clone(), &mut b_compile) {
                let opts = GrammarOptions {
                    max_steps: 10_000,
                    max_alloc_bytes: 32 * 1024,
                    ..GrammarOptions::default()
                };
                let mut bu = 10_000usize;
                let (unc, _) = parse_grammar_spans(&g, "top", &text, opts, &mut bu, false);
                let mut bc = 10_000usize;
                let cmp = cg.parse_spans("top", &text, opts, &mut bc);
                match (unc, cmp) {
                    (Ok(u), Ok(c)) => {
                        prop_assert_eq!(u.start, c.start);
                        prop_assert_eq!(u.end, c.end);
                        prop_assert_eq!(&u.captures, &c.captures);
                    }
                    (Err(u_err), Err(c_err)) => {
                        let is_limit = |k: ParseErrorKind| {
                            matches!(k, ParseErrorKind::StepBudget | ParseErrorKind::OutputLimit)
                        };
                        if !is_limit(u_err.kind) && !is_limit(c_err.kind) {
                            prop_assert_eq!(
                                u_err.kind,
                                c_err.kind,
                                "compiled vs uncompiled parse_spans error kind diverged: {:?} vs {:?}",
                                u_err,
                                c_err
                            );
                        }
                    }
                    (Err(e), Ok(_))
                        if matches!(e.kind, ParseErrorKind::StepBudget | ParseErrorKind::OutputLimit) => {}
                    (Ok(_), Err(e))
                        if matches!(e.kind, ParseErrorKind::StepBudget | ParseErrorKind::OutputLimit) => {}
                    (u, c) => prop_assert!(false, "compiled vs uncompiled parse_spans diverged: {:?} vs {:?}", u, c),
                }

                if let Some(top_id) = cg.rule_id("top") {
                    let mut rule_ids = std::collections::BTreeMap::new();
                    for i in 0..cg.rule_count() {
                        let rid = RuleId(i as u32);
                        if let Some(name) = cg.rule_name(rid) {
                            rule_ids.insert(name.to_string(), rid);
                        }
                    }
                    let mut bsu = 10_000usize;
                    let su = scan_grammar_highlights_prechecked(
                        &g,
                        &rule_ids,
                        "top",
                        &text,
                        0,
                        text.len(),
                        SliceContext::full_document(),
                        opts,
                        &mut bsu,
                    );
                    let mut bsc = 10_000usize;
                    let sc = cg.scan_highlights(
                        top_id,
                        &text,
                        0,
                        text.len(),
                        SliceContext::full_document(),
                        opts,
                        &mut bsc,
                    );
                    if let (Ok(su), Ok(sc)) = (su, sc) {
                        let is_limit_trunc = |t: &Option<kikkoscript::common::regex::RegexRuntimeError>| {
                            matches!(
                                t,
                                Some(
                                    kikkoscript::common::regex::RegexRuntimeError::StepBudgetExceeded
                                        | kikkoscript::common::regex::RegexRuntimeError::OutputLimitExceeded(_)
                                )
                            )
                        };
                        if !is_limit_trunc(&su.truncated_by) && !is_limit_trunc(&sc.truncated_by) {
                            prop_assert_eq!(
                                &su.truncated_by,
                                &sc.truncated_by,
                                "compiled vs uncompiled highlight truncated_by diverged"
                            );
                        }
                        if su.truncated_by.is_none() && sc.truncated_by.is_none() {
                            prop_assert_eq!(&su.spans, &sc.spans);
                            prop_assert_eq!(&su.skipped, &sc.skipped);
                            prop_assert_eq!(su.end_offset, sc.end_offset);
                        }
                        let flat = flatten_non_overlapping(&sc.spans, |rid| Some(rid.0));
                        let mut prev_end = 0usize;
                        for (_, r) in flat {
                            prop_assert!(r.start < r.end);
                            prop_assert!(r.start >= prev_end);
                            prop_assert!(r.end <= text.len());
                            prop_assert!(text.is_char_boundary(r.start) && text.is_char_boundary(r.end));
                            prev_end = r.end;
                        }
                    }

                    // Non-full partial-window SliceContext parity check mirroring fuzz_regex_grammar.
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
                        let mut b_pu = 10_000usize;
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
                        let mut b_pc = 10_000usize;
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
                            let is_limit_trunc = |t: &Option<kikkoscript::common::regex::RegexRuntimeError>| {
                                matches!(
                                    t,
                                    Some(
                                        kikkoscript::common::regex::RegexRuntimeError::StepBudgetExceeded
                                            | kikkoscript::common::regex::RegexRuntimeError::OutputLimitExceeded(_)
                                    )
                                )
                            };
                            if !is_limit_trunc(&pu.truncated_by) && !is_limit_trunc(&pc.truncated_by) {
                                prop_assert_eq!(
                                    &pu.truncated_by,
                                    &pc.truncated_by,
                                    "partial SliceContext truncated_by diverged"
                                );
                            }
                            if pu.truncated_by.is_none() && pc.truncated_by.is_none() {
                                prop_assert_eq!(&pu.spans, &pc.spans, "partial SliceContext spans diverged");
                                prop_assert_eq!(&pu.skipped, &pc.skipped, "partial SliceContext skipped diverged");
                                prop_assert_eq!(pu.end_offset, pc.end_offset, "partial SliceContext end_offset diverged");
                            }
                        }
                    }

                    let mut hl = IncrementalHighlighter::new(Arc::new(cg), top_id, opts);
                    let lines: Vec<&str> = text.split('\n').collect();
                    let mut bhl = 10_000usize;
                    if let Ok(vp) = hl.highlight_viewport(lines.len(), 0, lines.len(), |i| lines[i], &mut bhl) {
                        for lh in &vp.lines {
                            let line = lines[lh.line_index];
                            let flat = flatten_non_overlapping(&lh.spans, |rid| Some(rid.0));
                            let mut prev_end = 0usize;
                            for (_, r) in flat {
                                prop_assert!(r.start < r.end && r.start >= prev_end && r.end <= line.len());
                                prop_assert!(line.is_char_boundary(r.start) && line.is_char_boundary(r.end));
                                prev_end = r.end;
                            }
                        }
                    }
                    if !lines.is_empty() {
                        hl.apply_line_edit(0, 1, 1);
                        let mut bed = 10_000usize;
                        let _ = hl.update_from_edit(lines.len(), 0, lines.len(), |i| lines[i], &mut bed);
                    }
                }
            }
        }
    }

    #[test]
    fn fuzz_smoke_6_formatter_is_crash_free_and_idempotent(src in kk_token_strategy()) {
        if let Ok(formatted) = format_source(&src) {
            let second = format_source(&formatted)
                .expect("formatted output must remain valid for a second format pass");
            prop_assert_eq!(formatted, second);
        }
    }
}

#[test]
fn fuzz_smoke_structured_verified_bytecode_sequences_never_panic_vm() {
    // Systematically synthesize short valid-height bytecode sequences that
    // pass `Lambda::verify_detailed` and exercise diverse operand types at
    // runtime so verifier-VM mismatches surface immediately.
    let constants = vec![
        Data::Unit,
        Data::Boolean(true),
        Data::Integer(0),
        Data::Integer(7),
        Data::Float(2.5),
        Data::string("hi"),
        Data::bytes(vec![1, 2]),
        Data::kind("Tag"),
        Data::tuple(vec![Data::Integer(1), Data::Integer(2)]),
        Data::list(vec![Data::Integer(1), Data::Integer(2)]),
        Data::record(BTreeMap::from([("x".to_string(), Data::Integer(3))])),
    ];
    let unary_ops = [
        Opcode::Neg,
        Opcode::IsCondition,
        Opcode::IsRecord,
        Opcode::Del,
        Opcode::Copy,
    ];
    let binary_ops = [
        Opcode::Add,
        Opcode::Sub,
        Opcode::Concat,
        Opcode::SeqConcat,
        Opcode::Mul,
        Opcode::Div,
        Opcode::Rem,
        Opcode::Pow,
        Opcode::Equal,
        Opcode::NotEqual,
        Opcode::Less,
        Opcode::Greater,
        Opcode::LessEqual,
        Opcode::GreaterEqual,
        Opcode::UnData,
        Opcode::UnLabel,
        Opcode::Call,
    ];

    for (ci, _) in constants.iter().enumerate() {
        for &op in &unary_ops {
            let mut lam = Lambda::empty();
            lam.constants = constants.clone();
            lam.emit(Opcode::Con);
            lam.emit_u16(ci as u16);
            lam.emit(op);
            if op == Opcode::Copy {
                lam.emit(Opcode::Del);
            }
            if lam.verify_detailed().is_ok() {
                let mut f = Fiber::init(Closure::wrap(Arc::new(lam)))
                    .with_step_budget(1_000)
                    .with_memory_budget(64 * 1024);
                let _ = f.eval();
            }
        }
        for (cj, _) in constants.iter().enumerate() {
            for &op in &binary_ops {
                let mut lam = Lambda::empty();
                lam.constants = constants.clone();
                lam.emit(Opcode::Con);
                lam.emit_u16(ci as u16);
                lam.emit(Opcode::Con);
                lam.emit_u16(cj as u16);
                lam.emit(op);
                if lam.verify_detailed().is_ok() {
                    let mut f = Fiber::init(Closure::wrap(Arc::new(lam)))
                        .with_step_budget(1_000)
                        .with_memory_budget(64 * 1024);
                    let _ = f.eval();
                }
            }
        }
    }
}

#[test]
fn fuzz_smoke_ii_parse_format_roundtrip_never_panics() {
    let corpus = [
        "",
        " ",
        "; comment only\n",
        "()",
        "true",
        "false",
        "0",
        "-9223372036854775808",
        "0x2a",
        "0o52",
        "0b101010",
        "0.1",
        "-3.25",
        "1.5e-3",
        "#rat \"1/3\"",
        "#float \"NaN\"",
        "#float \"inf\"",
        "#float \"-inf\"",
        "\"hello\\nworld\"",
        "'raw\\n${no}'",
        "'''\n  a\n    b\n  '''",
        "\"\"\"\n  a\\t1\n  \"\"\"",
        ":kw",
        ":db/host",
        ":net.tls/verify",
        "[1, 2, #_ 3, 4]",
        "{ :a 1, :b 2 }",
        "#:db{ :host \"localhost\", :_/env :prod }",
        "#{:a, :b}",
        "Server-Cfg { host = \"a\", port = 80 }",
        "Some (Some 1)",
        "None",
        "#inst \"2026-12-18T06:00:00Z\"",
        "#uuid \"550e8400-e29b-41d4-a716-446655440000\"",
        "#custom/tag { :k 1 }",
        // Hostile / malformed inputs
        "#_",
        "#_ #_ #_",
        "{",
        "[",
        "#{",
        "#:_",
        "#:db",
        "\"unterminated",
        "'unterminated",
        "'''unterminated",
        "\"\"\"unterminated",
        "Rec { a = 1, a = 2 }",
        "{ :a 1, :a 2 }",
        "#{1, 1}",
        "Some",
        "Foo",
        "1 + 2",
        "\0",
        "\u{FFFF}",
    ];
    for sample in corpus {
        if let Ok(val) = kikkoscript::ii::parse(sample) {
            let compact = kikkoscript::ii::stringify(&val);
            let pretty = kikkoscript::ii::stringify_pretty(&val);
            assert_eq!(kikkoscript::ii::parse(&compact).unwrap(), val);
            assert_eq!(kikkoscript::ii::parse(&pretty).unwrap(), val);
            let fmt1 = kikkoscript::ii::format(sample).expect("valid ii must format");
            let fmt2 = kikkoscript::ii::format(&fmt1).expect("formatted ii must reformat");
            assert_eq!(fmt1, fmt2, "ii::format must be idempotent for {:?}", sample);
            assert_eq!(kikkoscript::ii::parse(&fmt1).unwrap(), val);
        } else {
            assert!(kikkoscript::ii::format(sample).is_err());
        }
    }

    // Deterministic pseudo-random byte mutation smoke test.
    let mut state: u64 = 0x517cc1b727220a95;
    let alphabet = b" \t\n;()[]{}#:,=\"'\\0123456789.-+eEabfnrtuSNodeT_/";
    for _ in 0..400 {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        let len = ((state >> 32) as usize) % 48;
        let mut s = String::with_capacity(len);
        for _ in 0..len {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            let idx = ((state >> 32) as usize) % alphabet.len();
            s.push(alphabet[idx] as char);
        }
        if let Ok(val) = kikkoscript::ii::parse(&s) {
            let c = kikkoscript::ii::stringify(&val);
            assert_eq!(kikkoscript::ii::parse(&c).unwrap(), val);
            if let Ok(f1) = kikkoscript::ii::format(&s) {
                assert_eq!(kikkoscript::ii::format(&f1).unwrap(), f1);
                assert_eq!(kikkoscript::ii::parse(&f1).unwrap(), val);
            }
        }
    }
}

fn corpus_files(target: &str) -> Vec<PathBuf> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../fuzz/corpus")
        .join(target);
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("failed to read fuzz corpus dir {}: {}", dir.display(), e))
        .map(|entry| entry.expect("dir entry").path())
        .filter(|p| p.is_file())
        .collect();
    files.sort();
    assert!(
        !files.is_empty(),
        "expected curated seeds in {}",
        dir.display()
    );
    files
}

#[test]
fn fuzz_smoke_replays_all_curated_fuzz_corpus_seeds() {
    // 1. Lex/read corpus (20 seeds)
    for path in corpus_files("fuzz_lex_read") {
        let src = std::fs::read_to_string(&path).expect("utf8 seed");
        let source = Source::source(&src);
        let lex_ok = check_lex(source.clone()).is_ok();
        let read_ok = check_read(source.clone()).is_ok();
        if read_ok {
            assert!(lex_ok, "check_read succeeded where check_lex failed on {:?}", path);
            assert!(
                format_token_stream(source).is_ok(),
                "format_token_stream failed on {:?}",
                path
            );
        }
    }

    // 2. Parse/expand/compile + portable Core .kkb round-trip corpus (20 seeds)
    for path in corpus_files("fuzz_parse_expand") {
        let src = std::fs::read_to_string(&path).expect("utf8 seed");
        let source = Source::source(&src);
        if parse_syntax(source.clone()).is_ok() {
            let _ = typecheck_source(source.clone());
            if let Ok(lambda) = compile_source(source) {
                assert!(lambda.verify_detailed().is_ok(), "verify failed on {:?}", path);
                if let Ok(encoded) = encode_lambda(&lambda) {
                    let dec = decode_lambda(&encoded).expect("decode compiled seed");
                    assert!(dec.verify_detailed().is_ok());
                }
            }
        }
    }

    // 3. Typecheck + sandboxed eval corpus (20 seeds)
    for path in corpus_files("fuzz_typecheck") {
        let src = std::fs::read_to_string(&path).expect("utf8 seed");
        let source = Source::source(&src);
        if kikkoscript::typecheck_with_prelude(source.clone()).is_ok() {
            if let Ok(cl) = kikkoscript::compile_with_prelude(source.clone()) {
                assert!(cl.lambda.verify_detailed().is_ok());
            }
        }
        let mut h = Host::sandbox(40_000)
            .with_memory_budget(2 * 1024 * 1024)
            .with_macros(true);
        let _ = h.eval_source(source);
    }

    // 4. Bytecode verifier + VM + portable Core ISA + TakeCap/DeferScope/IsRecord corpus (12 seeds)
    for path in corpus_files("fuzz_bytecode_verify_vm") {
        let data = std::fs::read(&path).expect("read bytecode seed");
        if data.len() < 2 {
            continue;
        }
        let header = data[0];
        let decls = (header & 0x0F) as usize;
        let include_cap_child = (header & 0x10) != 0;

        let mut sample_map = BTreeMap::new();
        sample_map.insert(Data::keyword("k"), Data::Integer(1));
        let mut sample_set = std::collections::BTreeSet::new();
        sample_set.insert(Data::keyword("k"));
        let mut sample_rec = BTreeMap::new();
        sample_rec.insert("x".to_string(), Data::Integer(1));
        let sample_rx = RegexProgram::compile("<digit>+", RegexFlags::default()).unwrap();
        let sample_sym_param_rx = RegexProgram::compile_full(
            "<sym> $delim",
            RegexFlags {
                ignore_case: true,
                ratchet: true,
                sigspace: false,
                ascii: false,
            },
            Some("kw"),
            &["delim".to_string()],
        )
        .unwrap();
        let (sliced_bytes, _) = KkBytes::new(vec![0, 1, 2, 3, 4, 5, 6, 7]).slice_with_alloc(2, 6);
        let mut zero_cap_thunk = Lambda::with_arity(1);
        zero_cap_thunk.constants.push(Data::Unit);
        zero_cap_thunk.emit(Opcode::Del);
        zero_cap_thunk.emit(Opcode::Con);
        zero_cap_thunk.emit_u16(0);
        zero_cap_thunk.emit(Opcode::Return);
        zero_cap_thunk.emit_u16(0);

        let mut lambda = Lambda::empty();
        lambda.decls = decls;
        lambda.code = data[1..].to_vec();
        lambda.constants = vec![
            Data::Unit,
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Integer(0),
            Data::Integer(1),
            Data::Integer(-1),
            Data::Float(1.5),
            Data::rat(kikkoscript::common::Rat::new(3, 4).unwrap()),
            Data::string("x"),
            Data::keyword("tag"),
            Data::kind("Tag"),
            Data::bytes(vec![1, 2, 3]),
            Data::float_array(vec![1.0, 2.0]),
            Data::Regex(Arc::new(sample_rx)),
            Data::list(vec![Data::Integer(1), Data::Integer(2)]),
            Data::tuple(vec![Data::Integer(1), Data::Integer(2)]),
            Data::map(sample_map),
            Data::set(sample_set),
            Data::record(sample_rec),
            Data::string("e\u{0301}\r\n"),
            Data::Bytes(sliced_bytes),
            Data::Regex(Arc::new(sample_sym_param_rx)),
            Data::Lambda(Arc::new(zero_cap_thunk)),
        ];
        if include_cap_child {
            let mut takecap_child = Lambda::with_arity(1);
            takecap_child.captures.push(Captured::Local(0));
            takecap_child.emit(Opcode::Del);
            takecap_child.emit(Opcode::TakeCap);
            takecap_child.emit_u16(0);
            takecap_child.emit(Opcode::Copy);
            takecap_child.emit(Opcode::SaveCap);
            takecap_child.emit_u16(0);
            takecap_child.emit(Opcode::Return);
            takecap_child.emit_u16(0);
            lambda.constants.push(Data::Lambda(Arc::new(takecap_child)));
        }
        if lambda.verify_detailed().is_ok() {
            assert_eq!(
                lambda.verify_portable_core().is_ok(),
                !lambda.has_vm_superinstructions(),
                "portable core mismatch on {:?}",
                path
            );
            let mut fused = lambda.clone();
            fused.fuse_superinstructions();
            assert!(fused.verify_detailed().is_ok());
            let _ = Fiber::init(Closure::wrap(Arc::new(lambda.clone())))
                .with_max_frames(64)
                .with_step_budget(10_000)
                .with_memory_budget(256 * 1024)
                .eval();
            let encoded = encode_lambda(&lambda).expect("encode verified bytecode seed");
            let decoded = decode_lambda(&encoded).expect("decode verified bytecode seed");
            assert!(decoded.verify_detailed().is_ok());
            assert_eq!(encode_lambda(&decoded).expect("re-encode"), encoded);
        }
    }

    // 5. Regex, CompiledGrammar, SliceContext, IncrementalHighlighter & Unicode 17.0 corpus (16 seeds)
    for path in corpus_files("fuzz_regex_grammar") {
        let data = std::fs::read(&path).expect("read regex seed");
        let flag_bits = data[0];
        let flags = RegexFlags {
            ignore_case: (flag_bits & 1) != 0,
            ratchet: (flag_bits & 2) != 0,
            sigspace: (flag_bits & 4) != 0,
            ascii: (flag_bits & 8) != 0,
        };
        let include_sym_and_params = (flag_bits & 0x10) != 0;
        let s = std::str::from_utf8(&data[1..]).expect("utf8 regex seed");
        let parts: Vec<&str> = s.split('\0').collect();
        let (top_pat, sub_pat, text, _rep) = match parts.as_slice() {
            [p] => (*p, "<alpha>+", "abc 123 (foo_bar)", "$0"),
            [p, t] => (*p, "<alpha>+", *t, "$0"),
            [p, t, r] => (*p, "<alpha>+", *t, *r),
            [p, sub, t, r, ..] => (*p, *sub, *t, *r),
            [] => continue,
        };

        // Unicode 17.0 UAX #15 + §3.13 + KkStr invariants on seed text.
        let mut b = 20_000;
        let nfc = normalize_nfc_budgeted(text, &mut b, 32 * 1024).expect("nfc");
        let mut b = 20_000;
        let nfd = normalize_nfd_budgeted(text, &mut b, 32 * 1024).expect("nfd");
        let mut b = 20_000;
        let nfkc = normalize_nfkc_budgeted(text, &mut b, 32 * 1024).expect("nfkc");
        let mut b = 20_000;
        let nfkd = normalize_nfkd_budgeted(text, &mut b, 32 * 1024).expect("nfkd");
        let mut b = 20_000;
        assert_eq!(is_nfc_budgeted(text, &mut b, 32 * 1024).unwrap(), nfc == text);
        let mut b = 20_000;
        assert!(canon_eq_budgeted(text, &nfd, &mut b, 32 * 1024).unwrap());
        let mut b = 20_000;
        assert_eq!(
            canon_cmp_budgeted(text, &nfc, &mut b, 32 * 1024).unwrap(),
            core::cmp::Ordering::Equal
        );
        let mut b = 20_000;
        let cf1 = canonical_casefold_budgeted(text, &mut b, 32 * 1024).unwrap();
        let mut b = 20_000;
        let cf2 = canonical_casefold_budgeted(&nfd, &mut b, 32 * 1024).unwrap();
        assert_eq!(cf1, cf2);
        let mut b = 20_000;
        assert_eq!(normalize_nfkc_budgeted(&nfkd, &mut b, 32 * 1024).unwrap(), nfkc);
        let ks = KkStr::from_str_slice(text);
        if ks.is_flat_ascii() {
            assert_eq!(grapheme_len(text), text.len());
        }

        if let Ok(rx) = RegexProgram::compile(top_pat, flags) {
            let mut g = BTreeMap::new();
            g.insert("top".to_string(), Arc::new(rx));
            if let Ok(sub_rx) = RegexProgram::compile(sub_pat, flags) {
                g.insert("sub".to_string(), Arc::new(sub_rx));
            }
            if include_sym_and_params {
                g.insert(
                    "tok".to_string(),
                    Arc::new(RegexProgram::compile("<*>", flags).unwrap()),
                );
                g.insert(
                    "tok:sym<kw>".to_string(),
                    Arc::new(RegexProgram::compile_with_sym("<sym>", flags, Some("kw")).unwrap()),
                );
                g.insert(
                    "quoted".to_string(),
                    Arc::new(
                        RegexProgram::compile_with_params(
                            "$delim <-[\n]>* $delim",
                            flags,
                            &["delim"],
                        )
                        .unwrap(),
                    ),
                );
            }
            let mut b_compile = 50_000;
            if let Ok(cg) = CompiledGrammar::compile_budgeted(g.clone(), &mut b_compile) {
                let opts = GrammarOptions {
                    max_steps: 20_000,
                    max_alloc_bytes: 64 * 1024,
                    ..GrammarOptions::default()
                };
                let mut bu = 20_000;
                let (unc, _) = parse_grammar_spans(&g, "top", text, opts, &mut bu, false);
                let mut bc = 20_000;
                let cmp = cg.parse_spans("top", text, opts, &mut bc);
                match (&unc, &cmp) {
                    (Ok(u), Ok(c)) => {
                        assert_eq!(u.start, c.start, "parse_spans start parity on {:?}", path);
                        assert_eq!(u.end, c.end, "parse_spans end parity on {:?}", path);
                        assert_eq!(&u.captures, &c.captures, "parse_spans captures parity on {:?}", path);
                    }
                    (Err(ue), Err(ce)) => {
                        let is_lim = |k: kikkoscript_common::regex::ParseErrorKind| {
                            matches!(
                                k,
                                kikkoscript_common::regex::ParseErrorKind::StepBudget
                                    | kikkoscript_common::regex::ParseErrorKind::OutputLimit
                            )
                        };
                        if !is_lim(ue.kind) && !is_lim(ce.kind) {
                            assert_eq!(ue.kind, ce.kind, "parse_spans err kind parity on {:?}", path);
                        }
                    }
                    _ => panic!("parse_spans parity diverged on {:?}: {:?} vs {:?}", path, unc, cmp),
                }
                if let Some(top_id) = cg.rule_id("top") {
                    let mut rule_ids = BTreeMap::new();
                    for i in 0..cg.rule_count() {
                        let rid = RuleId(i as u32);
                        if let Some(name) = cg.rule_name(rid) {
                            rule_ids.insert(name.to_string(), rid);
                        }
                    }
                    let mut bsu = 20_000;
                    let su = scan_grammar_highlights_prechecked(
                        &g,
                        &rule_ids,
                        "top",
                        text,
                        0,
                        text.len(),
                        SliceContext::full_document(),
                        opts,
                        &mut bsu,
                    );
                    let mut bsc = 20_000;
                    let sc = cg.scan_highlights(
                        top_id,
                        text,
                        0,
                        text.len(),
                        SliceContext::full_document(),
                        opts,
                        &mut bsc,
                    );
                    if let (Ok(su), Ok(sc)) = (su, sc) {
                        let is_lim_t = |t: &Option<kikkoscript_common::regex::RegexRuntimeError>| {
                            matches!(
                                t,
                                Some(
                                    kikkoscript_common::regex::RegexRuntimeError::StepBudgetExceeded
                                        | kikkoscript_common::regex::RegexRuntimeError::OutputLimitExceeded(_)
                                )
                            )
                        };
                        if !is_lim_t(&su.truncated_by) && !is_lim_t(&sc.truncated_by) {
                            assert_eq!(
                                su.truncated_by, sc.truncated_by,
                                "highlight truncated_by parity on {:?}",
                                path
                            );
                        }
                        if su.truncated_by.is_none() && sc.truncated_by.is_none() {
                            assert_eq!(su.spans, sc.spans, "highlight parity on {:?}", path);
                        }
                    }
                }
            }
        }
    }

    // 6 & 7. Formatter idempotency & semantic equivalence corpus (20 seeds)
    for path in corpus_files("fuzz_diff_format_eval") {
        let src = std::fs::read_to_string(&path).expect("utf8 seed");
        let fmt1 = format_source(&src).unwrap_or_else(|e| panic!("format failed on {:?}: {}", path, e));
        let fmt2 = format_source(&fmt1).expect("reformat");
        assert_eq!(fmt1, fmt2, "formatter idempotency failed on {:?}", path);
        let mut h1 = Host::sandbox(40_000).with_memory_budget(2 * 1024 * 1024);
        if let Ok(v1) = h1.eval_str(&src) {
            let mut h2 = Host::sandbox(40_000).with_memory_budget(2 * 1024 * 1024);
            let v2 = h2
                .eval_str(&fmt1)
                .unwrap_or_else(|e| panic!("formatted seed {:?} failed eval: {}", path, e));
            assert_eq!(v1, v2, "eval(s) != eval(format(s)) on {:?}", path);
        }
    }

    // 8. Separate-compilation vs whole-program corpus (12 seeds)
    for path in corpus_files("fuzz_diff_separate_compile") {
        let s = std::fs::read_to_string(&path).expect("utf8 sep seed");
        let parts: Vec<&str> = s.split('\x1f').collect();
        let child_names = ["a", "b", "c"];
        let mut children = Vec::new();
        for (idx, src) in parts[..parts.len() - 1].iter().enumerate() {
            let name = child_names[idx];
            children.push(
                Module::from_parts(Source::named(src, &format!("{}.kk", name)), Vec::new())
                    .with_name(name),
            );
        }
        let module = Module::from_parts(Source::named(parts[parts.len() - 1], "main.kk"), children);

        let whole = compile_module_tree_checked(&module);
        let mut cache_a = ModuleCache::new();
        let host_a = Host::sandbox(40_000)
            .with_prelude(false)
            .with_macros(true)
            .with_memory_budget(2 * 1024 * 1024);
        let cold = host_a.compile_module_bytecode_with_cache(&module, &mut cache_a);
        assert_eq!(whole.is_ok(), cold.is_ok(), "Mode A parity on {:?}", path);
        if let Ok(bc) = cold {
            let raw = bc.to_bytes().expect("encode sep kkb");
            assert!(HostBytecode::from_bytes(&raw).is_ok());
        }

        let uncached = compile_module_with_prelude_checked(&module);
        let mut cache_b = ModuleCache::new();
        let cold_b = compile_module_with_prelude_cache(&module, &mut cache_b);
        let warm_b = compile_module_with_prelude_cache(&module, &mut cache_b);
        assert!(uncached.is_ok(), "Mode B uncached failed on {:?}", path);
        assert!(cold_b.is_ok(), "Mode B cold failed on {:?}", path);
        assert!(warm_b.is_ok(), "Mode B warm failed on {:?}", path);
        let (cl_u, ty_u) = uncached.unwrap();
        let (cl_c, ty_c) = cold_b.unwrap();
        let (cl_w, ty_w) = warm_b.unwrap();
        assert_eq!(format!("{}", ty_u), format!("{}", ty_c));
        assert_eq!(format!("{}", ty_c), format!("{}", ty_w));
        let vu = Fiber::init(cl_u).with_step_budget(40_000).eval().unwrap();
        let vc = Fiber::init(cl_c).with_step_budget(40_000).eval().unwrap();
        let vw = Fiber::init(cl_w).with_step_budget(40_000).eval().unwrap();
        assert_eq!(vu, vc, "Mode B uncached vs cold eval mismatch on {:?}", path);
        assert_eq!(vc, vw, "Mode B cold vs warm eval mismatch on {:?}", path);
    }

    // 9. `.ii` round-trip & canonicalization corpus (10 seeds)
    for path in corpus_files("fuzz_diff_ii_roundtrip") {
        let s = std::fs::read_to_string(&path).expect("utf8 ii seed");
        let val = ii::parse(&s).unwrap_or_else(|e| panic!("ii::parse failed on {:?}: {}", path, e));
        let compact = ii::stringify(&val);
        let pretty = ii::stringify_pretty(&val);
        assert_eq!(ii::try_stringify(&val).unwrap(), compact);
        assert_eq!(ii::try_stringify_pretty(&val).unwrap(), pretty);
        assert_eq!(ii::parse(&compact).unwrap(), val);
        assert_eq!(ii::parse(&pretty).unwrap(), val);
        let fmt1 = ii::format(&s).expect("format ii seed");
        let fmt2 = ii::format(&fmt1).expect("reformat ii seed");
        assert_eq!(fmt1, fmt2, "ii::format idempotency failed on {:?}", path);
        assert_eq!(ii::parse(&fmt1).unwrap(), val);
        let rt = ii::IIValue::from_ii_data(&val.to_ii_data()).expect("IIValue <-> Data");
        assert_eq!(rt, val);
    }
}
