//! Offline deterministic mirror of the 6 `fuzz/` `cargo-fuzz` targets.
//!
//! Runs inside every `cargo test --workspace` and `nix flake check` using
//! `proptest` so lexer, reader, expander, parser, type-checker, bytecode
//! verifier + VM, regex/grammar engine, and formatter invariants are
//! continuously fuzzed offline.

use std::{collections::BTreeMap, sync::Arc};

use kikkoscript::{
    common::{
        lambda::Lambda,
        opcode::Opcode,
        regex::{parse_grammar, RegexFlags, RegexProgram},
        Closure, Data, Source,
    },
    compile_source, format_source,
    host::Host,
    typecheck_source, Fiber,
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
        ops in prop::collection::vec(0u8..90, 0..64),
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
        ];
        if lambda.verify_detailed().is_ok() {
            let mut fiber = Fiber::init(Closure::wrap(Arc::new(lambda)))
                .with_max_frames(32)
                .with_step_budget(5_000)
                .with_memory_budget(256 * 1024);
            let _ = fiber.eval();
        }
    }

    #[test]
    fn fuzz_smoke_5_regex_and_grammar_never_panic_or_hang(
        flag_bits in 0u8..16u8,
        pat in "[a-z0-9()\\[\\]{}<>*+?|^$\\\\:=.,;&~' -]{0,48}",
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
