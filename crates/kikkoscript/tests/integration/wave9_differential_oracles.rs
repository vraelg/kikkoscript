//! Wave 9 Differential Fuzzing Oracles & Fuzz-Discovered Regression Suite.
//!
//! Exercises the offline CI mirrors of the 4 Wave 9 differential oracles:
//! 1. Formatter semantic equivalence (`eval(s) == eval(format(s))`)
//! 2. Separate-compilation (`ModuleCache`) vs whole-program
//!    (`compile_module_tree_checked` & inlined prelude) equivalence
//! 3. Wave 4 `.ii` inert data format round-trip, canonicalization, budget caps,
//!    and Rust <-> `std.ii` differential parity
//! 4. Untrusted `.kkb` v2 bytecode fuzzing (raw + SHA-256-re-signed mutated
//!    payloads + forged reserved `EffectId` rejection)
//!
//! Plus deterministic regressions for every compiler, hoister, unifier, and
//! formatter defect uncovered during the 10^8-execution Wave 9 fuzzing soak.

use kikkoscript::{
    common::{
        bytecode::{
            decode_host_bytecode, decode_host_bytecode_untrusted, encode_host_bytecode,
            BYTECODE_MAGIC, BYTECODE_VERSION,
        },
        effect::builtin_std_effect_id,
        sha256::Sha256,
        Rat,
    },
    compile_module_tree_checked, compile_module_with_prelude_cache,
    compile_module_with_prelude_checked, compile_source, compile_with_prelude_checked,
    format_source,
    host::Host,
    ii::{self, IIValue, ParseOptions},
    parse_syntax, typecheck_with_prelude, Closure, Data, Fiber, HostBytecode, Module, ModuleCache,
    Source,
};
use proptest::prelude::*;

fn data_semantically_equivalent(lhs: &Data, rhs: &Data) -> bool {
    let mut stack = vec![(lhs, rhs)];
    let mut visited = 0usize;
    while let Some((a, b)) = stack.pop() {
        visited += 1;
        if visited > 100_000 {
            return true;
        }
        match (a, b) {
            (Data::Closure(c1), Data::Closure(c2)) => {
                if c1.lambda.arity != c2.lambda.arity {
                    return false;
                }
            }
            (Data::PartialBuiltin(p1), Data::PartialBuiltin(p2)) => {
                if p1.builtin() != p2.builtin() || p1.args().len() != p2.args().len() {
                    return false;
                }
                for (x, y) in p1.args().iter().zip(p2.args().iter()) {
                    stack.push((x, y));
                }
            }
            (Data::Effect(e1), Data::Effect(e2)) => {
                if e1.0.raw() < 100 || e2.0.raw() < 100 {
                    if e1.0 != e2.0 || e1.1 != e2.1 {
                        return false;
                    }
                } else if e1.1 != e2.1 {
                    return false;
                }
            }
            (Data::HostFn(_), Data::HostFn(_)) | (Data::UserData(_), Data::UserData(_)) => {}
            (Data::Label(l1), Data::Label(l2)) => {
                if l1.0 != l2.0 {
                    return false;
                }
                stack.push((&l1.1, &l2.1));
            }
            (Data::Tuple(xs), Data::Tuple(ys)) => {
                if xs.len() != ys.len() {
                    return false;
                }
                for (x, y) in xs.iter().zip(ys.iter()) {
                    stack.push((x, y));
                }
            }
            (Data::List(xs), Data::List(ys)) => {
                if xs.len() != ys.len() {
                    return false;
                }
                for (x, y) in xs.iter().zip(ys.iter()) {
                    stack.push((x, y));
                }
            }
            (Data::Record(r1), Data::Record(r2)) => {
                if r1.len() != r2.len() {
                    return false;
                }
                for ((k1, v1), (k2, v2)) in r1.iter().zip(r2.iter()) {
                    if k1 != k2 {
                        return false;
                    }
                    stack.push((v1, v2));
                }
            }
            (Data::Map(m1), Data::Map(m2)) => {
                if m1.len() != m2.len() {
                    return false;
                }
                for ((k1, v1), (k2, v2)) in m1.iter().zip(m2.iter()) {
                    stack.push((k1, k2));
                    stack.push((v1, v2));
                }
            }
            (Data::Set(s1), Data::Set(s2)) => {
                if s1.len() != s2.len() {
                    return false;
                }
                for (x, y) in s1.iter().zip(s2.iter()) {
                    stack.push((x, y));
                }
            }
            _ => {
                if a != b {
                    return false;
                }
            }
        }
    }
    true
}

fn eval_sandbox(src: &str) -> Result<Data, String> {
    let mut host = Host::sandbox(150_000).with_memory_budget(4 * 1024 * 1024);
    host.eval_str(src).map_err(|e| e.to_string())
}

// =============================================================================
// Oracle 1: Formatter Semantic Equivalence (`eval(s) == eval(format(s))`)
// =============================================================================

fn valid_kk_program_strategy() -> impl Strategy<Value = String> {
    let int_val = -50i64..50i64;
    let bool_val = any::<bool>();
    let str_val = prop_oneof![
        Just("alpha".to_string()),
        Just("beta-2".to_string()),
        Just("kikko".to_string()),
        Just("".to_string()),
    ];
    let indent_prefix = prop_oneof![Just(""), Just("  "), Just("\t"), Just("    ")];
    let trailing_comment = prop_oneof![Just(""), Just(" ; note"), Just("\t; trailing")];

    (int_val.clone(), int_val, bool_val, str_val, indent_prefix, trailing_comment).prop_flat_map(
        move |(a, b, flag, s, ind, cmt)| {
            let b_nonzero = if b == 0 { 1 } else { b };
            prop_oneof![
                // Wave 1: booleans, strict ops, heredocs, custom `${= ... =}`, `#:ns{}`, `#_`
                Just(format!(
                    "{ind}x = {a}{cmt}\n{ind}y = {b_nonzero}\n{ind}flag = {flag}\n\
                     {ind}doc = \"\"\"\n  v=${{= to-string (x + y) =}}\n  \"\"\"\n\
                     {ind}m = #:db{{ :a x, :_/b #_ 999 y }}\n\
                     {ind}s = \"p\" ~ \"{s}\"\n\
                     {ind}(flag, -x, x + y - 1, doc, m, s, [1,2]++[3])\n"
                )),
                // Wave 2: effects, conditions, defer
                Just(format!(
                    "{ind}effect Ask{cmt}\n\
                     {ind}mut acc = []\n\
                     {ind}res = handle do\n\
                     {ind}  defer (acc := acc ++ [1])\n\
                     {ind}  v = Ask ()\n\
                     {ind}  if v < 0 then raise (:err/neg, v) else v + {a}\n\
                     {ind}end with k do\n\
                     {ind}  | Ask () -> k.resume ({b})\n\
                     {ind}  | raise (:err/neg, n) -> k.resume (0 - n)\n\
                     {ind}end\n\
                     {ind}(res, acc)\n"
                )),
                // Wave 3 & 6: `trait Arith`, `std.stream`, `std.spec`, `when-pipe`, `|?>`
                Just(format!(
                    "{ind}use std.spec.{{ is-valid, pred }}{cmt}\n\
                     {ind}use std.stream.{{ collect, to-sum, to-product }}\n\
                     {ind}xs = [{a}, {b_nonzero}, 2]\n\
                     {ind}w = when-pipe ({a}) do\n\
                     {ind}  | {flag} -> (n -> n + 3)\n\
                     {ind}  | not {flag} -> (n -> n - 3)\n\
                     {ind}end\n\
                     {ind}opt = Some ({a}) |?> (n -> Some (n * 2))\n\
                     {ind}sp = pred :test/range \"in range\" (n -> n >= -100 and n <= 100)\n\
                     {ind}(sum xs, product xs, inc ({a}), dec ({b}), collect to-sum (s -> s) xs, collect to-product (s -> s) xs, is-valid sp ({a}), w, opt)\n"
                )),
                // Wave 4 & 6: `std.ii` + Raku S05 `&`/`&&`/`~` grammar
                Just(format!(
                    "{ind}use std.ii.{{ parse, stringify }}{cmt}\n\
                     {ind}grammar Pair do\n\
                     {ind}  ; semicolon comment inside grammar\n\
                     {ind}  rule top {{ '(' ~ ')' [ <ident> & <[a..z]>+ ] }}\n\
                     {ind}  token ident {{ <[a..z0..9]>+ }}\n\
                     {ind}end\n\
                     {ind}p = match parse \"#:cfg{{ :n {a}, :ok {flag} }}\" do\n\
                     {ind}  | Ok v -> stringify v\n\
                     {ind}  | Err e -> e\n\
                     {ind}end\n\
                     {ind}(p, is-ok (grammar-parse-result Pair \"top\" \"(hello)\"), is-ok (grammar-parse-result Pair \"top\" \"(123)\"))\n"
                )),
                // Wave 8: deferred `~~` (`Accepts`), Castagna unions, multi-clause eqns
                Just(format!(
                    "{ind}use std.pred.{{ Accepts }}{cmt}\n\
                     {ind}match-all = xs pats -> zip-with (u v -> u ~~ v) xs pats\n\
                     {ind}classify :: (Int | String | Bool) -> Int\n\
                     {ind}classify = v -> match v do\n\
                     {ind}  | true -> 1\n\
                     {ind}  | false -> 0\n\
                     {ind}  | n if is-int n -> n + {a}\n\
                     {ind}  | t -> str-len t\n\
                     {ind}end\n\
                     {ind}step 0 = 1\n\
                     {ind}step n = n + 1\n\
                     {ind}(match-all [\"{s}\", \"abc12\"] [/^<[a..z]>*$/, /<alpha>+<digit>+/], match-all [{a}, {b}] [#{{{a}}}, #{{{b}}}], classify {flag}, classify ({a}), classify \"{s}\", step 0, step 4)\n"
                )),
            ]
        },
    )
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn oracle_1_formatter_preserves_evaluation_semantics(src in valid_kk_program_strategy()) {
        let orig_val = eval_sandbox(&src).expect("generated program must evaluate cleanly");
        let fmt1 = format_source(&src).expect("valid program must format cleanly");
        let fmt2 = format_source(&fmt1).expect("formatted program must format again");
        prop_assert_eq!(&fmt1, &fmt2, "formatter must be strictly idempotent");
        let fmt_val = eval_sandbox(&fmt1).expect("formatted program must evaluate cleanly");
        prop_assert!(
            data_semantically_equivalent(&orig_val, &fmt_val),
            "eval(s) != eval(format(s))\norig={:?}\nfmt={:?}\n--- s ---\n{}\n--- fmt ---\n{}",
            orig_val,
            fmt_val,
            src,
            fmt1
        );
    }
}

// =============================================================================
// Oracle 2: Separate Compilation (`ModuleCache`) vs Whole-Program Equivalence
// =============================================================================

#[test]
fn oracle_2_separate_compilation_matches_whole_program_across_dag_matrix() {
    struct ModCase {
        name: &'static str,
        children: Vec<(&'static str, &'static str)>,
        main: &'static str,
        no_prelude_capable: bool,
        expect_ok: bool,
    }

    let cases = vec![
        ModCase {
            name: "diamond_values_and_functions",
            children: vec![
                ("a", "@pub { base, bump }\nbase = 10\nbump = x -> x + base\n"),
                ("b", "@pub { left }\nuse a.{ bump }\nleft = bump 5\n"),
                ("c", "@pub { right }\nuse a.{ base, bump }\nright = bump (base * 2)\n"),
            ],
            main: "use b.{ left }\nuse c.{ right }\n(left, right, left + right)\n",
            no_prelude_capable: true,
            expect_ok: true,
        },
        ModCase {
            name: "records_traits_and_aliases",
            children: vec![
                (
                    "a",
                    "@pub { Metric, score, Boxed as Wrap }\n\
                     record Boxed = { n :: Int }\n\
                     trait Metric a = do\n\
                         score :: a -> Int\n\
                     end\n\
                     impl Metric Boxed = do\n\
                         score = b -> b.n * 3\n\
                     end\n",
                ),
                (
                    "b",
                    "@pub { eval-wrap }\n\
                     use a.{ score, Wrap }\n\
                     eval-wrap = k -> score (Wrap { n = k })\n",
                ),
            ],
            main: "use b.{ eval-wrap }\nuse a.{ score, Wrap }\n(eval-wrap 7, score (Wrap { n = 9 }))\n",
            no_prelude_capable: true,
            expect_ok: true,
        },
        ModCase {
            name: "unimported_pub_record_rejected_by_both_compilers",
            children: vec![(
                "a",
                "@pub { Tag, tag-of, Item }\n\
                 record Item = { n :: Int }\n\
                 trait Tag a = do\n\
                     tag-of :: a -> Int\n\
                 end\n\
                 impl Tag Item = do\n\
                     tag-of = i -> i.n + 1\n\
                 end\n",
            )],
            main: "use a.{ tag-of }\ntag-of (Item { n = 41 })\n",
            no_prelude_capable: true,
            expect_ok: false,
        },
        ModCase {
            name: "effects_and_nested_mod",
            children: vec![(
                "a",
                "@pub { sub }\n\
                 sub = mod do\n\
                     @pub { Ask, run-ask }\n\
                     effect Ask\n\
                     run-ask = x -> x + Ask ()\n\
                 end\n",
            )],
            main: "use a.{ sub }\nuse sub.{ Ask, run-ask }\nhandle (run-ask 12) with k do\n    | Ask () -> k.resume 30\nend\n",
            no_prelude_capable: true,
            expect_ok: true,
        },
        ModCase {
            name: "prelude_arith_ii_smartmatch_separate_and_inlined",
            children: vec![
                (
                    "a",
                    "@pub { total, check-all, parse-cfg }\n\
                     use std.ii.{ parse, stringify }\n\
                     use std.pred.{ Accepts }\n\
                     total = xs -> sum xs\n\
                     check-all = xs pats -> zip-with (x p -> x ~~ p) xs pats\n\
                     parse-cfg = s -> match parse s do | Ok v -> stringify v | Err e -> e end\n",
                ),
            ],
            main: "use a.{ total, check-all, parse-cfg }\nuse std.pred.{ Accepts }\n\
                   (total [1, 2, 3, 4], check-all [\"ab\", \"99\"] [/<alpha>+/, /<digit>+/], parse-cfg \"#:db{ :p 5432 }\")\n",
            no_prelude_capable: false,
            expect_ok: true,
        },
    ];

    let mut cache_no_prelude = ModuleCache::new();
    let mut cache_prelude = ModuleCache::new();

    for case in cases {
        let children: Vec<Module> = case
            .children
            .iter()
            .map(|(name, src)| {
                Module::from_parts(Source::named(src, &format!("{}.kk", name)), Vec::new())
                    .with_name(*name)
            })
            .collect();
        let module = Module::from_parts(Source::named(case.main, "main.kk"), children);

        if case.no_prelude_capable {
            let whole = compile_module_tree_checked(&module);
            let host = Host::sandbox(100_000)
                .with_prelude(false)
                .with_memory_budget(4 * 1024 * 1024);
            let sep_cold = host.compile_module_bytecode_with_cache(&module, &mut cache_no_prelude);
            let sep_warm = host.compile_module_bytecode_with_cache(&module, &mut cache_no_prelude);

            assert_eq!(
                whole.is_ok(),
                case.expect_ok,
                "whole-program status mismatch for {}",
                case.name
            );
            assert_eq!(
                sep_cold.is_ok(),
                case.expect_ok,
                "separate (cold) status mismatch for {}",
                case.name
            );
            assert_eq!(
                sep_warm.is_ok(),
                case.expect_ok,
                "separate (warm) status mismatch for {}",
                case.name
            );

            if let (Ok((whole_lam, _)), Ok(bc_cold), Ok(bc_warm)) = (whole, sep_cold, sep_warm) {
                let v_whole = Fiber::init(Closure::wrap(whole_lam))
                    .with_step_budget(100_000)
                    .eval()
                    .expect("whole eval");
                let mut h1 = Host::sandbox(100_000).with_prelude(false);
                let v_cold = h1.run_bytecode(bc_cold).expect("cold separate eval");
                let mut h2 = Host::sandbox(100_000).with_prelude(false);
                let v_warm = h2.run_bytecode(bc_warm).expect("warm separate eval");
                assert!(
                    data_semantically_equivalent(&v_whole, &v_cold),
                    "whole vs cold mismatch in {}: {:?} vs {:?}",
                    case.name,
                    v_whole,
                    v_cold
                );
                assert!(
                    data_semantically_equivalent(&v_cold, &v_warm),
                    "cold vs warm mismatch in {}: {:?} vs {:?}",
                    case.name,
                    v_cold,
                    v_warm
                );
            }
        }

        // Prelude mode: uncached vs cold cache vs warm cache + inlined single-file monolithic parity.
        let uncached = compile_module_with_prelude_checked(&module);
        let cold = compile_module_with_prelude_cache(&module, &mut cache_prelude);
        let warm = compile_module_with_prelude_cache(&module, &mut cache_prelude);
        assert_eq!(uncached.is_ok(), case.expect_ok, "prelude uncached for {}", case.name);
        assert_eq!(cold.is_ok(), case.expect_ok, "prelude cold for {}", case.name);
        assert_eq!(warm.is_ok(), case.expect_ok, "prelude warm for {}", case.name);

        if let (Ok((cl_u, ty_u)), Ok((cl_c, ty_c)), Ok((cl_w, ty_w))) = (uncached, cold, warm) {
            assert_eq!(format!("{}", ty_u), format!("{}", ty_c));
            assert_eq!(format!("{}", ty_c), format!("{}", ty_w));
            let vu = Fiber::init(cl_u).with_step_budget(150_000).eval().unwrap();
            let vc = Fiber::init(cl_c).with_step_budget(150_000).eval().unwrap();
            let vw = Fiber::init(cl_w).with_step_budget(150_000).eval().unwrap();
            assert!(data_semantically_equivalent(&vu, &vc));
            assert!(data_semantically_equivalent(&vc, &vw));

            // Compare against inlined single-file monolithic compilation (`mod do ... end`).
            let mut inlined = String::new();
            for (cname, csrc) in &case.children {
                inlined.push_str(&format!("{} = mod do\n", cname));
                for line in csrc.lines() {
                    inlined.push_str("    ");
                    inlined.push_str(line);
                    inlined.push('\n');
                }
                inlined.push_str("end\n");
            }
            inlined.push_str(case.main);
            let (cl_mono, ty_mono) =
                compile_with_prelude_checked(Source::source(&inlined)).expect("inlined mono compile");
            assert_eq!(format!("{}", ty_mono), format!("{}", ty_u));
            let v_mono = Fiber::init(cl_mono).with_step_budget(150_000).eval().unwrap();
            assert!(
                data_semantically_equivalent(&v_mono, &vu),
                "inlined mono vs separate mismatch in {}: {:?} vs {:?}",
                case.name,
                v_mono,
                vu
            );
        }
    }
}

// =============================================================================
// Oracle 3: Wave 4 `.ii` Inert Data Format Round-Trip & Canonicalization
// =============================================================================

fn ii_value_strategy() -> impl Strategy<Value = IIValue> {
    let leaf = prop_oneof![
        Just(IIValue::Unit),
        any::<bool>().prop_map(IIValue::Bool),
        prop_oneof![
            Just(0i64),
            Just(i64::MIN),
            Just(i64::MAX),
            -10_000i64..10_000i64,
        ]
        .prop_map(IIValue::Int),
        prop_oneof![
            Just(Rat::new(1, 3).unwrap()),
            Just(Rat::new(-7, 4).unwrap()),
            Just(Rat::new(1, 10).unwrap()),
            Just(Rat::new(0, 1).unwrap()),
        ]
        .prop_map(IIValue::Rat),
        prop_oneof![
            Just(0.0f64),
            Just(-0.0f64),
            Just(1.5e-3f64),
            Just(f64::NAN),
            Just(f64::INFINITY),
            Just(f64::NEG_INFINITY),
        ]
        .prop_map(IIValue::Float),
        prop_oneof![
            Just("".to_string()),
            Just("plain".to_string()),
            Just("no ${interp} here".to_string()),
            Just("line1\n\t\"quoted\"\\end".to_string()),
        ]
        .prop_map(IIValue::Str),
        prop_oneof![
            Just("host".to_string()),
            Just("db/port".to_string()),
            Just("net.tls/verify".to_string()),
        ]
        .prop_map(IIValue::Keyword),
        Just(IIValue::None),
        Just(IIValue::Tag(
            "inst".to_string(),
            Box::new(IIValue::Str("2026-12-18T06:00:00Z".to_string())),
        )),
        Just(IIValue::Tag(
            "uuid".to_string(),
            Box::new(IIValue::Str(
                "550e8400-e29b-41d4-a716-446655440000".to_string(),
            )),
        )),
    ];

    leaf.prop_recursive(3, 24, 4, |inner| {
        prop_oneof![
            prop::collection::vec(inner.clone(), 0..4).prop_map(IIValue::List),
            prop::collection::btree_map(inner.clone(), inner.clone(), 0..4).prop_map(IIValue::Map),
            prop::collection::btree_set(inner.clone(), 0..4).prop_map(IIValue::Set),
            inner.clone().prop_map(|v| IIValue::Some(Box::new(v))),
            (
                prop_oneof![Just("Cfg".to_string()), Just("Host-Rule".to_string())],
                prop::collection::btree_map(
                    prop_oneof![Just("a".to_string()), Just("port".to_string()), Just("ok".to_string())],
                    inner.clone(),
                    0..3,
                ),
            )
                .prop_map(|(name, fields)| IIValue::Record { name, fields }),
            (
                prop_oneof![Just("custom/v1".to_string()), Just("app/tag".to_string())],
                inner,
            )
                .prop_map(|(t, v)| IIValue::Tag(t, Box::new(v))),
        ]
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]

    #[test]
    fn oracle_3_ii_generated_trees_roundtrip_canonical_format_and_data(val in ii_value_strategy()) {
        let compact = ii::stringify(&val);
        let pretty = ii::stringify_pretty(&val);
        let reparsed_compact = ii::parse(&compact).expect("stringify output must parse");
        let reparsed_pretty = ii::parse(&pretty).expect("stringify_pretty output must parse");
        prop_assert_eq!(&reparsed_compact, &val);
        prop_assert_eq!(&reparsed_pretty, &val);
        prop_assert_eq!(ii::stringify(&reparsed_compact), compact);

        let fmt_pretty = ii::format(&pretty).expect("pretty ii must format");
        let fmt_again = ii::format(&fmt_pretty).expect("formatted ii must reformat");
        prop_assert_eq!(&fmt_pretty, &fmt_again);
        prop_assert_eq!(ii::parse(&fmt_pretty).expect("formatted ii must parse"), val.clone());

        let rt_data = val.to_ii_data();
        let back = IIValue::from_ii_data(&rt_data).expect("IIValue <-> Data must round-trip");
        prop_assert_eq!(back, val);
    }

    #[test]
    fn oracle_3_ii_arbitrary_text_never_panics_and_parse_format_agree(s in "\\PC{0,160}") {
        let tight = ParseOptions {
            max_depth: 12,
            max_bytes: 32 * 1024,
            max_steps: 20_000,
            tags: None,
        };
        let _ = ii::parse_with_options(&s, &tight);

        match ii::parse(&s) {
            Ok(v) => {
                let f1 = ii::format(&s).expect("valid ii must format");
                let f2 = ii::format(&f1).expect("formatted ii must reformat");
                prop_assert_eq!(&f1, &f2);
                prop_assert_eq!(ii::parse(&f1).unwrap(), v);
            }
            Err(_) => {
                prop_assert!(ii::format(&s).is_err());
            }
        }
    }
}

#[test]
fn oracle_3_ii_rust_and_std_ii_vm_differential_parity() {
    let samples = [
        "#:db{ :host \"localhost\", :port 5432, :_/tags #{:a, :b}, :_/ratio #rat \"1/3\" }",
        "Rule { action = :allow, opt = Some 42, empty = None, ts = #inst \"2026-12-18T06:00:00Z\" }",
        "[(), true, false, -99, 0.25, 1.5e-2, 'raw ${x}', #_ :discarded \"ok\"]",
    ];
    for sample in samples {
        let rust_val = ii::parse(sample).expect("rust parse");
        let rust_compact = ii::stringify(&rust_val);
        let rust_fmt = ii::format(sample).expect("rust format");

        let escaped = kikkoscript::format_kk_string_literal(sample);
        let kk_prog = format!(
            "use std.ii.{{ parse, stringify, format }}\n\
             src = {}\n\
             match parse src do\n\
                 | Ok v -> (stringify v, match format src do | Ok f -> f | Err e -> e end)\n\
                 | Err e -> (e, e)\n\
             end\n",
            escaped
        );
        let vm_out = eval_sandbox(&kk_prog).expect("std.ii eval");
        assert_eq!(
            vm_out,
            Data::tuple(vec![Data::string(rust_compact), Data::string(rust_fmt)])
        );
    }
}

// =============================================================================
// Oracle 4b: Untrusted `.kkb` v2 Bytecode (Raw + SHA-256-Re-Signed)
// =============================================================================

fn wrap_signed_kkb_v2(payload: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(16 + payload.len() + 32);
    out.extend_from_slice(&BYTECODE_MAGIC);
    out.extend_from_slice(&BYTECODE_VERSION.to_be_bytes());
    out.extend_from_slice(&0u32.to_be_bytes());
    out.extend_from_slice(&(payload.len() as u32).to_be_bytes());
    out.extend_from_slice(payload);
    let digest = Sha256::digest_bytes(&out);
    out.extend_from_slice(&digest);
    out
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn oracle_4b_untrusted_kkb_v2_raw_and_resigned_never_panic_or_forge_effects(
        payload in prop::collection::vec(any::<u8>(), 0..512),
    ) {
        // 1. Raw arbitrary bytes.
        let _ = decode_host_bytecode(&payload);
        let _ = decode_host_bytecode_untrusted(&payload);
        let _ = HostBytecode::from_bytes(&payload);

        // 2. SHA-256-re-signed container punching past integrity check into decoder + verifier.
        let signed = wrap_signed_kkb_v2(&payload);
        if let Ok((lam, globals)) = decode_host_bytecode_untrusted(&signed) {
            prop_assert!(!lam.contains_builtin_std_effect());
            prop_assert!(lam.verify_detailed().is_ok());
            let reencoded = encode_host_bytecode(&lam, &globals).unwrap();
            let (redec, reglob) = decode_host_bytecode(&reencoded).unwrap();
            prop_assert_eq!(&reglob, &globals);
            prop_assert!(redec.verify_detailed().is_ok());
            if globals.is_empty() {
                let _ = Fiber::init(Closure::wrap(lam))
                    .with_max_frames(64)
                    .with_step_budget(5_000)
                    .with_memory_budget(256 * 1024)
                    .eval();
            }
        }
        if let Ok((lam, globals)) = decode_host_bytecode(&signed) {
            prop_assert!(lam.verify_detailed().is_ok());
            if globals.is_empty() {
                let _ = Fiber::init(Closure::wrap(lam))
                    .with_max_frames(64)
                    .with_step_budget(5_000)
                    .with_memory_budget(256 * 1024)
                    .eval();
            }
        }
    }
}

#[test]
fn oracle_4b_kkb_v2_resigned_mutations_of_real_compiled_bytecode_and_forged_effects() {
    // Compile a rich Wave 1-8 script into real `.kkb` v2 bytes, then systematically
    // flip/truncate/corrupt payload bytes and re-sign with valid SHA-256.
    let src = r#"
record Pt = { x :: Int, y :: Int }
impl To-String Pt = do
    to-string = p -> (to-string p.x) ~ "," ~ (to-string p.y)
end
p = Pt { x = 3, y = 4 }
(to-string p, sum [1, 2, 3], "abc" ~~ /<alpha>+/)
"#;
    let host = Host::sandbox(100_000);
    let bc = host.compile_bytecode(Source::source(src)).expect("compile bc");
    let raw = bc.to_bytes().expect("encode kkb");
    assert!(raw.len() > 48);
    let inner_payload = &raw[16..raw.len() - 32];

    // Bit-flip evenly spaced offsets across the real payload (plus head/tail bytes),
    // re-sign with SHA-256, and verify panic/OOM/verifier safety.
    let stride = (inner_payload.len() / 48).max(1);
    let mut offsets: Vec<usize> = (0..inner_payload.len()).step_by(stride).collect();
    for boundary in [0usize, 1, 4, 8, 12, inner_payload.len().saturating_sub(1)] {
        if boundary < inner_payload.len() && !offsets.contains(&boundary) {
            offsets.push(boundary);
        }
    }
    for offset in offsets {
        let mut mutated = inner_payload.to_vec();
        mutated[offset] ^= 0xff;
        let signed = wrap_signed_kkb_v2(&mutated);
        if let Ok((lam, globals)) = decode_host_bytecode_untrusted(&signed) {
            assert!(!lam.contains_builtin_std_effect());
            assert!(lam.verify_detailed().is_ok());
            if globals.is_empty() {
                let _ = Fiber::init(Closure::wrap(lam))
                    .with_max_frames(64)
                    .with_step_budget(5_000)
                    .with_memory_budget(256 * 1024)
                    .eval();
            }
        }
    }

    // Explicitly verify forged reserved `std.*` EffectId payload is rejected by untrusted decoder.
    let exec_id = builtin_std_effect_id("Exec").expect("Exec built-in effect id");
    let mut forged = Vec::new();
    forged.extend_from_slice(&0u32.to_be_bytes()); // 0 globals
    forged.extend_from_slice(&0u32.to_be_bytes()); // 0 sources
    forged.extend_from_slice(&0u32.to_be_bytes()); // decls = 0
    forged.extend_from_slice(&0u32.to_be_bytes()); // arity = 0
    forged.extend_from_slice(&3u32.to_be_bytes()); // code_len = 3
    forged.extend_from_slice(&[0u8, 0, 0]); // Con 0
    forged.extend_from_slice(&0u32.to_be_bytes()); // 0 captures
    forged.extend_from_slice(&0u32.to_be_bytes()); // 0 spans
    forged.extend_from_slice(&1u32.to_be_bytes()); // 1 constant
    forged.push(13u8); // TAG_EFFECT
    forged.extend_from_slice(&exec_id.raw().to_be_bytes());
    forged.extend_from_slice(&4u32.to_be_bytes());
    forged.extend_from_slice(b"Exec");
    let signed_forged = wrap_signed_kkb_v2(&forged);
    assert!(
        decode_host_bytecode_untrusted(&signed_forged).is_err(),
        "untrusted .kkb decoder must reject forged reserved built-in std.* EffectId"
    );
}

// =============================================================================
// Regressions for all bugs caught during the 10^8-execution Wave 9 soak
// =============================================================================

#[test]
fn wave9_fuzz_regressions_formatter_heredoc_cr_and_operator_adjacency() {
    // 1. Bare CR between tokens must not split a single line into a broken newline.
    let cr_src = "tags = #{:prod, :staging}\ncfg = #:db{ :host \"localhost\", :p\rrt 5432, :_/env :prod }\n";
    let cr_fmt = format_source(cr_src).expect("format bare CR");
    assert_eq!(format_source(&cr_fmt).unwrap(), cr_fmt);
    assert!(parse_syntax(Source::source(&cr_fmt)).is_ok());

    // 2. Non-canonical multi-quote heredoc with non-whitespace on closing line
    //    must preserve exact runtime string value after formatting.
    let noncanon = "raw = '''\n  line 1\n    line 2\n\" '''\nraw\n";
    let orig_val = eval_sandbox(noncanon).expect("eval orig heredoc");
    let fmt_heredoc = format_source(noncanon).expect("format noncanon heredoc");
    assert_eq!(format_source(&fmt_heredoc).unwrap(), fmt_heredoc);
    let fmt_val = eval_sandbox(&fmt_heredoc).expect("eval formatted heredoc");
    assert_eq!(orig_val, fmt_val);

    // 3. `.` before `/regex/`, `.` before `(`, unary `-` before `#{`, `.` before `#_`,
    //    and attached multi-char `/` operators (`std/<...`) remain idempotent and valid.
    let edge_cases = [
        "r1 = [/<alpha>+<digit>+/. /bar/]\n",
        "fib fib .(n - 2)\n",
        "xs = [#{1, 3},-#{1, 3}]\n",
        "usastd.#_ii std.ii\n",
        "use std/<alpha>+<digit>+/.pred.{ Accepts }\nmatch-all =\n",
    ];
    for case in edge_cases {
        let orig_parses = parse_syntax(Source::source(case)).is_ok();
        let f1 = format_source(case).expect("format edge case");
        let f2 = format_source(&f1).expect("reformat edge case");
        assert_eq!(f1, f2, "idempotency failed for {:?}", case);
        if orig_parses {
            assert!(
                parse_syntax(Source::source(&f1)).is_ok(),
                "format broke syntax for {:?} -> {:?}",
                case,
                f1
            );
        }
    }
}

#[test]
fn wave9_fuzz_regressions_nested_decl_scoping_and_hoister_sibling_capture() {
    // 1. `impl` inside a lambda must NOT escape to outer scope or crash Compiler::compile.
    let escaping_impl = r#"
record Box = { label :: String, val :: Int }
-> impl To-String Box = do
    to-string = b -> b.label ~ ":" ~ (to-string b.val)
end
b = Box { label = "ok", val = 42 }
to-string b
"#;
    assert!(
        typecheck_with_prelude(Source::source(escaping_impl)).is_err(),
        "impl inside lambda must not escape to outer scope"
    );
    let mut h = Host::sandbox(50_000);
    assert!(h.eval_str(escaping_impl).is_err());

    // 2. `impl` inside an `if` branch must NOT leak to outer scope.
    let escaping_if_impl = r#"
record Box = { val :: Int }
_ = if false then do
    impl To-String Box = do
        to-string = b -> to-string b.val
    end
    ()
end else ()
to-string (Box { val = 7 })
"#;
    assert!(
        typecheck_with_prelude(Source::source(escaping_if_impl)).is_err(),
        "impl inside if-branch must not escape after if"
    );

    // 3. Cross-closure unresolved hoist stealing must return a clean Syntax error,
    //    never panic in `compile.rs:627`.
    let sibling_steal = "\
fib :: Int -> Infib 0 = 0
fib 1 = 1
fib n = fit
fib 0
fib 1 = 1
fib n = fit
= 0
fib 1 = 1
fib n = fib (n - 1) + fib (n - 2)
fib 8
";
    assert!(
        compile_source(Source::source(sibling_steal)).is_err(),
        "cross-closure unresolved hoist must produce a clean Syntax error"
    );

    // 4. Cross-arm unresolved hoist stealing must also fail cleanly.
    let cross_arm_steal = r#"
match 0 do
    | 0 -> (-> missing-var)
    | _ -> do
        missing-var = 42
        (-> missing-var)
    end
end
"#;
    assert!(
        compile_source(Source::source(cross_arm_steal)).is_err(),
        "sibling match arm must not steal an unresolved hoist from an earlier arm"
    );
}

#[test]
fn wave9_reaudit_r1_hoister_unifier_type_soundness_regressions() {
    // C1: `unresolved_hoists` must not bypass lexical shadowing of lambda
    // parameters, match bindings, or inner locals.
    let c1_param = "f = () -> x\ng = x -> x + 1\nx = 42\ng 10\n";
    let mut host = Host::sandbox(100_000);
    assert_eq!(host.eval_str(c1_param).unwrap(), Data::Integer(11));

    let c1_nested = "f = () -> x\ng = x -> () -> x\nx = 42\n(g 10) ()\n";
    assert_eq!(host.eval_str(c1_nested).unwrap(), Data::Integer(10));

    let c1_match = "f = () -> x\nres = match 10 do | x -> x + 1 end\nx = 42\nres\n";
    assert_eq!(host.eval_str(c1_match).unwrap(), Data::Integer(11));

    // H1: Eager use-before-assignment after closure capture or inside
    // immediately-evaluated scopes (`mod`, `handle`, `restart`, `defer`) must
    // fail statically at compile time.
    for (name, src) in [
        ("eager_after_closure", "f = () -> x\ny = x\nx = 42\ny\n"),
        ("eager_in_mod", "m = mod do\n    y = x\nend\nx = 42\nm.y\n"),
        ("eager_in_handle", "y = handle x with k do | raise _ -> 0 end\nx = 42\ny\n"),
        ("eager_in_restart", "y = restart x do | :retry _ -> 0 end\nx = 42\ny\n"),
        ("eager_in_defer", "defer x\nx = 42\n0\n"),
    ] {
        assert!(
            compile_source(Source::source(src)).is_err(),
            "H1 case `{}` must fail statically",
            name
        );
    }
    // Lazy lambda inside `mod` referencing later outer binding still works.
    let h1_lazy_in_mod = "m = mod do\n    @pub { f }\n    f = () -> x\nend\nx = 42\nm.f ()\n";
    assert_eq!(host.eval_str(h1_lazy_in_mod).unwrap(), Data::Integer(42));

    // C2: Nested `type` declarations must restore `canonical_type_defs` and use
    // distinct scope provenance so opaque types and sibling local ADTs cannot collide.
    let c2_opaque = r#"
opaque type Tok = Int
unbox = (t: Tok) -> (t :: Int) + 1
_ = if false then do
    type Tok = String
    0
end else 0
make = (s: String) -> (s :: Tok)
unbox (make "boom")
"#;
    assert!(
        typecheck_with_prelude(Source::source(c2_opaque)).is_err(),
        "C2 dead branch type decl must not corrupt outer canonical_type_defs"
    );

    let c2_sibling_adt = r#"
f = () -> do
    type Box = | Mk Int
    Mk 42
end
g = b -> do
    type Box = | Mk String
    match b do | Mk s -> str-len s end
end
g (f ())
"#;
    assert!(
        typecheck_with_prelude(Source::source(c2_sibling_adt)).is_err(),
        "C2 sibling local nominal ADTs must receive distinct scope provenance"
    );

    let c2_nested_do_adt = r#"
type Box = | Mk Int
x = Mk 42
do
    type Box = | Mk String
    match x do | Mk s -> str-len s end
end
"#;
    assert!(
        typecheck_with_prelude(Source::source(c2_nested_do_adt)).is_err(),
        "C2 nested do-block shadowing nominal ADT must not collide with outer Box"
    );

    // C3: Shadowed `not` must not bypass Castagna singleton typechecking.
    let c3_shadow_not = r#"
not = (b: Bool) -> "boom"
f :: (true -> false) & (false -> true) = x -> not x
if f true then 1 else 2
"#;
    assert!(
        typecheck_with_prelude(Source::source(c3_shadow_not)).is_err(),
        "C3 shadowed `not` must be rejected by intersection check"
    );

    // C4: Incompatible static trait dictionaries across Castagna intersection
    // arms must be rejected, while properly branched dispatch succeeds.
    let c4_conflict = r#"
f :: (Int -> String) & (Bool -> String) = x -> to-string x
f 42
"#;
    assert!(
        typecheck_with_prelude(Source::source(c4_conflict)).is_err(),
        "C4 conflicting static trait dispatch across intersection arms must fail"
    );
    let c4_branched = r#"
f :: (Int -> String) & (Bool -> String) = x ->
    match x do
        | n if is-int n -> to-string n
        | b if is-bool b -> to-string b
    end
(f 42, f true)
"#;
    assert_eq!(
        host.eval_str(c4_branched).unwrap(),
        Data::Tuple(vec![Data::String("42".into()), Data::String("true".into())].into())
    );

    // C5: Cross-module `__impl_<Trait>_<N>` dictionary field-name collision under
    // separate compilation must never bind the wrong runtime dictionary.
    let c5_a = "@pub { Show, show }\ntrait Show a do\n    show :: a -> String\nend\nimpl Show Int do\n    show = n -> \"int\"\nend\n";
    let c5_b_priv = "@pub { use-b }\nuse a.{ Show, show }\nimpl Show String do\n    show = s -> s\nend\nuse-b = s -> show s\n";
    let c5_main_priv = "use b.{ use-b }\nuse a.{ show }\n(show 42, use-b \"ok\")\n";
    let mod_c5_priv = Module::from_parts(
        Source::named(c5_main_priv, "main.kk"),
        vec![
            Module::from_parts(Source::named(c5_a, "a.kk"), Vec::new()).with_name("a"),
            Module::from_parts(
                Source::named(c5_b_priv, "b.kk"),
                vec![Module::from_parts(Source::named(c5_a, "a.kk"), Vec::new()).with_name("a")],
            )
            .with_name("b"),
        ],
    );
    let mut cache_c5 = ModuleCache::new();
    let bc_c5 = host
        .compile_module_bytecode_with_cache(&mod_c5_priv, &mut cache_c5)
        .expect("C5 private impl collision compiles cleanly");
    assert_eq!(
        host.run_bytecode(bc_c5).unwrap(),
        Data::Tuple(vec![Data::String("int".into()), Data::String("ok".into())].into())
    );

    // C5 re-export case: `b` defines `impl Show String` BEFORE `@pub use a.{ Show, show }`.
    let c5_b_reexp = "@pub { Show }\nuse a.{ Show }\nimpl Show String do\n    show = s -> s\nend\n@pub use a.{ show }\n";
    let c5_main_reexp = "use b.{ show }\n(show 42, show \"hi\")\n";
    let mod_c5_reexp = Module::from_parts(
        Source::named(c5_main_reexp, "main.kk"),
        vec![
            Module::from_parts(Source::named(c5_a, "a.kk"), Vec::new()).with_name("a"),
            Module::from_parts(
                Source::named(c5_b_reexp, "b.kk"),
                vec![Module::from_parts(Source::named(c5_a, "a.kk"), Vec::new()).with_name("a")],
            )
            .with_name("b"),
        ],
    );
    let mut cache_c5_r = ModuleCache::new();
    let bc_c5_r = host
        .compile_module_bytecode_with_cache(&mod_c5_reexp, &mut cache_c5_r)
        .expect("C5 disambiguated re-export compiles cleanly");
    assert_eq!(
        host.run_bytecode(bc_c5_r).unwrap(),
        Data::Tuple(vec![Data::String("int".into()), Data::String("hi".into())].into())
    );

    // C6: Forward-group level clamping must clamp compound patterns (`mut (c, _) = ...`).
    let c6_compound_mut = r#"
a = () -> b ()
mut (c, _) = (b (), 0)
b = () -> []
get-c = () -> c
f = () -> match get-c () do
    | [s, .._] -> str-len s
    | [] -> 0
end
c := [1]
f ()
"#;
    assert!(
        typecheck_with_prelude(Source::source(c6_compound_mut)).is_err(),
        "C6 compound mut pattern inside forward group must not generalize"
    );

    // S4: Match arm guards must not leak local `impl` or contract declarations.
    let s4_guard_impl = r#"
record Box = { val :: Int }
_ = match 1 do
    | 0 if (do
        impl To-String Box do
            to-string = b -> to-string b.val
        end
        true
    end) -> ()
    | _ -> ()
end
to-string (Box { val = 7 })
"#;
    assert!(
        typecheck_with_prelude(Source::source(s4_guard_impl)).is_err(),
        "S4 impl inside match guard must not escape arm"
    );

    // H2: Inner `mod` defining same-named contract must not hijack outer `Pos` or
    // leak an out-of-scope module symbol into `compile.rs`.
    let h2_contract_hijack = r#"
type Pos = Int where (x -> x > 0)
f = () -> do
    m = mod do
        type Pos = Int where (x -> x > 10)
    end
    m
end
x :: Pos = 5
x
"#;
    assert_eq!(host.eval_str(h2_contract_hijack).unwrap(), Data::Integer(5));

    // H3: Union-member backtracking must roll back speculative trait/impl/type decls.
    let h3_union_backtrack = r#"
p :: (String, Int) | (Int, Int) = (
    do
        trait Local a do
            m :: a -> Int
        end
        impl Local Int do
            m = n -> n + 1
        end
        m 41
    end,
    0
)
p
"#;
    assert_eq!(
        host.eval_str(h3_union_backtrack).unwrap(),
        Data::Tuple(vec![Data::Integer(42), Data::Integer(0)].into())
    );

    // H4: `@pub` module must not leak `use`-imported types or private effects in
    // monolithic compilation, and must preserve shadowed and renamed `@pub` traits.
    let h4_a = "@pub { Foo }\ntype Foo = | MkFoo Int\n";
    let h4_b = "@pub { mk }\nuse a.{ Foo }\neffect SecretEff\nmk = () -> MkFoo 7\n";
    let h4_main_leak = "use b.{ mk }\n_ = mk ()\nMkFoo 1\n";
    let mod_h4_leak = Module::from_parts(
        Source::named(h4_main_leak, "main.kk"),
        vec![
            Module::from_parts(Source::named(h4_a, "a.kk"), Vec::new()).with_name("a"),
            Module::from_parts(
                Source::named(h4_b, "b.kk"),
                vec![Module::from_parts(Source::named(h4_a, "a.kk"), Vec::new()).with_name("a")],
            )
            .with_name("b"),
        ],
    );
    assert!(
        compile_module_tree_checked(&mod_h4_leak).is_err(),
        "H4 monolithic compile must not leak `use`-imported Foo from b.kk into main.kk"
    );
    let mut h4_cache = ModuleCache::new();
    assert!(
        Host::sandbox(100_000)
            .with_prelude(false)
            .compile_module_bytecode_with_cache(&mod_h4_leak, &mut h4_cache)
            .is_err(),
        "H4 separate compile must also reject unimported Foo"
    );

    let h4_effect_leak = "m = mod do\n    @pub { x }\n    effect SecretEff\n    x = 1\nend\nf :: Int -> Int can SecretEff = n -> n\nf 1\n";
    assert!(
        typecheck_with_prelude(Source::source(h4_effect_leak)).is_err(),
        "H4 private module effect must not leak into outer can-annotation"
    );

    let h4_renamed_trait = r#"
m = mod do
    @pub { LocalShow as PubShow, local-show }
    trait LocalShow a do
        local-show :: a -> String
    end
    impl LocalShow Int do
        local-show = n -> to-string n
    end
end
use m.{ PubShow, local-show }
impl PubShow Bool do
    local-show = b -> if b then "yes" else "no"
end
(local-show 7, local-show true)
"#;
    assert_eq!(
        host.eval_str(h4_renamed_trait).unwrap(),
        Data::Tuple(vec![Data::String("7".into()), Data::String("yes".into())].into())
    );

    // Fuzz-discovered Bug #9 (`resolve_scheme_for_export`): separate compilation
    // must never promote unquantified module-shared free variables (monomorphic
    // `effect` handle parameters or `mut` bindings) into polymorphic `ty_vars`.
    let b9_eff_a = "@pub { Tick, bump }\neffect Tick\nbump = x -> x + Tick ()\n";
    let b9_eff_main = "use a.{ Tick, bump }\nhandle (bump 10) with k do\n    | Tick () -> k.resume 3.\nend\n";
    let mod_b9_eff = Module::from_parts(
        Source::named(b9_eff_main, "main.kk"),
        vec![Module::from_parts(Source::named(b9_eff_a, "a.kk"), Vec::new()).with_name("a")],
    );
    assert!(
        compile_module_tree_checked(&mod_b9_eff).is_err(),
        "whole-program compile must reject Int vs Decimal across shared Tick return var"
    );
    let mut cache_b9_eff = ModuleCache::new();
    assert!(
        Host::sandbox(100_000)
            .with_prelude(false)
            .compile_module_bytecode_with_cache(&mod_b9_eff, &mut cache_b9_eff)
            .is_err(),
        "separate compile must preserve monomorphic free vars on Tick and bump"
    );

    let b9_mut_a = "@pub { cell, put-int }\nmut cell = []\nput-int = () -> cell := [1]\n";
    let b9_mut_main = "use a.{ cell, put-int }\nput-int ()\nmatch cell do\n    | [s, .._] -> str-len s\n    | [] -> 0\nend\n";
    let mod_b9_mut = Module::from_parts(
        Source::named(b9_mut_main, "main.kk"),
        vec![Module::from_parts(Source::named(b9_mut_a, "a.kk"), Vec::new()).with_name("a")],
    );
    let mut cache_b9_mut = ModuleCache::new();
    assert!(
        Host::sandbox(100_000)
            .compile_module_bytecode_with_cache(&mod_b9_mut, &mut cache_b9_mut)
            .is_err(),
        "separate compile must enforce value restriction on exported `mut cell = []`"
    );
}

#[test]
fn wave9_reaudit_r1_regex_ii_and_formatter_regressions() {
    use kikkoscript::common::regex::{
        check_grammar_left_recursion_budgeted, parse_grammar, RegexFlags, RegexProgram,
    };
    use std::collections::BTreeMap;
    use std::sync::Arc;

    // S3: Left-recursive lookbehind grammar must be rejected statically, and
    // nested lookbehinds must hit `MaxDepthExceeded` instead of stack overflow.
    let mut g_lr = BTreeMap::new();
    g_lr.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile("<?after <top>>", RegexFlags::default()).unwrap()),
    );
    let mut lr_budget = 20_000usize;
    assert!(
        check_grammar_left_recursion_budgeted(&g_lr, &mut lr_budget).is_err(),
        "S3 left-recursive <?after <top>> must be caught statically"
    );
    let mut run_budget = 20_000usize;
    assert!(
        parse_grammar(&g_lr, "top", "", &mut run_budget, false).is_err(),
        "S3 executing left-recursive lookbehind must fail cleanly without stack overflow"
    );

    // M2: Lookbehind must inspect full input for `$`, `\b`, `\B`, `>>` anchors.
    let rx_wb = RegexProgram::compile(r"<?after \w\b> \w", RegexFlags::default()).unwrap();
    let mut b = 10_000;
    assert!(
        rx_wb.find_first("ab", &mut b).unwrap().is_none(),
        "M2 <?after \\w\\b> \\w must not match between 'a' and 'b'"
    );
    let rx_eos = RegexProgram::compile("<?after 'a' $> 'b'", RegexFlags::default()).unwrap();
    let mut b = 10_000;
    assert!(
        rx_eos.find_first("ab", &mut b).unwrap().is_none(),
        "M2 <?after 'a' $> 'b' must not match at non-EOF offset 1"
    );
    // Ratchet lookbehind must still not over-consume past `pos`.
    let rx_ratchet_lb = RegexProgram::compile(
        r"<?after \w+> 'b'",
        RegexFlags {
            ratchet: true,
            ..RegexFlags::default()
        },
    )
    .unwrap();
    let mut b = 10_000;
    assert!(
        rx_ratchet_lb.find_first("ab", &mut b).unwrap().is_some(),
        "M2 ratchet <?after \\w+> 'b' must match at offset 1"
    );

    // M3: `probe_declarative_prefix` on `Quant` must stop at `::` cut.
    let rx_m3 = RegexProgram::compile("['ab' :: 'x']+ | 'a'", RegexFlags::default()).unwrap();
    let mut b = 10_000;
    assert!(
        rx_m3.find_first("abz", &mut b).unwrap().is_none(),
        "M3 ['ab' :: 'x']+ must win LTM over 'a', commit at ::, and fail alternation"
    );

    // M4: `:ratchet` `%%` trailing separator must be consistent in sequences and alternations.
    let ratchet = RegexFlags {
        ratchet: true,
        ..RegexFlags::default()
    };
    let rx_m4_seq = RegexProgram::compile(r"\d+ %% ',' ','", ratchet).unwrap();
    let rx_m4_alt = RegexProgram::compile(r"[\d+ %% ',' | 'z'] ','", ratchet).unwrap();
    let mut b1 = 10_000;
    let mut b2 = 10_000;
    assert!(rx_m4_seq.find_first("1,2,", &mut b1).unwrap().is_none());
    assert!(rx_m4_alt.find_first("1,2,", &mut b2).unwrap().is_none());

    // L1: Nullable `<*>` proto dispatch must trigger static left-recursion check.
    let mut g_proto = BTreeMap::new();
    g_proto.insert(
        "opt".to_string(),
        Arc::new(RegexProgram::compile("<*>", RegexFlags::default()).unwrap()),
    );
    g_proto.insert(
        "opt:sym<empty>".to_string(),
        Arc::new(RegexProgram::compile("''", RegexFlags::default()).unwrap()),
    );
    g_proto.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile("<opt> <top> | 'x'", RegexFlags::default()).unwrap()),
    );
    let mut l1_budget = 20_000usize;
    assert!(
        check_grammar_left_recursion_budgeted(&g_proto, &mut l1_budget).is_err(),
        "L1 nullable proto dispatch must be detected as static left recursion"
    );

    // S5: `IIValue::from_ii_data` must reject shared-DAG amplification via memory budget.
    let mut dag = Data::Label(kikkoscript::common::LabelBox::new(
        "II-Int".to_string(),
        Data::Integer(1),
    ));
    for _ in 0..24 {
        let pair = Data::List(vec![dag.clone(), dag].into());
        dag = Data::Label(kikkoscript::common::LabelBox::new(
            "II-List".to_string(),
            pair,
        ));
    }
    let err = ii::IIValue::from_ii_data_bounded(&dag, ii::MAX_SAFE_II_DEPTH, 64 * 1024)
        .expect_err("S5 shared-DAG bomb must hit memory budget");
    assert!(matches!(err, ii::IIError::MemoryLimit(_)));

    // S9: `#:ns{...}` expansion must enforce step and byte budgets (and skip discarded maps).
    let big_ns = "a".repeat(8192);
    let mut ns_doc = format!("#:{}{{ ", big_ns);
    for i in 0..200 {
        ns_doc.push_str(&format!(":k{} {} ", i, i));
    }
    ns_doc.push('}');
    let opts = ii::ParseOptions {
        max_bytes: 64 * 1024,
        ..ii::ParseOptions::default()
    };
    assert!(
        matches!(
            ii::parse_with_options(&ns_doc, &opts),
            Err(ii::IIError::MemoryLimit(_))
        ),
        "S9 namespaced keyword expansion must hit max_bytes before allocating"
    );
    let discarded_ns = format!("#_{} 42", ns_doc);
    assert_eq!(
        ii::parse_with_options(&discarded_ns, &opts).expect("discarded #:ns map must not allocate"),
        ii::IIValue::Int(42)
    );

    // L2: `ii::try_stringify` / `ii::try_stringify_pretty` enforce keyword/tag/record validators.
    assert!(ii::try_stringify(&ii::IIValue::Keyword("bad space".into())).is_err());
    assert!(ii::try_stringify(&ii::IIValue::Tag(
        "rat".into(),
        Box::new(ii::IIValue::Str("1/2".into()))
    ))
    .is_err());
    assert!(ii::try_stringify(&ii::IIValue::Tag(
        "uuid".into(),
        Box::new(ii::IIValue::Str("not-a-uuid".into()))
    ))
    .is_err());
    assert!(ii::try_stringify(&ii::IIValue::Record {
        name: "lowercase".into(),
        fields: BTreeMap::new(),
    })
    .is_err());
    assert!(ii::try_stringify_pretty(&ii::IIValue::Keyword("ok/key".into())).is_ok());

    // S8 / H5: Multi-quote heredoc with `}` inside string literal in multiline `${...}`
    // must preserve exact runtime string value through `format_source`.
    let h5_src = "x = \"\"\"\n        a ${\"}\" ~ \"hello\n        world\"}\n        \"\"\"\nx\n";
    let mut h1 = Host::sandbox(100_000);
    let v1 = h1.eval_str(h5_src).expect("orig heredoc evals");
    let fmt = format_source(h5_src).expect("heredoc formats");
    assert_eq!(format_source(&fmt).unwrap(), fmt, "heredoc format idempotent");
    let mut h2 = Host::sandbox(100_000);
    let v2 = h2.eval_str(&fmt).expect("formatted heredoc evals");
    assert_eq!(v1, v2, "S8/H5 formatter must preserve string value inside multiline interp");

    // M1: Single-char `/` attached before `,`, `)`, `]` must stay valid and idempotent.
    for m1_src in ["[a/, 1]", "(a/)", "[a/, b/]"] {
        let f1 = format_source(m1_src).unwrap_or_else(|e| panic!("M1 failed on {}: {}", m1_src, e));
        let f2 = format_source(&f1).unwrap_or_else(|e| panic!("M1 second pass failed on {}: {}", m1_src, e));
        assert_eq!(f1, f2, "M1 idempotency on {}", m1_src);
    }
}

#[test]
fn wave9_reaudit_r2_critic_regressions() {
    use kikkoscript::common::regex::{RegexFlags, RegexProgram};

    let mut host = Host::sandbox(200_000);

    // R2-C1: Local trait constraints must not escape `pop_decl_scope` to bind an outer trait.
    let r2_c1 = r#"
trait Foo a do
    bar :: a -> String
end
impl Foo Int do
    bar = _ -> "hello"
end
f = x -> do
    trait Foo a do
        bar :: a -> Int
    end
    bar x + 1
end
f 42
"#;
    assert!(
        typecheck_with_prelude(Source::source(r2_c1)).is_err(),
        "R2-C1 escaping local trait constraint must be rejected"
    );

    // R2-C2: Forward-group level clamping must clamp `mut` bindings inside RHS / expression blocks.
    let r2_c2_rhs = r#"
a = () -> b ()
_ = do
    mut r = []
    1
end
b = () -> ()
put = x -> do
    r := [x]
    ()
end
get = () -> r
put "hello"
xs :: [Int] = get ()
xs
"#;
    assert!(
        typecheck_with_prelude(Source::source(r2_c2_rhs)).is_err(),
        "R2-C2 mut binding inside RHS block during forward group must not generalize"
    );
    let r2_c2_ascribe = r#"
a = () -> b ()
(do
    mut r = []
    1
end) :: Int
b = () -> ()
put = x -> do
    r := [x]
    ()
end
get = () -> r
put "hello"
xs :: [Int] = get ()
xs
"#;
    assert!(
        typecheck_with_prelude(Source::source(r2_c2_ascribe)).is_err(),
        "R2-C2 mut binding inside ascribed block during forward group must not generalize"
    );

    // R2-C3 (Part 1): Union-candidate rollback must wipe stale `fn_dict_params` so
    // a later monomorphic union candidate does not compile with an extra dict lambda.
    let r2_c3_union = r#"
trait Foo a do
    foo :: a -> Int
end
impl Foo Int do
    foo = n -> n
end
v :: ((String -> String) & (Int -> String), :bad) | (Int -> Int, :ok) = (
    x -> do
        g = y -> do
            _ = if is-int x then (y == x) else true
            foo y
        end
        g 42
    end,
    :ok
)
match v do
    | (f, :ok) -> (f 10) + 1
    | (_, :bad) -> 0
end
"#;
    assert_eq!(
        host.eval_str(r2_c3_union).expect("R2-C3 union rollback must evaluate cleanly"),
        Data::Integer(43)
    );

    // R2-C3 (Part 2): Local constrained helper inside a valid Castagna intersection lambda
    // must canonicalize its per-arm synthetic dict param symbols cleanly.
    let r2_c3_inter_helper = r#"
f :: (Int -> String) & (Bool -> String) = x -> do
    g = y -> to-string y
    match x do
        | n if is-int n -> g n
        | b if is-bool b -> g b
    end
end
(f 42, f true)
"#;
    assert_eq!(
        host.eval_str(r2_c3_inter_helper)
            .expect("R2-C3 local constrained helper inside intersection must succeed"),
        Data::Tuple(vec![Data::String("42".into()), Data::String("true".into())].into())
    );

    // R2-C4: Conflicting `Rat` vs `Float` decimal literal across intersection arms must fail.
    let r2_c4 = r#"
f :: (Int -> Rat) & (String -> Float) = _ -> 0.5
r :: Rat = f 1
r + 1.0
"#;
    assert!(
        typecheck_with_prelude(Source::source(r2_c4)).is_err(),
        "R2-C4 conflicting Rat vs Float decimal literal across intersection arms must be rejected"
    );

    // R2-C5 (Case 1A): Local `Pos` + `@pub use a.{ Pos as BigPos }` must enforce distinct predicates.
    let c5_a = "@pub { Pos }\ntype Pos = Int where (x -> x > 100)\n";
    let c5_b_1a = "@pub { Pos }\n@pub use a.{ Pos as BigPos }\ntype Pos = Int where (x -> x > 0)\n";
    let c5_main_1a = r#"
use b.{ Pos, BigPos }
ok-pos :: Pos = 5
ok-big :: BigPos = 200
bad-big = handle (do
    x :: BigPos = 5
    x
end) with k do
    | raise (:std/contract-failed, _) -> -1
end
(ok-pos, ok-big, bad-big)
"#;
    let mod_1a = Module::from_parts(
        Source::named(c5_main_1a, "main.kk"),
        vec![
            Module::from_parts(Source::named(c5_a, "a.kk"), Vec::new()).with_name("a"),
            Module::from_parts(
                Source::named(c5_b_1a, "b.kk"),
                vec![Module::from_parts(Source::named(c5_a, "a.kk"), Vec::new()).with_name("a")],
            )
            .with_name("b"),
        ],
    );
    let expected_1a = Data::Tuple(
        vec![Data::Integer(5), Data::Integer(200), Data::Integer(-1)].into(),
    );
    let (cl_1a_whole, _) = compile_module_with_prelude_checked(&mod_1a).expect("1A whole compile");
    assert_eq!(
        Fiber::init(cl_1a_whole).with_step_budget(200_000).eval().unwrap(),
        expected_1a,
        "R2-C5 Case 1A whole-program must enforce distinct Pos and BigPos contracts"
    );
    let mut cache_1a = ModuleCache::new();
    let bc_1a_sep = host
        .compile_module_bytecode_with_cache(&mod_1a, &mut cache_1a)
        .expect("1A separate compile");
    assert_eq!(
        host.run_bytecode(bc_1a_sep).unwrap(),
        expected_1a,
        "R2-C5 Case 1A separate compilation must enforce distinct Pos and BigPos contracts"
    );

    // R2-C5 (Case 1B): Two re-exported same-named contracts (`a1.Pos as Pos1`, `a2.Pos as Pos2`).
    let c5_a1 = "@pub { Pos }\ntype Pos = Int where (x -> x > 10)\n";
    let c5_a2 = "@pub { Pos }\ntype Pos = Int where (x -> x > 100)\n";
    let c5_b_1b = "@pub use a1.{ Pos as Pos1 }\n@pub use a2.{ Pos as Pos2 }\n";
    let c5_main_1b = r#"
use b.{ Pos1, Pos2 }
ok1 :: Pos1 = 50
bad2 = handle (do
    x :: Pos2 = 50
    x
end) with k do
    | raise (:std/contract-failed, _) -> -2
end
(ok1, bad2)
"#;
    let mod_1b = Module::from_parts(
        Source::named(c5_main_1b, "main.kk"),
        vec![
            Module::from_parts(Source::named(c5_a1, "a1.kk"), Vec::new()).with_name("a1"),
            Module::from_parts(Source::named(c5_a2, "a2.kk"), Vec::new()).with_name("a2"),
            Module::from_parts(
                Source::named(c5_b_1b, "b.kk"),
                vec![
                    Module::from_parts(Source::named(c5_a1, "a1.kk"), Vec::new()).with_name("a1"),
                    Module::from_parts(Source::named(c5_a2, "a2.kk"), Vec::new()).with_name("a2"),
                ],
            )
            .with_name("b"),
        ],
    );
    let expected_1b = Data::Tuple(vec![Data::Integer(50), Data::Integer(-2)].into());
    let (cl_1b_whole, _) = compile_module_with_prelude_checked(&mod_1b).expect("1B whole compile");
    assert_eq!(
        Fiber::init(cl_1b_whole).with_step_budget(200_000).eval().unwrap(),
        expected_1b
    );
    let mut cache_1b = ModuleCache::new();
    let bc_1b_sep = host
        .compile_module_bytecode_with_cache(&mod_1b, &mut cache_1b)
        .expect("1B separate compile");
    assert_eq!(host.run_bytecode(bc_1b_sep).unwrap(), expected_1b);

    // R2-C5 (Case 2): Non-`@pub` `use a.{ Pos as BigPos }` + separate `@pub { BigPos }`.
    let c5_b_2 = "@pub { BigPos }\nuse a.{ Pos as BigPos }\n";
    let c5_main_2 = r#"
use b.{ BigPos }
ok-big :: BigPos = 150
bad-big = handle (do
    x :: BigPos = 5
    x
end) with k do
    | raise (:std/contract-failed, _) -> -3
end
(ok-big, bad-big)
"#;
    let mod_2 = Module::from_parts(
        Source::named(c5_main_2, "main.kk"),
        vec![
            Module::from_parts(Source::named(c5_a, "a.kk"), Vec::new()).with_name("a"),
            Module::from_parts(
                Source::named(c5_b_2, "b.kk"),
                vec![Module::from_parts(Source::named(c5_a, "a.kk"), Vec::new()).with_name("a")],
            )
            .with_name("b"),
        ],
    );
    let expected_2 = Data::Tuple(vec![Data::Integer(150), Data::Integer(-3)].into());
    let (cl_2_whole, _) = compile_module_with_prelude_checked(&mod_2).expect("Case 2 whole compile");
    assert_eq!(
        Fiber::init(cl_2_whole).with_step_budget(200_000).eval().unwrap(),
        expected_2
    );
    let mut cache_2 = ModuleCache::new();
    let bc_2_sep = host
        .compile_module_bytecode_with_cache(&mod_2, &mut cache_2)
        .expect("Case 2 separate compile");
    assert_eq!(host.run_bytecode(bc_2_sep).unwrap(), expected_2);

    // R2-H1: Inline `mod` without `@pub` must never leak un-rebound `DictAccess::Local` contracts.
    let r2_h1_lambda = r#"
f = () -> do
    m = mod do
        type Pos = Int where (x -> x > 0)
    end
    m
end
x :: Pos = 5
x
"#;
    assert!(
        host.compile_source(Source::source(r2_h1_lambda)).is_err(),
        "R2-H1 inner lambda inline mod contract must not escape to outer scope or panic"
    );
    let r2_h1_unassigned = r#"
mod do
    type Pos = Int where (x -> x > 0)
end
x :: Pos = 5
x
"#;
    assert!(
        host.compile_source(Source::source(r2_h1_unassigned)).is_err(),
        "R2-H1 unassigned inline mod contract must not expose un-rebound Local sym"
    );

    // R2-M1: Spaced `/` inside `(...)`, `[...]`, `#{...}` must stay valid and idempotent.
    for src in [
        "fold ( / ) 100 [2, 5]",
        "[ / , / ]",
        "#{ / , / }",
    ] {
        let f1 = format_source(src).unwrap_or_else(|e| panic!("R2-M1 failed on {}: {}", src, e));
        let f2 = format_source(&f1)
            .unwrap_or_else(|e| panic!("R2-M1 second pass failed on {}: {}", src, e));
        assert_eq!(f1, f2, "R2-M1 idempotency on {}", src);
        assert!(
            !f1.contains("(/ )".replace(' ', "").as_str()) && !f1.contains("/,"),
            "R2-M1 must not collapse spaced `/` into `/regex/` syntax: {}",
            f1
        );
    }

    // R2-M2: `probe_seq_declarative` respects `::` inside `Quant`, and `sep` barrier works when `count < min`.
    let rx_m2_seq = RegexProgram::compile("[ 'a' :: 'bc' ]+ 'x' | 'ab'", RegexFlags::default()).unwrap();
    let mut b = 10_000;
    let m2_match = rx_m2_seq.find_first("abcx", &mut b).unwrap().expect("must match 'ab'");
    assert_eq!(
        m2_match.text, "ab",
        "R2-M2 ['a' :: 'bc']+ 'x' has declarative len 1, so 'ab' (len 2) must win LTM"
    );
    let rx_m2_sep = RegexProgram::compile("'a' ** 2 % [ ',' :: ] | 'z'", RegexFlags::default()).unwrap();
    let mut b = 10_000;
    let m2_sep_match = rx_m2_sep
        .find_first("a,a", &mut b)
        .unwrap()
        .expect("R2-M2 sep barrier with count < min must not be dropped");
    assert_eq!(m2_sep_match.text, "a,a");

    // R2-M3: `probe_declarative_prefix` on `Lookahead` inside `<?after ...>` restores `match_end`.
    let rx_m3_lb =
        RegexProgram::compile("'a' <?after [ 'a' <?before 'b'> | 'x' ]> 'b'", RegexFlags::default())
            .unwrap();
    let mut b = 10_000;
    let m3_match = rx_m3_lb
        .find_first("ab", &mut b)
        .unwrap()
        .expect("R2-M3 lookahead inside lookbehind LTM must see past pos");
    assert_eq!(m3_match.text, "ab");
}
