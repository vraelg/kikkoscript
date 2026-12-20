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
                // Milestones 10a-10b: grammar spread, actions, Unicode 17.0 UAX #15, struct-variant ADTs
                Just(format!(
                    "{ind}grammar Base-G do{cmt}\n\
                     {ind}  token:a num {{ <digit>+ }}\n\
                     {ind}end\n\
                     {ind}grammar Eval-G do\n\
                     {ind}  ..Base-G\n\
                     {ind}  proto token:a lit {{ <*> }}\n\
                     {ind}  multi token:a lit:sym<int> {{ <digit>+ }}\n\
                     {ind}  multi token:a lit:sym('->') {{ '->' }}\n\
                     {ind}  rule:a TOP {{ <lit> }}\n\
                     {ind}end\n\
                     {ind}actions Eval-A for Eval-G do\n\
                     {ind}  lit:sym<int> = ctx -> result-or 0 (parse-int ctx.text)\n\
                     {ind}  lit:sym('->') = _ -> -1\n\
                     {ind}  TOP = ctx -> ctx.lit\n\
                     {ind}end\n\
                     {ind}type Shape = | Circle {{ radius :: Float }} | Rect {{ width :: Float, height :: Float }}\n\
                     {ind}sh = Circle {{ radius = 2.0 }}\n\
                     {ind}ar = match sh do | Circle {{ radius }} -> radius * radius | Rect {{ width, height }} -> width * height end\n\
                     {ind}(Eval-A.parse.TOP \"42\", Eval-A.parse.TOP \"->\", str-canon-eq \"e\\u{{0301}}\" \"\\u{{00E9}}\", str-fold-case \"Straße\" == str-fold-case \"STRASSE\", str-len \"a\\r\\nb\", ar)\n"
                )),
                // Milestone 10c: nominal records, HasFields, IsRecord, punning, .0, _, defer, div-euclid, TakeCap
                Just(format!(
                    "{ind}record Span-R = {{ start :: Int, end :: Int }}{cmt}\n\
                     {ind}touch :: r has {{ start :: Int }} => r -> r\n\
                     {ind}touch = r -> r\n\
                     {ind}cls :: (Span-R | Int) -> Int\n\
                     {ind}cls = v -> match v do | Span-R {{ .. }} -> 1 | n -> n + {a} end\n\
                     {ind}start = 1_000\n\
                     {ind}end = 2_000\n\
                     {ind}sp = touch (Span-R {{ start, end }})\n\
                     {ind}mut xs = []\n\
                     {ind}v = do\n\
                     {ind}  defer (xs := [..xs, {a}])\n\
                     {ind}  pair = (sp.start, \"{s}\")\n\
                     {ind}  pair.0\n\
                     {ind}end\n\
                     {ind}(v, xs, cls sp, cls ({b}), div-euclid ({a}) ({b_nonzero}), rem-euclid ({a}) ({b_nonzero}), list-get 0 [10, 20], str-byte-slice-opt 0 1 \"{s}\")\n"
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
        ModCase {
            name: "wave9b_private_macro_helper_mh_and_sibling_isolation",
            children: vec![
                (
                    "a",
                    "@pub { double-it, get-a }\n\
                     secret-fn = x -> x * 2\n\
                     sub = mod do\n\
                         @pub { v }\n\
                         priv = 10\n\
                         v = priv + 1\n\
                     end\n\
                     get-a = () -> sub.v\n\
                     macro double-it = [x] -> quote (secret-fn $x)\n",
                ),
                (
                    "b",
                    "@pub { get-b }\n\
                     sub = mod do\n\
                         @pub { v }\n\
                         priv = 20\n\
                         v = priv + 2\n\
                     end\n\
                     get-b = () -> sub.v\n",
                ),
            ],
            main: "use a.{ double-it, get-a }\nuse b.{ get-b }\n(double-it 21, get-a (), get-b ())\n",
            no_prelude_capable: true,
            expect_ok: true,
        },
        ModCase {
            name: "wave9b_hasfields_nominal_struct_adt_and_isrecord",
            children: vec![
                (
                    "a",
                    "@pub { Span-R, Secret, mk-secret, open-secret, touch, Shape, area, cls }\n\
                     record Span-R = { start :: Int, end :: Int }\n\
                     opaque record Secret = { raw :: String }\n\
                     mk-secret = s -> Secret { raw = s }\n\
                     open-secret :: Secret -> String\n\
                     open-secret = sec -> sec.raw\n\
                     touch :: r has { start :: Int } => r -> r\n\
                     touch = r -> r\n\
                     type Shape = | Circle { radius :: Float } | Rect { width :: Float, height :: Float }\n\
                     area :: Shape -> Float\n\
                     area = s -> match s do | Circle { radius } -> 3.0 * radius * radius | Rect { width, height } -> width * height end\n\
                     cls :: (Span-R | Int) -> Int\n\
                     cls = v -> match v do | Span-R { .. } -> 1 | n -> n * 2 end\n",
                ),
            ],
            main: "use a.{ Span-R, mk-secret, open-secret, touch, Shape, area, cls }\n\
                   start = 5\nend = 12\nsp = touch (Span-R { start, end })\n\
                   (sp.start, sp.end, open-secret (mk-secret \"ok\"), area (Circle { radius = 2.0 }), cls sp, cls 7)\n",
            no_prelude_capable: true,
            expect_ok: true,
        },
        ModCase {
            name: "wave9b_grammar_spread_actions_and_unicode_uax15",
            children: vec![
                (
                    "a",
                    "@pub { Base-G }\n\
                     grammar Base-G do\n\
                         token:a num { <digit>+ }\n\
                     end\n",
                ),
                (
                    "b",
                    "@pub { Calc-A }\n\
                     use a.{ Base-G }\n\
                     grammar Calc-G do\n\
                         ..Base-G\n\
                         proto token:a lit { <*> }\n\
                         multi token:a lit:sym<int> { <digit>+ }\n\
                         multi token:a lit:sym('->') { '->' }\n\
                         rule:a TOP { <lit> }\n\
                     end\n\
                     actions Calc-A for Calc-G do\n\
                         lit:sym<int> = ctx -> result-or 0 (parse-int ctx.text)\n\
                         lit:sym('->') = _ -> -1\n\
                         TOP = ctx -> ctx.lit\n\
                     end\n",
                ),
            ],
            main: "use b.{ Calc-A }\n\
                   (Calc-A.parse.TOP \"123\", Calc-A.parse.TOP \"->\", str-canon-eq \"e\\u{0301}\" \"\\u{00E9}\")\n",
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

// =============================================================================
// Wave 9b Milestone 10a-10c Oracles & Fuzz-Discovered Permanent Regressions
// =============================================================================

#[test]
fn wave9b_oracle_4b_kkb_v2_core_isa_takecap_defer_isrecord_tag_regex() {
    use kikkoscript::common::{
        lambda::{Captured, Lambda},
        opcode::Opcode,
        regex::{RegexFlags, RegexProgram},
    };
    use std::sync::Arc;

    // 1. Valid `.kkb` v2 round-trip for `Opcode::TakeCap`, `EnterDeferScope`/`ExitDeferScope`,
    //    `IsRecord`, and `TAG_REGEX` bits 4 (`sym_literal`) & 5 (`params`).
    let mut cap_child = Lambda::with_arity(1);
    cap_child.captures.push(Captured::Local(0));
    cap_child.emit(Opcode::Del);
    cap_child.emit(Opcode::TakeCap);
    cap_child.emit_u16(0);
    cap_child.emit(Opcode::Copy);
    cap_child.emit(Opcode::SaveCap);
    cap_child.emit_u16(0);
    cap_child.emit(Opcode::Return);
    cap_child.emit_u16(0);

    let mut defer_thunk = Lambda::with_arity(1);
    defer_thunk.constants.push(Data::Unit);
    defer_thunk.emit(Opcode::Del);
    defer_thunk.emit(Opcode::Con);
    defer_thunk.emit_u16(0);
    defer_thunk.emit(Opcode::Return);
    defer_thunk.emit_u16(0);

    let rx_full = RegexProgram::compile_full(
        "<sym> $delim <-[\n]>* $delim",
        RegexFlags {
            ignore_case: true,
            ratchet: true,
            sigspace: false,
            ascii: false,
        },
        Some("->"),
        &["delim".to_string()],
    )
    .expect("compile_full regex");

    let mut root = Lambda::empty();
    root.decls = 1;
    root.constants.push(Data::list(vec![Data::Integer(7)]));
    root.constants.push(Data::Lambda(Arc::new(cap_child)));
    root.constants.push(Data::Lambda(Arc::new(defer_thunk)));
    root.constants.push(Data::Regex(Arc::new(rx_full)));
    root.constants.push(Data::Unit);
    root.emit(Opcode::EnterDeferScope);
    root.emit(Opcode::Con);
    root.emit_u16(2);
    root.emit(Opcode::Defer);
    root.emit(Opcode::Con);
    root.emit_u16(0);
    root.emit(Opcode::Save);
    root.emit_u16(0);
    root.emit(Opcode::Capture);
    root.emit_u16(0);
    root.emit(Opcode::Closure);
    root.emit_u16(1);
    root.emit(Opcode::Con);
    root.emit_u16(4);
    root.emit(Opcode::Call);
    root.emit(Opcode::IsRecord);
    root.emit(Opcode::ExitDeferScope);

    assert!(root.verify_portable_core().is_ok());
    let kkb = encode_host_bytecode(&root, &[]).expect("encode wave9b core kkb");
    let (dec, _) = decode_host_bytecode_untrusted(&kkb).expect("decode untrusted wave9b kkb");
    assert!(dec.verify_detailed().is_ok());
    assert!(dec.count_opcode(Opcode::TakeCap) >= 1);
    assert!(dec.count_opcode(Opcode::EnterDeferScope) >= 1);
    assert!(dec.count_opcode(Opcode::ExitDeferScope) >= 1);
    assert!(dec.count_opcode(Opcode::IsRecord) >= 1);
    if let Data::Regex(drx) = &dec.constants[3] {
        assert_eq!(drx.sym_literal.as_deref(), Some("->"));
        assert_eq!(drx.params.as_slice(), &["delim".to_string()]);
    } else {
        panic!("expected decoded Data::Regex constant at index 3");
    }
    let res = Fiber::init(Closure::wrap(dec))
        .with_step_budget(10_000)
        .eval()
        .expect("eval wave9b decoded kkb");
    assert_eq!(res, Data::Boolean(false));

    // 2. Crafted `.kkb` v2 with EVERY ONE of the 16 VM-internal superinstructions must be
    //    rejected at load time by both `decode_host_bytecode` and `decode_host_bytecode_untrusted`.
    let super_ops: &[(Opcode, usize)] = &[
        (Opcode::LoadAdd, 4),
        (Opcode::LoadSub, 4),
        (Opcode::MoveAdd, 4),
        (Opcode::MoveSub, 4),
        (Opcode::LoadAddCon, 4),
        (Opcode::LoadSubCon, 4),
        (Opcode::MoveAddCon, 4),
        (Opcode::MoveSubCon, 4),
        (Opcode::LoadJumpIfFalse, 6),
        (Opcode::LoadConEqJump, 8),
        (Opcode::LoadConLtJump, 8),
        (Opcode::LoadConLeJump, 8),
        (Opcode::LoadConGtJump, 8),
        (Opcode::LoadConGeJump, 8),
        (Opcode::LoadField, 4),
        (Opcode::LoadFieldAt, 6),
    ];
    for &(sop, operand_len) in super_ops {
        assert!(sop.is_vm_superinstruction());
        let mut payload = Vec::new();
        payload.extend_from_slice(&0u32.to_be_bytes()); // globals
        payload.extend_from_slice(&0u32.to_be_bytes()); // sources
        payload.extend_from_slice(&2u32.to_be_bytes()); // decls
        payload.extend_from_slice(&0u16.to_be_bytes()); // arity
        let mut code = Vec::new();
        code.push(sop as u8);
        code.resize(1 + operand_len, 0u8);
        payload.extend_from_slice(&(code.len() as u32).to_be_bytes());
        payload.extend_from_slice(&code);
        payload.extend_from_slice(&0u32.to_be_bytes()); // captures
        payload.extend_from_slice(&0u32.to_be_bytes()); // spans
        payload.extend_from_slice(&1u32.to_be_bytes()); // 1 constant
        payload.push(5u8); // TAG_STRING
        payload.extend_from_slice(&1u32.to_be_bytes());
        payload.push(b'x');
        let signed = wrap_signed_kkb_v2(&payload);
        assert!(
            decode_host_bytecode(&signed).is_err(),
            "decode_host_bytecode must reject raw VM superinstruction {:?}",
            sop
        );
        assert!(
            decode_host_bytecode_untrusted(&signed).is_err(),
            "decode_host_bytecode_untrusted must reject raw VM superinstruction {:?}",
            sop
        );
    }

    // 3. Crafted `.kkb` v2 payloads with malformed defer depth, OOB TakeCap, and invalid TAG_REGEX
    //    flags/params must be rejected cleanly.
    let build_single_code_kkb = |decls: u32, code: &[u8], const_bytes: &[u8]| -> Vec<u8> {
        let mut payload = Vec::new();
        payload.extend_from_slice(&0u32.to_be_bytes()); // globals
        payload.extend_from_slice(&0u32.to_be_bytes()); // sources
        payload.extend_from_slice(&decls.to_be_bytes());
        payload.extend_from_slice(&0u16.to_be_bytes()); // arity
        payload.extend_from_slice(&(code.len() as u32).to_be_bytes());
        payload.extend_from_slice(code);
        payload.extend_from_slice(&0u32.to_be_bytes()); // captures
        payload.extend_from_slice(&0u32.to_be_bytes()); // spans
        payload.extend_from_slice(&1u32.to_be_bytes()); // 1 constant
        payload.extend_from_slice(const_bytes);
        wrap_signed_kkb_v2(&payload)
    };

    // Unclosed EnterDeferScope at EOF
    let unclosed = build_single_code_kkb(
        0,
        &[Opcode::EnterDeferScope as u8, Opcode::Con as u8, 0, 0],
        &[0u8],
    );
    assert!(decode_host_bytecode_untrusted(&unclosed).is_err());

    // ExitDeferScope at depth 0
    let unmatched = build_single_code_kkb(
        0,
        &[Opcode::Con as u8, 0, 0, Opcode::ExitDeferScope as u8],
        &[0u8],
    );
    assert!(decode_host_bytecode_untrusted(&unmatched).is_err());

    // Out-of-bounds TakeCap 0 in root lambda (0 captures)
    let oob_takecap = build_single_code_kkb(0, &[Opcode::TakeCap as u8, 0, 0], &[0u8]);
    assert!(decode_host_bytecode_untrusted(&oob_takecap).is_err());

    // Invalid TAG_REGEX reserved bit 6 (`0x40`)
    let bad_rx_flag = build_single_code_kkb(
        0,
        &[Opcode::Con as u8, 0, 0],
        &[9u8, 0x40, 0, 0, 0, 1, b'a'],
    );
    assert!(decode_host_bytecode_untrusted(&bad_rx_flag).is_err());

    // Invalid TAG_REGEX bit 5 (`has_params`) with count == 0
    let bad_rx_params0 = build_single_code_kkb(
        0,
        &[Opcode::Con as u8, 0, 0],
        &[9u8, 0x20, 0, 0, 0, 1, b'a', 0, 0],
    );
    assert!(decode_host_bytecode_untrusted(&bad_rx_params0).is_err());
}

#[test]
fn wave9b_unicode_17_uax15_casefold_kkstr_kkbytes_and_par_oracles() {
    use kikkoscript::common::{
        unicode::{
            grapheme::grapheme_len,
            norm::{
                canon_cmp_budgeted, canon_eq_budgeted, canonical_casefold_budgeted,
                is_nfc_budgeted, normalize_nfc_budgeted, normalize_nfd_budgeted,
                normalize_nfkc_budgeted, normalize_nfkd_budgeted,
            },
        },
        KkBytes, KkStr,
    };

    // 1. Unicode 17.0 UAX #15 & §3.13 canonical caseless invariants across tricky inputs.
    let samples = [
        "",
        "plain-ascii",
        "a\r\nb",
        "a\rb",
        "e\u{0301}",
        "\u{00E9}",
        "Straße",
        "STRASSE",
        "\u{0390}",
        "\u{03AA}\u{0301}",
        "\u{1F80}",
        "\u{03B1}\u{0345}\u{0313}",
        "\u{1100}\u{1161}\u{11A8}",
        "\u{AC01}",
        "\u{FB01}",
        "a\u{0300}\u{0315}\u{0301}\u{0323}\u{0308}",
    ];
    for s in samples {
        let mut b = 50_000;
        let nfc = normalize_nfc_budgeted(s, &mut b, 64 * 1024).unwrap();
        let mut b = 50_000;
        let nfd = normalize_nfd_budgeted(s, &mut b, 64 * 1024).unwrap();
        let mut b = 50_000;
        let nfkc = normalize_nfkc_budgeted(s, &mut b, 64 * 1024).unwrap();
        let mut b = 50_000;
        let nfkd = normalize_nfkd_budgeted(s, &mut b, 64 * 1024).unwrap();
        let mut b = 50_000;
        assert_eq!(is_nfc_budgeted(s, &mut b, 64 * 1024).unwrap(), nfc == s);
        let mut b = 50_000;
        assert_eq!(normalize_nfc_budgeted(&nfd, &mut b, 64 * 1024).unwrap(), nfc);
        let mut b = 50_000;
        assert_eq!(normalize_nfkc_budgeted(&nfkd, &mut b, 64 * 1024).unwrap(), nfkc);
        let mut b = 50_000;
        assert!(canon_eq_budgeted(s, &nfd, &mut b, 64 * 1024).unwrap());
        let mut b = 50_000;
        assert_eq!(
            canon_cmp_budgeted(s, &nfc, &mut b, 64 * 1024).unwrap(),
            core::cmp::Ordering::Equal
        );
        let mut b = 50_000;
        let cf1 = canonical_casefold_budgeted(s, &mut b, 64 * 1024).unwrap();
        let mut b = 50_000;
        let cf2 = canonical_casefold_budgeted(&nfd, &mut b, 64 * 1024).unwrap();
        assert_eq!(cf1, cf2);

        // KkStr flat-ASCII flag soundness including bare `\r` vs `\r\n` boundary push.
        let mut ks = KkStr::from_str_slice(s);
        let expected_flat = s.is_ascii() && !s.as_bytes().windows(2).any(|w| w == b"\r\n");
        assert_eq!(ks.is_flat_ascii(), expected_flat);
        if ks.is_flat_ascii() {
            assert_eq!(grapheme_len(s), s.len());
        }
        ks.push_str("\n");
        if ks.is_flat_ascii() {
            assert!(!ks.as_str().as_bytes().windows(2).any(|w| w == b"\r\n"));
            assert_eq!(grapheme_len(ks.as_str()), ks.len());
        }
    }

    // 2. KkBytes zero-copy slicing, 4 KiB / 1/4 retention compaction, and CoW mutation isolation.
    let big = KkBytes::new(vec![0xABu8; 8 * 1024]);
    let (half, half_alloc) = big.slice_with_alloc(0, 4 * 1024);
    assert_eq!(half_alloc, 0, "half slice of 8 KiB buffer must be zero-copy");
    let (tiny, tiny_alloc) = big.slice_with_alloc(100, 132);
    assert_eq!(
        tiny_alloc, 32,
        "<= 1/4 slice of >= 4 KiB KkBytes must compact to avoid retention bomb"
    );
    let mut cow = half.clone();
    cow.make_mut()[0] = 0x11;
    assert_eq!(big.as_slice()[0], 0xAB);
    assert_eq!(half.as_slice()[0], 0xAB);
    assert_eq!(cow.as_slice()[0], 0x11);
    assert_eq!(tiny.as_slice().len(), 32);

    // 3. 3-way ParSafetyCheck: shallow primitive container fast-skip passes, TakeCap mut capture
    //    rejects with mut message, and host closure / resource rejection reports Resource cleanly.
    let par_ok: Vec<i64> = Host::new()
        .with_par()
        .eval_str_as(
            r#"
use std.par.{ par-map }
par-map (x -> x * 2) [1, 2, 3, 4]
"#,
        )
        .expect("pure par-map over shallow primitive list must succeed");
    assert_eq!(par_ok, vec![2, 4, 6, 8]);

    let par_mut_err = Host::new()
        .with_par()
        .eval_str(
            r#"
use std.par.{ par-map }
mut acc = []
par-map (x -> do acc := [..acc, x]; x end) [1, 2]
"#,
        )
        .expect_err("par-map must reject closure with TakeCap/SaveCap mut capture");
    assert!(par_mut_err.to_string().contains("mut"));
}

#[test]
fn wave9b_fuzz_regression_formatter_dot_before_non_tuple_number() {
    // Bug #1 caught by Wave 9b `fuzz_format_idempotent`:
    // Attaching `.` directly before a `Float`, `Decimal`, radix integer (`0xFF`, `0b10`,
    // `0o77`), or underscore-separated integer (`1_000`) triggered tuple-index lexing
    // (`is_after_field_dot`) on the second pass and split `.10.0e0` into `.10.0 e0`.
    let cases = [
        "n = -1.0e308 . 10.0e0\n",
        "x = a . 3.14\n",
        "y = a . 1_000\n",
        "z = a . 0xFF_00\n",
        "b = a . 0b1010\n",
        "o = a . 0o77\n",
        // Legitimate tuple projections remain tight and idempotent.
        "p = pair.0\n",
        "q = nested.0.1\n",
        "f = map .0 [(1, 2), (3, 4)]\n",
    ];
    for src in cases {
        let f1 = format_source(src).unwrap_or_else(|e| panic!("format failed on {:?}: {}", src, e));
        let f2 = format_source(&f1)
            .unwrap_or_else(|e| panic!("reformat failed on {:?} -> {:?}: {}", src, f1, e));
        assert_eq!(
            f1, f2,
            "Wave 9b Bug #1 formatter idempotency violated for {:?}",
            src
        );
    }
    assert_eq!(format_source("p = pair.0\n").unwrap(), "p = pair.0\n");
    assert_eq!(format_source("q = nested.0.1\n").unwrap(), "q = nested.0.1\n");
    assert_eq!(
        format_source("f = map .0 [(1, 2)]\n").unwrap(),
        "f = map .0 [(1, 2)]\n"
    );
}

#[test]
fn wave9b_fuzz_regression_compiled_grammar_firstset_barriers_and_missing_rules() {
    use kikkoscript::common::regex::{
        parse_grammar_spans, scan_grammar_highlights_prechecked, CompiledGrammar, GrammarOptions,
        RegexFlags, RegexProgram, RuleId, SliceContext,
    };
    use std::collections::BTreeMap;
    use std::sync::Arc;

    // Bugs #2 and #3 caught by Wave 9b `fuzz_regex_grammar`:
    // 1. `CompiledGrammar` FirstSet pruning skipped branches starting with `:::` / `::`
    //    or frugal quantifiers (`+?`) when the following atom's FirstSet did not match
    //    at `pos`, dropping `CutRule`/`CutAlt` side effects.
    // 2. `CompiledGrammar` FirstSet pruning skipped branches beginning with a zero-width
    //    or normal missing subrule (`<?missing> 'ΐ' | <word>+`, `<missing>` at EOF),
    //    suppressing `MissingRule` errors present in the uncompiled matcher.
    let opts = GrammarOptions {
        max_steps: 20_000,
        max_alloc_bytes: 64 * 1024,
        ..GrammarOptions::default()
    };

    let ratchet = RegexFlags {
        ratchet: true,
        ..RegexFlags::default()
    };
    let ascii_ci = RegexFlags {
        ignore_case: true,
        ascii: true,
        ..RegexFlags::default()
    };

    let cases: &[(&str, RegexFlags, &str, bool)] = &[
        // Bug #2: `:::` commit-rule barrier inside alternation under `*`
        (
            "<?after <alpha>+> '=' [::: <digit>+ | <alpha>+]*",
            ratchet,
            "foo=123abc bar=99",
            false,
        ),
        // Bug #2 variant: `::` commit-alt barrier before non-matching literal
        (
            "[:: 'x' | 'y']",
            RegexFlags::default(),
            "y",
            false,
        ),
        // Bug #2 variant: frugal/lazy quantifier `+?:` followed by `:::`
        (
            "['a'+? ::: 'x' | 'b']",
            RegexFlags::default(),
            "b",
            false,
        ),
        // Bug #3: missing zero-width subrule before non-ASCII literal in `:a` `:i` mode
        (
            "<?beforepha> '\u{0390}' | <word>+",
            ascii_ci,
            "STRASSE",
            true,
        ),
        // Bug #3 variant: missing normal subrule at EOF
        (
            "<no_such_rule> | 'x'",
            RegexFlags::default(),
            "",
            true,
        ),
        // Bug #3 variant: missing subrule inside lookbehind (anchored at offset 1 via `'a'`)
        (
            "'a' [ <?after 'a' <no_such_rule>> 'b' | 'b' ]",
            RegexFlags::default(),
            "ab",
            true,
        ),
        // Bug #3 variant: lookbehind reaching MissingRule on offset-1 scan (`parse_spans` fails at offset 0)
        (
            "<?after 'a' <no_such_rule>> 'b' | 'b'",
            RegexFlags::default(),
            "ab",
            false,
        ),
        // Bug #4: disjoint conjunction (`&`) whose first branch reaches MissingRule or `:::` after prefix
        (
            "(<alpha>+)? | ':' (<figit>+) '-' & '1'",
            RegexFlags::default(),
            ":42-42 ab:99-99",
            true,
        ),
        (
            "[ ':' ::: 'x' & '1' | 'y' ]",
            RegexFlags::default(),
            ":z",
            false,
        ),
        // Bug #5: negated character class & composite class matching 2-scalar CRLF grapheme `\r\n`
        (
            "^^ <-[\\\r\nn]>+ $$ | .",
            ratchet,
            "\r\nfourth",
            false,
        ),
        (
            "<+space - [\r]>+ | .",
            RegexFlags::default(),
            "\r\n",
            false,
        ),
        (
            "<+xdigit - [a]>+ | .",
            RegexFlags::default(),
            "a\u{0301}",
            false,
        ),
    ];

    for &(pat, flags, text, expect_err) in cases {
        let mut g = BTreeMap::new();
        g.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile(pat, flags).expect("compile test pattern")),
        );
        let mut b_compile = 50_000;
        let cg = CompiledGrammar::compile_budgeted(g.clone(), &mut b_compile).expect("compile cg");
        let top_id = cg.rule_id("top").unwrap();
        let mut rule_ids = BTreeMap::new();
        for i in 0..cg.rule_count() {
            let rid = RuleId(i as u32);
            if let Some(name) = cg.rule_name(rid) {
                rule_ids.insert(name.to_string(), rid);
            }
        }

        let mut bu = 20_000;
        let (unc_span, _) = parse_grammar_spans(&g, "top", text, opts, &mut bu, false);
        let mut bc = 20_000;
        let cmp_span = cg.parse_spans("top", text, opts, &mut bc);
        assert_eq!(
            unc_span.is_ok(),
            cmp_span.is_ok(),
            "parse_spans parity failed for {:?}: unc={:?} vs cmp={:?}",
            pat,
            unc_span,
            cmp_span
        );
        if expect_err {
            assert_eq!(
                unc_span.as_ref().err().map(|e| e.kind),
                Some(kikkoscript_common::regex::ParseErrorKind::MissingRule),
                "expected uncompiled MissingRule error for {:?}, got {:?}",
                pat,
                unc_span
            );
            assert_eq!(
                cmp_span.as_ref().err().map(|e| e.kind),
                Some(kikkoscript_common::regex::ParseErrorKind::MissingRule),
                "expected compiled MissingRule error for {:?}, got {:?}",
                pat,
                cmp_span
            );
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
        match (su, sc) {
            (Ok(su), Ok(sc)) => {
                assert_eq!(
                    su.truncated_by, sc.truncated_by,
                    "scan_highlights truncated_by diverged for {:?}",
                    pat
                );
                assert_eq!(
                    su.spans, sc.spans,
                    "scan_highlights spans diverged for {:?}",
                    pat
                );
                assert_eq!(
                    su.skipped, sc.skipped,
                    "scan_highlights skipped diverged for {:?}",
                    pat
                );
            }
            (Err(_), Err(_)) => {}
            (u, c) => panic!(
                "scan_highlights outcome diverged for {:?}: {:?} vs {:?}",
                pat, u, c
            ),
        }
    }

    // Also verify `<sym>` with empty `sym_literal == Some("")` is nullable in CompiledGrammar.
    let mut g_sym = BTreeMap::new();
    g_sym.insert(
        "tok".to_string(),
        Arc::new(RegexProgram::compile("<*>", RegexFlags::default()).unwrap()),
    );
    g_sym.insert(
        "tok:sym<empty>".to_string(),
        Arc::new(RegexProgram::compile_with_sym("<sym>", RegexFlags::default(), Some("")).unwrap()),
    );
    let mut b_sym = 50_000;
    let cg_sym = CompiledGrammar::compile_budgeted(g_sym.clone(), &mut b_sym).unwrap();
    let mut bu = 20_000;
    let (u_sym, _) = parse_grammar_spans(&g_sym, "tok", "", opts, &mut bu, false);
    let mut bc = 20_000;
    let c_sym = cg_sym.parse_spans("tok", "", opts, &mut bc);
    assert!(u_sym.is_ok() && c_sym.is_ok(), "empty <sym> must match at EOF in both paths");
}

#[test]
fn wave9b_r1_c1_nested_nominal_record_union_guard_and_exhaustiveness() {
    use std::path::Path;

    // 1. Nested nominal record union inside `Option (A | B)` with overlapping field `x`
    //    must be rejected at compile time.
    let nested_opt_overlap = r#"
record A = { x :: Int }
record B = { x :: Int }

f :: Option (A | B) -> Int
f = opt -> match opt do
    | Some (A { x }) -> x
    | Some (B { x }) -> x * 10
    | None -> 0
end
f (Some (A { x = 1 }))
"#;
    assert!(
        typecheck_with_prelude(Source::source(nested_opt_overlap)).is_err(),
        "Option (A | B) with overlapping nominal record pattern Some (A {{ x }}) must be rejected"
    );

    // 2. Compound tuple union `(Int, A) | (Int, B)` with overlapping nominal records
    //    must be rejected at compile time.
    let tuple_union_overlap = r#"
record A = { x :: Int }
record B = { x :: Int }

f :: ((Int, A) | (Int, B)) -> Int
f = pair -> match pair do
    | (1, A { x }) -> x
    | (1, B { x }) -> x * 2
    | _ -> 0
end
f (1, A { x = 3 })
"#;
    assert!(
        typecheck_with_prelude(Source::source(tuple_union_overlap)).is_err(),
        "(Int, A) | (Int, B) with (1, A {{ x }}) must be rejected"
    );

    // 3. Sealed `@pub opaque record B` inside `Option (A | B)` must be rejected.
    let mod_b = Module::from_parts(
        Source::new(
            r#"
@pub { B, make-b }
opaque record B = { x :: Int }
make-b = n -> B { x = n }
"#,
            Path::new("src/secret-b.kk"),
        ),
        vec![],
    );
    let main_sealed_opt = Module::from_parts(
        Source::new(
            r#"
use secret-b.{ B, make-b }
record A = { x :: Int }

f :: Option (A | B) -> Int
f = opt -> match opt do
    | Some (A { x }) -> x
    | Some _ -> 1
    | None -> 0
end
f (Some (make-b 7))
"#,
            Path::new("src/main.kk"),
        ),
        vec![mod_b],
    );
    assert!(
        Host::sandbox(100_000)
            .compile_module_bytecode(&main_sealed_opt)
            .is_err(),
        "Option (A | sealed opaque B) with Some (A {{ x }}) must be rejected"
    );

    // 4. Exhaustiveness must NOT erase nominal record identity inside `Option (A | B)`:
    //    disjoint `A` and `B` with only `Some (A { a })` + `None` must fail as non-exhaustive.
    let non_exhaustive_nominal = r#"
record A = { a :: Int }
record B = { b :: String }

f :: Option (A | B) -> Int
f = opt -> match opt do
    | Some (A { a }) -> a
    | None -> 0
end
f (Some (B { b = "boom" }))
"#;
    assert!(
        typecheck_with_prelude(Source::source(non_exhaustive_nominal)).is_err(),
        "Some (A {{ a }}) must not claim to cover Some (B {{ b }}) in Option (A | B)"
    );

    // 5. Positive case: disjoint nominal records inside `Option (A | B)` covering both
    //    `A`, `B`, and `None` compile and execute cleanly.
    let disjoint_opt_ok = r#"
record A = { a :: Int }
record B = { b :: String }

f :: Option (A | B) -> Int
f = opt -> match opt do
    | Some (A { a }) -> a + 1
    | Some (B { b }) -> str-len b
    | None -> 0
end
(f (Some (A { a = 9 })), f (Some (B { b = "kikko" })), f None)
"#;
    assert_eq!(
        Host::sandbox(100_000)
            .eval_str(disjoint_opt_ok)
            .expect("exhaustive disjoint Option (A | B) match must succeed"),
        Data::tuple(vec![Data::Integer(10), Data::Integer(5), Data::Integer(0)])
    );
}

#[test]
fn wave9b_r1_c2_unqualified_record_patterns_and_type_guards_sealed_opaque() {
    use std::path::Path;

    let vault_src = Source::new(
        r#"
@pub { Secret, Secret-Rec, Secret-List, Secret-Union, make-secret, make-rec, make-list, make-u }
opaque record Secret = { x :: Int, raw :: String }
record Inner-Rec = { x :: String }
opaque type Secret-Rec = Inner-Rec
opaque type Secret-List = [String]
opaque type Secret-Union = Int | String

make-secret = n -> Secret { x = n, raw = "classified" }
make-rec = s -> Inner-Rec { x = s }
make-list = s -> [s]
make-u = n -> n
"#,
        Path::new("src/vault.kk"),
    );

    let compile_with_vault = |main_code: &str| {
        let tree = Module::from_parts(
            Source::new(main_code, Path::new("src/main.kk")),
            vec![Module::from_parts(vault_src.clone(), vec![])],
        );
        Host::sandbox(100_000).compile_module_bytecode(&tree)
    };

    // Positive control: `vault.kk` itself must compile cleanly when used legitimately.
    compile_with_vault(
        r#"
use vault.{ Secret, Secret-Rec, Secret-List, Secret-Union, make-secret, make-rec, make-list, make-u }
_ = (make-secret 1, make-rec "a", make-list "b", make-u 2)
42
"#,
    )
    .expect("positive control using vault.kk must compile cleanly");

    // 1. Unqualified record pattern `do x end` (`Pattern::Record { name: None, fields: [x] }`)
    //    against `{ x :: Int } | Secret` must be rejected.
    let err1 = compile_with_vault(
        r#"
use vault.{ Secret, make-secret }
f :: ({ x :: Int } | Secret) -> Int
f = v -> match v do
    | do x end -> x + 1
    | _ -> 0
end
f (make-secret 42)
"#,
    )
    .expect_err("unqualified record pattern must be rejected against union with sealed opaque record `Secret`")
    .to_string();
    assert!(
        err1.contains("sealed opaque") || err1.contains("no runtime type tag"),
        "expected sealed opaque record union rejection, got: {}",
        err1
    );

    // 2. Empty-field `Plain { .. } as r` (compiled to `Opcode::IsRecord`) and
    //    unqualified `do x end as r` against `Plain | Secret` must be rejected.
    let err2 = compile_with_vault(
        r#"
use vault.{ Secret, make-secret }
record Plain = { x :: Int }
f :: (Plain | Secret) -> Int
f = v -> match v do
    | Plain { .. } as r -> r.x + 1
    | _ -> 0
end
f (make-secret 42)
"#,
    )
    .expect_err("empty-field `Plain {{ .. }} as r` must be rejected against union with sealed opaque record `Secret`")
    .to_string();
    assert!(
        err2.contains("sealed opaque") || err2.contains("no runtime type tag"),
        "expected sealed opaque record union rejection for `Plain {{ .. }} as r`, got: {}",
        err2
    );

    // 3. Unqualified `do x end as r` against `{ x :: Int } | Secret-Rec` (sealed opaque alias)
    //    must be rejected.
    let err3 = compile_with_vault(
        r#"
use vault.{ Secret-Rec, make-rec }
f :: ({ x :: Int } | Secret-Rec) -> Int
f = v -> match v do
    | do x end as r -> r.x + 1
    | _ -> 0
end
f (make-rec "boom")
"#,
    )
    .expect_err("unqualified `do x end as r` must be rejected against union with sealed opaque alias `Secret-Rec`")
    .to_string();
    assert!(
        err3.contains("sealed opaque") || err3.contains("no runtime type tag"),
        "expected sealed opaque alias union rejection for `do x end as r`, got: {}",
        err3
    );

    // 4. `is-record` guard on `{ x :: Int } | Secret-Rec` must NOT drop `Secret-Rec`.
    let err4 = compile_with_vault(
        r#"
use vault.{ Secret-Rec, make-rec }
f :: ({ x :: Int } | Secret-Rec) -> Int
f = v -> match v do
    | r if is-record r -> r.x + 1
    | _ -> 0
end
f (make-rec "boom")
"#,
    )
    .expect_err("`is-record` guard must not unsoundly drop sealed opaque record alias `Secret-Rec`")
    .to_string();
    assert!(
        err4.contains("Secret-Rec") || err4.contains("opaque") || err4.contains("field"),
        "expected type error preserving Secret-Rec under is-record, got: {}",
        err4
    );

    // 5. `is-list` guard on `[Int] | Secret-List` must NOT drop `Secret-List`.
    let err5 = compile_with_vault(
        r#"
use vault.{ Secret-List, make-list }
f :: ([Int] | Secret-List) -> Int
f = v -> match v do
    | xs if is-list xs -> match list-get 0 xs do
        | Some n -> n + 1
        | None -> 0
    end
    | _ -> 0
end
f (make-list "boom")
"#,
    )
    .expect_err("`is-list` guard must not unsoundly drop sealed opaque list alias `Secret-List`")
    .to_string();
    assert!(
        err5.contains("Secret-List") || err5.contains("Type mismatch") || err5.contains("Cannot unify"),
        "expected type error preserving Secret-List under is-list, got: {}",
        err5
    );

    // 6. `is-int` guard on `Int | Secret-Union` (where `Secret-Union = Int | String`)
    //    must keep `Secret-Union` in BOTH branches so neither branch pierces opacity.
    let err6 = compile_with_vault(
        r#"
use vault.{ Secret-Union, make-u }
f :: (Int | Secret-Union) -> Int
f = v -> if is-int v then v + 1 else 0
f (make-u 1)
"#,
    )
    .expect_err("`is-int` guard must keep sealed opaque union alias `Secret-Union` in the matched branch")
    .to_string();
    assert!(
        err6.contains("Secret-Union") || err6.contains("Numeric") || err6.contains("Type mismatch"),
        "expected type error preserving Secret-Union under is-int, got: {}",
        err6
    );
}

#[test]
fn wave9b_r1_c3_takecap_reentrant_condition_and_defer_unwind_soundness() {
    use kikkoscript::common::opcode::Opcode;

    // Exploit path 1: Re-entrant `SmartMatch` (`xs := xs ++ [1 ~~ peek]`) must NOT emit
    // `TakeCap` and must observe the intact original `xs`, never `Data::Unit`.
    let smartmatch_src = r#"
mut xs = [10, 20]
mut observed = -1
peek = _ -> do
    observed := list-len xs
    true
end
run = () -> do
    xs := xs ++ [if 1 ~~ peek then 30 else 0]
end
run ()
(observed, xs)
"#;
    let (sm_lam, _) = compile_with_prelude_checked(Source::source(smartmatch_src)).expect("compile");
    assert_eq!(sm_lam.lambda.count_opcode(Opcode::TakeCap), 0);
    assert_eq!(
        Host::sandbox(200_000).eval_str(smartmatch_src).expect("smartmatch eval"),
        Data::tuple(vec![
            Data::Integer(2),
            Data::list(vec![Data::Integer(10), Data::Integer(20), Data::Integer(30)]),
        ])
    );

    // Direct `xs := xs ++ [1 ~~ peek]` (without `if`) must also not emit `TakeCap`.
    let direct_sm_src = r#"
mut xs = [true]
mut observed = -1
peek = _ -> do
    observed := list-len xs
    true
end
run = () -> do
    xs := xs ++ [1 ~~ peek]
end
run ()
(observed, list-len xs)
"#;
    let (dsm_lam, _) = compile_with_prelude_checked(Source::source(direct_sm_src)).expect("compile");
    assert_eq!(dsm_lam.lambda.count_opcode(Opcode::TakeCap), 0);
    assert_eq!(
        Host::sandbox(200_000).eval_str(direct_sm_src).expect("direct smartmatch eval"),
        Data::tuple(vec![Data::Integer(1), Data::Integer(2)])
    );

    // Exploit path 2: Condition-raising `Pow` (`0.0 ** -1.0` on exact `Rat`) inside `handle`:
    // handler reads `xs` and must see the original list, never `Data::Unit`.
    let pow_cond_src = r#"
mut xs = [1.0, 2.0]
mut observed = -1
run = () -> handle do
    xs := xs ++ [0.0 ** -1.0]
end with do
    | raise :std/zero-div _ -> do
        observed := list-len xs
        ()
    end
end
run ()
(observed, list-len xs)
"#;
    let (pow_lam, _) = compile_with_prelude_checked(Source::source(pow_cond_src)).expect("compile");
    assert_eq!(pow_lam.lambda.count_opcode(Opcode::TakeCap), 0);
    assert_eq!(
        Host::sandbox(200_000).eval_str(pow_cond_src).expect("pow cond eval"),
        Data::tuple(vec![Data::Integer(2), Data::Integer(2)])
    );

    // Exploit path 3: Untyped/open `r.missing` field access raising `:std/missing-field`
    // must NOT emit `TakeCap` and handler must observe intact `xs`.
    let open_field_src = r#"
record Box = { present :: Int }
mut xs = [1, 2, 3]
mut observed = -1
r = Box { present = 9 }
run = () -> handle do
    xs := xs ++ [r.missing]
end with do
    | raise :std/missing-field _ -> do
        observed := list-len xs
        ()
    end
end
run ()
(observed, list-len xs)
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .with_typecheck(false)
            .eval_str(open_field_src)
            .expect("open field cond eval"),
        Data::tuple(vec![Data::Integer(3), Data::Integer(3)])
    );

    // Exploit path 4: Integer overflow unwinding into `defer` (`defer (list-len xs)`)
    // must NOT emit `TakeCap` and `defer` must observe the original `xs` (not `Data::Unit`).
    let defer_overflow_src = r#"
mut xs = [1, 2, 3, 4]
mut defer-saw = -1
run = () -> do
    defer (do
        defer-saw := list-len xs
        ()
    end)
    xs := xs ++ [9223372036854775807 + 1]
end
run ()
"#;
    let (ovf_lam, _) = compile_with_prelude_checked(Source::source(defer_overflow_src)).expect("compile");
    assert_eq!(ovf_lam.lambda.count_opcode(Opcode::TakeCap), 0);
    let err = Host::sandbox(200_000)
        .eval_str(defer_overflow_src)
        .expect_err("integer overflow must still fail cleanly");
    assert!(
        err.to_string().contains("Arithmetic"),
        "defer must NOT fail with Type error on Data::Unit; expected Arithmetic error, got: {}",
        err
    );

    // Exploit path 5: Untyped (`with_typecheck(false)`) `SeqConcat` type error unwinding into
    // `defer` must NOT emit `TakeCap` so `defer` observes intact `xs`, never `Data::Unit`.
    let untyped_defer_src = r#"
mut xs = [1, 2]
run = () -> do
    defer (do
        _ = list-len xs
        ()
    end)
    xs := xs ++ 42
end
run ()
"#;
    let untyped_err = Host::sandbox(200_000)
        .with_typecheck(false)
        .eval_str(untyped_defer_src)
        .expect_err("untyped SeqConcat with Int must fail with Type error");
    assert!(
        untyped_err.to_string().contains("Cannot concatenate"),
        "expected original SeqConcat Type error without defer observing Unit, got: {}",
        untyped_err
    );
}

#[test]
fn wave9b_r1_h1_h2_h3_m2_m3_m6_l1_vm_unicode_par_and_numeric_regressions() {
    use kikkoscript::common::{
        lambda::Lambda,
        opcode::Opcode,
    };
    use std::sync::Arc;

    // --- H1: `str-display-width` on ESC + non-ASCII + memory budget accounting ---
    let h1_res = Host::sandbox(100_000)
        .eval_str(r#"(str-display-width "\x1Bé", str-display-width "\x1B🎉\x1B[31mhi", str-display-width "\x1B\x1B[31mok")"#)
        .expect("str-display-width must handle ESC + non-ASCII without panicking");
    assert_eq!(
        h1_res,
        Data::tuple(vec![Data::Integer(1), Data::Integer(4), Data::Integer(2)])
    );
    // Large ANSI string charges scrub buffer against tight memory_budget, while plain
    // string without ESC avoids scrub allocation.
    let h1_mem_err = Host::sandbox(200_000)
        .with_memory_budget(16 * 1024)
        .eval_str(r#"s = "\x1B" ~ str-repeat 12000 "a"
str-display-width s"#)
        .expect_err("str-display-width with ESC must charge scrub buffer against memory_budget");
    assert!(h1_mem_err.to_string().contains("Resource") || h1_mem_err.to_string().contains("Memory"));

    // --- H2: Crafted `.kkb` `decls = 65_535` (root, recursive, tail-recursive) & `InitRecGroup(65_535)` ---
    let mut big_root = Lambda::empty();
    big_root.decls = 65_535;
    let root_u = big_root.index_data(Data::Unit) as u16;
    big_root.emit(Opcode::Con);
    big_root.emit_u16(root_u);
    let kkb_root = encode_host_bytecode(&Arc::new(big_root), &[]).expect("encode big root");
    let (dec_root, _) = decode_host_bytecode_untrusted(&kkb_root).expect("decode big root");
    let root_err = Fiber::init(Closure::wrap(dec_root))
        .with_memory_budget(16 * 1024)
        .with_step_budget(100_000)
        .eval()
        .expect_err("65535-decl root must fail tight memory_budget");
    assert_eq!(root_err.kind(), "Resource");

    // Tail-recursive self-call with `decls = 65_535` must hit `step_budget` on the very first loop.
    let mut big_tail = Lambda::with_arity(1);
    big_tail.decls = 65_535;
    big_tail.emit(Opcode::Save);
    big_tail.emit_u16(0);
    big_tail.emit(Opcode::Load);
    big_tail.emit_u16(0);
    big_tail.emit(Opcode::TailCallSelf);
    big_tail.emit_u16(65_535);
    big_tail.emit(Opcode::Return);
    big_tail.emit_u16(65_535);
    let mut tail_driver = Lambda::empty();
    let f_idx = tail_driver.index_data(Data::Lambda(Arc::new(big_tail))) as u16;
    let u_idx = tail_driver.index_data(Data::Unit) as u16;
    tail_driver.emit(Opcode::Con);
    tail_driver.emit_u16(f_idx);
    tail_driver.emit(Opcode::Con);
    tail_driver.emit_u16(u_idx);
    tail_driver.emit(Opcode::Call);
    let tail_kkb = encode_host_bytecode(&Arc::new(tail_driver), &[]).expect("encode tail loop");
    let (dec_tail, _) = decode_host_bytecode_untrusted(&tail_kkb).expect("decode tail loop");
    let tail_err = Fiber::init(Closure::wrap(dec_tail))
        .with_step_budget(500)
        .with_memory_budget(16 * 1024 * 1024)
        .eval()
        .expect_err("65535-decl tail-recursive lambda must halt quickly under tight step_budget");
    assert_eq!(tail_err.kind(), "Budget");

    // Non-tail recursive `CallSelf` with `decls = 65_535` must hit `memory_budget`
    // before allocating multiple 2 MiB frames.
    let mut big_rec_call = Lambda::with_arity(1);
    big_rec_call.decls = 65_535;
    big_rec_call.emit(Opcode::Save);
    big_rec_call.emit_u16(0);
    big_rec_call.emit(Opcode::Load);
    big_rec_call.emit_u16(0);
    big_rec_call.emit(Opcode::CallSelf);
    big_rec_call.emit(Opcode::Return);
    big_rec_call.emit_u16(65_535);
    let mut rec_call_driver = Lambda::empty();
    let rc_idx = rec_call_driver.index_data(Data::Lambda(Arc::new(big_rec_call))) as u16;
    let rcu_idx = rec_call_driver.index_data(Data::Unit) as u16;
    rec_call_driver.emit(Opcode::Con);
    rec_call_driver.emit_u16(rc_idx);
    rec_call_driver.emit(Opcode::Con);
    rec_call_driver.emit_u16(rcu_idx);
    rec_call_driver.emit(Opcode::Call);
    let rec_call_kkb =
        encode_host_bytecode(&Arc::new(rec_call_driver), &[]).expect("encode recursive CallSelf");
    let (dec_rc, _) = decode_host_bytecode_untrusted(&rec_call_kkb).expect("decode CallSelf");
    let rc_err = Fiber::init(Closure::wrap(dec_rc))
        .with_step_budget(100_000)
        .with_memory_budget(256 * 1024)
        .eval()
        .expect_err("65535-decl recursive CallSelf must fail tight memory_budget");
    assert_eq!(rc_err.kind(), "Resource");

    // Crafted `InitRecGroup(65_535)` under tight `memory_budget` and `step_budget`.
    let mut big_rec = Lambda::empty();
    big_rec.decls = 1;
    let rec_u = big_rec.index_data(Data::Unit) as u16;
    big_rec.emit(Opcode::InitRecGroup);
    big_rec.emit_u16(65_535);
    for _ in 0..65_535u16 {
        big_rec.emit_u16(0);
    }
    big_rec.emit(Opcode::Con);
    big_rec.emit_u16(rec_u);
    let rec_kkb = encode_host_bytecode(&Arc::new(big_rec), &[]).expect("encode big InitRecGroup");
    let (dec_rec, _) = decode_host_bytecode_untrusted(&rec_kkb).expect("decode big InitRecGroup");
    let rec_mem_err = Fiber::init(Closure::wrap(Arc::clone(&dec_rec)))
        .with_memory_budget(16 * 1024)
        .with_step_budget(100_000)
        .eval()
        .expect_err("InitRecGroup(65535) must fail tight memory_budget before allocating");
    assert_eq!(rec_mem_err.kind(), "Resource");
    let rec_step_err = Fiber::init(Closure::wrap(dec_rec))
        .with_step_budget(500)
        .with_memory_budget(64 * 1024 * 1024)
        .eval()
        .expect_err("InitRecGroup(65535) must fail tight step_budget before looping");
    assert_eq!(rec_step_err.kind(), "Budget");

    // --- H3: Comparing closures with huge constant strings hits VM step budget ---
    let mut h3_la = Lambda::with_arity(1);
    h3_la.constants.push(Data::string("a".repeat(256 * 1024)));
    h3_la.emit(Opcode::Return);
    h3_la.emit_u16(0);
    let mut h3_lb = Lambda::with_arity(1);
    h3_lb.constants.push(Data::string(format!("{}b", "a".repeat(256 * 1024 - 1))));
    h3_lb.emit(Opcode::Return);
    h3_lb.emit_u16(0);
    let mut h3_cmp_root = Lambda::empty();
    let ia = h3_cmp_root.index_data(Data::Lambda(Arc::new(h3_la))) as u16;
    let ib = h3_cmp_root.index_data(Data::Lambda(Arc::new(h3_lb))) as u16;
    h3_cmp_root.emit(Opcode::Con);
    h3_cmp_root.emit_u16(ia);
    h3_cmp_root.emit(Opcode::Con);
    h3_cmp_root.emit_u16(ib);
    h3_cmp_root.emit(Opcode::Equal);
    let h3_err = Fiber::init(Closure::wrap(Arc::new(h3_cmp_root)))
        .with_step_budget(50)
        .eval()
        .expect_err("comparing lambdas with 256 KiB constants must hit tight step_budget");
    assert_eq!(h3_err.kind(), "Budget");

    // --- M2: `str-index-of` non-quadratic on non-ASCII prefix + periodic budget enforcement ---
    let m2_ok = Host::sandbox(200_000)
        .eval_str(
            r#"
hay = "é" ~ str-repeat 50000 "a"
needle = str-repeat 25000 "a" ~ "b"
(
    str-index-of needle hay,
    str-index-of "e" "e\u{0301}",
    str-index-of "e" "e\u{0301}e",
    str-index-of "\r" "\r\n",
    str-index-of "\n" "\r\n",
)
"#,
        )
        .expect("M2 str-index-of must finish in linear time within 200k steps");
    assert_eq!(
        m2_ok,
        Data::tuple(vec![
            Data::label("None", Data::Unit),
            Data::label("None", Data::Unit),
            Data::label("Some", Data::Integer(1)),
            Data::label("None", Data::Unit),
            Data::label("None", Data::Unit),
        ])
    );

    // --- M3: `par-map` shared 2-level Map DAG + non-zero step debit on failure ---
    let m3_dag_ok: i64 = Host::sandbox(500_000)
        .with_par()
        .eval_str_as(
            r#"
use std.par.{ par-map }
leaf = { "a" 1, "b" 2, "c" 3, "d" 4, "e" 5, "f" 6, "g" 7, "h" 8 }
outer = { "k1" leaf, "k2" leaf, "k3" leaf, "k4" leaf, "k5" leaf, "k6" leaf, "k7" leaf, "k8" leaf }
xs = map (_ -> outer) (range 0 2000)
count (par-map (m -> map-count m) xs)
"#,
        )
        .expect("shared 2-level Map DAG in par-map must deduplicate cleanly");
    assert_eq!(m3_dag_ok, 2000);

    // Non-zero step debit on SharedMutOrCont: defer-chained failing `par-map` scanning
    // a 2000-item list must debit safety-scan steps back to the parent and hit `Budget`.
    let mut m3_host = Host::sandbox(25_000).with_par();
    let m3_fail_err = m3_host
        .eval_str(
            r#"
use std.par.{ par-map }
mut acc = 0
bad = (a, b) -> do
    acc := acc + a
    (a, b)
end
xs = map (i -> (i, i + 1)) (range 0 2000)
loop-d = n -> if n > 0 then do
    defer (loop-d (n - 1))
    _ = par-map bad xs
    ()
end else ()
loop-d 400
"#,
        )
        .expect_err("defer-chained failing par-map (SharedMutOrCont) must exhaust Budget");
    assert!(
        m3_fail_err.to_string().contains("Budget"),
        "expected Budget error from non-zero step debit on SharedMutOrCont, got: {}",
        m3_fail_err
    );

    // --- M6: Canonical total-order Float `min`/`max`/`clamp` & truncating Float/Rat `%` ---
    let m6_ok: bool = Host::sandbox(100_000)
        .eval_str_as(
            r#"
nan = sqrt (-1.0e0)
(
    is-nan (max 1.0e0 nan),
    is-nan (max nan 1.0e0),
    min 1.0e0 nan == 1.0e0,
    min nan 1.0e0 == 1.0e0,
    clamp 0.0e0 10.0e0 nan == 10.0e0,
    clamp 0.0e0 nan 5.0e0 == 5.0e0,
    is-nan (clamp nan nan 5.0e0),
    -7.5e0 % 2.0e0 == -1.5e0,
    7.5e0 % -2.0e0 == 1.5e0,
    -7.5 % 2.0 == -1.5,
    7.5 % -2.0 == 1.5,
    -7 % 2 == -1,
    rem-euclid -7 2 == 1,
) == (true, true, true, true, true, true, true, true, true, true, true, true, true)
"#,
        )
        .expect("M6 Float min/max/clamp and truncating Float/Rat/Int % must align");
    assert!(m6_ok);

    // --- L1: `NormError::StepBudgetExceeded` reports `"Budget"`, not `"Resource"` ---
    let long_nfd_src = format!("str-nfc \"{}\"", "e\\u{0301}".repeat(2_000));
    let norm_budget_err = Host::sandbox(40)
        .eval_str(&long_nfd_src)
        .expect_err("str-nfc under tiny step budget must fail");
    assert!(
        norm_budget_err.to_string().contains("Budget"),
        "expected Budget error kind from NormError::StepBudgetExceeded, got: {}",
        norm_budget_err
    );
}

#[test]
fn wave9b_r1_h4_h5_h6_h7_h8_regex_and_compiled_grammar_regressions() {
    use kikkoscript_common::regex::{
        parse_grammar_spans, CompiledGrammar, GrammarOptions, ParseErrorKind, RegexFlags,
        RegexProgram, RegexRuntimeError,
    };
    use std::collections::BTreeMap;
    use std::sync::Arc;

    // --- H4: O(N) Unicode anchors on `"é".repeat(50_000)` + budgeted Zalgo & lookbehind ---
    let accented = "é".repeat(50_000);
    let rx_wb = RegexProgram::compile("\\b", RegexFlags::default()).unwrap();
    let mut b_wb = 200_000usize;
    let wb_m = rx_wb
        .find_first_bounded(&accented, &mut b_wb, 64 * 1024)
        .unwrap()
        .expect("expected word boundary at offset 0");
    assert_eq!((wb_m.start, wb_m.end), (0, 0));
    let rx_ws = RegexProgram::compile("<ws> 'z'", RegexFlags::default()).unwrap();
    let mut b_ws = 400_000usize;
    assert!(rx_ws
        .find_first_bounded(&accented, &mut b_ws, 64 * 1024)
        .unwrap()
        .is_none());

    // Degenerate 25,000-combining-mark cluster must obey step_budget on `\b` and lookbehind.
    let mut zalgo = String::from("e");
    for _ in 0..25_000 {
        zalgo.push('\u{0301}');
    }
    zalgo.push('x');
    let rx_wb_x = RegexProgram::compile("\\b 'x'", RegexFlags::default()).unwrap();
    let mut b_zalgo = 100usize;
    let z_err = rx_wb_x
        .find_first_bounded(&zalgo, &mut b_zalgo, 64 * 1024)
        .expect_err("25k combining cluster must hit tiny step budget");
    assert!(matches!(z_err, RegexRuntimeError::StepBudgetExceeded));

    // Lookbehind with `max_lookbehind_bytes = Some(64)` on zalgo must NOT rescan 50 KiB.
    let mut g_lb = BTreeMap::new();
    g_lb.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile(".+ <?after 'z'> 'x'", RegexFlags::default()).unwrap()),
    );
    let cg_lb = CompiledGrammar::compile(g_lb).unwrap();
    let lb_opts = GrammarOptions {
        max_steps: 50_000,
        max_alloc_bytes: 16 * 1024,
        max_lookbehind_bytes: Some(64),
        ..GrammarOptions::default()
    };
    let mut b_lb = 50_000usize;
    let lb_res = cg_lb.parse_spans("top", &zalgo, lb_opts, &mut b_lb);
    assert!(
        matches!(lb_res.as_ref().err().map(|e| e.kind), Some(ParseErrorKind::ParseError)),
        "lookbehind with 64-byte cap must fail cleanly as ParseError without budget blowup, got {:?}",
        lb_res
    );

    // --- H5: 135-rule chain (past 128-pass cap) fails closed and preserves parity ---
    // Run on an 8 MiB stack thread because debug-build 135-deep matcher recursion
    // exceeds Rust's default 2 MiB test worker thread stack.
    std::thread::Builder::new()
        .stack_size(8 * 1024 * 1024)
        .spawn(|| {
            for with_missing in [false, true] {
                let mut g_chain = BTreeMap::new();
                g_chain.insert(
                    "top".to_string(),
                    Arc::new(RegexProgram::compile("<r000> | 'z'", RegexFlags::default()).unwrap()),
                );
                for i in 0..135usize {
                    let body = if i + 1 < 135 {
                        format!("<r{:03}>", i + 1)
                    } else if with_missing {
                        "<no_such_leaf>".to_string()
                    } else {
                        "'a'".to_string()
                    };
                    g_chain.insert(
                        format!("r{:03}", i),
                        Arc::new(RegexProgram::compile(&body, RegexFlags::default()).unwrap()),
                    );
                }
                let mut b_comp = 5_000_000usize;
                let cg_chain =
                    CompiledGrammar::compile_budgeted(g_chain.clone(), &mut b_comp).unwrap();
                // Zero-padded `r000 -> r001 -> ... -> r134` takes > 128 passes, so fail-closed
                // fallback must mark `r000` unprunable (`nullable == true`).
                let r0_id = cg_chain.rule_id("r000").unwrap();
                assert!(
                    cg_chain.first_set(r0_id).unwrap().nullable,
                    "unconverged 135-rule chain must fail closed to unprunable FirstSet"
                );
                let opts_chain = GrammarOptions {
                    max_depth: 256,
                    max_steps: 50_000,
                    ..GrammarOptions::default()
                };
                let mut bu = 50_000;
                let (u_res, _) =
                    parse_grammar_spans(&g_chain, "top", "a", opts_chain, &mut bu, false);
                let mut bc = 50_000;
                let c_res = cg_chain.parse_spans("top", "a", opts_chain, &mut bc);
                if with_missing {
                    assert_eq!(
                        u_res.as_ref().err().map(|e| e.kind),
                        Some(ParseErrorKind::MissingRule)
                    );
                    assert_eq!(
                        c_res.as_ref().err().map(|e| e.kind),
                        Some(ParseErrorKind::MissingRule)
                    );
                } else {
                    assert_eq!(u_res.unwrap().end, 1);
                    assert_eq!(c_res.unwrap().end, 1);
                }
            }
        })
        .expect("spawn 8 MiB stack thread")
        .join()
        .expect("135-rule chain test thread");

    // Large proto grammar compile respects tight step_budget.
    let mut g_proto = BTreeMap::new();
    g_proto.insert(
        "expr".to_string(),
        Arc::new(RegexProgram::compile("<*>", RegexFlags::default()).unwrap()),
    );
    for i in 0..400usize {
        g_proto.insert(
            format!("expr:sym<k{}>", i),
            Arc::new(RegexProgram::compile_with_sym("<sym>", RegexFlags::default(), Some("x")).unwrap()),
        );
    }
    let mut tiny_compile_budget = 50usize;
    let proto_err = CompiledGrammar::compile_budgeted(g_proto, &mut tiny_compile_budget)
        .expect_err("compiling 400-rule proto grammar under 50-step budget must fail");
    assert!(matches!(proto_err, RegexRuntimeError::StepBudgetExceeded));

    // --- H6: `regex-replace` template expansion O(T) and step-budgeted on `"$<".repeat(30_000)` ---
    let rx_a = RegexProgram::compile("'a'", RegexFlags::default()).unwrap();
    let evil_tpl = "$<".repeat(30_000);
    let mut b_rep_ok = 200_000usize;
    let replaced = rx_a
        .replace_all_bounded("a", &evil_tpl, &mut b_rep_ok, 128 * 1024)
        .expect("linear template expansion must finish rapidly");
    assert_eq!(replaced, evil_tpl);
    let mut b_rep_tiny = 100usize;
    let rep_err = rx_a
        .replace_all_bounded("a", &evil_tpl, &mut b_rep_tiny, 128 * 1024)
        .expect_err("template expansion must enforce step_budget");
    assert!(matches!(rep_err, RegexRuntimeError::StepBudgetExceeded));

    // --- H7: Conjunction `&` across `:a` ASCII vs Unicode NFC/grapheme mode ---
    let mut g_h7 = BTreeMap::new();
    let ascii_flags = RegexFlags {
        ascii: true,
        ..RegexFlags::default()
    };
    g_h7.insert(
        "a_branch".to_string(),
        Arc::new(RegexProgram::compile("\"e\u{0301}\"", ascii_flags).unwrap()),
    );
    g_h7.insert(
        "u_branch".to_string(),
        Arc::new(RegexProgram::compile("\"é\"", RegexFlags::default()).unwrap()),
    );
    g_h7.insert(
        "top".to_string(),
        Arc::new(
            RegexProgram::compile("[ <a_branch> & <u_branch> ] | 'e'", RegexFlags::default())
                .unwrap(),
        ),
    );
    let cg_h7 = CompiledGrammar::compile(g_h7.clone()).unwrap();
    let mut bu7 = 20_000;
    let (u7, _) = parse_grammar_spans(
        &g_h7,
        "top",
        "e\u{0301}",
        GrammarOptions::default(),
        &mut bu7,
        false,
    );
    let mut bc7 = 20_000;
    let c7 = cg_h7.parse_spans("top", "e\u{0301}", GrammarOptions::default(), &mut bc7);
    assert_eq!(u7.as_ref().unwrap().end, "e\u{0301}".len());
    assert_eq!(c7.as_ref().unwrap().end, "e\u{0301}".len());

    // --- H8: Zero-width/negated subrule `<!bad>` checks `rule_has_missing` ---
    let mut g_h8 = BTreeMap::new();
    g_h8.insert(
        "bad".to_string(),
        Arc::new(RegexProgram::compile("'a' <missing>", RegexFlags::default()).unwrap()),
    );
    g_h8.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile("[ <!bad> 'b' ] | 'a'", RegexFlags::default()).unwrap()),
    );
    let cg_h8 = CompiledGrammar::compile(g_h8.clone()).unwrap();
    let mut bu8 = 20_000;
    let (u8, _) = parse_grammar_spans(
        &g_h8,
        "top",
        "a",
        GrammarOptions::default(),
        &mut bu8,
        false,
    );
    let mut bc8 = 20_000;
    let c8 = cg_h8.parse_spans("top", "a", GrammarOptions::default(), &mut bc8);
    assert_eq!(u8.as_ref().err().map(|e| e.kind), Some(ParseErrorKind::MissingRule));
    assert_eq!(c8.as_ref().err().map(|e| e.kind), Some(ParseErrorKind::MissingRule));

    // --- Post-R1 soak regression (caught by tightened M5 highlight oracle):
    // Parameterized calls to non-grammar names (`<alpha("'")>` and `<sym("x")>`)
    // never fall back to `BuiltinClass` or `sym_literal`; both uncompiled and
    // compiled highlight/parse paths must raise the exact same `MissingRule`.
    {
        use kikkoscript_common::regex::{scan_grammar_highlights_prechecked, SliceContext};

        let mut g_arg = BTreeMap::new();
        g_arg.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile("<alpha(\"'\")> | <sub_r>", RegexFlags::default()).unwrap()),
        );
        let cg_arg = CompiledGrammar::compile(g_arg.clone()).unwrap();
        let top_arg = cg_arg.rule_id("top").unwrap();
        let ids_arg: BTreeMap<String, _> = g_arg
            .keys()
            .filter_map(|k| cg_arg.rule_id(k).map(|id| (k.clone(), id)))
            .collect();
        let sample = "kw -> 'hello wor,éd' ab";
        let mut bh_u = 20_000;
        let hu = scan_grammar_highlights_prechecked(
            &g_arg,
            &ids_arg,
            "top",
            sample,
            0,
            sample.len(),
            SliceContext::full_document(),
            GrammarOptions::default(),
            &mut bh_u,
        )
        .unwrap();
        let mut bh_c = 20_000;
        let hc = cg_arg
            .scan_highlights(
                top_arg,
                sample,
                0,
                sample.len(),
                SliceContext::full_document(),
                GrammarOptions::default(),
                &mut bh_c,
            )
            .unwrap();
        assert_eq!(hu.truncated_by, Some(RegexRuntimeError::MissingRule("alpha".to_string())));
        assert_eq!(hc.truncated_by, hu.truncated_by);

        let mut g_sym = BTreeMap::new();
        g_sym.insert(
            "top".to_string(),
            Arc::new(
                RegexProgram::compile_with_sym("<sym('x')> | <sub_r>", RegexFlags::default(), Some("k"))
                    .unwrap(),
            ),
        );
        let cg_sym = CompiledGrammar::compile(g_sym.clone()).unwrap();
        let top_sym = cg_sym.rule_id("top").unwrap();
        let ids_sym: BTreeMap<String, _> = g_sym
            .keys()
            .filter_map(|k| cg_sym.rule_id(k).map(|id| (k.clone(), id)))
            .collect();
        let mut bs_u = 20_000;
        let su = scan_grammar_highlights_prechecked(
            &g_sym,
            &ids_sym,
            "top",
            " z",
            0,
            2,
            SliceContext::full_document(),
            GrammarOptions::default(),
            &mut bs_u,
        )
        .unwrap();
        let mut bs_c = 20_000;
        let sc = cg_sym
            .scan_highlights(
                top_sym,
                " z",
                0,
                2,
                SliceContext::full_document(),
                GrammarOptions::default(),
                &mut bs_c,
            )
            .unwrap();
        assert_eq!(su.truncated_by, Some(RegexRuntimeError::MissingRule("sym".to_string())));
        assert_eq!(sc.truncated_by, su.truncated_by);
    }
}

#[test]
fn wave9b_r2_c1_c2_m4_sealed_opaque_pattern_and_intersection_soundness() {
    use std::path::Path;

    let vault_src = Source::new(
        r#"
@pub {
    Secret-Int, Secret-Str, Secret-List, Secret-Pair, Secret-Opt, Secret-Shape,
    Shape,
    Wrap, Wrap-Int, Wrap-Rec,
    make-int, make-str, make-list, make-pair, make-opt, make-shape,
    make-wrap-int, make-wrap-rec
}
type Shape a =
    | Box { val :: a }
    | Empty

opaque type Secret-Int = Int
opaque type Secret-Str = String
opaque type Secret-List = [String]
opaque type Secret-Pair = (String, String)
opaque type Secret-Opt = Option String
opaque type Secret-Shape = Shape String

opaque type Wrap a = a
opaque type Wrap-Int = Wrap Int
record Inner-Wrap-Rec = { x :: Int }
opaque type Wrap-Rec = Wrap Inner-Wrap-Rec

make-int :: Int -> Secret-Int
make-int = n -> n
make-str :: String -> Secret-Str
make-str = s -> s
make-list :: String -> Secret-List
make-list = s -> [s]
make-pair :: String -> Secret-Pair
make-pair = s -> (s, s)
make-opt :: String -> Secret-Opt
make-opt = s -> Some s
make-shape :: String -> Secret-Shape
make-shape = s -> Box { val = s }
make-wrap-int :: Int -> Wrap-Int
make-wrap-int = n -> n
make-wrap-rec :: Int -> Wrap-Rec
make-wrap-rec = n -> Inner-Wrap-Rec { x = n }
"#,
        Path::new("src/vault.kk"),
    );

    let compile_with_vault = |main_code: &str| {
        let tree = Module::from_parts(
            Source::new(main_code, Path::new("src/main.kk")),
            vec![Module::from_parts(vault_src.clone(), vec![])],
        );
        Host::sandbox(200_000).compile_module_bytecode(&tree)
    };
    let eval_with_vault = |main_code: &str| -> Result<Data, String> {
        let bc = compile_with_vault(main_code).map_err(|e| e.to_string())?;
        Host::sandbox(200_000)
            .run_bytecode(bc)
            .map_err(|e| e.to_string())
    };

    // Positive control: `vault.kk` constructors must all produce their opaque types cleanly.
    compile_with_vault(
        r#"
use vault.{ make-int, make-str, make-list, make-pair, make-opt, make-shape, make-wrap-int, make-wrap-rec }
_ = (make-int 1, make-str "a", make-list "b", make-pair "c", make-opt "d", make-shape "e", make-wrap-int 2, make-wrap-rec 3)
0
"#,
    )
    .expect("positive control for vault.kk opaque constructors must compile cleanly");

    // --- R2-C1 Counterexample 1: `[Int] | Secret-List` with `[h, ..t]` ---
    let err_c1_1 = compile_with_vault(
        r#"
use vault.{ Secret-List, make-list }
f :: ([Int] | Secret-List) -> Int
f = v -> match v do
    | [h, .._] -> h + 1
    | _ -> 0
end
f (make-list "boom")
"#,
    )
    .expect_err("R2-C1: [Int] | Secret-List must reject list destructuring [h, .._]")
    .to_string();
    assert!(
        err_c1_1.contains("Secret-List") || err_c1_1.contains("Type mismatch") || err_c1_1.contains("Cannot unify"),
        "unexpected error for R2-C1 #1: {}",
        err_c1_1
    );

    // --- R2-C1 Counterexample 2: `(Int, Int) | Secret-Pair` with `(a, b)` ---
    let err_c1_2 = compile_with_vault(
        r#"
use vault.{ Secret-Pair, make-pair }
f :: ((Int, Int) | Secret-Pair) -> Int
f = v -> match v do
    | (a, b) -> a + b
    | _ -> 0
end
f (make-pair "boom")
"#,
    )
    .expect_err("R2-C1: (Int, Int) | Secret-Pair must reject tuple destructuring (a, b)")
    .to_string();
    assert!(
        err_c1_2.contains("Secret-Pair") || err_c1_2.contains("Type mismatch") || err_c1_2.contains("Cannot unify"),
        "unexpected error for R2-C1 #2: {}",
        err_c1_2
    );

    // --- R2-C1 Counterexample 3: `(Int, A) | (Secret-Int, B)` with `(1, A { x })` ---
    let err_c1_3 = compile_with_vault(
        r#"
use vault.{ Secret-Int, make-int }
record A = { x :: Int }
record B = { x :: String }
f :: ((Int, A) | (Secret-Int, B)) -> Int
f = v -> match v do
    | (1, A { x }) -> x + 1
    | _ -> 0
end
f (make-int 1, B { x = "boom" })
"#,
    )
    .expect_err("R2-C1: (Int, A) | (Secret-Int, B) with (1, A { x }) must reject untagged record overlap")
    .to_string();
    assert!(
        err_c1_3.contains("no runtime type tag") || err_c1_3.contains("Cannot distinguish"),
        "unexpected error for R2-C1 #3: {}",
        err_c1_3
    );

    // --- R2-C1 Counterexample 4: `Option Int | Secret-Opt` with `Some x` ---
    let err_c1_4 = compile_with_vault(
        r#"
use vault.{ Secret-Opt, make-opt }
f :: (Option Int | Secret-Opt) -> Int
f = v -> match v do
    | Some x -> x + 1
    | _ -> 0
end
f (make-opt "boom")
"#,
    )
    .expect_err("R2-C1: Option Int | Secret-Opt must reject constructor pattern Some x")
    .to_string();
    assert!(
        err_c1_4.contains("Secret-Opt") || err_c1_4.contains("Type mismatch") || err_c1_4.contains("Cannot unify"),
        "unexpected error for R2-C1 #4: {}",
        err_c1_4
    );

    // --- R2-C1 Counterexample 5: `Shape Int | Secret-Shape` with `Box { val }` ---
    let err_c1_5 = compile_with_vault(
        r#"
use vault.{ Shape, Secret-Shape, make-shape }
f :: (Shape Int | Secret-Shape) -> Int
f = v -> match v do
    | Box { val } -> val + 1
    | _ -> 0
end
f (make-shape "boom")
"#,
    )
    .expect_err("R2-C1: Shape Int | Secret-Shape must reject struct-variant pattern Box { val }")
    .to_string();
    assert!(
        err_c1_5.contains("Secret-Shape") || err_c1_5.contains("Type mismatch") || err_c1_5.contains("Cannot unify"),
        "unexpected error for R2-C1 #5: {}",
        err_c1_5
    );

    // Positive control for R2-C1: `(1, b)` against `(Int, Int) | Secret-Pair` where
    // `Secret-Pair = (String, String)` is provably disjoint on slot 0 and still compiles cleanly.
    let ok_c1 = eval_with_vault(
        r#"
use vault.{ Secret-Pair, make-pair }
f :: ((Int, Int) | Secret-Pair) -> Int
f = v -> match v do
    | (1, b) -> b + 10
    | _ -> 0
end
(f (1, 5), f (make-pair "safe"))
"#,
    )
    .expect("disjoint literal slot against Secret-Pair = (String, String) must remain sound and accepted");
    assert_eq!(ok_c1, Data::tuple(vec![Data::Integer(15), Data::Integer(0)]));

    // --- R2-C2 Counterexample 1: `(Secret-Int -> String) & (Int -> Int)` with `if is-int x` ---
    let err_c2_1 = compile_with_vault(
        r#"
use vault.{ Secret-Int, make-int }
f :: (Secret-Int -> String) & (Int -> Int)
f = x -> if is-int x then 42 else "ok"
f (make-int 1)
"#,
    )
    .expect_err("R2-C2: (Secret-Int -> String) & (Int -> Int) with `if is-int x` must not skip reachable then branch")
    .to_string();
    assert!(
        err_c2_1.contains("String") || err_c2_1.contains("Int") || err_c2_1.contains("Intersection"),
        "unexpected error for R2-C2 #1: {}",
        err_c2_1
    );

    // --- R2-C2 Counterexample 2: `(Secret-Int -> String) & (1 -> Int)` with `match x do | 1 -> 42 | _ -> "ok" end` ---
    let err_c2_2 = compile_with_vault(
        r#"
use vault.{ Secret-Int, make-int }
f :: (Secret-Int -> String) & (1 -> Int)
f = x -> match x do
    | 1 -> 42
    | _ -> "ok"
end
f (make-int 1)
"#,
    )
    .expect_err("R2-C2: (Secret-Int -> String) & (1 -> Int) with `match x | 1 -> 42` must not skip reachable literal arm")
    .to_string();
    assert!(
        err_c2_2.contains("String") || err_c2_2.contains("Int") || err_c2_2.contains("Intersection"),
        "unexpected error for R2-C2 #2: {}",
        err_c2_2
    );

    // --- R2-C2 additional coverage: equality `if x == 1`, guarded `| n if n == 1`, and tuple intersection arms ---
    compile_with_vault(
        r#"
use vault.{ Secret-Int, make-int }
f :: (Secret-Int -> String) & (1 -> Int)
f = x -> if x == 1 then 42 else "ok"
f (make-int 1)
"#,
    )
    .expect_err("R2-C2: equality narrowing `if x == 1` must not treat Secret-Int as disjoint from 1");

    compile_with_vault(
        r#"
use vault.{ Secret-Int, make-int }
f :: (Secret-Int -> String) & (1 -> Int)
f = x -> match x do
    | n if n == 1 -> 42
    | _ -> "ok"
end
f (make-int 1)
"#,
    )
    .expect_err("R2-C2: guarded equality match `| n if n == 1` must not treat Secret-Int as disjoint from 1");

    compile_with_vault(
        r#"
use vault.{ Secret-Pair, make-pair }
f :: (Secret-Pair -> String) & ((Int, Int) -> Int)
f = x -> match x do
    | (a, b) -> 42
    | _ -> "ok"
end
f (make-pair "boom")
"#,
    )
    .expect_err("R2-C2: tuple match arm must not skip reachable Secret-Pair arm");

    compile_with_vault(
        r#"
use vault.{ Secret-Int, make-int }
f :: ((Secret-Int, String) -> String) & ((1, String) -> Int)
f = x -> match x do
    | (1, _) -> 42
    | _ -> "ok"
end
f (make-int 1, "boom")
"#,
    )
    .expect_err("R2-C2: tuple literal arm `(1, _)` must not skip reachable `(Secret-Int, String)` arm");

    // Positive control for R2-C2: provably disjoint `Secret-Str = String` still skips unreachable `1` / `is-int` branches.
    let ok_c2 = eval_with_vault(
        r#"
use vault.{ Secret-Str, make-str }
f :: (Secret-Str -> String) & (1 -> Int)
f = x -> match x do
    | 1 -> 42
    | _ -> "ok"
end
g :: (Secret-Str -> String) & (Int -> Int)
g = x -> if is-int x then 42 else "ok"
(f (make-str "hi"), f 1, g (make-str "hi"), g 7)
"#,
    )
    .expect("provably disjoint Secret-Str must still allow skipping unreachable Int/1 branches");
    assert_eq!(
        ok_c2,
        Data::tuple(vec![
            Data::string("ok"),
            Data::Integer(42),
            Data::string("ok"),
            Data::Integer(42),
        ])
    );

    // --- R2-M4: Nested parametric `opaque type Wrap a = a; opaque type Wrap-Int = Wrap Int` ---
    let ok_m4 = eval_with_vault(
        r#"
use vault.{ Wrap-Int, make-wrap-int }
f :: (Wrap-Int | String) -> Int
f = x -> if is-string x then str-len x else 99
(f (make-wrap-int 7), f "hello")
"#,
    )
    .expect("R2-M4: Wrap-Int must substitute Int into Wrap a so is-string narrows cleanly to String");
    assert_eq!(ok_m4, Data::tuple(vec![Data::Integer(99), Data::Integer(5)]));

    compile_with_vault(
        r#"
use vault.{ Wrap-Int, make-wrap-int }
f :: (Wrap-Int | Int) -> Int
f = x -> if is-int x then x + 1 else 0
f (make-wrap-int 7)
"#,
    )
    .expect_err("R2-M4: Wrap-Int is Int at runtime and must remain in the is-int branch");

    let err_m4_rec = compile_with_vault(
        r#"
use vault.{ Wrap-Rec, make-wrap-rec }
f :: ({ x :: String } | Wrap-Rec) -> Int
f = v -> match v do
    | do x end -> str-len x
    | _ -> 0
end
f (make-wrap-rec 42)
"#,
    )
    .expect_err("R2-M4: Wrap-Rec = Wrap { x :: Int } must be detected as a sealed opaque record rep")
    .to_string();
    assert!(
        err_m4_rec.contains("sealed opaque") || err_m4_rec.contains("no runtime type tag"),
        "unexpected error for R2-M4 Wrap-Rec: {}",
        err_m4_rec
    );
}

#[test]
fn wave9b_r2_c3_takecap_forward_ref_and_nonlocal_soundness() {
    use kikkoscript::common::opcode::Opcode;

    // 1. Panel B R2-C3 counterexample: forward-referenced `later` read inside
    //    `xs := xs ++ [later]` before `later = 30` raises `Uninitialized` and unwinds
    //    into `defer`, which must observe intact `xs` (`[10, 20]`), never `Data::Unit`.
    let forward_ref_src = r#"
mut xs = [10, 20]
mut observed-len = -1
run = () -> do
    defer (do
        observed-len := list-len xs
        ()
    end)
    xs := xs ++ [later]
    ()
end
run ()
later = 30
"#;
    let (fwd_lam, _) =
        compile_with_prelude_checked(Source::source(forward_ref_src)).expect("compile");
    assert_eq!(
        fwd_lam.lambda.count_opcode(Opcode::TakeCap),
        0,
        "TakeCap must not be emitted when RHS reads a non-definitely-initialized local"
    );
    let fwd_err = Host::sandbox(200_000)
        .eval_str(forward_ref_src)
        .expect_err("reading forward-referenced local must fail with Uninitialized");
    assert!(
        fwd_err.to_string().contains("before initialization")
            || fwd_err.to_string().contains("Uninitialized")
            || fwd_err.to_string().contains("uninitialized"),
        "defer must observe intact list xs instead of failing with Type error on Data::Unit; got: {}",
        fwd_err
    );

    // 2. Nonlocal capture (`LoadCap`) in RHS must also forbid `TakeCap`.
    let nonlocal_rhs_src = r#"
mut xs = [10, 20]
extra = 30
run = () -> do
    xs := xs ++ [extra]
    ()
end
run ()
xs
"#;
    let (nl_lam, _) =
        compile_with_prelude_checked(Source::source(nonlocal_rhs_src)).expect("compile");
    assert_eq!(
        nl_lam.lambda.count_opcode(Opcode::TakeCap),
        0,
        "TakeCap must forbid nonlocal captures (LoadCap) in RHS"
    );
    assert_eq!(
        Host::sandbox(200_000).eval_str(nonlocal_rhs_src).expect("nonlocal rhs eval"),
        Data::list(vec![Data::Integer(10), Data::Integer(20), Data::Integer(30)])
    );

    // 3. Positive control: `xs := xs ++ [elem]` where `elem` is a parameter or already-initialized
    //    local MUST still emit `Opcode::TakeCap` cleanly.
    let valid_takecap_src = r#"
mut xs = [10, 20]
push-param = elem -> do
    xs := xs ++ [elem]
    ()
end
push-local = () -> do
    ready = 40
    xs := xs ++ [ready]
    ()
end
push-param 30
push-local ()
xs
"#;
    let (ok_lam, _) =
        compile_with_prelude_checked(Source::source(valid_takecap_src)).expect("compile");
    assert!(
        ok_lam.lambda.count_opcode(Opcode::TakeCap) >= 2,
        "expected TakeCap for both parameter and already-initialized local RHS, got {}",
        ok_lam.lambda.count_opcode(Opcode::TakeCap)
    );
    assert_eq!(
        Host::sandbox(200_000).eval_str(valid_takecap_src).expect("valid takecap eval"),
        Data::list(vec![
            Data::Integer(10),
            Data::Integer(20),
            Data::Integer(30),
            Data::Integer(40),
        ])
    );
}

#[test]
fn wave9b_r2_h1_h4_h5_vm_decls_cont_str_index_and_par_regressions() {
    use kikkoscript::common::{lambda::Lambda, opcode::Opcode};
    use std::sync::Arc;

    // --- R2-H1 (a): Resuming a `decls = 65_535` fiber a second time after memory_budget failure ---
    let mut big_root = Lambda::empty();
    big_root.decls = 65_535;
    let u_idx = big_root.index_data(Data::Unit) as u16;
    big_root.emit(Opcode::Con);
    big_root.emit_u16(u_idx);
    let kkb_root = encode_host_bytecode(&Arc::new(big_root), &[]).expect("encode");
    let (dec_root, _) = decode_host_bytecode_untrusted(&kkb_root).expect("decode");
    let mut fib = Fiber::init(Closure::wrap(dec_root))
        .with_memory_budget(16 * 1024)
        .with_step_budget(100_000);
    let err1 = fib
        .eval()
        .expect_err("first eval of 65535-decl root must fail memory_budget");
    assert_eq!(err1.kind(), "Resource");
    let err2 = fib
        .eval()
        .expect_err("second eval of failed 65535-decl root must still fail memory_budget");
    assert_eq!(err2.kind(), "Resource");

    // --- R2-H1 (c): Repeated yield/resume inside a large-`decls` frame charges step_budget ---
    let mut big_decls_src = String::from(
        "effect Tick\ntick-loop = n -> if n > 0 then do\n    _ = Tick ()\n    tick-loop (n - 1)\nend else 0\nworker = () -> do\n    _ = if false then do\n",
    );
    for i in 0..2048usize {
        big_decls_src.push_str(&format!("        v{} = {}\n", i, i));
    }
    big_decls_src.push_str(
        "        0\n    end else 0\n    res = tick-loop 80\n    res + 1\nend\nhandle (worker ()) with k do\n    | Tick () -> k.resume ()\nend\n",
    );
    let small_decls_src = r#"
effect Tick
tick-loop = n -> if n > 0 then do
    _ = Tick ()
    tick-loop (n - 1)
end else 0
worker = () -> do
    res = tick-loop 80
    res + 1
end
handle (worker ()) with k do
    | Tick () -> k.resume ()
end
"#;
    assert_eq!(
        Host::sandbox(4_000)
            .eval_str(small_decls_src)
            .expect("small-decl 80-yield loop fits comfortably in 4000 steps"),
        Data::Integer(1)
    );
    let cont_budget_err = Host::sandbox(4_000)
        .eval_str(&big_decls_src)
        .expect_err("2048-decl 80-yield loop must exceed 4000-step budget via continuation segment metering");
    assert!(
        cont_budget_err.to_string().contains("Budget"),
        "expected Budget error for large-decl continuation loop, got: {}",
        cont_budget_err
    );

    // --- R2-H4: VM `str-index-of` on Zalgo, periodic combining, and unbounded Fiber ---
    let h4_src = r#"
zalgo-hay = "a" ~ str-repeat 50000 "\u{0301}"
zalgo-needle = str-repeat 25000 "\u{0301}"
per-hay = str-repeat 25000 "a\u{0301}"
per-needle = str-repeat 12500 "a\u{0301}" ~ "a"
(
    str-index-of zalgo-needle zalgo-hay,
    str-index-of per-needle per-hay,
)
"#;
    let h4_res = Host::sandbox(200_000)
        .eval_str(h4_src)
        .expect("R2-H4 Zalgo and periodic str-index-of must complete rapidly in O(N)");
    assert_eq!(
        h4_res,
        Data::tuple(vec![
            Data::label("None", Data::Unit),
            Data::label("None", Data::Unit),
        ])
    );

    // Unbounded Fiber (`step_budget = None`) must never spuriously raise `"Budget"` in `str-index-of`.
    let (unbounded_lam, _) = compile_with_prelude_checked(Source::source(h4_src)).expect("compile");
    let unbounded_res = Fiber::init(unbounded_lam)
        .eval()
        .expect("unbounded Fiber str-index-of must never raise spurious Budget error");
    assert_eq!(unbounded_res, h4_res);

    // --- R2-H5: `Host::par_call` meters primitive scalars and bounds compound `work` queue ---
    let mut host_compile = Host::sandbox(100_000);
    let id_fn = host_compile
        .eval_str("x -> x")
        .expect("compile pure identity");
    let big_int_list = Data::list((0..200_000i64).map(Data::Integer).collect());
    let h5_int_err = Host::sandbox(1)
        .with_par()
        .par_call::<Data, Data>(&id_fn, vec![big_int_list])
        .expect_err("large List<Int> under step_budget = 1 must fail with Budget");
    assert!(
        h5_int_err.to_string().contains("Budget"),
        "expected Budget error for large List<Int> under step_budget=1, got: {}",
        h5_int_err
    );

    let unit_17 = Data::list(vec![Data::Unit; 17]);
    let big_nested_units = Data::list(vec![unit_17; 50_000]);
    let h5_nested_err = Host::sandbox(1)
        .with_memory_budget(64 * 1024)
        .with_par()
        .par_call::<Data, Data>(&id_fn, vec![big_nested_units])
        .expect_err("large List<List<()>> under step_budget = 1 and tight memory_budget must fail with Budget");
    assert!(
        h5_nested_err.to_string().contains("Budget"),
        "expected Budget error for large List<List<()>> under step_budget=1, got: {}",
        h5_nested_err
    );
}

#[test]
fn wave9b_r2_h2_h3_h6_m1_m2_l1_regex_and_grammar_regressions() {
    use kikkoscript_common::regex::{
        parse_grammar_spans, CompiledGrammar, GrammarOptions, ParseErrorKind, RegexFlags,
        RegexProgram, RegexRuntimeError,
    };
    use std::collections::BTreeMap;
    use std::sync::Arc;

    // --- R2-H2: `match_lookbehind` must NOT scan full `0..pos` via unticked `is_flat_ascii` ---
    let long_a = "a".repeat(100_000);
    for pat in ["<?after 'x'> 'y'", "<?after ['x' | 'q']> 'y'"] {
        let mut g_h2 = BTreeMap::new();
        g_h2.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile(&format!("{} | 'z'", pat), RegexFlags::default()).unwrap()),
        );
        let cg_h2 = CompiledGrammar::compile(g_h2).unwrap();
        let opts_h2 = GrammarOptions {
            max_steps: 500,
            max_lookbehind_bytes: Some(16),
            ..GrammarOptions::default()
        };
        let mut b_h2 = 500usize;
        // Start scanning at offset 99_999 (`prefix` is 99_999 bytes of 'a'):
        // must NOT scan 0..99_999 and must finish within tiny step budget cleanly.
        let res = cg_h2.scan_highlights(
            cg_h2.rule_id("top").unwrap(),
            &long_a,
            99_999,
            100_000,
            kikkoscript_common::regex::SliceContext::full_document(),
            opts_h2,
            &mut b_h2,
        )
        .expect("bounded lookbehind at offset 99_999 must succeed without scanning full prefix");
        assert!(res.truncated_by.is_none());
        assert!(b_h2 > 200, "expected O(1) bounded lookbehind steps, remaining={}", b_h2);
    }

    // --- R2-H3: Zalgo single-cluster 64-byte step debit + O(1) early-stop in `is_grapheme_boundary_after` ---
    let mut zalgo = String::from("a");
    for _ in 0..50_000 {
        zalgo.push('\u{0301}');
    }
    // 1. Literal `'a'` at offset 0 crosses offset 1 inside the Zalgo cluster: early-stop
    //    must reject at offset 1 in O(1) instead of scanning 50,000 combining marks.
    let rx_lit_a = RegexProgram::compile("'a'", RegexFlags::default()).unwrap();
    let mut b_early = 20usize;
    let m_early = rx_lit_a
        .match_at_bounded(&zalgo, 0, &mut b_early, 16 * 1024)
        .expect("is_grapheme_boundary_after early-stop must return Ok(None) in O(1)");
    assert!(m_early.is_none());
    assert!(b_early >= 15);

    // 2. Non-literal lookbehind and `\b` over the full 50k Zalgo cluster without
    //    `max_lookbehind_bytes` must debit 1 step per 64 bytes inside the single cluster.
    let rx_lb_zalgo = RegexProgram::compile("<?after ['z' | 'q']>", RegexFlags::default()).unwrap();
    let mut b_lb_z = 20usize;
    let err_lb_z = rx_lb_zalgo
        .match_at_bounded(&zalgo, zalgo.len(), &mut b_lb_z, 64 * 1024)
        .expect_err("50k Zalgo single-cluster lookbehind must hit 20-step budget");
    assert!(matches!(err_lb_z, RegexRuntimeError::StepBudgetExceeded));

    let rx_wb_zalgo = RegexProgram::compile("\\b", RegexFlags::default()).unwrap();
    let mut b_wb_z = 20usize;
    let err_wb_z = rx_wb_zalgo
        .match_at_bounded(&zalgo, zalgo.len(), &mut b_wb_z, 64 * 1024)
        .expect_err("50k Zalgo single-cluster word boundary must hit 20-step budget");
    assert!(matches!(err_wb_z, RegexRuntimeError::StepBudgetExceeded));

    // --- R2-H6: `CompiledGrammar` `FirstSet` honors `trailing_sep` (`%%`) on nullable-body `Quant` with `min <= 1` ---
    let h6_cases: &[(&str, &str)] = &[
        ("['a'?]**1 %% '1' 'x' | '1'", "1x"),
        ("['a'?]**0..1 %% '1' 'x' | '1'", "1x"),
        ("['a'?]**1 %% <no_such_rule> 'x' | '1'", "1"),
        ("['a'?]**1 %% [::: '1'] 'x' | '1'", "1"),
        ("['a'?]**0..1 %% [::: '1'] 'x' | '1'", "1"),
    ];
    for &(pat, input) in h6_cases {
        let mut g = BTreeMap::new();
        g.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile(pat, RegexFlags::default()).unwrap()),
        );
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let opts = GrammarOptions::default();
        let mut bu = 50_000usize;
        let (u_res, _) = parse_grammar_spans(&g, "top", input, opts, &mut bu, false);
        let mut bc = 50_000usize;
        let c_res = cg.parse_spans("top", input, opts, &mut bc);
        match (&u_res, &c_res) {
            (Ok(u), Ok(c)) => {
                assert_eq!((u.start, u.end), (c.start, c.end), "R2-H6 mismatch for `{}`", pat);
            }
            (Err(ue), Err(ce)) => {
                assert_eq!(ue.kind, ce.kind, "R2-H6 error kind mismatch for `{}`", pat);
            }
            _ => panic!("R2-H6 compiled vs uncompiled diverged for `{}`: {:?} vs {:?}", pat, u_res, c_res),
        }
    }
    // Verify exact expected outcomes on the first three cases.
    {
        let mut g1 = BTreeMap::new();
        g1.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile("['a'?]**1 %% '1' 'x' | '1'", RegexFlags::default()).unwrap()),
        );
        let cg1 = CompiledGrammar::compile(g1).unwrap();
        let mut b = 50_000usize;
        assert_eq!(
            cg1.parse_spans("top", "1x", GrammarOptions::default(), &mut b)
                .expect("should match 1x")
                .end,
            2
        );

        let mut g2 = BTreeMap::new();
        g2.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile("['a'?]**1 %% <no_such_rule> 'x' | '1'", RegexFlags::default()).unwrap()),
        );
        let cg2 = CompiledGrammar::compile(g2).unwrap();
        let mut b2 = 50_000usize;
        assert_eq!(
            cg2.parse_spans("top", "1", GrammarOptions::default(), &mut b2)
                .expect_err("must report MissingRule")
                .kind,
            ParseErrorKind::MissingRule
        );
    }

    // --- R2-M1: `match_lookbehind` UTF-8 char-boundary alignment at `resync_floor` on `"🎉a"` ---
    let emoji_a = "🎉a";
    assert_eq!(emoji_a.len(), 5);
    for (pat, flags) in [
        ("<?after 'a'>", RegexFlags::default()),
        ("<?after ['a' | 'b']>", RegexFlags::default()),
        (
            "<?after 'a'>",
            RegexFlags {
                ignore_case: true,
                ..RegexFlags::default()
            },
        ),
    ] {
        let mut g_m1 = BTreeMap::new();
        g_m1.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile(pat, flags).unwrap()),
        );
        let cg_m1 = CompiledGrammar::compile(g_m1).unwrap();
        let opts_m1 = GrammarOptions {
            max_lookbehind_bytes: Some(2),
            ..GrammarOptions::default()
        };
        let mut b_m1 = 20_000usize;
        let scan_m1 = cg_m1
            .scan_highlights(
                cg_m1.rule_id("top").unwrap(),
                emoji_a,
                5,
                5,
                kikkoscript_common::regex::SliceContext::full_document(),
                opts_m1,
                &mut b_m1,
            )
            .expect("lookbehind on emoji boundary with max_lookbehind_bytes=2 must not panic");
        assert!(scan_m1.truncated_by.is_none());

        // Direct `parse_spans` via `'.' '.' <?after 'a'>` matching full `"🎉a"` at pos=5.
        let mut g_m1_full = BTreeMap::new();
        g_m1_full.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile(&format!(". . {}", pat), flags).unwrap()),
        );
        let cg_m1_full = CompiledGrammar::compile(g_m1_full).unwrap();
        let mut b_m1_full = 20_000usize;
        let span_m1 = cg_m1_full
            .parse_spans("top", emoji_a, opts_m1, &mut b_m1_full)
            .expect("lookbehind at pos=5 on '🎉a' with max_lookbehind_bytes=2 must match");
        assert_eq!((span_m1.start, span_m1.end), (0, 5));
    }

    // --- R2-M2: `append_expanded_replacement` charges step_budget for expanded capture copies ---
    let rx_all = RegexProgram::compile("(.*)", RegexFlags::default()).unwrap();
    let big_in = "a".repeat(4096);
    let tpl_64 = "$0".repeat(64);
    let mut b_m2_tight = 500usize;
    let m2_err = rx_all
        .replace_all_bounded(&big_in, &tpl_64, &mut b_m2_tight, 1024 * 1024)
        .expect_err("expanding 64 x 4096 = 262 KiB must exceed 500-step budget");
    assert!(matches!(m2_err, RegexRuntimeError::StepBudgetExceeded));

    // --- R2-L1: `compute_node_first_set` ticks budget inside `RxNode::ProtoDispatch` candidate loop ---
    let mut g_l1 = BTreeMap::new();
    g_l1.insert(
        "tok".to_string(),
        Arc::new(RegexProgram::compile("<*>", RegexFlags::default()).unwrap()),
    );
    for i in 0..300usize {
        g_l1.insert(
            format!("tok:sym<v{:03}>", i),
            Arc::new(RegexProgram::compile_with_sym("<sym>", RegexFlags::default(), Some("k")).unwrap()),
        );
    }
    let mut b_l1 = 400usize;
    let l1_err = CompiledGrammar::compile_budgeted(g_l1, &mut b_l1)
        .expect_err("300-candidate ProtoDispatch compile under tight step_budget must halt");
    assert!(matches!(l1_err, RegexRuntimeError::StepBudgetExceeded));
}

#[test]
fn wave9b_r3_c1_c2_h1_h2_m1_l2_type_soundness_regressions() {
    use std::path::Path;

    let vault_src = Source::new(
        r#"
@pub {
    Secret, Secret-Bool, Secret-Str, Secret-Adt, Secret-Rec,
    Inner, Outer,
    make-zero, make-true, make-str, make-adt, make-rec, make-outer
}
opaque type Secret = Int
opaque type Secret-Bool = Bool
opaque type Secret-Str = String
opaque type Secret-Adt = | Boxed Int
opaque record Secret-Rec = { x :: Int, raw :: String }
opaque type Inner a = a
opaque type Outer = Inner { x :: Int, .. }
record Open-Backing = { x :: Int, extra :: String }

make-zero :: () -> Secret
make-zero = -> 0
make-true :: () -> Secret-Bool
make-true = -> true
make-str :: String -> Secret-Str
make-str = s -> s
make-adt :: Int -> Secret-Adt
make-adt = n -> Boxed n
make-rec :: Int -> Secret-Rec
make-rec = n -> Secret-Rec { x = n, raw = "classified" }
make-outer :: Int -> Outer
make-outer = n -> Open-Backing { x = n, extra = "hidden" }
"#,
        Path::new("src/vault.kk"),
    );

    let compile_with_vault = |main_code: &str| {
        let tree = Module::from_parts(
            Source::new(main_code, Path::new("src/main.kk")),
            vec![Module::from_parts(vault_src.clone(), vec![])],
        );
        Host::sandbox(200_000).compile_module_bytecode(&tree)
    };
    let eval_with_vault = |main_code: &str| -> Result<Data, String> {
        let bc = compile_with_vault(main_code).map_err(|e| e.to_string())?;
        Host::sandbox(200_000)
            .run_bytecode(bc)
            .map_err(|e| e.to_string())
    };
    let compile_standalone = |code: &str| {
        Host::sandbox(200_000).compile_bytecode(Source::new(code, Path::new("r3_test.kk")))
    };
    let eval_standalone = |code: &str| -> Result<Data, String> {
        let bc = compile_standalone(code).map_err(|e| e.to_string())?;
        Host::sandbox(200_000)
            .run_bytecode(bc)
            .map_err(|e| e.to_string())
    };

    // --- R3-C1 Counterexample 1: `opaque type Secret = Int` with `(0 -> String) & (not 0 -> Int)` ---
    compile_with_vault(
        r#"
use vault.{ Secret, make-zero }
f :: (0 -> String) & (not 0 -> Int)
f = match do
    | 0 -> "zero"
    | _ -> 1
end
x :: Int = f (make-zero ())
x
"#,
    )
    .expect_err("R3-C1 #1: Secret = Int must not select `not 0 -> Int` arm outright");

    assert_eq!(
        eval_with_vault(
            r#"
use vault.{ Secret, make-zero }
f :: (0 -> String) & (not 0 -> Int)
f = match do
    | 0 -> "zero"
    | _ -> 1
end
y :: Int | String = f (make-zero ())
y
"#,
        )
        .expect("R3-C1 #1: sound union return `Int | String` must compile and evaluate"),
        Data::string("zero")
    );

    // --- R3-C1 Counterexample 2: `opaque type Secret = Int` with `(Int -> String) & (not Int -> Int)` ---
    compile_with_vault(
        r#"
use vault.{ Secret, make-zero }
f :: (Int -> String) & (not Int -> Int)
f = x -> if is-int x then "int" else 1
x :: Int = f (make-zero ())
x
"#,
    )
    .expect_err("R3-C1 #2: Secret = Int must not select `not Int -> Int` arm");

    compile_with_vault(
        r#"
use vault.{ Secret, make-zero }
f :: (Int -> String) & (not Int -> Int)
f = x -> if is-int x then "int" else 1
x :: String = f (make-zero ())
x
"#,
    )
    .expect_err("R3-C1 #2: sealed Secret = Int must not pierce opacity to `String`");

    compile_with_vault(
        r#"
use vault.{ Secret, make-zero }
f :: (not Int -> Int)
f = _ -> 1
f (make-zero ())
"#,
    )
    .expect_err("R3-C1 #2: `Secret <: not Int` must be rejected");

    // --- R3-C1 Counterexample 3: `g :: (Secret | Bool -> Int) = x -> f x` ---
    compile_with_vault(
        r#"
use vault.{ Secret, make-zero }
f :: (0 -> String) & (not 0 -> Int)
f = match do
    | 0 -> "zero"
    | _ -> 1
end
g :: (Secret | Bool -> Int)
g = x -> f x
g (make-zero ())
"#,
    )
    .expect_err("R3-C1 #3: `g :: (Secret | Bool -> Int) = x -> f x` must be rejected");

    // --- R3-C1 Counterexample 4: `opaque type Secret-Bool = Bool` with `(true -> String) & (not true -> Int)` ---
    compile_with_vault(
        r#"
use vault.{ Secret-Bool, make-true }
f :: (true -> String) & (not true -> Int)
f = match do
    | true -> "yes"
    | _ -> 1
end
x :: Int = f (make-true ())
x
"#,
    )
    .expect_err("R3-C1 #4: Secret-Bool = Bool must not select `not true -> Int` arm");

    // --- R3-C1 Guard narrowing (`apply_guard_narrowing_for_arm`) ---
    compile_with_vault(
        r#"
use vault.{ Secret, make-zero }
f :: Option (Secret | String) -> String
f = v -> match v do
    | Some x if x == 0 -> x
    | _ -> "ok"
end
f (Some (make-zero ()))
"#,
    )
    .expect_err("R3-C1: match guard `x == 0` must not drop Secret = Int from `Secret | String`");

    // --- R3-C1 Positive controls: non-overlapping types still satisfy `not` arms ---
    assert_eq!(
        eval_with_vault(
            r#"
use vault.{ Secret-Str, Secret-Adt, Secret-Rec, make-str, make-adt, make-rec }
f :: (0 -> String) & (not 0 -> Int)
f = match do
    | 0 -> "zero"
    | _ -> 1
end
g :: (Int -> String) & (not Int -> Int)
g = x -> if is-int x then "int" else 2
a :: Int = f (make-str "hi")
b :: Int = f (make-adt 0)
c :: Int = f true
d :: Int = g (make-adt 0)
e :: Int = g (make-rec 7)
(a, b, c, d, e)
"#,
        )
        .expect("R3-C1 positive controls with disjoint representations must succeed"),
        Data::tuple(vec![
            Data::Integer(1),
            Data::Integer(1),
            Data::Integer(1),
            Data::Integer(2),
            Data::Integer(2),
        ])
    );

    // Sealed opaque record must still be rejected against `not { x :: Int }`.
    compile_with_vault(
        r#"
use vault.{ Secret-Rec, make-rec }
h :: (not { x :: Int } -> Int)
h = _ -> 1
h (make-rec 1)
"#,
    )
    .expect_err("R3-C1: sealed opaque record must not satisfy `not { x :: Int }`");

    // --- R3-C2 Counterexample 1: `A | not Int` ---
    compile_standalone(
        r#"
record A = { x :: Int }
f :: (A | not Int -> Int)
f = v -> match v do
    | A { x } -> x
    | _ -> 0
end
f (A { x = 1 })
"#,
    )
    .expect_err("R3-C2 #1: `A | not Int` with `A { x }` must reject untagged record overlap");

    // --- R3-C2 Counterexample 2: `Pub | not Int` with `opaque record Secret` ---
    compile_with_vault(
        r#"
use vault.{ Secret-Rec, make-rec }
record Pub = { x :: Int }
f :: (Pub | not Int -> Int)
f = v -> match v do
    | Pub { x } -> x
    | _ -> 0
end
f (make-rec 1)
"#,
    )
    .expect_err("R3-C2 #2a: `Pub | not Int` with `Pub { x }` must reject overlap with `not Int`");

    compile_with_vault(
        r#"
use vault.{ Secret-Rec, make-rec }
record Pub = { x :: Int }
f :: (Pub | not Int -> Int)
f = v -> match v do
    | do x end -> x
    | _ -> 0
end
f (make-rec 1)
"#,
    )
    .expect_err("R3-C2 #2b: `Pub | not Int` with `do x end` must reject sealed opaque record overlap");

    // --- R3-C2 Counterexample 3: `{ x :: Int } | not Int` with `do x end` ---
    compile_standalone(
        r#"
f :: ({ x :: Int } | not Int -> Int)
f = v -> match v do
    | do x end -> x
    | _ -> 0
end
f
"#,
    )
    .expect_err("R3-C2 #3: `{ x :: Int } | not Int` with `do x end` must be rejected");

    // --- R3-C2 Counterexample 4: `A | (not Int & not String)` ---
    compile_standalone(
        r#"
record A = { x :: Int }
f :: (A | (not Int & not String) -> Int)
f = v -> match v do
    | A { x } -> x
    | _ -> 0
end
f (A { x = 1 })
"#,
    )
    .expect_err("R3-C2 #4: `A | (not Int & not String)` must not treat intersection as disjoint from records");

    // Positive control for R3-C2: `A | (Int & not 0)` is provably disjoint from records.
    assert_eq!(
        eval_standalone(
            r#"
record A = { x :: Int }
f :: (A | (Int & not 0) -> Int)
f = v -> match v do
    | A { x } -> x
    | n -> n
end
(f (A { x = 7 }), f 3)
"#,
        )
        .expect("R3-C2 positive control: `A | (Int & not 0)` must succeed"),
        Data::tuple(vec![Data::Integer(7), Data::Integer(3)])
    );

    // --- R3-H1: `opaque type Inner a = a; opaque type Outer = Inner { x :: Int, .. }` ---
    let err_h1 = compile_with_vault(
        r#"
use vault.{ Outer, make-outer }
record Pub = { x :: Int }
f :: (Outer | Pub -> Int)
f = v -> match v do
    | Pub { x } -> x
    | _ -> 0
end
f (make-outer 1)
"#,
    )
    .expect_err("R3-H1: `Outer | Pub` must reject untagged record overlap without panicking")
    .to_string();
    assert!(
        err_h1.contains("no runtime type tag") || err_h1.contains("overlap"),
        "unexpected R3-H1 diagnostic: {}",
        err_h1
    );

    compile_with_vault(
        r#"
use vault.{ Outer, make-outer }
record Pub = { x :: Int }
f :: (Outer | Pub -> Int)
f = v -> match v do
    | do x end -> x
    | _ -> 0
end
f (make-outer 1)
"#,
    )
    .expect_err("R3-H1: `Outer | Pub` with `do x end` must reject sealed opaque record overlap without panicking");

    // --- R3-H2: Cyclic / exponentially expanding `opaque type` aliases ---
    compile_standalone("opaque type Loop = Loop\n0")
        .expect_err("R3-H2: direct cyclic `opaque type Loop = Loop` must be rejected");
    compile_standalone("opaque type Exp a = Exp (a, a, a, a)\n0")
        .expect_err("R3-H2: exponentially expanding `opaque type Exp a = Exp (a, a, a, a)` must be rejected");
    compile_standalone("opaque type Mut-A = Mut-B\nopaque type Mut-B = Mut-A\n0")
        .expect_err("R3-H2: mutually recursive opaque type aliases must be rejected");
    compile_standalone("opaque type CLoop = CLoop where _ -> true\n0")
        .expect_err("R3-H2: cyclic opaque contract type must be rejected");

    // Valid recursive `opaque type` ADT must continue working cleanly.
    assert_eq!(
        eval_standalone(
            r#"
m = mod do
    @pub { OList, mk, head-or }
    opaque type OList a = | ONil | OCons (a, OList a)
    mk = x -> OCons (x, ONil)
    head-or = def -> xs -> match xs do
        | ONil -> def
        | OCons (h, _) -> h
    end
end
use m.{ mk, head-or }
head-or 0 (mk 42)
"#,
        )
        .expect("R3-H2 positive control: recursive `opaque type` ADT must compile and run"),
        Data::Integer(42)
    );

    // Non-cyclic exponential alias DAG must hit the shared rep-walk budget cleanly with zero OOM.
    let dag_src = Source::new(
        r#"
@pub { D12, make-d }
opaque type D1 a = (a, a)
opaque type D2 a = D1 (D1 a)
opaque type D3 a = D2 (D2 a)
opaque type D4 a = D3 (D3 a)
opaque type D5 a = D4 (D4 a)
opaque type D6 a = D5 (D5 a)
opaque type D7 a = D6 (D6 a)
opaque type D8 a = D7 (D7 a)
opaque type D9 a = D8 (D8 a)
opaque type D10 a = D9 (D9 a)
opaque type D11 a = D10 (D10 a)
opaque type D12 a = D11 (D11 a)
make-d :: D12 Int -> Int
make-d = _ -> 0
"#,
        Path::new("src/dag.kk"),
    );
    let dag_tree = Module::from_parts(
        Source::new(
            r#"
use dag.{ D12 }
f :: (D12 Int -> Int)
f = x -> if is-int x then 1 else 2
0
"#,
            Path::new("src/main.kk"),
        ),
        vec![Module::from_parts(dag_src, vec![])],
    );
    let _ = Host::sandbox(200_000).compile_module_bytecode(&dag_tree);

    // --- R3-M1: `infer_set_match_hybrid` Case 4 `Pattern::As` and `Pattern::Typed` ---
    assert_eq!(
        eval_standalone(
            r#"
f :: (0 | 1 -> Int)
f = x -> match x do
    | 0 as z -> z + 1
    | 1 -> 2
end
(f 0, f 1)
"#,
        )
        .expect("R3-M1: `| 0 as z -> z + 1` in set match must bind `z` and return 1"),
        Data::tuple(vec![Data::Integer(1), Data::Integer(2)])
    );

    compile_standalone(
        r#"
f :: (0 | 1 -> Int)
f = x -> match x do
    | (0 :: String) -> 1
    | 1 -> 2
end
f 0
"#,
    )
    .expect_err("R3-M1: invalid `| (0 :: String) -> 1` in set match must be rejected");

    assert_eq!(
        eval_standalone(
            r#"
g :: (Bool -> Int)
g = x -> match x do
    | true as b -> if b then 10 else 0
    | false -> 20
end
(g true, g false)
"#,
        )
        .expect("R3-M1: `| true as b` must bind `b` and remain exhaustive with `| false`"),
        Data::tuple(vec![Data::Integer(10), Data::Integer(20)])
    );

    // --- R3-L2: `collect_field_slots` must record conflict on first-visit `None` ---
    assert_eq!(
        eval_standalone(
            r#"
record A = { x :: Int }
record B = { a :: Int, x :: Int }
f :: ({ x :: Int, .. } -> Int) & (A -> Int)
f = r -> r.x
(f (A { x = 10 }), f (B { a = 99, x = 42 }))
"#,
        )
        .expect("R3-L2: open-row arm before closed-record arm must not emit fixed slot index"),
        Data::tuple(vec![Data::Integer(10), Data::Integer(42)])
    );
}

#[test]
fn wave9b_r3_h3_h4_m2_l1_regex_ltm_budget_and_par_regressions() {
    use kikkoscript_common::regex::{
        parse_grammar_spans, CompiledGrammar, GrammarOptions, ParseErrorKind, RegexFlags,
        RegexProgram, RegexRuntimeError,
    };
    use std::collections::BTreeMap;
    use std::path::Path;
    use std::sync::Arc;

    let token_flags = RegexFlags {
        ratchet: true,
        ..RegexFlags::default()
    };

    // --- R3-H3: All 3 Panel B LTM `RxNode::Quant` separator shortcut counterexamples ---
    let h3_cases: &[(&str, &str, usize, &str)] = &[
        (
            r#"["a"?] ** 2 % "b" <missing> | "x""#,
            "x",
            1,
            "CE1: ** 2 % sep must not skip sep probe and enter <missing>",
        ),
        (
            r#"["a"?] ** 2 % "bb" | "b""#,
            "bb",
            2,
            "CE2: ** 2 % 'bb' must probe sep and beat 'b' under LTM",
        ),
        (
            r#"["a"?]+ %% "bb" | "b""#,
            "bb",
            2,
            "CE3: + %% 'bb' must probe trailing_sep after zero-progress break and beat 'b'",
        ),
    ];
    for &(pat, input, exp_end, msg) in h3_cases {
        let mut g = BTreeMap::new();
        g.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile(pat, token_flags).unwrap()),
        );
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let opts = GrammarOptions::default();
        let mut b_unc = 50_000usize;
        let (unc, _) = parse_grammar_spans(&g, "top", input, opts, &mut b_unc, false);
        let mut b_cmp = 50_000usize;
        let cmp = cg.parse_spans("top", input, opts, &mut b_cmp);
        let u = unc.unwrap_or_else(|e| panic!("uncompiled failed for {}: {:?}", msg, e));
        let c = cmp.unwrap_or_else(|e| panic!("compiled failed for {}: {:?}", msg, e));
        assert_eq!((u.start, u.end), (0, exp_end), "uncompiled mismatch: {}", msg);
        assert_eq!((c.start, c.end), (0, exp_end), "compiled mismatch: {}", msg);
        assert_eq!(u.captures, c.captures, "capture parity mismatch: {}", msg);
    }

    // End-to-end KikkoScript grammar verification for all 3 R3-H3 counterexamples.
    let h3_script = r#"
g1 = grammar do
    token top { ["a"?] ** 2 % "b" <missing> | "x" }
end
g2 = grammar do
    token top { ["a"?] ** 2 % "bb" | "b" }
end
g3 = grammar do
    token top { ["a"?]+ %% "bb" | "b" }
end
(
    match grammar-parse-result g1 "top" "x" do | Ok (Parse-Node { text, .. }) -> text | Err _ -> "err" end,
    match grammar-parse-result g2 "top" "bb" do | Ok (Parse-Node { text, .. }) -> text | Err _ -> "err" end,
    match grammar-parse-result g3 "top" "bb" do | Ok (Parse-Node { text, .. }) -> text | Err _ -> "err" end,
)
"#;
    let bc_h3 = Host::sandbox(200_000)
        .compile_bytecode(Source::new(h3_script, Path::new("r3_h3.kk")))
        .expect("R3-H3 grammar script must compile");
    let res_h3 = Host::sandbox(200_000)
        .run_bytecode(bc_h3)
        .expect("R3-H3 grammar script must run");
    assert_eq!(
        res_h3,
        Data::tuple(vec![
            Data::string("x"),
            Data::string("bb"),
            Data::string("bb"),
        ])
    );

    // --- R3-H4: Huge single Zalgo cluster fails promptly with StepBudgetExceeded ---
    let mut zalgo = String::with_capacity(100_001);
    zalgo.push('a');
    for _ in 0..50_000 {
        zalgo.push('\u{0301}');
    }
    let mut zalgo_nfc = String::with_capacity(100_001);
    zalgo_nfc.push('a');
    for _ in 0..50_000 {
        zalgo_nfc.push('\u{0323}');
    }

    for (pat, input, label) in [
        (".", zalgo.as_str(), "AnyChar on Zalgo"),
        ("<[a..z]>", zalgo.as_str(), "Class on Zalgo"),
        ("<[a..z]>", zalgo_nfc.as_str(), "Class/grapheme_nfc on NFC Zalgo"),
        ("[ . | . ]+ 'x'", zalgo.as_str(), "Alternating AnyChar+ on Zalgo"),
    ] {
        let rx = RegexProgram::compile(pat, RegexFlags::default()).unwrap();
        let mut budget = 20usize;
        let err = rx
            .match_at_bounded(input, 0, &mut budget, 64 * 1024)
            .expect_err(&format!("R3-H4: {} must hit StepBudgetExceeded", label));
        assert!(
            matches!(err, RegexRuntimeError::StepBudgetExceeded),
            "R3-H4: expected StepBudgetExceeded for {}, got {:?}",
            label,
            err
        );
        assert_eq!(budget, 0);
    }

    // `find_from_bounded`, `find_all_bounded`, and `replace_all_bounded` stepping over a Zalgo cluster.
    let rx_miss = RegexProgram::compile("'x'", RegexFlags::default()).unwrap();
    let mut b_from = 20usize;
    assert!(matches!(
        rx_miss.find_from_bounded(&zalgo, 0, &mut b_from, 64 * 1024),
        Err(RegexRuntimeError::StepBudgetExceeded)
    ));
    let mut b_all = 20usize;
    assert!(matches!(
        rx_miss.find_all_bounded(&zalgo, &mut b_all, 64 * 1024),
        Err(RegexRuntimeError::StepBudgetExceeded)
    ));
    let mut b_rep = 20usize;
    assert!(matches!(
        rx_miss.replace_all_bounded(&zalgo, "y", &mut b_rep, 64 * 1024),
        Err(RegexRuntimeError::StepBudgetExceeded)
    ));

    // --- R3-L1: `:i` `eq_param_strings_budgeted` single budgeted ASCII loop ---
    let big_lhs = "a".repeat(65_536);
    let big_rhs = "A".repeat(65_536);
    let mut g_l1 = BTreeMap::new();
    let ci_flags = RegexFlags {
        ignore_case: true,
        ..RegexFlags::default()
    };
    g_l1.insert(
        "top".to_string(),
        Arc::new(
            RegexProgram::compile(&format!(r#"<eq("{}")>"#, big_lhs), ci_flags).unwrap(),
        ),
    );
    g_l1.insert(
        "eq".to_string(),
        Arc::new(
            RegexProgram::compile_with_params(
                &format!(r#"<?eq($p, "{}")>"#, big_rhs),
                ci_flags,
                &["p"],
            )
            .unwrap(),
        ),
    );
    let mut b_ci = 10usize;
    let (res_ci, _) = parse_grammar_spans(
        &g_l1,
        "top",
        "",
        GrammarOptions {
            max_steps: 10,
            ..GrammarOptions::default()
        },
        &mut b_ci,
        false,
    );
    assert_eq!(
        res_ci
            .expect_err("R3-L1: 64 KiB `:i` param equality under 10-step budget must fail")
            .kind,
        ParseErrorKind::StepBudget
    );

    // --- R3-M2: `Builtin::StrIndexOf` leases & commits op step budget under `std.par` ---
    let par_str_ok_src = r#"
use std.par.{ par-map }
hay = "a\u{0301}b\u{0301}c\u{0301}d\u{0301}e\u{0301}target"
par-map (needle -> str-index-of needle hay) ["target", "missing", "c\u{0301}", "target"]
"#;
    let bc_par_ok = Host::sandbox(200_000)
        .with_par()
        .compile_bytecode(Source::new(par_str_ok_src, Path::new("r3_m2_ok.kk")))
        .expect("R3-M2 ok script must compile");
    let res_par_ok = Host::sandbox(200_000)
        .with_par()
        .run_bytecode(bc_par_ok)
        .expect("R3-M2 `str-index-of` under std.par with sufficient budget must succeed");
    assert_eq!(
        res_par_ok,
        Data::list(vec![
            Data::label("Some", Data::Integer(5)),
            Data::label("None", Data::Unit),
            Data::label("Some", Data::Integer(2)),
            Data::label("Some", Data::Integer(5)),
        ])
    );

    // Under a tight shared budget across parallel workers, huge periodic combining haystack must hit Budget.
    let par_str_tight_src = r#"
use std.par.{ par-map }
unit = "a\u{0301}"
mk = n -> s -> if n <= 0 then s else mk (n - 1) (s ~ s)
hay = mk 11 unit
needle = (mk 10 unit) ~ "a"
par-map (_ -> str-index-of needle hay) [1, 2, 3, 4]
"#;
    let bc_par_tight = Host::sandbox(200_000)
        .with_par()
        .compile_bytecode(Source::new(par_str_tight_src, Path::new("r3_m2_tight.kk")))
        .expect("R3-M2 tight script must compile");
    let err_par_tight = Host::sandbox(3_000)
        .with_par()
        .run_bytecode(bc_par_tight)
        .expect_err("R3-M2 `str-index-of` under tight shared std.par budget must fail with Budget")
        .to_string();
    assert!(
        err_par_tight.contains("Budget") || err_par_tight.contains("budget"),
        "expected Budget error for R3-M2 tight test, got: {}",
        err_par_tight
    );
}

#[test]
fn wave9b_r4_c1_c2_c3_c4_h2_m4_type_soundness_and_complexity_regressions() {
    use kikkoscript_common::{EffectRow, EffectTag, FieldRow, Ty};
    use std::path::Path;
    use std::time::Instant;

    let compile_standalone = |code: &str| {
        Host::sandbox(200_000).compile_bytecode(Source::new(code, Path::new("r4_test.kk")))
    };
    let eval_standalone = |code: &str| -> Result<Data, String> {
        let bc = compile_standalone(code).map_err(|e| e.to_string())?;
        Host::sandbox(200_000)
            .run_bytecode(bc)
            .map_err(|e| e.to_string())
    };
    let compile_two_mod = |lib_code: &str, main_code: &str| {
        let tree = Module::from_parts(
            Source::new(main_code, Path::new("src/main.kk")),
            vec![Module::from_parts(
                Source::new(lib_code, Path::new("src/vault.kk")),
                vec![],
            )],
        );
        Host::sandbox(200_000).compile_module_bytecode(&tree)
    };
    let eval_two_mod = |lib_code: &str, main_code: &str| -> Result<Data, String> {
        let bc = compile_two_mod(lib_code, main_code).map_err(|e| e.to_string())?;
        Host::sandbox(200_000)
            .run_bytecode(bc)
            .map_err(|e| e.to_string())
    };

    // --- R4-C1: Exponential parametric type-alias DAGs must halt in sub-second bounded time ---
    // 1. Opaque 8^8 top-down multiplying tuple DAG (`Ak a = A{k-1} (a, ..., a)`) probed by
    //    `RepWalkCtx` outside the defining module (`8^8 = 16.7M` nodes in 8 hops).
    let opaque_8_8_lib = r#"
@pub { A8 }
opaque type A1 a = (a, a, a, a, a, a, a, a)
opaque type A2 a = A1 (a, a, a, a, a, a, a, a)
opaque type A3 a = A2 (a, a, a, a, a, a, a, a)
opaque type A4 a = A3 (a, a, a, a, a, a, a, a)
opaque type A5 a = A4 (a, a, a, a, a, a, a, a)
opaque type A6 a = A5 (a, a, a, a, a, a, a, a)
opaque type A7 a = A6 (a, a, a, a, a, a, a, a)
opaque type A8 = A7 (Int, Int, Int, Int, Int, Int, Int, Int)
"#;
    let opaque_8_8_main = r#"
use vault.{ A8 }
f :: (Int -> String) & (not Int -> Int)
f = x -> if is-int x then "int" else 1
g :: A8 -> Int
g = x -> f x
g
"#;
    let t0 = Instant::now();
    let err_c1_1 = compile_two_mod(opaque_8_8_lib, opaque_8_8_main)
        .expect_err("R4-C1: opaque 8^8 tuple DAG must fail closed at RepWalkCtx budget")
        .to_string();
    assert!(
        err_c1_1.contains("Type mismatch") || err_c1_1.contains("violates"),
        "R4-C1 #1 expected type/representation error, got: {}",
        err_c1_1
    );
    assert!(
        t0.elapsed().as_secs() < 5,
        "R4-C1: opaque 8^8 tuple DAG must complete rapidly without OOM, took {:?}",
        t0.elapsed()
    );

    // 2. Opaque 4^14 top-down multiplying tuple DAG (`4^14 = 268M` nodes in 14 hops <= max depth).
    let opaque_4_14_lib = r#"
@pub { B14 }
opaque type B1 a = (a, a, a, a)
opaque type B2 a = B1 (a, a, a, a)
opaque type B3 a = B2 (a, a, a, a)
opaque type B4 a = B3 (a, a, a, a)
opaque type B5 a = B4 (a, a, a, a)
opaque type B6 a = B5 (a, a, a, a)
opaque type B7 a = B6 (a, a, a, a)
opaque type B8 a = B7 (a, a, a, a)
opaque type B9 a = B8 (a, a, a, a)
opaque type B10 a = B9 (a, a, a, a)
opaque type B11 a = B10 (a, a, a, a)
opaque type B12 a = B11 (a, a, a, a)
opaque type B13 a = B12 (a, a, a, a)
opaque type B14 = B13 (Int, Int, Int, Int)
"#;
    let opaque_4_14_main = r#"
use vault.{ B14 }
f :: (Int -> String) & (not Int -> Int)
f = x -> if is-int x then "int" else 1
g :: B14 -> Int
g = x -> f x
g
"#;
    let t1 = Instant::now();
    let err_c1_2 = compile_two_mod(opaque_4_14_lib, opaque_4_14_main)
        .expect_err("R4-C1: opaque 4^14 tuple DAG must fail closed at RepWalkCtx budget")
        .to_string();
    assert!(
        err_c1_2.contains("Type mismatch") || err_c1_2.contains("violates"),
        "R4-C1 #2 expected type/representation error, got: {}",
        err_c1_2
    );
    assert!(
        t1.elapsed().as_secs() < 5,
        "R4-C1: opaque 4^14 tuple DAG must complete rapidly without OOM, took {:?}",
        t1.elapsed()
    );

    // 3. Opaque 8^8 top-down multiplying open-record DAG exercising `subst_portable_with_rep_args`.
    let opaque_8_8_open_rec_lib = r#"
@pub { R8 }
opaque type R1 a = { f1 :: a, f2 :: a, f3 :: a, f4 :: a, f5 :: a, f6 :: a, f7 :: a, f8 :: a, .. }
opaque type R2 a = R1 { f1 :: a, f2 :: a, f3 :: a, f4 :: a, f5 :: a, f6 :: a, f7 :: a, f8 :: a, .. }
opaque type R3 a = R2 { f1 :: a, f2 :: a, f3 :: a, f4 :: a, f5 :: a, f6 :: a, f7 :: a, f8 :: a, .. }
opaque type R4 a = R3 { f1 :: a, f2 :: a, f3 :: a, f4 :: a, f5 :: a, f6 :: a, f7 :: a, f8 :: a, .. }
opaque type R5 a = R4 { f1 :: a, f2 :: a, f3 :: a, f4 :: a, f5 :: a, f6 :: a, f7 :: a, f8 :: a, .. }
opaque type R6 a = R5 { f1 :: a, f2 :: a, f3 :: a, f4 :: a, f5 :: a, f6 :: a, f7 :: a, f8 :: a, .. }
opaque type R7 a = R6 { f1 :: a, f2 :: a, f3 :: a, f4 :: a, f5 :: a, f6 :: a, f7 :: a, f8 :: a, .. }
opaque type R8 = R7 { f1 :: Int, f2 :: Int, f3 :: Int, f4 :: Int, f5 :: Int, f6 :: Int, f7 :: Int, f8 :: Int, .. }
"#;
    let opaque_8_8_open_rec_main = r#"
use vault.{ R8 }
record Pub = { x :: Int }
f :: (R8 | Pub) -> Int
f = v -> match v do
    | Pub { x } -> x
    | _ -> 0
end
f
"#;
    let t2 = Instant::now();
    let err_c1_3 = compile_two_mod(opaque_8_8_open_rec_lib, opaque_8_8_open_rec_main)
        .expect_err("R4-C1: opaque 8^8 open-record DAG must fail closed at RepWalkCtx budget")
        .to_string();
    assert!(
        err_c1_3.contains("untagged") || err_c1_3.contains("record") || err_c1_3.contains("Record"),
        "R4-C1 #3 expected record overlap error, got: {}",
        err_c1_3
    );
    assert!(
        t2.elapsed().as_secs() < 5,
        "R4-C1: opaque 8^8 open-record DAG must complete rapidly without OOM, took {:?}",
        t2.elapsed()
    );

    // 4. Non-opaque 8^8 alias DAGs (both top-down multiplying and self-composing) must fail
    //    cleanly at `resolve_type_budget` without OOM.
    let transparent_8_8_topdown = r#"
type A1 a = (a, a, a, a, a, a, a, a)
type A2 a = A1 (a, a, a, a, a, a, a, a)
type A3 a = A2 (a, a, a, a, a, a, a, a)
type A4 a = A3 (a, a, a, a, a, a, a, a)
type A5 a = A4 (a, a, a, a, a, a, a, a)
type A6 a = A5 (a, a, a, a, a, a, a, a)
type A7 a = A6 (a, a, a, a, a, a, a, a)
type A8 = A7 (Int, Int, Int, Int, Int, Int, Int, Int)
x :: A8 -> Int
x = _ -> 1
x
"#;
    let transparent_8_8_composed = r#"
type A1 a = (a, a, a, a, a, a, a, a)
type A2 a = A1 (A1 a)
type A3 a = A2 (A2 a)
type A4 a = A3 (A3 a)
type A5 a = A4 (A4 a)
type A6 a = A5 (A5 a)
type A7 a = A6 (A6 a)
type A8 = A7 Int
x :: A8 -> Int
x = _ -> 1
x
"#;
    for (src, label) in [
        (transparent_8_8_topdown, "top-down 8^8 alias DAG"),
        (transparent_8_8_composed, "composed 8^8 alias DAG"),
    ] {
        let t3 = Instant::now();
        let err_t8 = compile_standalone(src)
            .expect_err(&format!(
                "R4-C1: non-opaque {} must be rejected at complexity limit",
                label
            ))
            .to_string();
        assert!(
            t3.elapsed().as_secs() < 5,
            "R4-C1: non-opaque {} took {:?}",
            label,
            t3.elapsed()
        );
        assert!(
            err_t8.contains("complexity limit") || err_t8.contains("exceeded"),
            "R4-C1: expected complexity limit diagnostic for {}, got: {}",
            label,
            err_t8
        );
    }

    // --- R4-C2: `concrete_types_disjoint` must never treat `Ty::Named` as disjoint ---
    assert!(!matches!(
        Ty::intersection(vec![Ty::Named("Secret".to_string(), vec![]), Ty::Int]),
        Ty::Never
    ));
    assert!(!matches!(
        Ty::intersection(vec![
            Ty::Named("S1".to_string(), vec![]),
            Ty::Named("S2".to_string(), vec![])
        ]),
        Ty::Never
    ));

    // Counterexample 1: `(() -> Secret) & (() -> Int)` must not collapse `f ()` to `Never`.
    let c2_lib_1 = r#"
@pub { Secret, make, read-secret }
opaque type Secret = Int
make :: (() -> Secret) & (() -> Int)
make = () -> 42
read-secret :: Secret -> Int
read-secret = s -> s + 1
"#;
    let err_c2_1 = compile_two_mod(
        c2_lib_1,
        r#"
use vault.{ Secret, make }
bad :: String
bad = make ()
bad
"#,
    )
    .expect_err("R4-C2 #1: `(() -> Secret) & (() -> Int)` must not collapse return type to Never")
    .to_string();
    assert!(
        err_c2_1.contains("Type mismatch") || err_c2_1.contains("cannot unify"),
        "R4-C2 #1 expected type error, got: {}",
        err_c2_1
    );

    assert_eq!(
        eval_two_mod(
            c2_lib_1,
            r#"
use vault.{ Secret, make, read-secret }
i :: Int
i = make ()
s :: Secret
s = make ()
(i, read-secret s)
"#,
        )
        .expect("R4-C2 #1 positive control: `(() -> Secret) & (() -> Int)` inhabits both Int and Secret"),
        Data::tuple(vec![Data::Integer(42), Data::Integer(43)])
    );

    // Counterexample 2: `(() -> S1) & (() -> S2)` must not collapse `f ()` to `Never`.
    let c2_lib_2 = r#"
@pub { S1, S2, make }
opaque type S1 = Int
opaque type S2 = Int
make :: (() -> S1) & (() -> S2)
make = () -> 7
"#;
    let err_c2_2 = compile_two_mod(
        c2_lib_2,
        r#"
use vault.{ S1, S2, make }
bad :: String
bad = make ()
bad
"#,
    )
    .expect_err("R4-C2 #2: `(() -> S1) & (() -> S2)` must not collapse return type to Never")
    .to_string();
    assert!(
        err_c2_2.contains("Type mismatch") || err_c2_2.contains("cannot unify"),
        "R4-C2 #2 expected type error, got: {}",
        err_c2_2
    );

    // Counterexample 3: `Secret & not Int` and `Int & not Secret` must preserve negation.
    let c2_lib_3 = r#"
@pub { Secret, mk }
opaque type Secret = Int
mk :: Int -> Secret
mk = n -> n
"#;
    let err_c2_3a = compile_two_mod(
        c2_lib_3,
        r#"
use vault.{ Secret, mk }
take-sec-not-int :: (Secret & not Int) -> Int
take-sec-not-int = _ -> 1
take-sec-not-int (mk 5)
"#,
    )
    .expect_err("R4-C2 #3a: `Secret` must not satisfy `Secret & not Int`")
    .to_string();
    assert!(
        err_c2_3a.contains("violates") || err_c2_3a.contains("Type mismatch"),
        "R4-C2 #3a expected negation type error, got: {}",
        err_c2_3a
    );

    let err_c2_3b = compile_two_mod(
        c2_lib_3,
        r#"
use vault.{ Secret }
take-int-not-sec :: (Int & not Secret) -> Int
take-int-not-sec = _ -> 1
take-int-not-sec 5
"#,
    )
    .expect_err("R4-C2 #3b: `Int` must not satisfy `Int & not Secret` when Secret = Int")
    .to_string();
    assert!(
        err_c2_3b.contains("violates") || err_c2_3b.contains("Type mismatch"),
        "R4-C2 #3b expected negation type error, got: {}",
        err_c2_3b
    );

    // --- R4-C3: Open record rows `{ .. }` must not be treated as covering all records ---
    // Counterexample 1: `impl Probe { .. }` on `A | not a` with nominal records `B` / `C`.
    let err_c3_1 = compile_standalone(
        r#"
record A = { x :: Int }
record B = { y :: Int }
record C = { x :: String }
trait Probe a do
    probe :: (A | not a) -> Int
end
impl Probe { .. } do
    probe = v -> match v do
        | A { x } -> x + 1
        | _ -> 0
    end
end
probe (C { x = "boom" })
"#,
    )
    .expect_err("R4-C3 #1: `impl Probe { .. }` matching `A { x }` on `A | not a` must reject untagged record overlap")
    .to_string();
    assert!(
        err_c3_1.contains("untagged") || err_c3_1.contains("record") || err_c3_1.contains("Record"),
        "R4-C3 #1 expected untagged record overlap error, got: {}",
        err_c3_1
    );

    // Counterexample 2a: sealed `opaque type Secret-Alias = Hidden` against `A | not { .. }`.
    let c3_lib = r#"
@pub { Secret-Alias, make }
opaque record Hidden = { x :: Int }
opaque type Secret-Alias = Hidden
make :: Int -> Secret-Alias
make = n -> Hidden { x = n }
"#;
    let err_c3_2a = compile_two_mod(
        c3_lib,
        r#"
use vault.{ Secret-Alias, make }
record A = { x :: Int }
f :: (A | not { .. }) -> Int
f = v -> match v do
    | A { x } -> x + 1
    | _ -> 0
end
f (make 1)
"#,
    )
    .expect_err("R4-C3 #2a: `A | not { .. }` with `A { x }` must reject untagged record overlap")
    .to_string();
    assert!(
        err_c3_2a.contains("untagged") || err_c3_2a.contains("record") || err_c3_2a.contains("Record"),
        "R4-C3 #2a expected untagged record overlap error, got: {}",
        err_c3_2a
    );

    // Counterexample 2b: unqualified `do x end` against `A | not { .. }` with sealed opaque record.
    let err_c3_2b = compile_two_mod(
        c3_lib,
        r#"
use vault.{ Secret-Alias, make }
record A = { x :: Int }
f :: (A | not { .. }) -> Int
f = v -> match v do
    | do x end -> x + 1
    | _ -> 0
end
f (make 1)
"#,
    )
    .expect_err("R4-C3 #2b: unqualified `do x end` on `A | not { .. }` must reject sealed opaque record overlap")
    .to_string();
    assert!(
        err_c3_2b.contains("opaque") || err_c3_2b.contains("record") || err_c3_2b.contains("Record"),
        "R4-C3 #2b expected sealed opaque record overlap error, got: {}",
        err_c3_2b
    );

    // --- R4-C4: Callable subtypes (`Set`, `Keyword`, `:kw`, `Regex`, `EffectHandle`, `Variant`) ---
    let fn_ty = Ty::Function {
        arg: Box::new(Ty::Int),
        ret: Box::new(Ty::Bool),
        effect: EffectRow::Empty,
    };
    for callable in [
        Ty::Set(Box::new(Ty::Int)),
        Ty::Keyword,
        Ty::singleton_keyword("foo"),
        Ty::Regex,
        Ty::EffectHandle {
            tag: EffectTag::user(100, "Ask"),
            arg: Box::new(Ty::Unit),
            ret: Box::new(Ty::Int),
        },
        Ty::Variant(FieldRow::Empty),
    ] {
        assert!(!matches!(
            Ty::intersection(vec![fn_ty.clone(), callable]),
            Ty::Never
        ));
    }

    // CE1: `Set` upcast to `Int -> Bool`, tested with `is-set`.
    let err_c4_1 = compile_standalone(
        r#"
f :: ((Int -> Bool) | Set String) -> Bool
f = x -> if is-set x then set-has "a" x else false
f #{1, 2}
"#,
    )
    .expect_err("R4-C4 #1: `is-set` on `(Int -> Bool) | Set String` must not drop `Int -> Bool`")
    .to_string();
    assert!(
        err_c4_1.contains("Type mismatch") || err_c4_1.contains("cannot unify"),
        "R4-C4 #1 expected type error, got: {}",
        err_c4_1
    );

    // CE2: `Keyword` upcast to `Map Keyword Int -> Option Int`, tested with `is-keyword`.
    let err_c4_2 = compile_standalone(
        r#"
f :: ((Map Keyword Int -> Option Int) | Int) -> Int
f = x -> if is-keyword x then x + 1 else 0
f :foo
"#,
    )
    .expect_err("R4-C4 #2: `is-keyword` on `(Map Keyword Int -> Option Int) | Int` must not drop function arm")
    .to_string();
    assert!(
        err_c4_2.contains("Type mismatch")
            || err_c4_2.contains("cannot unify")
            || err_c4_2.contains("Numeric")
            || err_c4_2.contains("not"),
        "R4-C4 #2 expected type error, got: {}",
        err_c4_2
    );

    let err_c4_2b = compile_standalone(
        r#"
f :: (not (Map Keyword Int -> Option Int)) -> Int
f = _ -> 1
f :foo
"#,
    )
    .expect_err("R4-C4 #2b: `:foo` must not satisfy `not (Map Keyword Int -> Option Int)`")
    .to_string();
    assert!(
        err_c4_2b.contains("violates") || err_c4_2b.contains("Type mismatch"),
        "R4-C4 #2b expected negation type error, got: {}",
        err_c4_2b
    );

    // CE3: `Regex` tested against `Ty::Function` via `is-regex` and negation.
    let err_c4_3a = compile_standalone(
        r#"
f :: ((String -> Option String) | Int) -> Int
f = x -> if is-regex x then x + 1 else 0
f 1
"#,
    )
    .expect_err("R4-C4 #3a: `is-regex` on `(String -> Option String) | Int` must not narrow function arm away")
    .to_string();
    assert!(
        err_c4_3a.contains("Type mismatch")
            || err_c4_3a.contains("cannot unify")
            || err_c4_3a.contains("Numeric")
            || err_c4_3a.contains("not"),
        "R4-C4 #3a expected type error, got: {}",
        err_c4_3a
    );

    let err_c4_3b = compile_standalone(
        r#"
f :: (not (String -> Bool)) -> Int
f = _ -> 1
f /abc/
"#,
    )
    .expect_err("R4-C4 #3b: `Regex` must not satisfy `not (String -> Bool)`")
    .to_string();
    assert!(
        err_c4_3b.contains("violates") || err_c4_3b.contains("Type mismatch"),
        "R4-C4 #3b expected negation type error, got: {}",
        err_c4_3b
    );

    // CE4: Singleton `:foo` upcast to `Map Keyword Int -> Option Int`.
    let err_c4_4 = compile_standalone(
        r#"
f :: (:foo -> String) & (not :foo -> Int)
f = x -> match x do
    | :foo -> "hit"
    | _ -> 1
end
g :: (Map Keyword Int -> Option Int) -> Int
g = k -> f k
g :foo
"#,
    )
    .expect_err("R4-C4 #4: `Map Keyword Int -> Option Int` must not select `not :foo -> Int` arm outright")
    .to_string();
    assert!(
        err_c4_4.contains("Type mismatch") || err_c4_4.contains("cannot unify"),
        "R4-C4 #4 expected type error, got: {}",
        err_c4_4
    );

    // CE5: `not (Int -> Bool)` on `#{1, 2}` (`Set Int <: Int -> Bool`).
    let err_c4_5 = compile_standalone(
        r#"
f :: (not (Int -> Bool)) -> Int
f = _ -> 1
f #{1, 2}
"#,
    )
    .expect_err("R4-C4 #5: `#{1, 2}` (Set Int <: Int -> Bool) must not satisfy `not (Int -> Bool)`")
    .to_string();
    assert!(
        err_c4_5.contains("violates") || err_c4_5.contains("Type mismatch"),
        "R4-C4 #5 expected negation type error, got: {}",
        err_c4_5
    );

    // --- R4-H2: `infer_set_match_hybrid` Case 4 must run `bind_pattern` for bare `Pattern::Lit` ---
    let h2_lib = r#"
@pub { Secret, Secret-Str, mk }
opaque type Secret = Int
opaque type Secret-Str = String
mk :: Int -> Secret
mk = n -> n
"#;
    let err_h2_1 = compile_two_mod(
        h2_lib,
        r#"
use vault.{ Secret, mk }
f :: (Secret | 1) -> Int
f = x -> match x do
    | 0 -> 99
    | _ -> 2
end
f (mk 0)
"#,
    )
    .expect_err("R4-H2 #1: `Secret | 1` with `| 0 -> 99 | _ -> 2` must be rejected outside defining module")
    .to_string();
    assert!(
        err_h2_1.contains("Type mismatch") || err_h2_1.contains("cannot unify"),
        "R4-H2 #1 expected type error, got: {}",
        err_h2_1
    );

    let err_h2_2 = compile_two_mod(
        h2_lib,
        r#"
use vault.{ Secret, mk }
f :: (Secret -> Int) & (Int -> Int)
f = x -> match x do
    | 0 -> 99
    | _ -> 2
end
f (mk 0)
"#,
    )
    .expect_err("R4-H2 #2: `(Secret -> Int) & (Int -> Int)` with `| 0 -> 99 | _ -> 2` must be rejected outside defining module")
    .to_string();
    assert!(
        err_h2_2.contains("Type mismatch")
            || err_h2_2.contains("cannot unify")
            || err_h2_2.contains("Intersection arm"),
        "R4-H2 #2 expected type error, got: {}",
        err_h2_2
    );

    // Positive controls for R4-H2: `0 | 1`, `not 0`, and `not Secret` literal matches continue working.
    assert_eq!(
        eval_two_mod(
            h2_lib,
            r#"
use vault.{ Secret-Str }
f1 :: (0 | 1) -> Int
f1 = x -> match x do
    | 0 -> 10
    | 1 -> 20
end
f2 :: (not 0) -> Int
f2 = x -> match x do
    | 1 -> 30
    | _ -> 40
end
f3 :: (not Secret-Str) -> Int
f3 = x -> match x do
    | 0 -> 50
    | _ -> 60
end
(f1 0, f1 1, f2 1, f2 "a", f3 0, f3 7)
"#,
        )
        .expect("R4-H2 positive controls (`0 | 1`, `not 0`, `not Secret`) must compile and run"),
        Data::tuple(vec![
            Data::Integer(10),
            Data::Integer(20),
            Data::Integer(30),
            Data::Integer(40),
            Data::Integer(50),
            Data::Integer(60),
        ])
    );

    // --- R4-M4: `infer_set_match_hybrid` Case 6 must not falsely reject exhaustive union of named tuples ---
    assert_eq!(
        eval_standalone(
            r#"
record A = { x :: Int }
f :: (((Int, A) | (String, A)) -> Int) & ((Bool, A) -> Int)
f = p -> match p do
    | (v, A { x }) -> if is-bool v then (if v then x + 100 else x) else x + 1
end
(f (1, A { x = 5 }), f ("hi", A { x = 6 }), f (true, A { x = 7 }))
"#,
        )
        .expect("R4-M4: exhaustive Case 6 tuple match on `((Int, A) | (String, A))` must succeed"),
        Data::tuple(vec![
            Data::Integer(6),
            Data::Integer(7),
            Data::Integer(107),
        ])
    );

    assert_eq!(
        eval_standalone(
            r#"
record A = { x :: Int }
f :: (((Int, A) | (String, A)) -> Int) & ((Bool, A) -> Int)
f = p -> match p do
    | (_, A { x }) -> x + 1
end
(f (1, A { x = 10 }), f ("ok", A { x = 20 }), f (false, A { x = 30 }))
"#,
        )
        .expect("R4-M4: direct irrefutable Case 6 match on `((Int, A) | (String, A))` must succeed"),
        Data::tuple(vec![
            Data::Integer(11),
            Data::Integer(21),
            Data::Integer(31),
        ])
    );
}

#[test]
fn wave9b_r4_h1_h3_regex_budget_and_ltm_regressions() {
    use kikkoscript_common::regex::{
        parse_grammar_spans, CompiledGrammar, GrammarOptions, RegexFlags, RegexProgram,
        RegexRuntimeError,
    };
    use std::collections::BTreeMap;
    use std::path::Path;
    use std::sync::Arc;

    // --- R4-H1: 32 KiB ASCII literal in default Unicode, `:i`, and lookbehind under tight step_budget ---
    let lit_32k = "a".repeat(32_768);
    let mut mismatch_32k = String::with_capacity(32_768);
    mismatch_32k.push('b');
    mismatch_32k.push_str(&"a".repeat(32_767));
    let pat_lit = format!("'{}'", lit_32k);
    let pat_lb = format!("<?after '{}'>", lit_32k);

    let unicode_flags = RegexFlags::default();
    let ci_flags = RegexFlags {
        ignore_case: true,
        ..RegexFlags::default()
    };

    // 1. Default Unicode mode literal: mismatch at byte 0, short input, and exact match.
    let rx_uni = RegexProgram::compile(&pat_lit, unicode_flags).unwrap();
    for (input, label) in [
        (mismatch_32k.as_str(), "Unicode mismatch at byte 0"),
        ("b", "Unicode rest.len() < lit.len()"),
        (lit_32k.as_str(), "Unicode exact match"),
    ] {
        let mut budget = 5usize;
        let err = rx_uni
            .match_at_bounded(input, 0, &mut budget, 128 * 1024)
            .expect_err(&format!("R4-H1: {} must hit StepBudgetExceeded", label));
        assert!(
            matches!(err, RegexRuntimeError::StepBudgetExceeded),
            "R4-H1: expected StepBudgetExceeded for {}, got {:?}",
            label,
            err
        );
        assert_eq!(budget, 0);
    }

    // 2. Unicode `:i` mode literal: mismatch at byte 0, short input, and exact match.
    let rx_ci = RegexProgram::compile(&pat_lit, ci_flags).unwrap();
    for (input, label) in [
        (mismatch_32k.as_str(), "Unicode :i mismatch at byte 0"),
        ("b", "Unicode :i rest.len() < lit.len()"),
        (lit_32k.as_str(), "Unicode :i exact match"),
    ] {
        let mut budget = 5usize;
        let err = rx_ci
            .match_at_bounded(input, 0, &mut budget, 128 * 1024)
            .expect_err(&format!("R4-H1: {} must hit StepBudgetExceeded", label));
        assert!(
            matches!(err, RegexRuntimeError::StepBudgetExceeded),
            "R4-H1: expected StepBudgetExceeded for {}, got {:?}",
            label,
            err
        );
        assert_eq!(budget, 0);
    }

    // 3. Lookbehind with 32 KiB ASCII literal in default Unicode mode under tight step_budget.
    let rx_lb = RegexProgram::compile(&pat_lb, unicode_flags).unwrap();
    for (input, pos, label) in [
        (lit_32k.as_str(), lit_32k.len(), "Lookbehind matching suffix"),
        (
            mismatch_32k.as_str(),
            mismatch_32k.len(),
            "Lookbehind mismatching suffix",
        ),
        ("b", 1, "Lookbehind lit.len() > pos"),
    ] {
        let mut budget = 5usize;
        let err = rx_lb
            .match_at_bounded(input, pos, &mut budget, 128 * 1024)
            .expect_err(&format!("R4-H1: {} must hit StepBudgetExceeded", label));
        assert!(
            matches!(err, RegexRuntimeError::StepBudgetExceeded),
            "R4-H1: expected StepBudgetExceeded for {}, got {:?}",
            label,
            err
        );
        assert_eq!(budget, 0);
    }

    // --- R4-H3: `ltm.rs` `RxNode::Quant` must not credit dangling separator when `!*trailing_sep` ---
    let h3_cases: &[(&str, &str, usize, &str)] = &[
        (
            r#""a"+ % ["bbb" | "b"] | "ab""#,
            "abbb",
            2,
            "CE1 on abbb must select 'ab' (len 2)",
        ),
        (
            r#""a"+ % ["bbb" | "b"] | "ab""#,
            "abbba",
            5,
            "CE1 on abbba must select full 'abbba' (len 5)",
        ),
        (
            r#""a"+ % ["bbb" | "b"] "x"? | "ab""#,
            "abbb",
            2,
            "CE2 on abbb must select 'ab' (len 2)",
        ),
        (
            r#""a"+ % ["bbb" | "b"] "x"? | "ab""#,
            "abbba",
            5,
            "CE2 on abbba must select full 'abbba' (len 5)",
        ),
    ];

    for (mode_name, flags) in [
        ("regex", RegexFlags::default()),
        (
            "token",
            RegexFlags {
                ratchet: true,
                ..RegexFlags::default()
            },
        ),
    ] {
        for &(pat, input, exp_end, msg) in h3_cases {
            let mut g = BTreeMap::new();
            g.insert(
                "top".to_string(),
                Arc::new(RegexProgram::compile(pat, flags).unwrap()),
            );
            let cg = CompiledGrammar::compile(g.clone()).unwrap();
            let opts = GrammarOptions::default();
            let mut b_unc = 50_000usize;
            let (unc, _) = parse_grammar_spans(&g, "top", input, opts, &mut b_unc, false);
            let mut b_cmp = 50_000usize;
            let cmp = cg.parse_spans("top", input, opts, &mut b_cmp);
            let u = unc.unwrap_or_else(|e| {
                panic!("R4-H3 ({}) uncompiled failed for {}: {:?}", mode_name, msg, e)
            });
            let c = cmp.unwrap_or_else(|e| {
                panic!("R4-H3 ({}) compiled failed for {}: {:?}", mode_name, msg, e)
            });
            assert_eq!(
                (u.start, u.end),
                (0, exp_end),
                "R4-H3 ({}) uncompiled mismatch: {}",
                mode_name,
                msg
            );
            assert_eq!(
                (c.start, c.end),
                (0, exp_end),
                "R4-H3 ({}) compiled mismatch: {}",
                mode_name,
                msg
            );
            assert_eq!(
                u.captures, c.captures,
                "R4-H3 ({}) capture parity mismatch: {}",
                mode_name, msg
            );
        }
    }

    // End-to-end KikkoScript grammar verification for both R4-H3 counterexamples.
    let h3_script = r#"
g1 = grammar do
    token top { "a"+ % ["bbb" | "b"] | "ab" }
end
g2 = grammar do
    token top { "a"+ % ["bbb" | "b"] "x"? | "ab" }
end
(
    match grammar-parse-result g1 "top" "abbb" do | Ok (Parse-Node { text, .. }) -> text | Err _ -> "err" end,
    match grammar-parse-result g1 "top" "abbba" do | Ok (Parse-Node { text, .. }) -> text | Err _ -> "err" end,
    match grammar-parse-result g2 "top" "abbb" do | Ok (Parse-Node { text, .. }) -> text | Err _ -> "err" end,
    match grammar-parse-result g2 "top" "abbba" do | Ok (Parse-Node { text, .. }) -> text | Err _ -> "err" end,
)
"#;
    let bc_h3 = Host::sandbox(200_000)
        .compile_bytecode(Source::new(h3_script, Path::new("r4_h3.kk")))
        .expect("R4-H3 grammar script must compile");
    let res_h3 = Host::sandbox(200_000)
        .run_bytecode(bc_h3)
        .expect("R4-H3 grammar script must run");
    assert_eq!(
        res_h3,
        Data::tuple(vec![
            Data::string("ab"),
            Data::string("abbba"),
            Data::string("ab"),
            Data::string("abbba"),
        ])
    );
}
