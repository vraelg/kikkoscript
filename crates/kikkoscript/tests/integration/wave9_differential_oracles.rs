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
type Outer = Inner { x :: Int, .. }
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

    // --- R3-H1: `opaque type Inner a = a; type Outer = Inner { x :: Int, .. }` ---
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

#[test]
fn wave9b_r5_c1_c2_c3_c4_h1_type_soundness_and_complexity_regressions() {
    use std::path::Path;
    use std::time::Instant;

    let compile_standalone = |code: &str| {
        Host::sandbox(200_000).compile_bytecode(Source::new(code, Path::new("r5_test.kk")))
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

    // --- R5-C1: Node-weighted distribution budget in `Ty::intersection` / `Ty::subtract` ---
    // 1. Panel A's 3-level nested 7-pair union-intersection annotation with type variables.
    let c1_var_code = r#"
f :: ([[[[Int] & (a0 | a1) & (a2 | a3) & (a4 | a5) & (a6 | a7) & (a8 | a9) & (a10 | a11) & (a12 | a13)]] & (b0 | b1) & (b2 | b3) & (b4 | b5) & (b6 | b7) & (b8 | b9) & (b10 | b11) & (b12 | b13)] & (c0 | c1) & (c2 | c3) & (c4 | c5) & (c6 | c7) & (c8 | c9) & (c10 | c11) & (c12 | c13)) -> Int
f = _ -> 1
f
"#;
    let t0 = Instant::now();
    let _ = compile_standalone(c1_var_code);
    assert!(
        t0.elapsed().as_secs() < 2,
        "R5-C1 var annotation must stay bounded and finish sub-second, took {:?}",
        t0.elapsed()
    );

    // 2. Panel A's `opaque type S0..S13` 3-level nested variant.
    let c1_opaque_code = r#"
opaque type S0 = Int
opaque type S1 = Int
opaque type S2 = Int
opaque type S3 = Int
opaque type S4 = Int
opaque type S5 = Int
opaque type S6 = Int
opaque type S7 = Int
opaque type S8 = Int
opaque type S9 = Int
opaque type S10 = Int
opaque type S11 = Int
opaque type S12 = Int
opaque type S13 = Int
f :: ([[[[Int] & (S0 | S1) & (S2 | S3) & (S4 | S5) & (S6 | S7) & (S8 | S9) & (S10 | S11) & (S12 | S13)]] & (S0 | S1) & (S2 | S3) & (S4 | S5) & (S6 | S7) & (S8 | S9) & (S10 | S11) & (S12 | S13)] & (S0 | S1) & (S2 | S3) & (S4 | S5) & (S6 | S7) & (S8 | S9) & (S10 | S11) & (S12 | S13)) -> Int
f = _ -> 1
f
"#;
    let t1 = Instant::now();
    let _ = compile_standalone(c1_opaque_code);
    assert!(
        t1.elapsed().as_secs() < 2,
        "R5-C1 opaque S0..S13 annotation must stay bounded and finish sub-second, took {:?}",
        t1.elapsed()
    );

    // --- R5-C2: Shared `RepWalkCtx` node budget and cycle guard in `resolve_portable_ty_pure` ---
    // 1. Single-hop `4096 * 4096` (`A6 a` with `a = A6 Int`): each side is only 4096 nodes
    //    (passes `decls.rs` `resolve_type_budget` cleanly) and hits `resolve_portable_ty_pure`
    //    directly inside `impl_targets_overlap_with` and `match_impl_target`.
    let c2_single_hop = r#"
type A1 a = (a, a, a, a)
type A2 a = A1 (a, a, a, a)
type A3 a = A2 (a, a, a, a)
type A4 a = A3 (a, a, a, a)
type A5 a = A4 (a, a, a, a)
type A6 a = A5 (a, a, a, a)
record R a = { x :: A6 a }
trait Probe a do
    probe :: a -> Int
end
impl Probe { x :: Int, .. } do
    probe = _ -> 1
end
impl Probe (R (A6 Int)) do
    probe = _ -> 2
end
0
"#;
    let t2 = Instant::now();
    let err_c2_1 = compile_standalone(c2_single_hop)
        .expect_err("R5-C2 single-hop `R (A6 Int)` overlap check must fail closed in resolve_portable_ty_pure")
        .to_string();
    assert!(
        t2.elapsed().as_secs() < 2,
        "R5-C2 single-hop repro must complete rapidly without OOM, took {:?} (err: {})",
        t2.elapsed(),
        err_c2_1
    );
    assert!(
        err_c2_1.contains("Overlapping") || err_c2_1.contains("overlap"),
        "R5-C2 single-hop expected fail-closed overlap error from resolve_portable_ty_pure, got: {}",
        err_c2_1
    );

    let c2_single_hop_match = r#"
type A1 a = (a, a, a, a)
type A2 a = A1 (a, a, a, a)
type A3 a = A2 (a, a, a, a)
type A4 a = A3 (a, a, a, a)
type A5 a = A4 (a, a, a, a)
type A6 a = A5 (a, a, a, a)
record R a = { x :: A6 a }
trait Probe-M a do
    probe-m :: a -> Int
end
impl Probe-M { x :: Int, .. } do
    probe-m = _ -> 1
end
use-r :: R (A6 Int) -> Int
use-r = r -> probe-m r
use-r
"#;
    let t2m = Instant::now();
    let err_c2_1m = compile_standalone(c2_single_hop_match)
        .expect_err("R5-C2 single-hop `match_impl_target` on `R (A6 Int)` must fail closed")
        .to_string();
    assert!(
        t2m.elapsed().as_secs() < 2,
        "R5-C2 single-hop match_impl_target must complete rapidly without OOM, took {:?}",
        t2m.elapsed()
    );
    assert!(
        err_c2_1m.contains("No impl") || err_c2_1m.contains("impl"),
        "R5-C2 single-hop match_impl_target expected clean trait error, got: {}",
        err_c2_1m
    );

    // 2. Multi-hop recursive `record R a = { x :: R (a, ..., a) }` with 8 nested open records
    //    exercising `impl_targets_overlap_with`, `match_impl_target`, and `has_potential_impl`.
    let c2_multi_hop = r#"
record R a = { x :: R (a, a, a, a, a, a, a, a) }
trait Deep-Probe a do
    dprobe :: a -> Int
end
impl Deep-Probe { x :: { x :: { x :: { x :: { x :: { x :: { x :: { x :: Int, .. }, .. }, .. }, .. }, .. }, .. }, .. }, .. } do
    dprobe = _ -> 1
end
impl Deep-Probe (R Int) do
    dprobe = _ -> 2
end
0
"#;
    let t3 = Instant::now();
    let err_c2_2 = compile_standalone(c2_multi_hop)
        .expect_err("R5-C2 multi-hop recursive `R` overlap check must fail closed at RepWalkCtx budget")
        .to_string();
    assert!(
        t3.elapsed().as_secs() < 2,
        "R5-C2 multi-hop overlap repro must complete rapidly without OOM, took {:?}",
        t3.elapsed()
    );
    assert!(
        err_c2_2.contains("Overlapping") || err_c2_2.contains("overlap"),
        "R5-C2 multi-hop expected fail-closed overlap error, got: {}",
        err_c2_2
    );

    // Also exercise `match_impl_target` / `has_potential_impl_resolved` directly on recursive `R`.
    let c2_match_target = r#"
record R a = { x :: R (a, a, a, a, a, a, a, a) }
trait Deep-Match a do
    dmatch :: a -> Int
end
impl Deep-Match { x :: { x :: { x :: { x :: { x :: { x :: { x :: { x :: Int, .. }, .. }, .. }, .. }, .. }, .. }, .. }, .. } do
    dmatch = _ -> 1
end
use-r :: R Int -> Int
use-r = r -> dmatch r
use-r
"#;
    let t4 = Instant::now();
    let err_c2_3 = compile_standalone(c2_match_target)
        .expect_err("R5-C2 match_impl_target on recursive `R Int` must fail closed cleanly")
        .to_string();
    assert!(
        t4.elapsed().as_secs() < 2,
        "R5-C2 match_impl_target must complete rapidly without OOM, took {:?}",
        t4.elapsed()
    );
    assert!(
        err_c2_3.contains("No impl") || err_c2_3.contains("impl"),
        "R5-C2 match_impl_target expected clean trait error, got: {}",
        err_c2_3
    );

    // Positive control for R5-C2: disjoint open-record and nominal-record impls stay accepted.
    assert_eq!(
        eval_standalone(
            r#"
record Box a = { x :: a }
trait Tag-Box a do
    tag-box :: a -> Int
end
impl Tag-Box { x :: Int, .. } do
    tag-box = _ -> 10
end
impl Tag-Box (Box String) do
    tag-box = _ -> 20
end
(tag-box (Box { x = 7 }), tag-box (Box { x = "hi" }))
"#,
        )
        .expect("R5-C2 positive control must compile and run"),
        Data::tuple(vec![Data::Integer(10), Data::Integer(20)])
    );

    // --- R5-C3: Callable ADT & struct-variant constructors vs `Ty::Function` ---
    // CE1: `((Int -> Option Int) | Option Int) -> Int` with `| Some v -> v + 1 | _ -> 0`.
    let err_c3_1 = compile_standalone(
        r#"
f :: ((Int -> Option Int) | Option Int) -> Int
f = x -> match x do
    | Some v -> v + 1
    | _ -> 0
end
f Some
"#,
    )
    .expect_err("R5-C3 CE1: `(Int -> Option Int) | Option Int` matching `Some v` must be rejected")
    .to_string();
    assert!(
        err_c3_1.contains("Type mismatch") || err_c3_1.contains("cannot unify"),
        "R5-C3 CE1 expected type mismatch, got: {}",
        err_c3_1
    );

    // CE2: `(Option Int -> String) & ((Int -> Option Int) -> Int)` with `| Some _ -> "some"`.
    let err_c3_2 = compile_standalone(
        r#"
f :: (Option Int -> String) & ((Int -> Option Int) -> Int)
f = x -> match x do
    | Some _ -> "some"
    | None -> "none"
    | _ -> 1
end
f Some
"#,
    )
    .expect_err("R5-C3 CE2: intersection arm `(Int -> Option Int) -> Int` must not skip `Some _`")
    .to_string();
    assert!(
        err_c3_2.contains("Type mismatch")
            || err_c3_2.contains("cannot unify")
            || err_c3_2.contains("Intersection arm"),
        "R5-C3 CE2 expected type error, got: {}",
        err_c3_2
    );

    // CE3: struct-variant constructor `Box` in `({ val :: Int } -> Shape) | Shape`.
    let err_c3_3 = compile_standalone(
        r#"
type Shape = | Box { val :: Int } | Empty
f :: (({ val :: Int } -> Shape) | Shape) -> Int
f = x -> match x do
    | Box { val } -> val + 1
    | _ -> 0
end
f Box
"#,
    )
    .expect_err("R5-C3 CE3: `({ val :: Int } -> Shape) | Shape` matching `Box { val }` must be rejected")
    .to_string();
    assert!(
        err_c3_3.contains("Type mismatch") || err_c3_3.contains("cannot unify"),
        "R5-C3 CE3 expected type mismatch, got: {}",
        err_c3_3
    );

    // CE4: `f :: (not (Option Int)) -> Int` called with unapplied `Some`.
    let err_c3_4 = compile_standalone(
        r#"
f :: (not (Option Int)) -> Int
f = _ -> 1
f Some
"#,
    )
    .expect_err("R5-C3 CE4: unapplied `Some` must not satisfy `not (Option Int)`")
    .to_string();
    assert!(
        err_c3_4.contains("violates") || err_c3_4.contains("Type mismatch"),
        "R5-C3 CE4 expected negation violation error, got: {}",
        err_c3_4
    );

    // Extra C3 checks: user ADT `not Shape` on `Box`, and sealed opaque wrapper around `Int -> Option Int`.
    let err_c3_5 = compile_standalone(
        r#"
type Shape = | Box { val :: Int } | Empty
f :: (not Shape) -> Int
f = _ -> 1
f Box
"#,
    )
    .expect_err("R5-C3 extra: unapplied struct-variant ctor `Box` must not satisfy `not Shape`")
    .to_string();
    assert!(
        err_c3_5.contains("violates") || err_c3_5.contains("Type mismatch"),
        "R5-C3 extra expected negation violation error, got: {}",
        err_c3_5
    );

    let c3_opaque_fn_lib = r#"
@pub { Fn-Wrap, wrap }
opaque type Fn-Wrap = Int -> Option Int
wrap :: (Int -> Option Int) -> Fn-Wrap
wrap = f -> f
"#;
    let err_c3_6 = compile_two_mod(
        c3_opaque_fn_lib,
        r#"
use vault.{ Fn-Wrap, wrap }
f :: (Fn-Wrap | Option Int) -> Int
f = x -> match x do
    | Some v -> v + 1
    | _ -> 0
end
f (wrap Some)
"#,
    )
    .expect_err("R5-C3 extra: sealed `Fn-Wrap = Int -> Option Int` in union with `Option Int` must reject `Some v`")
    .to_string();
    assert!(
        err_c3_6.contains("Type mismatch") || err_c3_6.contains("cannot unify"),
        "R5-C3 extra expected type mismatch, got: {}",
        err_c3_6
    );

    // --- R5-C4: Transparent open-record parametric alias DAGs & memoized `ty_contains_eff_rv` ---
    let c4_top_level = r#"
type R1 a = { a :: a, b :: a, c :: a, d :: a, e :: a, f :: a, g :: a, h :: a, .. }
type R2 a = R1 (R1 a)
type R3 a = R2 (R2 a)
type R4 a = R3 (R3 a)
type R5 a = R4 (R4 a)
type R6 a = R5 (R5 a)
type R7 a = R6 (R6 a)
type R8 a = R7 (R7 a)
f :: R8 Int -> Int
f = _ -> 1
f
"#;
    let t5 = Instant::now();
    let err_c4_1 = compile_standalone(c4_top_level)
        .expect_err("R5-C4 top-level `R1..R8` open-record DAG must hit complexity limit")
        .to_string();
    assert!(
        t5.elapsed().as_secs() < 2,
        "R5-C4 top-level open-record DAG must reject rapidly, took {:?}",
        t5.elapsed()
    );
    assert!(
        err_c4_1.contains("complexity limit"),
        "R5-C4 top-level expected complexity limit error, got: {}",
        err_c4_1
    );

    // Exact Panel B repro inside `do ... end` with `apply pure-id`.
    let c4_apply_pure = r#"
type R1 a = { a :: a, b :: a, c :: a, d :: a, e :: a, f :: a, g :: a, h :: a, .. }
type R2 a = R1 (R1 a)
type R3 a = R2 (R2 a)
type R4 a = R3 (R3 a)
type R5 a = R4 (R4 a)
type R6 a = R5 (R5 a)
type R7 a = R6 (R6 a)
type R8 a = R7 (R7 a)
pure-id :: a -> a
pure-id = x -> x
apply :: (a -> b) -> a -> b
apply = g -> x -> g x
do
    h :: R8 Int -> Int
    h = _ -> 1
    apply pure-id h
end
"#;
    let t6 = Instant::now();
    let err_c4_2 = compile_standalone(c4_apply_pure)
        .expect_err("R5-C4 `do ... apply pure-id` with `R1..R8` open-record DAG must hit complexity limit")
        .to_string();
    assert!(
        t6.elapsed().as_secs() < 2,
        "R5-C4 `apply pure-id` open-record DAG must reject rapidly, took {:?}",
        t6.elapsed()
    );
    assert!(
        err_c4_2.contains("complexity limit"),
        "R5-C4 `apply pure-id` expected complexity limit error, got: {}",
        err_c4_2
    );

    // Valid smaller open-record DAG (`R1..R3`) inside `do ... apply pure-id` stays fast via memoized `ty_contains_eff_rv`.
    let c4_small_dag = r#"
type R1 a = { a :: a, b :: a, c :: a, d :: a, .. }
type R2 a = R1 (R1 a)
type R3 a = R2 (R2 a)
pure-id :: a -> a
pure-id = x -> x
apply :: (a -> b) -> a -> b
apply = g -> x -> g x
do
    h :: R3 Int -> Int
    h = _ -> 42
    _ = apply pure-id h
    42
end
"#;
    let t7 = Instant::now();
    assert_eq!(
        eval_standalone(c4_small_dag).expect("R5-C4 valid R1..R3 open-record DAG must succeed"),
        Data::Integer(42)
    );
    assert!(
        t7.elapsed().as_secs() < 2,
        "R5-C4 valid R1..R3 open-record DAG with memoized ty_contains_eff_rv must run fast, took {:?}",
        t7.elapsed()
    );

    // --- R5-H1: `bind_pattern` for `Pattern::Lit` on `Ty::Intersection` must not pierce sealed `opaque type` ---
    let h1_lib = r#"
@pub { Secret, Secret-Str, mk, match-inside }
opaque type Secret = Int
opaque type Secret-Str = String
mk :: Int -> Secret
mk = n -> n
match-inside :: (Secret & not "x") -> Int
match-inside = x -> match x do
    | 0 -> 99
    | _ -> 2
end
"#;
    let err_h1_1 = compile_two_mod(
        h1_lib,
        r#"
use vault.{ Secret, mk }
f :: (Secret & not "x") -> Int
f = x -> match x do
    | 0 -> 99
    | _ -> 2
end
f (mk 0)
"#,
    )
    .expect_err("R5-H1: `(Secret & not \"x\")` with `| 0 -> 99` must be rejected outside Secret's module")
    .to_string();
    assert!(
        err_h1_1.contains("cannot match") || err_h1_1.contains("Type mismatch"),
        "R5-H1 expected pattern mismatch error, got: {}",
        err_h1_1
    );

    // `Int & not 0` must reject `| 0 -> ...`.
    let err_h1_2 = compile_standalone(
        r#"
f :: (Int & not 0) -> Int
f = x -> match x do
    | 0 -> 99
    | _ -> 2
end
f 1
"#,
    )
    .expect_err("R5-H1: `Int & not 0` must reject `| 0 -> 99`")
    .to_string();
    assert!(
        err_h1_2.contains("cannot match") || err_h1_2.contains("Type mismatch"),
        "R5-H1 `Int & not 0` expected pattern mismatch error, got: {}",
        err_h1_2
    );

    // `not Secret` (where `Secret = Int`) must reject `| 0 -> ...` outside `Secret`'s module.
    let err_h1_3 = compile_two_mod(
        h1_lib,
        r#"
use vault.{ Secret }
f :: (not Secret) -> Int
f = x -> match x do
    | 0 -> 99
    | _ -> 2
end
f "ok"
"#,
    )
    .expect_err("R5-H1: `not Secret` (Secret = Int) must reject `| 0 -> 99`")
    .to_string();
    assert!(
        err_h1_3.contains("cannot match") || err_h1_3.contains("Type mismatch"),
        "R5-H1 `not Secret` expected pattern mismatch error, got: {}",
        err_h1_3
    );

    // Positive controls for R5-H1: inside defining module, `Int & not 0` matching `| 1`,
    // `Int & not "x"` matching `| 0`, and `(Int | String) & not "x"` matching `| 0`.
    assert_eq!(
        eval_two_mod(
            h1_lib,
            r#"
use vault.{ Secret-Str, mk, match-inside }
f1 :: (Int & not 0) -> Int
f1 = x -> match x do
    | 1 -> 11
    | _ -> 12
end
f2 :: (Int & not "x") -> Int
f2 = x -> match x do
    | 0 -> 21
    | _ -> 22
end
f3 :: ((Int | String) & not "x") -> Int
f3 = x -> match x do
    | 0 -> 31
    | _ -> 32
end
f4 :: (not Secret-Str) -> Int
f4 = x -> match x do
    | 0 -> 41
    | _ -> 42
end
(match-inside (mk 0), match-inside (mk 5), f1 1, f1 2, f2 0, f2 3, f3 0, f3 "y", f4 0)
"#,
        )
        .expect("R5-H1 positive controls must compile and run"),
        Data::tuple(vec![
            Data::Integer(99),
            Data::Integer(2),
            Data::Integer(11),
            Data::Integer(12),
            Data::Integer(21),
            Data::Integer(22),
            Data::Integer(31),
            Data::Integer(32),
            Data::Integer(41),
        ])
    );
}

#[test]
fn wave9b_r5_h2_ltm_procedural_barriers_and_ambiguous_separators() {
    use kikkoscript_common::regex::{
        parse_grammar_spans, CompiledGrammar, GrammarOptions, RegexFlags, RegexProgram,
    };
    use std::collections::BTreeMap;
    use std::path::Path;
    use std::sync::Arc;

    // Cases across `regex` (`ratchet = false`) and `token` (`ratchet = true`) modes,
    // verifying both uncompiled and `CompiledGrammar` produce identical exact spans.
    let cases: &[(&str, bool, &str, usize, &str)] = &[
        // g1: lazy quantifier inside `sep` is a procedural barrier (never probe `body` past it).
        (r#""a"+ % ["b" "x"*? "c"] | "ab""#, false, "aba", 2, "g1 regex on aba -> ab"),
        (r#""a"+ % ["b" "x"*? "c"] | "ab""#, true, "aba", 2, "g1 token on aba -> ab"),
        // g2: `::` cut inside `sep` is a procedural barrier (never probe `body` past it).
        (r#""a"+ % ["b" :: "c"] | "ab""#, false, "aba", 2, "g2 regex on aba -> ab"),
        (r#""a"+ % ["b" :: "c"] | "ab""#, true, "aba", 2, "g2 token on aba -> ab"),
        // g3: `probe_seq_declarative` with trailing optional `"z"?` after procedural-barrier `sep`.
        (r#""a"+ % ["b" "x"*? "c"] "z"? | "ab""#, false, "aba", 2, "g3 regex on aba -> ab"),
        (r#""a"+ % ["b" "x"*? "c"] "z"? | "ab""#, true, "aba", 2, "g3 token on aba -> ab"),
        // g4: purely declarative ambiguous `sep` `["b" | "ba"]`.
        // In greedy `regex` mode, `sep` backtracks `"ba"` -> `"b"` so `"aba"` (3) beats `"ab"` (2).
        (r#""a"+ % ["b" | "ba"] | "ab""#, false, "aba", 3, "g4 regex on aba -> aba"),
        (r#""a"+ % ["b" | "ba"] | "ab""#, false, "ababa", 5, "g4 regex on ababa -> ababa"),
        (r#""a"+ % ["b" | "ba"] "z"? | "ab""#, false, "abaz", 4, "g4 seq regex on abaz -> abaz"),
        // In `:ratchet` `token` mode, `["b" | "ba"]` commits to `"ba"`, so `"a"+` only matches `"a"` (1)
        // and `"ab"` (2) is the true longest match.
        (r#""a"+ % ["b" | "ba"] | "ab""#, true, "aba", 2, "g4 token on aba -> ab"),
        // R4-H3 cases remain exact across both modes and both engines.
        (r#""a"+ % ["bbb" | "b"] | "ab""#, false, "abbb", 2, "r4-h3 regex on abbb -> ab"),
        (r#""a"+ % ["bbb" | "b"] | "ab""#, true, "abbb", 2, "r4-h3 token on abbb -> ab"),
        (r#""a"+ % ["bbb" | "b"] | "ab""#, false, "abbba", 5, "r4-h3 regex on abbba -> abbba"),
        (r#""a"+ % ["bbb" | "b"] | "ab""#, true, "abbba", 5, "r4-h3 token on abbba -> abbba"),
        (r#""a"+ % ["bbb" | "b"] "x"? | "ab""#, false, "abbb", 2, "r4-h3 seq regex on abbb -> ab"),
        (r#""a"+ % ["bbb" | "b"] "x"? | "ab""#, true, "abbb", 2, "r4-h3 seq token on abbb -> ab"),
        (r#""a"+ % ["bbb" | "b"] "x"? | "ab""#, false, "abbba", 5, "r4-h3 seq regex on abbba -> abbba"),
        (r#""a"+ % ["bbb" | "b"] "x"? | "ab""#, true, "abbba", 5, "r4-h3 seq token on abbba -> abbba"),
    ];

    for &(pat, ratchet, input, exp_end, label) in cases {
        let flags = RegexFlags {
            ratchet,
            ..RegexFlags::default()
        };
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
        let u = unc.unwrap_or_else(|e| panic!("R5-H2 uncompiled failed ({}): {:?}", label, e));
        let c = cmp.unwrap_or_else(|e| panic!("R5-H2 compiled failed ({}): {:?}", label, e));
        assert_eq!(
            (u.start, u.end),
            (0, exp_end),
            "R5-H2 uncompiled span mismatch ({})",
            label
        );
        assert_eq!(
            (c.start, c.end),
            (0, exp_end),
            "R5-H2 compiled span mismatch ({})",
            label
        );
        assert_eq!(
            u.captures, c.captures,
            "R5-H2 capture parity mismatch ({})",
            label
        );
    }

    // End-to-end KikkoScript grammar verification across all 4 Panel B counterexamples + R4-H3.
    let h2_script = r#"
g1 = grammar do
    regex top { "a"+ % ["b" "x"*? "c"] | "ab" }
end
g2 = grammar do
    regex top { "a"+ % ["b" :: "c"] | "ab" }
end
g3 = grammar do
    regex top { "a"+ % ["b" "x"*? "c"] "z"? | "ab" }
end
g4 = grammar do
    regex top { "a"+ % ["b" | "ba"] | "ab" }
end
g5 = grammar do
    token top { "a"+ % ["bbb" | "b"] | "ab" }
end
(
    match grammar-parse-result g1 "top" "aba" do | Ok (Parse-Node { text, .. }) -> text | Err _ -> "err" end,
    match grammar-parse-result g2 "top" "aba" do | Ok (Parse-Node { text, .. }) -> text | Err _ -> "err" end,
    match grammar-parse-result g3 "top" "aba" do | Ok (Parse-Node { text, .. }) -> text | Err _ -> "err" end,
    match grammar-parse-result g4 "top" "aba" do | Ok (Parse-Node { text, .. }) -> text | Err _ -> "err" end,
    match grammar-parse-result g5 "top" "abbb" do | Ok (Parse-Node { text, .. }) -> text | Err _ -> "err" end,
    match grammar-parse-result g5 "top" "abbba" do | Ok (Parse-Node { text, .. }) -> text | Err _ -> "err" end,
)
"#;
    let bc_h2 = Host::sandbox(200_000)
        .compile_bytecode(Source::new(h2_script, Path::new("r5_h2.kk")))
        .expect("R5-H2 grammar script must compile");
    let res_h2 = Host::sandbox(200_000)
        .run_bytecode(bc_h2)
        .expect("R5-H2 grammar script must run");
    assert_eq!(
        res_h2,
        Data::tuple(vec![
            Data::string("ab"),
            Data::string("ab"),
            Data::string("ab"),
            Data::string("aba"),
            Data::string("ab"),
            Data::string("abbba"),
        ])
    );
}

#[test]
fn wave9b_r6_c2_c3_m1_type_graph_memoization_and_scan_polarity_regressions() {
    use std::path::Path;
    use std::time::Instant;

    let compile_standalone = |src: &str| {
        Host::sandbox(500_000).compile_bytecode(Source::new(src, Path::new("r6_type.kk")))
    };
    let eval_standalone = |src: &str| {
        let bc = compile_standalone(src).map_err(|e| e.to_string())?;
        Host::sandbox(500_000)
            .run_bytecode(bc)
            .map_err(|e| e.to_string())
    };

    // --- R6-C2: 10-level 8-way opaque alias union DAG passed to `deep-merge` ---
    // Non-map leaf DAG must complete in sub-second time.
    let mut r6_c2_non_map = String::from(
        "m = mod do\n    opaque type A0 = Int\n    opaque type B0 = String\n",
    );
    for i in 1..=10 {
        let p = i - 1;
        r6_c2_non_map.push_str(&format!(
            "    opaque type A{i} = A{p} | B{p} | A{p} | B{p} | A{p} | B{p} | A{p} | B{p}\n"
        ));
        if i < 10 {
            r6_c2_non_map.push_str(&format!(
                "    opaque type B{i} = A{p} | B{p} | A{p} | B{p} | A{p} | B{p} | A{p} | B{p}\n"
            ));
        }
    }
    r6_c2_non_map.push_str(
        "    @pub { A10, mk }\n    mk :: Int -> A10\n    mk = x -> x\nend\n\
         m1 = { \"k\" (m.mk 1) }\n\
         m2 = { \"k\" (m.mk 2) }\n\
         _ = m1 |> deep-merge m2\n\
         42\n",
    );
    let t_c2_ok = Instant::now();
    let res_c2_ok = eval_standalone(&r6_c2_non_map)
        .expect("R6-C2 non-map 10-level 8-way opaque alias DAG in deep-merge must succeed");
    assert_eq!(res_c2_ok, Data::Integer(42));
    assert!(
        t_c2_ok.elapsed().as_secs() < 2,
        "R6-C2 non-map alias DAG in deep-merge must complete rapidly, took {:?}",
        t_c2_ok.elapsed()
    );

    // Map-wrapping leaf DAG must reject sealed opaque Map deep-merge in sub-second time.
    let mut r6_c2_map = String::from(
        "m = mod do\n    opaque type A0 = Map String Int\n    opaque type B0 = String\n",
    );
    for i in 1..=10 {
        let p = i - 1;
        r6_c2_map.push_str(&format!(
            "    opaque type A{i} = A{p} | B{p} | A{p} | B{p} | A{p} | B{p} | A{p} | B{p}\n"
        ));
        if i < 10 {
            r6_c2_map.push_str(&format!(
                "    opaque type B{i} = A{p} | B{p} | A{p} | B{p} | A{p} | B{p} | A{p} | B{p}\n"
            ));
        }
    }
    r6_c2_map.push_str(
        "    @pub { A10, mk }\n    mk :: Map String Int -> A10\n    mk = x -> x\nend\n\
         m1 = { \"k\" (m.mk { \"a\" 1 }) }\n\
         m2 = { \"k\" (m.mk { \"b\" 2 }) }\n\
         m1 |> deep-merge m2\n",
    );
    let t_c2_err = Instant::now();
    let err_c2 = compile_standalone(&r6_c2_map)
        .expect_err("R6-C2 map-wrapping sealed opaque alias DAG in deep-merge must reject")
        .to_string();
    assert!(
        t_c2_err.elapsed().as_secs() < 2,
        "R6-C2 map-wrapping alias DAG must reject rapidly, took {:?}",
        t_c2_err.elapsed()
    );
    assert!(
        err_c2.contains("deep-merge") || err_c2.contains("Sealed opaque"),
        "R6-C2 expected deep-merge rejection, got: {}",
        err_c2
    );

    // --- R6-C3 (1): Depth-15 4-tuple Link DAG `[x1, (x0, x0, x0, x0)] .. [x15, ...]` ---
    let mut r6_c3_quad = String::from("f = ");
    for i in 0..=15 {
        r6_c3_quad.push_str(&format!("x{i} -> "));
    }
    r6_c3_quad.push_str("do\n");
    for i in 1..=15 {
        let p = i - 1;
        r6_c3_quad.push_str(&format!("    _ = [x{i}, (x{p}, x{p}, x{p}, x{p})]\n"));
    }
    r6_c3_quad.push_str("    0\nend\n0\n");
    let t_c3_1 = Instant::now();
    let _ = compile_standalone(&r6_c3_quad);
    assert!(
        t_c3_1.elapsed().as_secs() < 2,
        "R6-C3 depth-15 4-tuple Link DAG must complete rapidly, took {:?}",
        t_c3_1.elapsed()
    );

    // --- R6-C3 (2): Depth-17 binary Link DAG + 8 calls to `apply pure-id` ---
    let mut r6_c3_bin = String::from(
        "pure-id :: a -> a\npure-id = x -> x\n\
         apply :: (a -> b) -> a -> b\napply = g -> x -> g x\n\
         do\n    f = ",
    );
    for i in 0..=17 {
        r6_c3_bin.push_str(&format!("x{i} -> "));
    }
    r6_c3_bin.push_str("do\n");
    for i in 1..=17 {
        let p = i - 1;
        r6_c3_bin.push_str(&format!("        _ = [x{i}, (x{p}, x{p})]\n"));
    }
    for k in 1..=8 {
        r6_c3_bin.push_str(&format!("        _ = apply pure-id {k}\n"));
    }
    r6_c3_bin.push_str("        0\n    end\n    0\nend\n");
    let t_c3_2 = Instant::now();
    let _ = compile_standalone(&r6_c3_bin);
    assert!(
        t_c3_2.elapsed().as_secs() < 2,
        "R6-C3 depth-17 binary Link DAG + 8 apply pure-id calls must complete rapidly, took {:?}",
        t_c3_2.elapsed()
    );

    // --- R6-M1: `scan_polarity` inspects `Ty::Var(id)` `RecordConstraint`s ---
    // Annotated and unannotated open-record higher-order effect counterexamples.
    let r6_m1_annotated = r#"
effect Ask
record Rec = { cb :: () -> Int can Ask }
ho :: (() -> Int can e) -> { cb :: () -> Int can e, .. } -> Int can e
ho = f -> r -> f () + r.cb ()
g = ho (-> 10)
handle (g (Rec { cb = -> Ask () })) with k do
    | Ask () -> k.resume 32
end
"#;
    assert_eq!(
        eval_standalone(r6_m1_annotated)
            .expect("R6-M1 annotated Rec { cb = -> Ask () } must compile and return 42"),
        Data::Integer(42)
    );

    let r6_m1_inferred = r#"
effect Ask
record Rec = { cb :: () -> Int can Ask }
ho = f -> r -> f () + r.cb ()
g = ho (-> 10)
handle (g (Rec { cb = -> Ask () })) with k do
    | Ask () -> k.resume 32
end
"#;
    assert_eq!(
        eval_standalone(r6_m1_inferred)
            .expect("R6-M1 inferred Rec { cb = -> Ask () } must compile and return 42"),
        Data::Integer(42)
    );

    // Positive control: strictly covariant open-record callback effect closes cleanly to pure.
    let r6_m1_covariant = r#"
record Pure-Rec = { cb :: () -> Int can () }
id-open = r -> do
    _ = r.cb
    r
end
pure-check :: { cb :: () -> Int can (), .. } -> Int
pure-check = r -> r.cb ()
pure-check (id-open (Pure-Rec { cb = -> 42 }))
"#;
    assert_eq!(
        eval_standalone(r6_m1_covariant)
            .expect("R6-M1 covariant open-record callback must still close cleanly"),
        Data::Integer(42)
    );
}

#[test]
fn wave9b_r6_c1_h1_h2_h3_h4_l1_ltm_and_quantifier_regressions() {
    use kikkoscript_common::regex::{
        parse_grammar_spans, CompiledGrammar, GrammarOptions, ParseErrorKind, RegexFlags,
        RegexProgram,
    };
    use std::collections::BTreeMap;
    use std::path::Path;
    use std::sync::Arc;
    use std::time::Instant;

    let check_grammar_parity =
        |rules: &[(&str, &str, bool)], start: &str, input: &str, exp_end: usize, label: &str| {
            let mut g = BTreeMap::new();
            for &(name, pat, ratchet) in rules {
                let flags = RegexFlags {
                    ratchet,
                    ..RegexFlags::default()
                };
                g.insert(
                    name.to_string(),
                    Arc::new(
                        RegexProgram::compile(pat, flags)
                            .unwrap_or_else(|e| panic!("compile failed ({label}/{name}): {e:?}")),
                    ),
                );
            }
            let cg = CompiledGrammar::compile(g.clone())
                .unwrap_or_else(|e| panic!("CompiledGrammar failed ({label}): {e:?}"));
            let opts = GrammarOptions::default();
            let mut b_unc = 100_000usize;
            let (unc, _) = parse_grammar_spans(&g, start, input, opts, &mut b_unc, false);
            let mut b_cmp = 100_000usize;
            let cmp = cg.parse_spans(start, input, opts, &mut b_cmp);
            let u = unc.unwrap_or_else(|e| panic!("uncompiled failed ({label}): {e:?}"));
            let c = cmp.unwrap_or_else(|e| panic!("compiled failed ({label}): {e:?}"));
            assert_eq!((u.start, u.end), (0, exp_end), "uncompiled span ({label})");
            assert_eq!((c.start, c.end), (0, exp_end), "compiled span ({label})");
            assert_eq!(u.captures, c.captures, "capture parity ({label})");
        };

    // --- R6-C1: Zero-progress quantifier with `min = usize::MAX, max = None` must never panic ---
    let c1_pat = r#"["a"?] ** 18446744073709551615..* %% [ "" | "b" ] | "x""#;
    let c1_prog = Arc::new(
        RegexProgram::compile(c1_pat, RegexFlags::default())
            .expect("R6-C1 pattern must compile"),
    );
    let mut c1_g = BTreeMap::new();
    c1_g.insert("top".to_string(), c1_prog);
    let c1_cg = CompiledGrammar::compile(c1_g.clone()).expect("R6-C1 CompiledGrammar");
    let mut b1 = 20_000usize;
    let (r_unc, _) = parse_grammar_spans(&c1_g, "top", "b", GrammarOptions::default(), &mut b1, false);
    let mut b2 = 20_000usize;
    let r_cmp = c1_cg.parse_spans("top", "b", GrammarOptions::default(), &mut b2);
    assert_eq!(r_unc.is_ok(), r_cmp.is_ok(), "R6-C1 parity on `b`");

    // Nested R6-C1 inside `probe_declarative_endpoints` must also never overflow.
    let c1_nested = r#""a"+ % [["a"?] ** 18446744073709551615..* %% [ "" | "b" ]] | "x""#;
    let mut c1_ng = BTreeMap::new();
    c1_ng.insert(
        "top".to_string(),
        Arc::new(
            RegexProgram::compile(c1_nested, RegexFlags::default())
                .expect("R6-C1 nested pattern must compile"),
        ),
    );
    let c1_ncg = CompiledGrammar::compile(c1_ng.clone()).expect("R6-C1 nested CompiledGrammar");
    let mut b3 = 20_000usize;
    let (rn_unc, _) =
        parse_grammar_spans(&c1_ng, "top", "ab", GrammarOptions::default(), &mut b3, false);
    let mut b4 = 20_000usize;
    let rn_cmp = c1_ncg.parse_spans("top", "ab", GrammarOptions::default(), &mut b4);
    assert_eq!(rn_unc.is_ok(), rn_cmp.is_ok(), "R6-C1 nested parity on `ab`");

    // End-to-end KikkoScript `regex-compile` + `regex-match-at` for R6-C1.
    let c1_script = r#"
_ = match regex-compile "[\"a\"?] ** 18446744073709551615..* %% [ \"\" | \"b\" ] | \"x\"" do
    | Ok rx -> regex-match-at rx 0 "b"
    | Err _ -> None
end
42
"#;
    let c1_bc = Host::sandbox(200_000)
        .compile_bytecode(Source::new(c1_script, Path::new("r6_c1.kk")))
        .expect("R6-C1 script compile");
    // Must complete cleanly without panicking (either `Ok(42)` or a recoverable grammar error).
    match Host::sandbox(200_000).run_bytecode(c1_bc) {
        Ok(val) => assert_eq!(val, Data::Integer(42)),
        Err(err) => assert!(
            err.to_string().contains("grammar-error") || err.to_string().contains("depth"),
            "R6-C1 expected clean grammar error or Ok(42), got: {err}"
        ),
    }

    // --- R6-H1: O(4096 * N) linear-scan elimination on N=150_000 `"a,"` + 4 KiB `"b"` suffix ---
    let mut h1_input = String::with_capacity(150_000 * 2 + 4096);
    for _ in 0..150_000 {
        h1_input.push_str("a,");
    }
    for _ in 0..4096 {
        h1_input.push('b');
    }
    let h1_branch = r#""a"+ % ["," | "b"+] "z""#;
    let h1_pat = (0..8)
        .map(|_| h1_branch)
        .collect::<Vec<_>>()
        .join(" | ");
    let mut h1_g = BTreeMap::new();
    h1_g.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile(&h1_pat, RegexFlags::default()).unwrap()),
    );
    let h1_cg = CompiledGrammar::compile(h1_g.clone()).unwrap();
    let t_h1 = Instant::now();
    let mut h1_budget = 200_000usize;
    let h1_res = h1_cg.parse_spans("top", &h1_input, GrammarOptions::default(), &mut h1_budget);
    assert!(
        t_h1.elapsed().as_secs() < 2,
        "R6-H1 150k + 4KiB across 8 AltLongest branches (tight budget) must be fast and bounded, took {:?}",
        t_h1.elapsed()
    );
    assert!(
        matches!(
            &h1_res,
            Err(e) if matches!(e.kind, ParseErrorKind::StepBudget | ParseErrorKind::OutputLimit)
        ),
        "R6-H1 expected clean budget truncation, got: {:?}",
        h1_res
    );

    // Also run with enough budget to traverse all 150_000 `"a,"` items and enter
    // `probe_quant_ambiguous_sep` on the 4 KiB `"b"` suffix (previously O(4096 * N) unmetered).
    let t_h1_deep = Instant::now();
    let mut h1_deep_budget = 4_000_000usize;
    let h1_deep_res = h1_cg.parse_spans(
        "top",
        &h1_input,
        GrammarOptions::default(),
        &mut h1_deep_budget,
    );
    assert!(
        t_h1_deep.elapsed().as_secs() < 2,
        "R6-H1 150k + 4KiB reaching ambiguous sep across 8 branches must stay fast, took {:?}",
        t_h1_deep.elapsed()
    );
    assert!(
        matches!(
            &h1_deep_res,
            Err(e) if matches!(e.kind, ParseErrorKind::StepBudget | ParseErrorKind::OutputLimit)
        ),
        "R6-H1 deep expected clean budget truncation, got: {:?}",
        h1_deep_res
    );

    // --- R6-H2: `:ratchet` (`QuantMode::Ratchet`) never clears `ambiguous` on incomplete `sep` ---
    check_grammar_parity(
        &[("top", r#""a"+ % [["b" | "bb"] "c"] | "ab""#, true)],
        "top",
        "abba",
        2,
        "R6-H2 #1 token % on abba -> ab",
    );
    check_grammar_parity(
        &[("top", r#""a"+ % [["b" | "bb"] "c"] "z"? | "ab""#, true)],
        "top",
        "abba",
        2,
        "R6-H2 #2 token % seq z? on abba -> ab",
    );
    check_grammar_parity(
        &[("top", r#""a"+ %% [["b" | "bb"] "c"] | "ab""#, true)],
        "top",
        "abb",
        2,
        "R6-H2 #3 token %% on abb -> ab",
    );
    check_grammar_parity(
        &[("top", r#""a"+: % [["b" | "bb"] "c"] | "ab""#, false)],
        "top",
        "abba",
        2,
        "R6-H2 #4 regex +: % on abba -> ab",
    );
    check_grammar_parity(
        &[("top", r#""a" ** 1 %% [["b" | "bb"] "c"] | "ab""#, true)],
        "top",
        "abb",
        2,
        "R6-H2 extra post-loop token ** 1 %% on abb -> ab",
    );
    check_grammar_parity(
        &[("top", r#""a"+ % [["b" | "bb"] "c" | "b"] | "ab""#, true)],
        "top",
        "abba",
        2,
        "R6-H2 extra token nested alt on abba -> ab",
    );
    check_grammar_parity(
        &[("top", r#""a"+ % [["b" | "bb"] "c"] | "ab""#, true)],
        "top",
        "abbca",
        5,
        "R6-H2 positive control token on abbca -> abbca",
    );
    check_grammar_parity(
        &[("top", r#""a"+: % [["b" | "bb"] "c"] | "ab""#, false)],
        "top",
        "abca",
        4,
        "R6-H2 positive control regex +: on abca -> abca",
    );

    // --- R6-H3: Atomic `Subrule`, overridden `Builtin`, and `ProtoDispatch` candidates ---
    check_grammar_parity(
        &[
            ("sep", r#""b" | "ba""#, false),
            ("top", r#""a"+ % <sep> | "ab""#, false),
        ],
        "top",
        "aba",
        2,
        "R6-H3 #1 regex sep subrule on aba -> ab",
    );
    check_grammar_parity(
        &[
            ("sep", r#"<*>"#, false),
            ("sep:sym<1>", r#""b""#, false),
            ("sep:sym<2>", r#""ba""#, false),
            ("top", r#""a"+ % <sep> | "ab""#, false),
        ],
        "top",
        "aba",
        2,
        "R6-H3 #2 proto regex sep on aba -> ab",
    );
    check_grammar_parity(
        &[
            ("alpha", r#""b" | "ba""#, false),
            ("top", r#""a"+ % <alpha> | "ab""#, false),
        ],
        "top",
        "aba",
        2,
        "R6-H3 #3 overridden regex alpha on aba -> ab",
    );
    check_grammar_parity(
        &[
            ("sep", r#"["b" | "bb"] "c""#, false),
            ("top", r#""a"+ % <sep> | "ab""#, false),
        ],
        "top",
        "abba",
        2,
        "R6-H3 extra seq subrule incomplete on abba -> ab",
    );
    check_grammar_parity(
        &[
            ("sep", r#"["b" | "bb"] "c""#, false),
            ("top", r#""a"+ % <sep> | "ab""#, false),
        ],
        "top",
        "abca",
        4,
        "R6-H3 extra seq subrule complete on abca -> abca",
    );

    // --- R6-H4: Nested quantifiers, ambiguous-body quantifiers, `ConjLongest`, and `cut` vs `terminated` ---
    check_grammar_parity(
        &[("top", r#""a"+ % ["b"+ % "a"] | "ab""#, false)],
        "top",
        "abab",
        3,
        "R6-H4 #1 nested separated quant on abab -> aba",
    );
    check_grammar_parity(
        &[("top", r#""a"+ % [["b" | "ba"]+] | "ab""#, false)],
        "top",
        "aba",
        3,
        "R6-H4 #2 ambiguous-body quant + on aba -> aba",
    );
    check_grammar_parity(
        &[("top", r#""a"+ % [["b" | "ba"] ** 2] | "ab""#, false)],
        "top",
        "abba",
        4,
        "R6-H4 #3 ambiguous-body quant ** 2 on abba -> abba",
    );
    check_grammar_parity(
        &[("top", r#""a"+ % [["b" | "ba"] & ["b" | "ba"]] | "ab""#, false)],
        "top",
        "aba",
        3,
        "R6-H4 #4 ConjLongest ambiguous sep on aba -> aba",
    );
    check_grammar_parity(
        &[("top", r#""a"+ % ["ba" "x"*? "c" | "b"] | "ab""#, false)],
        "top",
        "aba",
        3,
        "R6-H4 #5 non-cut lazy barrier in alt sep on aba -> aba",
    );
    check_grammar_parity(
        &[("top", r#""a"+ % ["ba" :: "c" | "b"] | "ab""#, false)],
        "top",
        "aba",
        2,
        "R6-H4 #5 cut negative control in alt sep on aba -> ab",
    );
    check_grammar_parity(
        &[("top", r#""a"+ % ["b" :: "c"] "bb" | "ab""#, true)],
        "top",
        "abb",
        2,
        "R6-H4 #6a token sep :: cut before bb on abb -> ab",
    );
    check_grammar_parity(
        &[("top", r#""a"+ % ["b" ::: "c"] "bb" | "ab""#, false)],
        "top",
        "abb",
        2,
        "R6-H4 #6b regex sep ::: cut before bb on abb -> ab",
    );
    check_grammar_parity(
        &[("top", r#""a"+ % ["b" :: "c"] "bb" | "ab""#, false)],
        "top",
        "abb",
        2,
        "R6-H4 #6c regex sep :: cut before bb on abb -> ab",
    );
    check_grammar_parity(
        &[("top", r#""a"+ % ["b" :: "c"] "bc" | "z""#, true)],
        "top",
        "abc",
        3,
        "R6-H4 #6 positive control token sep :: succeeds on abc -> abc",
    );

    // --- R6-L1: Overridden `Builtin` proto dispatch updates `current_rule_id` / `current_rule` ---
    check_grammar_parity(
        &[
            ("alpha", r#"<*>"#, false),
            ("alpha:sym<1>", r#""b""#, false),
            ("alpha:sym<2>", r#""ba""#, false),
            ("top", r#"<alpha> | "b""#, false),
        ],
        "top",
        "ba",
        2,
        "R6-L1 proto regex alpha override on ba -> ba",
    );

    // End-to-end KikkoScript `grammar do ... end` verification across R6-H2, R6-H3, R6-H4, and R6-L1.
    let r6_grammar_script = r#"
gh2-1 = grammar do
    token top { "a"+ % [["b" | "bb"] "c"] | "ab" }
end
gh2-2 = grammar do
    token top { "a"+ % [["b" | "bb"] "c"] "z"? | "ab" }
end
gh2-3 = grammar do
    token top { "a"+ %% [["b" | "bb"] "c"] | "ab" }
end
gh2-4 = grammar do
    regex top { "a"+: % [["b" | "bb"] "c"] | "ab" }
end
gh3-1 = grammar do
    regex sep { "b" | "ba" }
    regex top { "a"+ % <sep> | "ab" }
end
gh3-2 = grammar do
    proto regex sep { <*> }
    multi regex sep:sym<1> { "b" }
    multi regex sep:sym<2> { "ba" }
    regex top { "a"+ % <sep> | "ab" }
end
gh3-3 = grammar do
    regex alpha { "b" | "ba" }
    regex top { "a"+ % <alpha> | "ab" }
end
gh4-1 = grammar do
    regex top { "a"+ % ["b"+ % "a"] | "ab" }
end
gh4-2 = grammar do
    regex top { "a"+ % [["b" | "ba"]+] | "ab" }
end
gh4-3 = grammar do
    regex top { "a"+ % [["b" | "ba"] ** 2] | "ab" }
end
gh4-4 = grammar do
    regex top { "a"+ % [["b" | "ba"] & ["b" | "ba"]] | "ab" }
end
gh4-5 = grammar do
    regex top { "a"+ % ["ba" "x"*? "c" | "b"] | "ab" }
end
gh4-6a = grammar do
    token top { "a"+ % ["b" :: "c"] "bb" | "ab" }
end
gh4-6b = grammar do
    regex top { "a"+ % ["b" ::: "c"] "bb" | "ab" }
end
gl1 = grammar do
    proto regex alpha { <*> }
    multi regex alpha:sym<1> { "b" }
    multi regex alpha:sym<2> { "ba" }
    regex top { <alpha> | "b" }
end
parse-text = g -> s -> match grammar-parse-result g "top" s do
    | Ok (Parse-Node { text, .. }) -> text
    | Err _ -> "err"
end
[
    parse-text gh2-1 "abba",
    parse-text gh2-2 "abba",
    parse-text gh2-3 "abb",
    parse-text gh2-4 "abba",
    parse-text gh3-1 "aba",
    parse-text gh3-2 "aba",
    parse-text gh3-3 "aba",
    parse-text gh4-1 "abab",
    parse-text gh4-2 "aba",
    parse-text gh4-3 "abba",
    parse-text gh4-4 "aba",
    parse-text gh4-5 "aba",
    parse-text gh4-6a "abb",
    parse-text gh4-6b "abb",
    parse-text gl1 "ba",
]
"#;
    let bc_r6 = Host::sandbox(400_000)
        .compile_bytecode(Source::new(r6_grammar_script, Path::new("r6_ltm.kk")))
        .expect("R6 grammar script must compile");
    let res_r6 = Host::sandbox(400_000)
        .run_bytecode(bc_r6)
        .expect("R6 grammar script must run");
    assert_eq!(
        res_r6,
        Data::list(vec![
            Data::string("ab"),
            Data::string("ab"),
            Data::string("ab"),
            Data::string("ab"),
            Data::string("ab"),
            Data::string("ab"),
            Data::string("ab"),
            Data::string("aba"),
            Data::string("aba"),
            Data::string("abba"),
            Data::string("aba"),
            Data::string("aba"),
            Data::string("ab"),
            Data::string("ab"),
            Data::string("ba"),
        ])
    );
}

#[test]
fn wave9b_r7_c1_c2_c3_h1_type_graph_memoization_and_monomorphic_sharing_regressions() {
    use std::path::Path;
    use std::time::Instant;

    let compile_standalone = |code: &str| {
        Host::sandbox(200_000).compile_bytecode(Source::new(code, Path::new("r7_test.kk")))
    };
    let eval_standalone = |code: &str| -> Result<Data, String> {
        let bc = compile_standalone(code).map_err(|e| e.to_string())?;
        Host::sandbox(200_000)
            .run_bytecode(bc)
            .map_err(|e| e.to_string())
    };

    // --- R7-C1 (1): Depth-15 `record-merge` + `Quad` `RowVarState::LinkField` DAG (plain) ---
    let mut r7_c1_plain = String::from(
        "record Tag = { tag :: Int }\n\
         record Quad a = { a :: a, b :: a, c :: a, d :: a }\n\
         pure-id :: a -> a\npure-id = x -> x\n\
         apply :: (a -> b) -> a -> b\napply = g -> x -> g x\n\
         f = ",
    );
    for i in 0..=15 {
        r7_c1_plain.push_str(&format!("r{i} -> "));
    }
    r7_c1_plain.push_str("do\n");
    for i in 0..=15 {
        r7_c1_plain.push_str(&format!(
            "    _ = record-merge (Tag {{ tag = 1 }}) r{i}\n"
        ));
    }
    for i in 1..=15 {
        let p = i - 1;
        r7_c1_plain.push_str(&format!(
            "    _ = [r{i}, record-merge (Quad {{ a = r{p}, b = r{p}, c = r{p}, d = r{p} }}) (Tag {{ tag = 1 }})]\n"
        ));
    }
    r7_c1_plain.push_str("    _ = apply pure-id 1\n    0\nend\n0\n");
    let t_c1_plain = Instant::now();
    let err_c1_plain = compile_standalone(&r7_c1_plain)
        .expect_err("R7-C1 depth-15 LinkField DAG (4^15 nodes) must trip generalize complexity limit cleanly")
        .to_string();
    assert!(
        t_c1_plain.elapsed().as_secs() < 2,
        "R7-C1 depth-15 record-merge + Quad LinkField DAG must complete sub-second, took {:?}",
        t_c1_plain.elapsed()
    );
    assert!(
        err_c1_plain.contains("complexity limit"),
        "R7-C1 depth-15 LinkField DAG (plain) expected complexity limit, got: {}",
        err_c1_plain
    );

    // --- R7-C1 (2): Same `RowVarState::LinkField` DAG with `mut z = r10` (4^10 nodes) ---
    let mut r7_c1_mut = String::from(
        "record Tag = { tag :: Int }\n\
         record Quad a = { a :: a, b :: a, c :: a, d :: a }\n\
         f = ",
    );
    for i in 0..=15 {
        r7_c1_mut.push_str(&format!("r{i} -> "));
    }
    r7_c1_mut.push_str("do\n");
    for i in 0..=15 {
        r7_c1_mut.push_str(&format!(
            "    _ = record-merge (Tag {{ tag = 1 }}) r{i}\n"
        ));
    }
    for i in 1..=15 {
        let p = i - 1;
        r7_c1_mut.push_str(&format!(
            "    _ = [r{i}, record-merge (Quad {{ a = r{p}, b = r{p}, c = r{p}, d = r{p} }}) (Tag {{ tag = 1 }})]\n"
        ));
    }
    r7_c1_mut.push_str("    mut z = r10\n    _ = z\n    0\nend\n0\n");
    let t_c1_mut = Instant::now();
    let err_c1_mut = compile_standalone(&r7_c1_mut)
        .expect_err("R7-C1 depth-15 LinkField DAG with `mut z = r10` must trip complexity limit cleanly")
        .to_string();
    assert!(
        t_c1_mut.elapsed().as_secs() < 2,
        "R7-C1 depth-15 LinkField DAG with `mut z = r10` must complete sub-second, took {:?}",
        t_c1_mut.elapsed()
    );
    assert!(
        err_c1_mut.contains("complexity limit"),
        "R7-C1 depth-15 LinkField DAG with `mut z = r10` expected complexity limit, got: {}",
        err_c1_mut
    );

    // --- R7-C2: Depth-26 binary `Ty::Union` `TyVarState::Link` DAG + `a26 ~ "x"` ---
    let mut r7_c2 = String::from("mk :: a -> b -> (a | b | Int)\nmk = _ -> _ -> 1\na0 = 1\n");
    for i in 1..=26 {
        let p = i - 1;
        r7_c2.push_str(&format!("a{i} = mk a{p} a{p}\n"));
    }
    let r7_c2_ok = format!("{r7_c2}a26 + 1\n");
    let r7_c2_err = format!("{r7_c2}a26 ~ \"x\"\n");
    let t_c2_ok = Instant::now();
    assert_eq!(
        eval_standalone(&r7_c2_ok)
            .expect("R7-C2 depth-26 binary Ty::Union DAG `a26 + 1` must evaluate to 2"),
        Data::Integer(2)
    );
    assert!(
        t_c2_ok.elapsed().as_secs() < 2,
        "R7-C2 depth-26 binary Ty::Union Link DAG (`a26 + 1`) must complete sub-second, took {:?}",
        t_c2_ok.elapsed()
    );
    let t_c2 = Instant::now();
    let err_c2 = compile_standalone(&r7_c2_err)
        .expect_err("R7-C2 `a26 ~ \"x\"` must widen depth-26 Union DAG to Int and reject concat with String")
        .to_string();
    assert!(
        t_c2.elapsed().as_secs() < 2,
        "R7-C2 depth-26 binary Ty::Union Link DAG (`a26 ~ \"x\"`) must complete sub-second, took {:?}",
        t_c2.elapsed()
    );
    assert!(
        err_c2.contains("Type mismatch") || err_c2.contains("cannot unify") || err_c2.contains("String"),
        "R7-C2 expected smartmatch type error, got: {}",
        err_c2
    );

    // Also test R7-C2 when linked via lambda unification variables.
    let mut r7_c2_lam = String::from("mk :: a -> b -> (a | b | Int)\nmk = _ -> _ -> 1\nf = ");
    for i in 0..=26 {
        r7_c2_lam.push_str(&format!("a{i} -> "));
    }
    r7_c2_lam.push_str("do\n    _ = a0 + 1\n");
    for i in 1..=26 {
        let p = i - 1;
        r7_c2_lam.push_str(&format!("    _ = [a{i}, mk a{p} a{p}]\n"));
    }
    r7_c2_lam.push_str("    a26 ~ \"x\"\nend\n0\n");
    let t_c2_lam = Instant::now();
    let err_c2_lam = compile_standalone(&r7_c2_lam)
        .expect_err("R7-C2 lambda-linked `a26 ~ \"x\"` must reject Int vs String cleanly")
        .to_string();
    assert!(
        t_c2_lam.elapsed().as_secs() < 2,
        "R7-C2 depth-26 lambda-linked Ty::Union DAG must complete sub-second, took {:?}",
        t_c2_lam.elapsed()
    );
    assert!(
        err_c2_lam.contains("Type mismatch")
            || err_c2_lam.contains("cannot unify")
            || err_c2_lam.contains("String"),
        "R7-C2 lambda-linked expected smartmatch type error, got: {}",
        err_c2_lam
    );

    // --- R7-C3 (1): 13-line `mut x0..mut x11` 4-way tuple OOM trigger ---
    let mut r7_c3_mut = String::from("mut x0 = 1\n");
    for i in 1..=11 {
        let p = i - 1;
        r7_c3_mut.push_str(&format!("mut x{i} = (x{p}, x{p}, x{p}, x{p})\n"));
    }
    r7_c3_mut.push_str("0\n");
    let t_c3_mut = Instant::now();
    let res_c3_mut = compile_standalone(&r7_c3_mut);
    assert!(
        t_c3_mut.elapsed().as_secs() < 2,
        "R7-C3 mut x0..x11 4-way tuple chain must complete sub-second without OOM, took {:?}",
        t_c3_mut.elapsed()
    );
    assert!(
        res_c3_mut.is_ok(),
        "R7-C3 DAG-shared mut x0..x11 should compile cleanly, got: {:?}",
        res_c3_mut.err()
    );

    // --- R7-C3 (2): Pure immutable expansive `x0 = do _ = id 0; 1 end .. x11` ---
    let mut r7_c3_exp = String::from("id = x -> x\nx0 = do _ = id 0\n    1\nend\n");
    for i in 1..=11 {
        let p = i - 1;
        r7_c3_exp.push_str(&format!(
            "x{i} = do _ = id 0\n    (x{p}, x{p}, x{p}, x{p})\nend\n"
        ));
    }
    r7_c3_exp.push_str("0\n");
    let t_c3_exp = Instant::now();
    let res_c3_exp = compile_standalone(&r7_c3_exp);
    assert!(
        t_c3_exp.elapsed().as_secs() < 2,
        "R7-C3 pure expansive x0..x11 must complete sub-second without OOM, took {:?}",
        t_c3_exp.elapsed()
    );
    assert!(
        res_c3_exp.is_ok(),
        "R7-C3 DAG-shared pure expansive x0..x11 should compile cleanly, got: {:?}",
        res_c3_exp.err()
    );

    // --- R7-C3 (3): Repeated cloning of a ~16k-node generalized `Scheme::mono` hits `instantiate_node_budget` ---
    let mut r7_c3_inst = String::from("x0 = 1\n");
    for i in 1..=7 {
        let p = i - 1;
        r7_c3_inst.push_str(&format!("x{i} = (x{p}, x{p}, x{p}, x{p})\n"));
    }
    for _ in 0..30 {
        r7_c3_inst.push_str("_ = x7\n");
    }
    r7_c3_inst.push_str("0\n");
    let t_c3_inst = Instant::now();
    let err_c3_inst = compile_standalone(&r7_c3_inst)
        .expect_err("R7-C3 30x copies of 16k-node concrete scheme must trip instantiate_node_budget")
        .to_string();
    assert!(
        t_c3_inst.elapsed().as_secs() < 2,
        "R7-C3 instantiate_node_budget trip must complete sub-second, took {:?}",
        t_c3_inst.elapsed()
    );
    assert!(
        err_c3_inst.contains("complexity limit"),
        "R7-C3 expected complexity limit error, got: {}",
        err_c3_inst
    );

    // --- R7-H1: `y0..y300` + `z0..z14` + `mut m1..m5 = z14` ---
    let mut r7_h1 = String::from("mut y0 = 1\n");
    for i in 1..=300 {
        let p = i - 1;
        r7_h1.push_str(&format!("mut y{i} = (y{p}, 1)\n"));
    }
    r7_h1.push_str("mut z0 = (y300, () -> 1)\n");
    for i in 1..=14 {
        let p = i - 1;
        r7_h1.push_str(&format!("mut z{i} = (z{p}, z{p})\n"));
    }
    for k in 1..=5 {
        r7_h1.push_str(&format!("mut m{k} = z14\n_ = m{k}\n"));
    }
    r7_h1.push_str("0\n");
    let t_h1 = Instant::now();
    let res_h1 = compile_standalone(&r7_h1);
    assert!(
        t_h1.elapsed().as_secs() < 2,
        "R7-H1 y0..y300 + z0..z14 + mut m1..m5 must complete sub-second, took {:?}",
        t_h1.elapsed()
    );
    assert!(
        res_h1.is_ok(),
        "R7-H1 DAG-preserving open_covariant_closed_effects should compile cleanly, got: {:?}",
        res_h1.err()
    );

    // Positive control for R7-H1: unannotated `mut` binding holding a DAG of closed-pure
    // functions opens covariant closed effects so reassignment to an effectful fn still works.
    let r7_h1_pos = r#"
effect Ask
z0 = (() -> 1, () -> 2)
mut m = (z0, z0)
m := ((() -> Ask (), () -> 2), (() -> 3, () -> 4))
handle (m.0.0 ()) with k do
    | Ask () -> k.resume 42
end
"#;
    assert_eq!(
        eval_standalone(r7_h1_pos)
            .expect("R7-H1 positive control mut DAG reassignment to effectful fn must succeed"),
        Data::Integer(42)
    );
}

#[test]
fn wave9b_r7_h2_h3_h4_h5_ltm_streaming_ratchet_and_cut_scoping_regressions() {
    use kikkoscript_common::regex::{
        parse_grammar_spans, CompiledGrammar, GrammarOptions, ParseErrorKind, RegexFlags,
        RegexProgram, RegexRuntimeError,
    };
    use std::collections::BTreeMap;
    use std::path::Path;
    use std::sync::Arc;
    use std::time::Instant;

    let check_grammar_parity =
        |rules: &[(&str, &str, bool)], start: &str, input: &str, exp_end: usize, label: &str| {
            let mut g = BTreeMap::new();
            for &(name, pat, ratchet) in rules {
                let flags = RegexFlags {
                    ratchet,
                    ..RegexFlags::default()
                };
                g.insert(
                    name.to_string(),
                    Arc::new(
                        RegexProgram::compile(pat, flags)
                            .unwrap_or_else(|e| panic!("compile failed ({label}/{name}): {e:?}")),
                    ),
                );
            }
            let cg = CompiledGrammar::compile(g.clone())
                .unwrap_or_else(|e| panic!("CompiledGrammar failed ({label}): {e:?}"));
            let opts = GrammarOptions::default();
            let mut b_unc = 100_000usize;
            let (unc, _) = parse_grammar_spans(&g, start, input, opts, &mut b_unc, false);
            let mut b_cmp = 100_000usize;
            let cmp = cg.parse_spans(start, input, opts, &mut b_cmp);
            let u = unc.unwrap_or_else(|e| panic!("uncompiled failed ({label}): {e:?}"));
            let c = cmp.unwrap_or_else(|e| panic!("compiled failed ({label}): {e:?}"));
            assert_eq!((u.start, u.end), (0, exp_end), "uncompiled span ({label})");
            assert_eq!((c.start, c.end), (0, exp_end), "compiled span ({label})");
            assert_eq!(u.captures, c.captures, "capture parity ({label})");
        };

    // --- R7-H2: 8,193-branch `ConjLongest` `"x"+ % ["a"+&...&"a"+] "z" | "y"` under 64 KiB alloc_budget ---
    let mut conj_inner = String::with_capacity(8_193 * 5);
    for i in 0..8_193 {
        if i > 0 {
            conj_inner.push('&');
        }
        conj_inner.push_str("\"a\"+");
    }
    let h2_pat = format!("\"x\"+ % [{}] \"z\" | \"y\"", conj_inner);
    let h2_prog = Arc::new(
        RegexProgram::compile(&h2_pat, RegexFlags::default())
            .expect("R7-H2 8193-branch ConjLongest must compile"),
    );

    // 1. Tight step_budget (20_000) + tight alloc_budget (64 KiB): must return StepBudgetExceeded quickly.
    let t_h2_tight = Instant::now();
    let mut step_budget_tight = 20_000usize;
    let err_tight = h2_prog
        .match_at_bounded("xaaaaz", 0, &mut step_budget_tight, 64 * 1024)
        .expect_err("R7-H2 tight step_budget must return StepBudgetExceeded");
    assert!(
        matches!(err_tight, RegexRuntimeError::StepBudgetExceeded),
        "R7-H2 expected StepBudgetExceeded, got {:?}",
        err_tight
    );
    assert!(
        t_h2_tight.elapsed().as_secs() < 2,
        "R7-H2 tight step_budget must complete rapidly, took {:?}",
        t_h2_tight.elapsed()
    );

    // 2. Generous step_budget + tight 64 KiB alloc_budget on `"xaaaaz"`: streaming O(64)
    //    `ConjLongest` never performs multi-MB allocations and halts cleanly within 64 KiB.
    let t_h2_alloc = Instant::now();
    let mut step_budget_alloc = 5_000_000usize;
    let res_alloc = h2_prog.match_at_bounded("xaaaaz", 0, &mut step_budget_alloc, 64 * 1024);
    assert!(
        matches!(
            res_alloc,
            Ok(None)
                | Err(RegexRuntimeError::OutputLimitExceeded(_))
                | Err(RegexRuntimeError::StepBudgetExceeded)
        ),
        "R7-H2 64 KiB alloc_budget must halt cleanly without OOM or stack overflow, got {:?}",
        res_alloc
    );
    assert!(
        t_h2_alloc.elapsed().as_secs() < 2,
        "R7-H2 64 KiB alloc_budget must finish rapidly, took {:?}",
        t_h2_alloc.elapsed()
    );

    // 3. Generous step_budget + 4 MiB alloc_budget on `"xaaaaxz"`: matches full span cleanly
    //    in O(64) LTM memory and O(1) Rust stack (far below the old ~25 MiB `all_branch_ends`).
    let t_h2_stream = Instant::now();
    let mut step_budget_stream = 5_000_000usize;
    let res_stream = h2_prog
        .match_at_bounded("xaaaaxz", 0, &mut step_budget_stream, 4 * 1024 * 1024)
        .expect("R7-H2 streaming 8193-branch ConjLongest must succeed within 4 MiB");
    assert_eq!(
        res_stream.map(|m| (m.start, m.end)),
        Some((0, 7)),
        "R7-H2 8193-branch ConjLongest must match full `xaaaaxz`"
    );
    assert!(
        t_h2_stream.elapsed().as_secs() < 2,
        "R7-H2 streaming 8193-branch ConjLongest must finish rapidly, took {:?}",
        t_h2_stream.elapsed()
    );

    // Also test via CompiledGrammar under 64 KiB alloc_budget and tight step_budget.
    let mut h2_g = BTreeMap::new();
    h2_g.insert("top".to_string(), h2_prog);
    let h2_cg = CompiledGrammar::compile(h2_g).expect("R7-H2 CompiledGrammar");
    let mut cg_budget = 20_000usize;
    let cg_res = h2_cg.parse_spans(
        "top",
        "xaaaaz",
        GrammarOptions {
            max_alloc_bytes: 64 * 1024,
            ..GrammarOptions::default()
        },
        &mut cg_budget,
    );
    assert!(
        matches!(&cg_res, Err(e) if e.kind == ParseErrorKind::StepBudget),
        "R7-H2 CompiledGrammar expected StepBudget, got {:?}",
        cg_res
    );

    // --- R7-H3: Explicit `QuantMode::Ratchet` arm + ambiguous-body `Quant` handling ---
    // Group 1: `token top { "a"+ % [["b" | "bb"] ** 2] | "ab" }` on `"abba"` and `"abbba"`.
    check_grammar_parity(
        &[("top", r#""a"+ % [["b" | "bb"] ** 2] | "ab""#, true)],
        "top",
        "abba",
        2,
        "R7-H3 G1 token % ** 2 on abba -> ab",
    );
    check_grammar_parity(
        &[("top", r#""a"+ % [["b" | "bb"] ** 2] | "ab""#, true)],
        "top",
        "abbba",
        5,
        "R7-H3 G1 token % ** 2 on abbba -> abbba",
    );
    // Group 2: `%%` on `"abb"` (plus positive control on `"abbb"`).
    check_grammar_parity(
        &[("top", r#""a"+ %% [["b" | "bb"] ** 2] | "ab""#, true)],
        "top",
        "abb",
        2,
        "R7-H3 G2 token %% ** 2 on abb -> ab",
    );
    check_grammar_parity(
        &[("top", r#""a"+ %% [["b" | "bb"] ** 2] | "ab""#, true)],
        "top",
        "abbb",
        4,
        "R7-H3 G2 positive token %% ** 2 on abbb -> abbb",
    );
    // Group 3: `** 2 "c"` on `"abbca"` and `"abbbca"`.
    check_grammar_parity(
        &[("top", r#""a"+ % [["b" | "bb"] ** 2 "c"] | "ab""#, true)],
        "top",
        "abbca",
        2,
        "R7-H3 G3a token % [** 2 c] on abbca -> ab",
    );
    check_grammar_parity(
        &[("top", r#""a"+ % [["b" | "bb"] ** 2 "c"] | "ab""#, true)],
        "top",
        "abbbca",
        6,
        "R7-H3 G3b token % [** 2 c] on abbbca -> abbbca",
    );
    check_grammar_parity(
        &[("top", r#""a" ["b" | "bb"] ** 2 "c" | "ab""#, true)],
        "top",
        "abbca",
        2,
        "R7-H3 G3c token seq ** 2 c on abbca -> ab",
    );
    check_grammar_parity(
        &[("top", r#""a" ["b" | "bb"] ** 2 "c" | "ab""#, true)],
        "top",
        "abbbca",
        5,
        "R7-H3 G3d token seq ** 2 c on abbbca -> abbbc",
    );
    // Group 4: Atomic `token sep { ["b" | "bb"] ** 2 }`.
    check_grammar_parity(
        &[
            ("sep", r#"["b" | "bb"] ** 2"#, true),
            ("top", r#""a"+ % <sep> | "ab""#, false),
        ],
        "top",
        "abba",
        2,
        "R7-H3 G4a atomic token sep on abba -> ab",
    );
    check_grammar_parity(
        &[
            ("sep", r#"["b" | "bb"] ** 2"#, true),
            ("top", r#""a"+ % <sep> | "ab""#, false),
        ],
        "top",
        "abbba",
        5,
        "R7-H3 G4b atomic token sep on abbba -> abbba",
    );
    // Group 5: `["b" | "bb"]+ "c"` and `["b" | "bb"]+: "c"` on `"abbbca"`.
    check_grammar_parity(
        &[("top", r#""a" ["b" | "bb"]+ "c" | "ab""#, false)],
        "top",
        "abbbca",
        5,
        "R7-H3 G5a greedy ambiguous body + c on abbbca -> abbbc",
    );
    check_grammar_parity(
        &[("top", r#""a" ["b" | "bb"]+: "c" | "ab""#, false)],
        "top",
        "abbbca",
        5,
        "R7-H3 G5b ratchet ambiguous body +: c on abbbca -> abbbc",
    );
    check_grammar_parity(
        &[("top", r#""a"+ % [["b" | "bb"]+: "c"] | "ab""#, false)],
        "top",
        "abbbca",
        6,
        "R7-H3 G5c ratchet ambiguous body +: c in sep on abbbca -> abbbca",
    );
    // Group 6: `["a" | "ab"]+ | "ab"` on `"aba"` and `["a" | "ab"]+ "c" | "ab"` on `"abc"`.
    check_grammar_parity(
        &[("top", r#"["a" | "ab"]+ | "ab""#, false)],
        "top",
        "aba",
        3,
        "R7-H3 G6a ambiguous body + on aba -> aba",
    );
    check_grammar_parity(
        &[("top", r#"["a" | "ab"]+ "c" | "ab""#, false)],
        "top",
        "abc",
        3,
        "R7-H3 G6b ambiguous body + c on abc -> abc",
    );

    // --- R7-H4: Propagate escaping `cut` out of `probe_quant_ambiguous_sep` and post-loop `trailing_sep` ---
    check_grammar_parity(
        &[("top", r#""a"+ % [["b" | "bb"] ::: "d"] "bb" | "ab""#, false)],
        "top",
        "abb",
        2,
        "R7-H4 #1 ambiguous sep ::: cut on abb -> ab",
    );
    check_grammar_parity(
        &[(
            "top",
            r#""a"+ % ["b" | "ba" | "c" ::: "d"] "cc" | "abac""#,
            false,
        )],
        "top",
        "abacc",
        4,
        "R7-H4 #2 frontier-later sep ::: cut on abacc -> abac",
    );
    check_grammar_parity(
        &[(
            "top",
            r#""a" ** 1 %% [["b" | "bb"] ::: "d"] "bbb" | "abb""#,
            false,
        )],
        "top",
        "abbb",
        3,
        "R7-H4 #3 post-loop ambiguous trailing_sep ::: cut on abbb -> abb",
    );
    // Positive control for R7-H4: when `"d"` is present and the trailing atom does not
    // re-trigger `sep`'s `:::`, the branch matches the full `"abbdax"` span cleanly.
    check_grammar_parity(
        &[("top", r#""a"+ % [["b" | "bb"] ::: "d"] "x" | "z""#, false)],
        "top",
        "abbdax",
        6,
        "R7-H4 positive control on abbdax -> abbdax",
    );

    // --- R7-H5: Split `LtmScore.cut_alt` (`::`) vs `cut_rule` (`:::`) with proper scoping ---
    // CE1: `regex scut { "ba" :: "c" }` (and `:::`) inside `[<scut> | "b"]`.
    check_grammar_parity(
        &[
            ("scut", r#""ba" :: "c""#, false),
            ("top", r#""a"+ % [<scut> | "b"] | "ab""#, false),
        ],
        "top",
        "aba",
        3,
        "R7-H5 #1a subrule :: does not cut caller alt on aba -> aba",
    );
    check_grammar_parity(
        &[
            ("scut", r#""ba" ::: "c""#, false),
            ("top", r#""a"+ % [<scut> | "b"] | "ab""#, false),
        ],
        "top",
        "aba",
        3,
        "R7-H5 #1b subrule ::: does not cut caller alt on aba -> aba",
    );
    // CE2: `[["ba" :: "c" | "z"] | "b"]` vs `[["ba" ::: "c" | "z"] | "b"]`.
    check_grammar_parity(
        &[("top", r#""a"+ % [["ba" :: "c" | "z"] | "b"] | "ab""#, false)],
        "top",
        "aba",
        3,
        "R7-H5 #2a inner alt :: stops at inner alt on aba -> aba",
    );
    check_grammar_parity(
        &[(
            "top",
            r#""a"+ % [["ba" ::: "c" | "z"] | "b"] | "ab""#,
            false,
        )],
        "top",
        "aba",
        2,
        "R7-H5 #2b inner alt ::: cuts outer alt on aba -> ab",
    );
    // CE3: `regex sep { "b" ::: "c" }` and `regex sep { "b" :: "c" }` with `"bb"`.
    check_grammar_parity(
        &[
            ("sep", r#""b" ::: "c""#, false),
            ("top", r#""a"+ % <sep> "bb" | "ab""#, false),
        ],
        "top",
        "abb",
        3,
        "R7-H5 #3a subrule sep ::: stops at subrule boundary on abb -> abb",
    );
    check_grammar_parity(
        &[
            ("sep", r#""b" :: "c""#, false),
            ("top", r#""a"+ % <sep> "bb" | "ab""#, false),
        ],
        "top",
        "abb",
        3,
        "R7-H5 #3b subrule sep :: stops at subrule boundary on abb -> abb",
    );
    // CE4: `["ba" :: "c" | "b"] "ba" | "ab"` on `"aba"` / `"abb"`.
    check_grammar_parity(
        &[("top", r#""a"+ % ["ba" :: "c" | "b"] "ba" | "ab""#, false)],
        "top",
        "aba",
        3,
        "R7-H5 #4a alt :: inside sep stays scoped on aba -> aba",
    );
    check_grammar_parity(
        &[("top", r#""a"+ % ["ba" :: "c" | "b"] "bb" | "ab""#, false)],
        "top",
        "abb",
        3,
        "R7-H5 #4b alt :: inside sep with bb on abb -> abb",
    );
    check_grammar_parity(
        &[("top", r#""a"+ % ["ba" :: "c" | "b"] "ba" | "ab""#, false)],
        "top",
        "abb",
        2,
        "R7-H5 #4c alt :: inside sep with ba on abb -> ab",
    );

    // End-to-end KikkoScript `grammar do ... end` verification across R7-H3, R7-H4, and R7-H5.
    let r7_grammar_script = r#"
gh3-1 = grammar do
    token top { "a"+ % [["b" | "bb"] ** 2] | "ab" }
end
gh3-2 = grammar do
    token top { "a"+ %% [["b" | "bb"] ** 2] | "ab" }
end
gh3-3 = grammar do
    token top { "a"+ % [["b" | "bb"] ** 2 "c"] | "ab" }
end
gh3-4 = grammar do
    token sep { ["b" | "bb"] ** 2 }
    regex top { "a"+ % <sep> | "ab" }
end
gh3-5a = grammar do
    regex top { "a" ["b" | "bb"]+ "c" | "ab" }
end
gh3-5b = grammar do
    regex top { "a" ["b" | "bb"]+: "c" | "ab" }
end
gh3-6a = grammar do
    regex top { ["a" | "ab"]+ | "ab" }
end
gh3-6b = grammar do
    regex top { ["a" | "ab"]+ "c" | "ab" }
end
gh4-1 = grammar do
    regex top { "a"+ % [["b" | "bb"] ::: "d"] "bb" | "ab" }
end
gh4-2 = grammar do
    regex top { "a"+ % ["b" | "ba" | "c" ::: "d"] "cc" | "abac" }
end
gh4-3 = grammar do
    regex top { "a" ** 1 %% [["b" | "bb"] ::: "d"] "bbb" | "abb" }
end
gh5-1 = grammar do
    regex scut { "ba" :: "c" }
    regex top { "a"+ % [<scut> | "b"] | "ab" }
end
gh5-2 = grammar do
    regex top { "a"+ % [["ba" :: "c" | "z"] | "b"] | "ab" }
end
gh5-3a = grammar do
    regex sep { "b" ::: "c" }
    regex top { "a"+ % <sep> "bb" | "ab" }
end
gh5-3b = grammar do
    regex sep { "b" :: "c" }
    regex top { "a"+ % <sep> "bb" | "ab" }
end
gh5-4 = grammar do
    regex top { "a"+ % ["ba" :: "c" | "b"] "ba" | "ab" }
end
parse-text = g -> s -> match grammar-parse-result g "top" s do
    | Ok (Parse-Node { text, .. }) -> text
    | Err _ -> "err"
end
[
    parse-text gh3-1 "abba",
    parse-text gh3-1 "abbba",
    parse-text gh3-2 "abb",
    parse-text gh3-3 "abbca",
    parse-text gh3-3 "abbbca",
    parse-text gh3-4 "abba",
    parse-text gh3-4 "abbba",
    parse-text gh3-5a "abbbca",
    parse-text gh3-5b "abbbca",
    parse-text gh3-6a "aba",
    parse-text gh3-6b "abc",
    parse-text gh4-1 "abb",
    parse-text gh4-2 "abacc",
    parse-text gh4-3 "abbb",
    parse-text gh5-1 "aba",
    parse-text gh5-2 "aba",
    parse-text gh5-3a "abb",
    parse-text gh5-3b "abb",
    parse-text gh5-4 "aba",
    parse-text gh5-4 "abb",
]
"#;
    let bc_r7 = Host::sandbox(400_000)
        .compile_bytecode(Source::new(r7_grammar_script, Path::new("r7_ltm.kk")))
        .expect("R7 grammar script must compile");
    let res_r7 = Host::sandbox(400_000)
        .run_bytecode(bc_r7)
        .expect("R7 grammar script must run");
    assert_eq!(
        res_r7,
        Data::list(vec![
            Data::string("ab"),
            Data::string("abbba"),
            Data::string("ab"),
            Data::string("ab"),
            Data::string("abbbca"),
            Data::string("ab"),
            Data::string("abbba"),
            Data::string("abbbc"),
            Data::string("abbbc"),
            Data::string("aba"),
            Data::string("abc"),
            Data::string("ab"),
            Data::string("abac"),
            Data::string("abb"),
            Data::string("aba"),
            Data::string("aba"),
            Data::string("abb"),
            Data::string("abb"),
            Data::string("aba"),
            Data::string("ab"),
        ])
    );
}

#[test]
fn wave9b_r8_c1_c2_c3_h1_h4_type_rollback_effects_and_dag_regressions() {
    use std::path::Path;
    use std::time::Instant;

    let compile_standalone = |src: &str| {
        Host::sandbox(400_000).compile_bytecode(Source::new(src, Path::new("r8_types.kk")))
    };
    let eval_standalone = |src: &str| {
        let bc = Host::sandbox(400_000)
            .compile_bytecode(Source::new(src, Path::new("r8_types.kk")))?;
        Host::sandbox(400_000).run_bytecode(bc)
    };

    // --- R8-C1: Transactional rollback must restore `scopes.env` / `mut_sym_contracts` / `trait_plan` ---
    // CE1: Union rollback with `mut a = (1, 2)` inside first failing candidate.
    let r8_c1_mut = r#"
x :: (Int, Int) | (Int, String)
x = (do
    mut a = (1, 2)
    a.0
end, "hi")
x.0
"#;
    assert_eq!(
        eval_standalone(r8_c1_mut)
            .expect("R8-C1 union rollback with mut a = (1, 2) must compile and eval cleanly"),
        Data::Integer(1)
    );
    // Also exercise LSP `analyze_document` side-table path across transactional rollback.
    let inspect_c1 = kikkoscript::inspect::analyze_document(Source::new(
        r8_c1_mut,
        Path::new("r8_c1_inspect.kk"),
    ));
    assert!(
        inspect_c1.diagnostics.is_empty(),
        "R8-C1 analyze_document side-table must complete without dangling TyVarId panic: {:?}",
        inspect_c1.diagnostics
    );

    // CE2: Union rollback with pure expansive binding `a = do _ = id 0; (1, 2) end`.
    let r8_c1_exp = r#"
id = x -> x
x :: (Int, Int) | (Int, String)
x = (do
    a = do
        _ = id 0
        (1, 2)
    end
    a.0
end, "hi")
x.0
"#;
    assert_eq!(
        eval_standalone(r8_c1_exp)
            .expect("R8-C1 union rollback with pure expansive binding must compile and eval cleanly"),
        Data::Integer(1)
    );

    // CE3: Polymorphic call-spine rollback `f (do mut a = (1, 2); a.0 end) "hi"`
    // exercising BOTH `check.rs` peeled call-spine rollback AND union rollback.
    let r8_c1_spine = r#"
f = x -> y -> (x, y)
res :: (Int, Int) | (Int, String)
res = f (do
    mut a = (1, 2)
    a.0
end) "hi"
res.0
"#;
    assert_eq!(
        eval_standalone(r8_c1_spine)
            .expect("R8-C1 polymorphic call-spine rollback must compile and eval cleanly"),
        Data::Integer(1)
    );
    // Direct peeled call-spine failure path (returns clean type error, zero panic).
    let r8_c1_spine_err = r#"
f = x -> y -> (x, y)
res :: (Int, Int)
res = f (do
    mut a = (1, 2)
    a.0
end) "hi"
res.0
"#;
    assert!(
        compile_standalone(r8_c1_spine_err).is_err(),
        "R8-C1 direct mismatched call-spine must return clean type error without panic"
    );

    // --- R8-C2: 8-level nested `handle ... with c1..c8 do` must box `handle_ret` & `cap_record` ---
    // Each nested `handle c_k with c_{k+1}` uses the enclosing `cap_record` as
    // `handle_ret` (which would blow up as `8^8` nodes without `box_mono_ty`).
    let r8_c2_handle = r#"
effect E
_ = handle 0 with c1 do
    | E _ -> do
        _ = handle c1 with c2 do
            | E _ -> do
                _ = handle c2 with c3 do
                    | E _ -> do
                        _ = handle c3 with c4 do
                            | E _ -> do
                                _ = handle c4 with c5 do
                                    | E _ -> do
                                        _ = handle c5 with c6 do
                                            | E _ -> do
                                                _ = handle c6 with c7 do
                                                    | E _ -> do
                                                        _ = handle c7 with c8 do
                                                            | E _ -> c7
                                                        end
                                                        c6
                                                    end
                                                end
                                                c5
                                            end
                                        end
                                        c4
                                    end
                                end
                                c3
                            end
                        end
                        c2
                    end
                end
                c1
            end
        end
        0
    end
end
0
"#;
    let t_c2 = Instant::now();
    let res_c2 = eval_standalone(r8_c2_handle);
    assert!(
        t_c2.elapsed().as_secs() < 2,
        "R8-C2 8-level nested handle...with cap must complete sub-second without OOM, took {:?}",
        t_c2.elapsed()
    );
    assert_eq!(
        res_c2.expect("R8-C2 8-level nested handle...with cap must compile and eval cleanly"),
        Data::Integer(0)
    );

    // Also test returning a nested chain across distinct effects with `c1..c8` at every level.
    let r8_c2_chain = r#"
effect E1
effect E2
effect E3
effect E4
effect E5
effect E6
effect E7
effect E8
handle (
    handle (
        handle (
            handle (
                handle (
                    handle (
                        handle (
                            handle (if false then E1 () else 7) with c1 do
                                | E1 _ -> c1.resume 1
                            end
                        ) with c2 do
                            | E2 _ -> c2.resume 2
                        end
                    ) with c3 do
                        | E3 _ -> c3.resume 3
                    end
                ) with c4 do
                    | E4 _ -> c4.resume 4
                end
            ) with c5 do
                | E5 _ -> c5.resume 5
            end
        ) with c6 do
            | E6 _ -> c6.resume 6
        end
    ) with c7 do
        | E7 _ -> c7.resume 7
    end
) with c8 do
    | E8 _ -> c8.resume 8
end
"#;
    let t_c2_chain = Instant::now();
    let res_c2_chain = eval_standalone(r8_c2_chain);
    assert!(
        t_c2_chain.elapsed().as_secs() < 2,
        "R8-C2 8-level distinct-effect handle chain must complete sub-second, took {:?}",
        t_c2_chain.elapsed()
    );
    assert_eq!(
        res_c2_chain.expect("R8-C2 8-level distinct-effect handle chain must eval to 7"),
        Data::Integer(7)
    );

    // --- R8-C3: Memoized, budgeted `join_effect_types_inner` on `box_mono_ty` / `LinkField` DAGs ---
    // Variant 1: `type U = | Mk` + `r0..r18` + expansive `z = do _ = id 0; (r18, p) end`
    // (preserving closed-pure `p` so `ty_needs_bidirectional` routes into `join_effect_types_inner`)
    // across both `if true then z else z` (`id1 == id2` fast path) and `if true then z else w`
    // (`(TyVarId, TyVarId)` DAG memoization).
    let mut r8_c3_tup =
        String::from("type U = | Mk\nid = x -> x\np :: () -> Int\np = () -> 1\nmut r0 = (Mk, Mk)\n");
    for i in 1..=18 {
        let prev = i - 1;
        r8_c3_tup.push_str(&format!("mut r{i} = (r{prev}, r{prev})\n"));
    }
    r8_c3_tup.push_str("mut s0 = (Mk, Mk)\n");
    for i in 1..=18 {
        let prev = i - 1;
        r8_c3_tup.push_str(&format!("mut s{i} = (s{prev}, s{prev})\n"));
    }
    r8_c3_tup.push_str(
        "z = do\n  _ = id 0\n  (r18, p)\nend\n\
         w = do\n  _ = id 0\n  (s18, p)\nend\n\
         _ = if true then z else z\n\
         _ = if true then z else w\n0\n",
    );
    let t_c3_tup = Instant::now();
    let res_c3_tup = compile_standalone(&r8_c3_tup);
    assert!(
        t_c3_tup.elapsed().as_secs() < 2,
        "R8-C3 tuple DAG join_effect_types must complete sub-second, took {:?}",
        t_c3_tup.elapsed()
    );
    assert!(
        res_c3_tup.is_ok(),
        "R8-C3 tuple DAG join_effect_types should compile cleanly, got: {:?}",
        res_c3_tup.err()
    );

    // Variant 2: `record-merge` `LinkField` DAG joined across `if true then z else z` and `if true then z else w`.
    let mut r8_c3_rec = String::from(
        "record Tag = { tag :: Int }\n\
         record Pair a = { a :: a, b :: a }\n\
         id = x -> x\n\
         p :: () -> Int\n\
         p = () -> 1\n\
         f = m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 -> do\n",
    );
    for i in 0..=15 {
        r8_c3_rec.push_str(&format!("  _ = record-merge (Tag {{ tag = 1 }}) m{i}\n"));
    }
    for i in 1..=15 {
        let prev = i - 1;
        r8_c3_rec.push_str(&format!(
            "  _ = [m{i}, record-merge (Pair {{ a = m{prev}, b = m{prev} }}) (Tag {{ tag = 1 }})]\n"
        ));
    }
    r8_c3_rec.push_str(
        "  z = do\n    _ = id 0\n    (m15, p)\n  end\n\
           _ = if true then z else z\n  0\nend\n0\n",
    );
    let t_c3_rec = Instant::now();
    let res_c3_rec = compile_standalone(&r8_c3_rec);
    assert!(
        t_c3_rec.elapsed().as_secs() < 2,
        "R8-C3 record-merge LinkField DAG join_effect_types must complete sub-second, took {:?}",
        t_c3_rec.elapsed()
    );
    assert!(
        res_c3_rec.is_ok()
            || res_c3_rec
                .as_ref()
                .err()
                .is_some_and(|e| e.to_string().contains("complexity limit")),
        "R8-C3 record-merge LinkField DAG join_effect_types must complete cleanly or hit complexity limit, got: {:?}",
        res_c3_rec.err()
    );

    // --- R8-H1: `open_covariant_closed_effects` must NOT alias fresh effect row vars across slots ---
    // CE1: Expansive `z0` (holding a closed-pure function) shared across both tuple slots of `mut p = (z0, z0)`.
    let r8_h1_exp = r#"
effect A
effect B
id = x -> x
pf :: () -> Int
pf = () -> 1
z0 = do
    _ = id 0
    pf
end
mut p = (z0, z0)
p := (() -> A (), () -> B ())
v1 = handle (p.0 ()) with k do
    | A () -> k.resume 1
end
v2 = handle (p.1 ()) with k do
    | B () -> k.resume 2
end
v1 + v2
"#;
    assert_eq!(
        eval_standalone(r8_h1_exp)
            .expect("R8-H1 expansive z0 shared tuple slots must get independent effect rows"),
        Data::Integer(3)
    );

    // CE2: `match`-bound `z0` (holding a closed-pure function) shared across both tuple slots.
    let r8_h1_match = r#"
effect A
effect B
pf :: () -> Int
pf = () -> 1
match pf do
    | z0 -> do
        mut p = (z0, z0)
        p := (() -> A (), () -> B ())
        v1 = handle (p.0 ()) with k do
            | A () -> k.resume 1
        end
        v2 = handle (p.1 ()) with k do
            | B () -> k.resume 2
        end
        v1 + v2
    end
end
"#;
    assert_eq!(
        eval_standalone(r8_h1_match)
            .expect("R8-H1 match-bound z0 shared tuple slots must get independent effect rows"),
        Data::Integer(3)
    );

    // CE3: `record-merge` shared `RowVarState::LinkField` across distinct covariant record slots.
    let r8_h1_rec = r#"
effect A
effect B
record Box a = { f :: a }
record T1 = { t1 :: Int }
record T2 = { t2 :: Int }
pf :: () -> Int
pf = () -> 1
make-pair = r -> do
    _ = [r, record-merge (T1 { t1 = 1 }) (Box { f = pf })]
    r1 = record-merge (T2 { t2 = 1 }) r
    r2 = record-merge (T2 { t2 = 2 }) r
    mut p = (r1, r2)
    p := (
        record-merge (T2 { t2 = 1 }) (record-merge (T1 { t1 = 1 }) (Box { f = () -> A () })),
        record-merge (T2 { t2 = 2 }) (record-merge (T1 { t1 = 1 }) (Box { f = () -> B () }))
    )
    v1 = handle (p.0.f ()) with k do
        | A () -> k.resume 1
    end
    v2 = handle (p.1.f ()) with k do
        | B () -> k.resume 2
    end
    v1 + v2
end
make-pair (record-merge (T1 { t1 = 1 }) (Box { f = pf }))
"#;
    assert_eq!(
        eval_standalone(r8_h1_rec)
            .expect("R8-H1 record-merge shared row slots must get independent effect rows"),
        Data::Integer(3)
    );

    // --- R8-H4: Boxed `Scheme::mono` + DAG-preserving, budgeted `infer_set_match_hybrid` ---
    let mut r8_h4 = String::from(
        "f :: (Int -> Int) & (String -> Int)\nf = x ->\n  match (x, x) do\n    | x0 ->\n",
    );
    for i in 1..=7 {
        let prev = i - 1;
        r8_h4.push_str(&format!(
            "      match (x{prev}, x{prev}) do\n        | x{i} ->\n"
        ));
    }
    r8_h4.push_str("          match x7 do\n");
    for k in 0..400 {
        r8_h4.push_str(&format!("            | z if z == {k} -> {k}\n"));
    }
    r8_h4.push_str("            | _ -> 42\n          end\n");
    for _ in 0..8 {
        r8_h4.push_str("      end\n");
    }
    r8_h4.push_str("f 1 + f \"hi\"\n");
    let t_h4 = Instant::now();
    let res_h4 = eval_standalone(&r8_h4);
    assert!(
        t_h4.elapsed().as_secs() < 2,
        "R8-H4 8-nested match + 400 guarded arms must complete sub-second, took {:?}",
        t_h4.elapsed()
    );
    assert_eq!(
        res_h4.expect("R8-H4 8-nested match + 400 guarded arms must compile and eval cleanly"),
        Data::Integer(84)
    );
}

#[test]
fn wave9b_r8_h2_h3_h5_h6_m1_regex_conj_ltm_ratchet_and_budget_regressions() {
    use kikkoscript_common::regex::{
        parse_grammar_spans, CompiledGrammar, GrammarOptions, ParseErrorKind, RegexFlags,
        RegexProgram, RegexRuntimeError,
    };
    use std::collections::BTreeMap;
    use std::path::Path;
    use std::sync::Arc;
    use std::time::Instant;

    let check_grammar_parity =
        |rules: &[(&str, &str, bool)], start: &str, input: &str, exp_end: usize, label: &str| {
            let mut g = BTreeMap::new();
            for &(name, pat, ratchet) in rules {
                let flags = RegexFlags {
                    ratchet,
                    ..RegexFlags::default()
                };
                g.insert(
                    name.to_string(),
                    Arc::new(
                        RegexProgram::compile(pat, flags)
                            .unwrap_or_else(|e| panic!("compile failed ({label}/{name}): {e:?}")),
                    ),
                );
            }
            let cg = CompiledGrammar::compile(g.clone())
                .unwrap_or_else(|e| panic!("CompiledGrammar failed ({label}): {e:?}"));
            let opts = GrammarOptions::default();
            let mut b_unc = 100_000usize;
            let (unc, _) = parse_grammar_spans(&g, start, input, opts, &mut b_unc, false);
            let mut b_cmp = 100_000usize;
            let cmp = cg.parse_spans(start, input, opts, &mut b_cmp);
            let u = unc.unwrap_or_else(|e| panic!("uncompiled failed ({label}): {e:?}"));
            let c = cmp.unwrap_or_else(|e| panic!("compiled failed ({label}): {e:?}"));
            assert_eq!((u.start, u.end), (0, exp_end), "uncompiled span ({label})");
            assert_eq!((c.start, c.end), (0, exp_end), "compiled span ({label})");
            assert_eq!(u.captures, c.captures, "capture parity ({label})");
        };

    // --- R8-H2: Precomputed conj purity & fallback driver (zero runtime AST walks) ---
    let dots = " .".repeat(32_000);
    let long_a = "a".repeat(100_000);

    let pat_h2_ord = format!("\"a\"+ && [\"b\"{dots}]");
    let prog_h2_ord = RegexProgram::compile(&pat_h2_ord, RegexFlags::default())
        .expect("R8-H2 32k-dot ConjOrdered must compile");
    let t_h2_ord = Instant::now();
    let mut b_h2_ord = 200_000usize;
    let res_h2_ord = prog_h2_ord.match_at_bounded(&long_a, 0, &mut b_h2_ord, 64 * 1024 * 1024);
    assert!(
        t_h2_ord.elapsed().as_secs() < 2,
        "R8-H2 32k-dot ConjOrdered must complete rapidly without runtime AST walks, took {:?}",
        t_h2_ord.elapsed()
    );
    assert!(
        matches!(res_h2_ord, Ok(None) | Err(RegexRuntimeError::StepBudgetExceeded)),
        "R8-H2 32k-dot ConjOrdered unexpected result: {:?}",
        res_h2_ord
    );

    let pat_h2_ltm = format!("\"a\"+ & [\"b\"*? \"b\"{dots}]");
    let prog_h2_ltm = RegexProgram::compile(&pat_h2_ltm, RegexFlags::default())
        .expect("R8-H2 32k-dot ConjLongest must compile");
    let t_h2_ltm = Instant::now();
    let mut b_h2_ltm = 200_000usize;
    let res_h2_ltm = prog_h2_ltm.match_at_bounded(&long_a, 0, &mut b_h2_ltm, 64 * 1024 * 1024);
    assert!(
        t_h2_ltm.elapsed().as_secs() < 2,
        "R8-H2 32k-dot ConjLongest must complete rapidly without runtime AST walks, took {:?}",
        t_h2_ltm.elapsed()
    );
    assert!(
        matches!(res_h2_ltm, Ok(None) | Err(RegexRuntimeError::StepBudgetExceeded)),
        "R8-H2 32k-dot ConjLongest unexpected result: {:?}",
        res_h2_ltm
    );

    // --- R8-H3: `CutAlt` CPS-tunneling parity across `ConjOrdered`, `ConjLongest`, and `record_trace` ---
    for (pat, label) in [
        (r#"[ "a" && [ "a" || "a" ] && [ "a" :: ] "z" ] || "a""#, "R8-H3 r1 ConjOrdered bracket"),
        (r#"[ "a" && ( "a" || "a" ) && [ "a" :: ] "z" ] || "a""#, "R8-H3 r2 ConjOrdered capture"),
        (r#"[ "a" & [ "a" || "a" ] & [ "a" :: ] "z" ] || "a""#, "R8-H3 r3 ConjLongest bracket"),
        (r#"[ "a" & ( "a" || "a" ) & [ "a" :: ] "z" ] || "a""#, "R8-H3 r4 ConjLongest capture"),
        (r#"[ [ "a" || "a" ] && [ "a" :: ] "z" ] || "a""#, "R8-H3 r5 ConjOrdered b0"),
        (r#"[ [ "a" || "a" ] & [ "a" :: ] "z" ] || "a""#, "R8-H3 r6 ConjLongest b0"),
    ] {
        let prog = Arc::new(
            RegexProgram::compile(pat, RegexFlags::default())
                .unwrap_or_else(|e| panic!("compile failed ({label}): {e:?}")),
        );
        let mut b1 = 100_000usize;
        assert!(
            prog.match_at_bounded("a", 0, &mut b1, 64 * 1024 * 1024)
                .unwrap_or_else(|e| panic!("match_at_bounded failed ({label}): {e:?}"))
                .is_none(),
            "{label}: direct match_at_bounded must return None (CutAlt must not be swallowed)"
        );
        let mut g = BTreeMap::new();
        g.insert("top".to_string(), prog);
        for record_trace in [false, true] {
            let mut b2 = 100_000usize;
            let (res, _) = parse_grammar_spans(
                &g,
                "top",
                "a",
                GrammarOptions::default(),
                &mut b2,
                record_trace,
            );
            assert!(
                res.is_err(),
                "{label} (record_trace={record_trace}): CutAlt must block outer `|| \"a\"`, got {:?}",
                res
            );
        }
    }

    // --- R8-H5: Zero-consumption `terminated` / `cut_alt` / `cut_rule` barrier preservation ---
    // G1: zero-consumption cut inside `probe_declarative_prefix` `Quant` loop.
    check_grammar_parity(
        &[("top", r#"[ [ "a" | "" ::: "z" ]* ] "bc" | "ab""#, false)],
        "top",
        "abc",
        2,
        "R8-H5 G1 zero-consumption body cut in probe_declarative_prefix on abc -> ab",
    );
    // G3: `barrier_best` cut-flag merge in `probe_seq_declarative` when `ambig_barrier` already exists.
    check_grammar_parity(
        &[(
            "top",
            r#""a"+ % [ "b" [""*?] | "" ::: "z" ] "bc" | "ab""#,
            false,
        )],
        "top",
        "abc",
        2,
        "R8-H5 G3 barrier_best cut merge when ambig_barrier exists on abc -> ab",
    );
    // G_tsep: post-loop ambiguous `trailing_sep` cut in `probe_declarative_prefix` (Greedy),
    // with the zero-consumption `:::` cut branch first in declaration order.
    check_grammar_parity(
        &[("top", r#"[ "a" ** 1 %% [ "" ::: "z" | "" ] ] "bc" | "ab""#, false)],
        "top",
        "abc",
        2,
        "R8-H5 G_tsep post-loop ambiguous trailing_sep cut on abc -> ab",
    );
    // G_tsep_tok: post-loop `trailing_sep` zero-consumption cut under `:ratchet` (`token`).
    check_grammar_parity(
        &[("top", r#"[ "a" ** 1 %% [ "b" "z" | "" ::: "z" ] ] "bc" | "ab""#, true)],
        "top",
        "abc",
        2,
        "R8-H5 G_tsep_tok post-loop ratchet trailing_sep cut on abc -> ab",
    );

    // --- R8-H6: Under `QuantMode::Ratchet`, non-cut procedural barrier inside `sep` sets `terminated` ---
    // 1. Direct (inside nested alt so LTM over-scoring would commit to inner fallback `"a"`).
    check_grammar_parity(
        &[("top", r#"[ "a"+ % ["b" || "bb"] "ba" | "a" ] | "ab""#, true)],
        "top",
        "aba",
        2,
        "R8-H6 #1 direct ratchet sep || barrier on aba -> ab",
    );
    // 2. Wrapped (`probe_declarative_prefix` path).
    check_grammar_parity(
        &[("top", r#"[ [ "a"+ % ["b" || "bb"] ] "ba" | "a" ] | "ab""#, true)],
        "top",
        "aba",
        2,
        "R8-H6 #2 wrapped ratchet sep || barrier on aba -> ab",
    );
    // 3. Subrule (`token sub`).
    check_grammar_parity(
        &[
            ("sub", r#""a"+ % ["b" || "bb"]"#, true),
            ("top", r#"[ <sub> "ba" | "a" ] | "ab""#, true),
        ],
        "top",
        "aba",
        2,
        "R8-H6 #3 subrule ratchet sep || barrier on aba -> ab",
    );
    // 4. Nested (`probe_declarative_endpoints` `QuantMode::Ratchet` path).
    check_grammar_parity(
        &[(
            "top",
            r#""x"+ % [ "a"+ % ["b" || "bb"] "ba" ] | "xab""#,
            true,
        )],
        "top",
        "xabax",
        3,
        "R8-H6 #4 nested ratchet sep || barrier on xabax -> xab",
    );

    // End-to-end KikkoScript `grammar do ... end` verification across all R8-H5 and R8-H6 cases.
    let r8_grammar_script = r#"
g-h5-1 = grammar do
    regex top { [ [ "a" | "" ::: "z" ]* ] "bc" | "ab" }
end
g-h5-3 = grammar do
    regex top { "a"+ % [ "b" [""*?] | "" ::: "z" ] "bc" | "ab" }
end
g-h5-tsep = grammar do
    regex top { [ "a" ** 1 %% [ "" ::: "z" | "" ] ] "bc" | "ab" }
end
g-h5-tsep-tok = grammar do
    token top { [ "a" ** 1 %% [ "b" "z" | "" ::: "z" ] ] "bc" | "ab" }
end
g-h6-1 = grammar do
    token top { [ "a"+ % ["b" || "bb"] "ba" | "a" ] | "ab" }
end
g-h6-2 = grammar do
    token top { [ [ "a"+ % ["b" || "bb"] ] "ba" | "a" ] | "ab" }
end
g-h6-3 = grammar do
    token sub { "a"+ % ["b" || "bb"] }
    token top { [ <sub> "ba" | "a" ] | "ab" }
end
g-h6-4 = grammar do
    token top { "x"+ % [ "a"+ % ["b" || "bb"] "ba" ] | "xab" }
end
parse-text = g -> s -> match grammar-parse-result g "top" s do
    | Ok (Parse-Node { text, .. }) -> text
    | Err _ -> "err"
end
[
    parse-text g-h5-1 "abc",
    parse-text g-h5-3 "abc",
    parse-text g-h5-tsep "abc",
    parse-text g-h5-tsep-tok "abc",
    parse-text g-h6-1 "aba",
    parse-text g-h6-2 "aba",
    parse-text g-h6-3 "aba",
    parse-text g-h6-4 "xabax",
]
"#;
    let bc_r8 = Host::sandbox(400_000)
        .compile_bytecode(Source::new(r8_grammar_script, Path::new("r8_ltm.kk")))
        .expect("R8 grammar script must compile");
    let res_r8 = Host::sandbox(400_000)
        .run_bytecode(bc_r8)
        .expect("R8 grammar script must run");
    assert_eq!(
        res_r8,
        Data::list(vec![
            Data::string("ab"),
            Data::string("ab"),
            Data::string("ab"),
            Data::string("ab"),
            Data::string("ab"),
            Data::string("ab"),
            Data::string("ab"),
            Data::string("xab"),
        ])
    );

    // --- R8-M1: Charge `Vec::with_capacity` and tick `FirstSet` scans in 16,383-branch `AltLongest` ---
    let mut alt_all_a = String::with_capacity(16_383 * 4);
    let mut alt_all_b = String::with_capacity(16_383 * 4);
    let mut alt_two_a = String::with_capacity(16_383 * 4);
    for i in 0..16_383 {
        if i > 0 {
            alt_all_a.push('|');
            alt_all_b.push('|');
            alt_two_a.push('|');
        }
        alt_all_a.push_str("\"a\"");
        alt_all_b.push_str("\"b\"");
        alt_two_a.push_str(if i < 2 { "\"a\"" } else { "\"b\"" });
    }
    let prog_all_a = Arc::new(
        RegexProgram::compile(&alt_all_a, RegexFlags::default())
            .expect("R8-M1 16383-branch all-a AltLongest must compile"),
    );
    // 1. Uncompiled 16,383-branch AltLongest under 64 KiB alloc_budget must fail with OutputLimitExceeded.
    let mut b_m1_unc = 500_000usize;
    let err_m1_unc = prog_all_a
        .match_at_bounded("a", 0, &mut b_m1_unc, 64 * 1024)
        .expect_err("R8-M1 uncompiled 16383-branch AltLongest must exceed 64 KiB alloc_budget");
    assert!(
        matches!(err_m1_unc, RegexRuntimeError::OutputLimitExceeded(_)),
        "R8-M1 expected OutputLimitExceeded, got {:?}",
        err_m1_unc
    );
    // 2. CompiledGrammar 16,383-branch all-a under 64 KiB alloc_budget must fail with OutputLimit.
    let mut g_all_a = BTreeMap::new();
    g_all_a.insert("top".to_string(), prog_all_a);
    let cg_all_a = CompiledGrammar::compile(g_all_a).expect("R8-M1 cg_all_a");
    let mut b_m1_cg = 500_000usize;
    let res_m1_cg = cg_all_a.parse_spans(
        "top",
        "a",
        GrammarOptions {
            max_alloc_bytes: 64 * 1024,
            ..GrammarOptions::default()
        },
        &mut b_m1_cg,
    );
    assert!(
        matches!(&res_m1_cg, Err(e) if e.kind == ParseErrorKind::OutputLimit),
        "R8-M1 compiled all-a expected OutputLimit, got {:?}",
        res_m1_cg
    );
    // 3. CompiledGrammar 16,383-branch all-b under tight step_budget = 100 must tick FirstSet scan and hit StepBudget.
    let mut g_all_b = BTreeMap::new();
    g_all_b.insert(
        "top".to_string(),
        Arc::new(
            RegexProgram::compile(&alt_all_b, RegexFlags::default())
                .expect("R8-M1 16383-branch all-b AltLongest must compile"),
        ),
    );
    let cg_all_b = CompiledGrammar::compile(g_all_b).expect("R8-M1 cg_all_b");
    let mut b_m1_step = 100usize;
    let res_m1_step = cg_all_b.parse_spans("top", "a", GrammarOptions::default(), &mut b_m1_step);
    assert!(
        matches!(&res_m1_step, Err(e) if e.kind == ParseErrorKind::StepBudget),
        "R8-M1 compiled FirstSet scan must tick and hit StepBudget, got {:?}",
        res_m1_step
    );
    // 4. CompiledGrammar 16,383-branch two-a + 16,381-b: ticks second scan at step_budget = 300,
    //    and succeeds cleanly within 64 KiB alloc_budget when step_budget is sufficient.
    let mut g_two_a = BTreeMap::new();
    g_two_a.insert(
        "top".to_string(),
        Arc::new(
            RegexProgram::compile(&alt_two_a, RegexFlags::default())
                .expect("R8-M1 16383-branch two-a AltLongest must compile"),
        ),
    );
    let cg_two_a = CompiledGrammar::compile(g_two_a).expect("R8-M1 cg_two_a");
    let mut b_m1_step2 = 300usize;
    let res_m1_step2 = cg_two_a.parse_spans(
        "top",
        "a",
        GrammarOptions {
            max_alloc_bytes: 64 * 1024,
            ..GrammarOptions::default()
        },
        &mut b_m1_step2,
    );
    assert!(
        matches!(&res_m1_step2, Err(e) if e.kind == ParseErrorKind::StepBudget),
        "R8-M1 compiled second FirstSet scan must tick and hit StepBudget, got {:?}",
        res_m1_step2
    );
    let mut b_m1_ok = 10_000usize;
    let ok_m1 = cg_two_a
        .parse_spans(
            "top",
            "a",
            GrammarOptions {
                max_alloc_bytes: 64 * 1024,
                ..GrammarOptions::default()
            },
            &mut b_m1_ok,
        )
        .expect("R8-M1 2-survivor compiled AltLongest must succeed within 64 KiB");
    assert_eq!((ok_m1.start, ok_m1.end), (0, 1));
}

#[test]
fn wave9b_r9_c1_c2_c3_h1_h2_h3_m1_typechecker_rollback_dag_and_variance_regressions() {
    use std::time::Instant;

    // --- R9-C1: Trailed `ann_var_scopes` / `ann_eff_scopes` & `infer_bind` early-error scope cleanup ---
    // 1. Inline type variable inside speculative union trial.
    let c1_1 = r#"
x :: String | (Int, Int)
x = ((1 :: a), 2)
x
"#;
    assert_eq!(
        Host::sandbox(100_000)
            .eval_str(c1_1)
            .expect("R9-C1 #1 inline ty-var in speculative union arm must succeed"),
        Data::tuple(vec![Data::Integer(1), Data::Integer(2)])
    );

    // 2. Inline effect-row variables inside speculative union trial.
    let c1_2 = r#"
f = y -> y
x :: String | (Int -> Int, Int -> Int)
x = ((f :: (Int -> Int can e1)), (f :: (Int -> Int can e2)))
match x do
    | (g, h) -> g 41 + h 1
    | _ -> 0
end
"#;
    assert_eq!(
        Host::sandbox(100_000)
            .eval_str(c1_2)
            .expect("R9-C1 #2 inline eff-var in speculative union arm must succeed"),
        Data::Integer(42)
    );

    // 3. Panel A Reproducer C: leaked `ann_scope` / `arena.level` on failing annotation
    //    `y :: (b, No-Such-Type)` inside an intersection-in-union arm, followed by outer union
    //    arm 2 skipping the dead `is-string` branch and succeeding cleanly.
    let c1_3 = r#"
h :: ((Int -> Int) & (String -> String)) | ((Int -> Int) & (Float -> Float))
h = x -> match x do
    | n if is-int n -> n + 1
    | f if is-float f -> f + 1.0
    | s if is-string s -> do
        y :: (b, No-Such-Type)
        y = (1, 2)
        "ok"
    end
end
_ = h
z :: (b, Int)
z = (40, 2)
z.0 + z.1
"#;
    assert_eq!(
        Host::sandbox(100_000)
            .eval_str(c1_3)
            .expect("R9-C1 #3a Panel A Reproducer C must roll back leaked ann_scope and succeed"),
        Data::Integer(42)
    );
    // Inline type variable annotation inside intersection-in-union rollback.
    let c1_3b = r#"
g :: ((Int -> (Int, Int)) & (String -> (Int, Int))) | (Int -> (Int, Int))
g = x -> do
    z :: (a, Int)
    z = (x, 2)
    z
end
_ = g
42
"#;
    assert_eq!(
        Host::sandbox(100_000)
            .eval_str(c1_3b)
            .expect("R9-C1 #3b intersection-in-union rollback with inline ann must succeed"),
        Data::Integer(42)
    );

    // 4. Panel B Reproducer 4: inline ty-var in 3-tuple speculative union trial.
    let c1_4 = r#"
id = x -> x
(id 1, (1 :: a), "bad") :: ((Int, Int, Int) | (Int, Int, String))
"#;
    assert_eq!(
        Host::sandbox(100_000)
            .eval_str(c1_4)
            .expect("R9-C1 #4 3-tuple inline ty-var union trial must succeed"),
        Data::tuple(vec![
            Data::Integer(1),
            Data::Integer(1),
            Data::string("bad"),
        ])
    );

    // 5. Panel B Reproducer 5: inline eff-var rollback must NOT cause stale aliasing or
    //    spurious `Infinite effect row cycle detected`.
    let c1_5 = r#"
effect Ask
_ = (((x -> x) :: (Int -> Int can e1)), ((x -> Ask x) :: (Int -> Int can e2)), "bad") :: ((Int -> Int, Int -> Int can Ask, Int) | (Int -> Int, Int -> Int can Ask, String))
1
"#;
    assert_eq!(
        Host::sandbox(100_000)
            .eval_str(c1_5)
            .expect("R9-C1 #5 inline eff-var union trial must succeed and return 1"),
        Data::Integer(1)
    );

    // 6. Sibling audit: forward-referenced block error inside speculative union arm must not leak `arena.level`.
    let c1_6 = r#"
v :: ((Int -> Int) & (String -> String)) | (Int -> Int)
v = n -> do
    a = x -> b x
    b = x -> x + 1
    a n
end
_ = v
10
"#;
    assert_eq!(
        Host::sandbox(100_000)
            .eval_str(c1_6)
            .expect("R9-C1 #6 forward-ref block inside union-of-intersection must succeed"),
        Data::Integer(10)
    );

    // --- R9-C2: `Arc<ModuleExports>` + `Arc<ModuleShape>` + budgeted/deduped recursive contract rebinding ---
    // 1. Panel A's 4-way `m0..m12` nested `mod do ... end` re-export DAG with monomorphic `mut` fields
    //    (keeps `Ty` boxed in DAG form so `ModuleExports` / `ModuleShape` sharing is exercised directly).
    let mut c2_src = String::from("mut m0 = mod do\n    @pub { x }\n    x = 1\nend\n");
    for k in 0..12 {
        c2_src.push_str(&format!(
            "mut m{} = mod do\n    @pub {{ a, b, c, d }}\n    mut a = m{}\n    mut b = m{}\n    mut c = m{}\n    mut d = m{}\nend\n",
            k + 1,
            k,
            k,
            k,
            k
        ));
    }
    c2_src.push_str("m12.a.b.c.d.a.b.c.d.a.b.c.d.x\n");
    let t0 = Instant::now();
    let c2_res = Host::sandbox(200_000)
        .eval_str(&c2_src)
        .expect("R9-C2 4^12 boxed nested mod DAG must compile and evaluate rapidly");
    assert_eq!(c2_res, Data::Integer(1));
    assert!(
        t0.elapsed().as_secs() < 5,
        "R9-C2 4^12 nested mod DAG took too long: {:?}",
        t0.elapsed()
    );

    // 2. Pure (generalized) 4-way `m0..m12` nested `mod do ... end` DAG fails fast with a clean
    //    complexity error instead of OOM or CPU hang.
    let mut c2_pure_src = String::from("m0 = mod do\n    @pub { x }\n    x = 1\nend\n");
    for k in 0..12 {
        c2_pure_src.push_str(&format!(
            "m{} = mod do\n    @pub {{ a, b, c, d }}\n    a = m{}\n    b = m{}\n    c = m{}\n    d = m{}\nend\n",
            k + 1,
            k,
            k,
            k,
            k
        ));
    }
    c2_pure_src.push_str("m12.a.b.c.d.x\n");
    let t0b = Instant::now();
    let c2_pure_err = typecheck_with_prelude(Source::source(&c2_pure_src))
        .expect_err("R9-C2 pure 4^12 generalized mod DAG must hit clean complexity limit");
    assert!(
        c2_pure_err.to_string().contains("complexity limit"),
        "R9-C2 pure 4^12 DAG expected complexity limit error, got: {}",
        c2_pure_err
    );
    assert!(
        t0b.elapsed().as_secs() < 5,
        "R9-C2 pure 4^12 DAG took too long: {:?}",
        t0b.elapsed()
    );

    // 3. 4-way `m0..m12` DAG with a leaf boundary contract `type Pos = Int where ...` (deduped O(k) rebind + runtime check).
    let mut c2_contract_src = String::from(
        "mut m0 = mod do\n    @pub { Pos, v }\n    type Pos = Int where n -> n > 0\n    v = 7\nend\n",
    );
    for k in 0..12 {
        c2_contract_src.push_str(&format!(
            "mut m{} = mod do\n    @pub {{ a, b, c, d }}\n    mut a = m{}\n    mut b = m{}\n    mut c = m{}\n    mut d = m{}\nend\n",
            k + 1,
            k,
            k,
            k,
            k
        ));
    }
    c2_contract_src.push_str("use m12.a.b.c.d.a.b.c.d.a.b.c.d.{ Pos }\ngood :: Pos\ngood = 5\ngood\n");
    let t1 = Instant::now();
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(&c2_contract_src)
            .expect("R9-C2 4^12 mod DAG with leaf contract must succeed"),
        Data::Integer(5)
    );
    assert!(
        t1.elapsed().as_secs() < 5,
        "R9-C2 4^12 mod DAG with contract took too long: {:?}",
        t1.elapsed()
    );

    // --- R9-C3: DAG-preserving & step-metered `infer_union_match_hybrid` ---
    let mut c3_src = String::from("mut x0 = (1, 1)\n");
    for k in 0..14 {
        c3_src.push_str(&format!("mut x{} = (x{}, x{})\n", k + 1, k, k));
    }
    c3_src.push_str("match (x14 :: Bool | _) do\n");
    for _ in 0..400 {
        c3_src.push_str("    | v if not (is-bool v) and false -> 0\n");
    }
    c3_src.push_str("    | true -> 1\n    | false -> 2\n    | _ -> 3\nend\n");
    let t2 = Instant::now();
    assert_eq!(
        Host::sandbox(300_000)
            .eval_str(&c3_src)
            .expect("R9-C3 mut x0..x14 union match with 400 guarded arms must succeed"),
        Data::Integer(3)
    );
    assert!(
        t2.elapsed().as_secs() < 5,
        "R9-C3 union match took too long: {:?}",
        t2.elapsed()
    );

    // --- R9-H1: `Ty::EffectHandle` `box_mono_ty` pruning on `use m.{ Ask }` and re-registration ---
    let h1_exact = r#"
m = mod do
    @pub { Ask }
    effect Ask
end
use m.{ Ask }
f :: Int -> Int can Ask
f = x -> Ask x
handle f 1 with k do
    | Ask n -> k.resume (n + 1)
end
"#;
    assert_eq!(
        Host::sandbox(100_000)
            .eval_str(h1_exact)
            .expect("R9-H1 Panel B `use m.{ Ask }` reproducer must evaluate to 2"),
        Data::Integer(2)
    );
    // Renamed import + nested submodule re-export of effect handle.
    let h1_nested = r#"
outer = mod do
    @pub { inner }
    inner = mod do
        @pub { Ping }
        effect Ping
    end
end
use outer.inner.{ Ping as My-Ping }
g :: Int -> Int can My-Ping
g = n -> My-Ping n
handle g 40 with k do
    | My-Ping v -> k.resume (v + 2)
end
"#;
    assert_eq!(
        Host::sandbox(100_000)
            .eval_str(h1_nested)
            .expect("R9-H1 renamed nested effect import must evaluate to 42"),
        Data::Integer(42)
    );

    // --- R9-H2: Pattern-guided bounded pruning before `exhaust::uncovered_union_members` ---
    // 1. Panel B exact reproducer.
    let h2_exact = r#"
f :: (Option Int -> Int) & (Option String -> Int)
f = opt -> match (opt, 0) do
    | (Some _, _) -> 1
    | (None, _) -> 0
end
(f (Some 1), f None, f (Some "hi"))
"#;
    assert_eq!(
        Host::sandbox(100_000)
            .eval_str(h2_exact)
            .expect("R9-H2 Panel B boxed Option tuple match must succeed"),
        Data::tuple(vec![Data::Integer(1), Data::Integer(0), Data::Integer(1)])
    );
    // 2. Nested boxed nominal parametric record, list, and nested ADT exhaustive matches inside Castagna intersection arms.
    let h2_nested = r#"
record R a = { flag :: Bool, val :: a }

f-rec :: (R Int -> Int) & (R String -> Int)
f-rec = r -> match (r, 0) do
    | (R { flag = true, .. }, _) -> 1
    | (R { flag = false, .. }, _) -> 0
end

f-list :: ([Int] -> Int) & ([String] -> Int)
f-list = xs -> match (xs, 0) do
    | ([], _) -> 0
    | ([_, .._], _) -> 1
end

f-opt2 :: (Option (Option Bool) -> Int) & (Option (Option Bool) -> Int)
f-opt2 = o -> match (o, 0) do
    | (Some (Some true), _) -> 1
    | (Some (Some false), _) -> 2
    | (Some None, _) -> 3
    | (None, _) -> 4
end

(f-rec (R { flag = true, val = 9 }), f-list [1], f-opt2 (Some (Some false)))
"#;
    assert_eq!(
        Host::sandbox(100_000)
            .eval_str(h2_nested)
            .expect("R9-H2 nested record/list/ADT boxed exhaustive matches must succeed"),
        Data::tuple(vec![Data::Integer(1), Data::Integer(1), Data::Integer(2)])
    );
    // 3. Non-exhaustive negative controls must still be rejected.
    let h2_non_exh = r#"
f :: (Option Int -> Int) & (Option String -> Int)
f = opt -> match (opt, 0) do
    | (Some _, _) -> 1
end
f (Some 1)
"#;
    assert!(
        typecheck_with_prelude(Source::source(h2_non_exh)).is_err(),
        "R9-H2 missing (None, _) arm must still be rejected as non-exhaustive"
    );
    let h2_non_exh_rec = r#"
record R a = { flag :: Bool, val :: a }
f :: (R Int -> Int) & (R String -> Int)
f = r -> match (r, 0) do
    | (R { flag = true, .. }, _) -> 1
end
f (R { flag = true, val = 1 })
"#;
    assert!(
        typecheck_with_prelude(Source::source(h2_non_exh_rec)).is_err(),
        "R9-H2 missing ({{ a: false }}, _) arm must still be rejected as non-exhaustive"
    );
    // 4. Wildcarded deep DAG tuple inside boxed Castagna match stays sub-second.
    let mut h2_dag = String::from("mut x0 = (1, 1)\n");
    for k in 0..14 {
        h2_dag.push_str(&format!("mut x{} = (x{}, x{})\n", k + 1, k, k));
    }
    h2_dag.push_str(
        r#"
f :: (Option Int -> Int) & (Option String -> Int)
f = opt -> match (opt, x14) do
    | (Some _, _) -> 1
    | (None, _) -> 0
end
f (Some 7)
"#,
    );
    let t3 = Instant::now();
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(&h2_dag)
            .expect("R9-H2 wildcarded deep DAG match must succeed rapidly"),
        Data::Integer(1)
    );
    assert!(
        t3.elapsed().as_secs() < 5,
        "R9-H2 wildcarded deep DAG match took too long: {:?}",
        t3.elapsed()
    );

    // --- R9-H3: Cached, budgeted `adt_param_variances` with transparent aliases in fixed-point table ---
    // 1. Panel A's `A0..A4` + `H00..H04` + `W200..W000` + 30 `mut v_j = W200 pf` reproducer.
    let mut h3_src = String::from("type A0 a = (a, a, a, a)\n");
    for k in 0..4 {
        h3_src.push_str(&format!(
            "type A{} a = (A{} a, A{} a, A{} a, A{} a)\n",
            k + 1,
            k,
            k,
            k,
            k
        ));
    }
    h3_src.push_str("type H00 a = | H00 (A4 a)\n");
    for k in 0..4 {
        h3_src.push_str(&format!("type H0{} a = | H0{} (H0{} a)\n", k + 1, k + 1, k));
    }
    h3_src.push_str("type W000 a = | W000 (H04 a)\n");
    for k in 1..200 {
        h3_src.push_str(&format!("type W{:03} a = | W{:03} (W{:03} a)\n", k, k, k - 1));
    }
    h3_src.push_str("type W200 a = | W200 a | W200-Wrap (W199 a)\n");
    h3_src.push_str("pf :: Int -> Int\npf = x -> x\n");
    for j in 0..30 {
        h3_src.push_str(&format!("mut v{} = W200 pf\n", j));
    }
    h3_src.push_str("42\n");
    let t4 = Instant::now();
    assert_eq!(
        Host::sandbox(500_000)
            .eval_str(&h3_src)
            .expect("R9-H3 A0..A4 + H00..H04 + W200..W000 + 30 mut bindings must succeed rapidly"),
        Data::Integer(42)
    );
    assert!(
        t4.elapsed().as_secs() < 5,
        "R9-H3 variance hierarchy took too long: {:?}",
        t4.elapsed()
    );
    // 2. Soundness: transparent contravariant / invariant / phantom aliases preserve exact variance.
    let h3_contra_ok = r#"
type Sink-A a = a -> Int
type Wrap-S a = | Wrap-S (Sink-A a)
g :: Wrap-S (Int | String) -> Wrap-S Int
g = w -> w
1
"#;
    assert_eq!(
        Host::sandbox(100_000)
            .eval_str(h3_contra_ok)
            .expect("R9-H3 contravariant transparent alias must allow Wrap-S (Int | String) <: Wrap-S Int"),
        Data::Integer(1)
    );
    let h3_contra_bad = r#"
type Sink-A a = a -> Int
type Wrap-S a = | Wrap-S (Sink-A a)
g :: Wrap-S Int -> Wrap-S (Int | String)
g = w -> w
1
"#;
    assert!(
        typecheck_with_prelude(Source::source(h3_contra_bad)).is_err(),
        "R9-H3 contravariant transparent alias must reject Wrap-S Int <: Wrap-S (Int | String)"
    );
    let h3_inv_bad = r#"
type Endo-A a = a -> a
type Wrap-E a = | Wrap-E (Endo-A a)
g :: Wrap-E Int -> Wrap-E (Int | String)
g = w -> w
1
"#;
    assert!(
        typecheck_with_prelude(Source::source(h3_inv_bad)).is_err(),
        "R9-H3 invariant transparent alias must reject Wrap-E Int <: Wrap-E (Int | String)"
    );
    // Cache invalidation when a nested block shadows a nominal type with flipped variance.
    let h3_shadow = r#"
type Box a = | Box a
_ = do
    g1 :: Box Int -> Box (Int | String)
    g1 = b -> b
    g1
end
_ = do
    type Box a = | Box (a -> Int)
    g2 :: Box (Int | String) -> Box Int
    g2 = b -> b
    g2
end
1
"#;
    assert_eq!(
        Host::sandbox(100_000)
            .eval_str(h3_shadow)
            .expect("R9-H3 variance cache must invalidate on scoped type redeclaration"),
        Data::Integer(1)
    );

    // --- R9-M1: Zero full `TrailMap::clone()` in Castagna intersection checking ---
    // 1. Panel A's 500 local bindings + 1,000 Castagna intersection arms.
    let mut m1_src = String::new();
    for i in 0..500 {
        m1_src.push_str(&format!("b{} = {}\n", i, i));
    }
    m1_src.push_str("f :: ");
    for i in 0..1000 {
        if i > 0 {
            m1_src.push_str(" & ");
        }
        m1_src.push_str(&format!("({} -> Int)", i));
    }
    m1_src.push_str("\nf = x -> x + b499\nf 1\n");
    let t5 = Instant::now();
    assert_eq!(
        Host::sandbox(500_000)
            .eval_str(&m1_src)
            .expect("R9-M1 500 bindings + 1000 intersection arms must succeed rapidly"),
        Data::Integer(500)
    );
    assert!(
        t5.elapsed().as_secs() < 5,
        "R9-M1 500 bindings + 1000 intersection arms took too long: {:?}",
        t5.elapsed()
    );
    // 2. Nested trail: outer union arm binds `local-s`, checks an intersection lambda whose Arm 1
    //    succeeds and Arm 2 fails (rolling back the outer union arm), then outer union arm 2 succeeds.
    let m1_nested_trail = r#"
k :: ((Int -> Int) & (String -> String)) | (Int -> Int)
k = x -> do
    local-s = "outer"
    _ = local-s
    x + 1
end
_ = k
42
"#;
    assert_eq!(
        Host::sandbox(100_000)
            .eval_str(m1_nested_trail)
            .expect("R9-M1 nested union-containing-intersection rollback must succeed cleanly"),
        Data::Integer(42)
    );
}

#[test]
fn wave9b_r9_h4_h5_h6_proto_dispatch_budget_and_ltm_cut_barrier_regressions() {
    use kikkoscript::common::regex::{
        parse_grammar_spans, CompiledGrammar, GrammarOptions, ParseErrorKind, RegexFlags,
        RegexProgram,
    };
    use std::{collections::BTreeMap, path::Path, sync::Arc};

    let check_grammar_parity =
        |rules: &[(&str, &str, bool)], start: &str, text: &str, expected_end: usize, label: &str| {
            let mut g: BTreeMap<String, Arc<RegexProgram>> = BTreeMap::new();
            for &(name, pat, ratchet) in rules {
                let flags = RegexFlags {
                    ratchet,
                    ..RegexFlags::default()
                };
                g.insert(
                    name.to_string(),
                    Arc::new(
                        RegexProgram::compile(pat, flags)
                            .unwrap_or_else(|e| panic!("compile {} ({}): {:?}", label, name, e)),
                    ),
                );
            }
            let cg = CompiledGrammar::compile(g.clone())
                .unwrap_or_else(|e| panic!("CompiledGrammar {} failed: {:?}", label, e));
            let mut b_unc = 200_000usize;
            let (unc, _) =
                parse_grammar_spans(&g, start, text, GrammarOptions::default(), &mut b_unc, false);
            let mut b_cmp = 200_000usize;
            let cmp = cg.parse_spans(start, text, GrammarOptions::default(), &mut b_cmp);
            let u_end = unc
                .unwrap_or_else(|e| panic!("uncompiled {} failed: {:?}", label, e))
                .end;
            let c_end = cmp
                .unwrap_or_else(|e| panic!("compiled {} failed: {:?}", label, e))
                .end;
            assert_eq!(
                (u_end, c_end),
                (expected_end, expected_end),
                "{}: expected end {} (uncompiled={}, compiled={})",
                label,
                expected_end,
                u_end,
                c_end
            );
        };

    // --- R9-H4: Tick compiled `ProtoDispatch` FirstSet scan & bound uncompiled `proto_candidates` ---
    // 1. Compiled 10,000-candidate ProtoDispatch inside `probe_declarative_prefix` (`<tok> | "a"` on `"a"`)
    //    where 1 candidate starts with `"a"` (so `<tok>` survives `top`'s FirstSet filter) and 9,999
    //    candidates start with `"b"` must tick every 64 candidates in `ltm.rs:133` and hit `StepBudget`.
    let mut g_compiled_10k: BTreeMap<String, Arc<RegexProgram>> = BTreeMap::new();
    g_compiled_10k.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile(r#"<tok> | "a""#, RegexFlags::default()).unwrap()),
    );
    g_compiled_10k.insert(
        "tok".to_string(),
        Arc::new(RegexProgram::compile("<*>", RegexFlags::default()).unwrap()),
    );
    let cand_a = Arc::new(RegexProgram::compile(r#""a""#, RegexFlags::default()).unwrap());
    let cand_prog = Arc::new(RegexProgram::compile(r#""b""#, RegexFlags::default()).unwrap());
    g_compiled_10k.insert("tok:sym<k00000>".to_string(), cand_a);
    for i in 1..10_000 {
        g_compiled_10k.insert(format!("tok:sym<k{:05}>", i), Arc::clone(&cand_prog));
    }
    let cg_10k = CompiledGrammar::compile(g_compiled_10k).expect("R9-H4 compile 10k proto");
    let mut b_10k = 50usize;
    let res_10k = cg_10k.parse_spans("top", "a", GrammarOptions::default(), &mut b_10k);
    assert!(
        matches!(&res_10k, Err(e) if e.kind == ParseErrorKind::StepBudget),
        "R9-H4 compiled 10k ProtoDispatch FirstSet scan must hit StepBudget, got {:?}",
        res_10k
    );

    // 2. Uncompiled 4,000-candidate ProtoDispatch under tight `max_alloc_bytes = 4 KiB` and tight
    //    `step_budget = 50` must enforce budgets BEFORE allocating across `engine.rs` and `ltm.rs`.
    let mut g_unc_4k: BTreeMap<String, Arc<RegexProgram>> = BTreeMap::new();
    g_unc_4k.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile(r#"<tok> | "a""#, RegexFlags::default()).unwrap()),
    );
    g_unc_4k.insert(
        "direct".to_string(),
        Arc::new(RegexProgram::compile("<*>", RegexFlags::default()).unwrap()),
    );
    g_unc_4k.insert(
        "tok".to_string(),
        Arc::new(RegexProgram::compile("<*>", RegexFlags::default()).unwrap()),
    );
    for i in 0..4_000 {
        g_unc_4k.insert(format!("tok:sym<k{:04}>", i), Arc::clone(&cand_prog));
        g_unc_4k.insert(format!("direct:sym<k{:04}>", i), Arc::clone(&cand_prog));
    }
    // Tight alloc_budget via LTM path (`top` -> `probe_declarative_prefix` -> `tok`).
    let mut b_4k_alloc = 500_000usize;
    let (res_4k_alloc, _) = parse_grammar_spans(
        &g_unc_4k,
        "top",
        "a",
        GrammarOptions {
            max_alloc_bytes: 4 * 1024,
            ..GrammarOptions::default()
        },
        &mut b_4k_alloc,
        false,
    );
    assert!(
        matches!(&res_4k_alloc, Err(e) if e.kind == ParseErrorKind::OutputLimit),
        "R9-H4 uncompiled 4k ProtoDispatch (LTM path) must hit OutputLimit, got {:?}",
        res_4k_alloc
    );
    // Tight alloc_budget via engine path (`direct` -> `match_node` `ProtoDispatch`).
    let mut b_4k_dir_alloc = 500_000usize;
    let (res_4k_dir_alloc, _) = parse_grammar_spans(
        &g_unc_4k,
        "direct",
        "b",
        GrammarOptions {
            max_alloc_bytes: 4 * 1024,
            ..GrammarOptions::default()
        },
        &mut b_4k_dir_alloc,
        false,
    );
    assert!(
        matches!(&res_4k_dir_alloc, Err(e) if e.kind == ParseErrorKind::OutputLimit),
        "R9-H4 uncompiled 4k ProtoDispatch (engine path) must hit OutputLimit, got {:?}",
        res_4k_dir_alloc
    );
    // Tight step_budget = 20 via uncompiled range scan.
    let mut b_4k_step = 20usize;
    let (res_4k_step, _) = parse_grammar_spans(
        &g_unc_4k,
        "direct",
        "b",
        GrammarOptions::default(),
        &mut b_4k_step,
        false,
    );
    assert!(
        matches!(&res_4k_step, Err(e) if e.kind == ParseErrorKind::StepBudget),
        "R9-H4 uncompiled 4k ProtoDispatch range scan must hit StepBudget, got {:?}",
        res_4k_step
    );

    // --- R9-H5: Equal-key barrier preservation in `probe_atomic_declarative_endpoint` & `:ratchet` `ConjLongest` ---
    // Panel B Counterexample #1.
    check_grammar_parity(
        &[(
            "top",
            r#"[ "a"+: % [ [ "" ["b"*?] "b" | "" ]* ] "ba" | "a" ] | "ab""#,
            false,
        )],
        "top",
        "aba",
        2,
        "R9-H5 #1 probe_atomic_declarative_endpoint equal-key barrier on aba -> ab",
    );
    // Panel B Counterexample #2.
    check_grammar_parity(
        &[
            ("inner", r#"[ "" ["b"*?] "b" | "" ]*"#, false),
            ("top", r#"[ "a"+ % [ <inner> & <inner> ] "ba" | "a" ] | "ab""#, true),
        ],
        "top",
        "aba",
        2,
        "R9-H5 #2 ratchet ConjLongest equal-key barrier on aba -> ab",
    );

    // --- R9-H6: Stop greedy `Quant` tail loop in `probe_seq_declarative` (and `probe_declarative_endpoints`) on cuts ---
    // Panel B live counterexample (`:::` escapes inner `Alt` and cuts greedy `"a"?`).
    check_grammar_parity(
        &[
            ("sub", r#""a"? [ "abc" | "" ::: "z" ]"#, false),
            ("top", r#"[ <sub> | "a" ] | "ab""#, false),
        ],
        "top",
        "abc",
        2,
        "R9-H6 Panel B greedy quant tail cut ::: on abc -> ab",
    );
    // Sibling: same `sub` probed through `ConjLongest` (`probe_declarative_endpoints` `Seq` path).
    check_grammar_parity(
        &[
            ("sub", r#""a"? [ "abc" | "" ::: "z" ]"#, false),
            ("top", r#"[ <sub> & <sub> | "a" ] | "ab""#, false),
        ],
        "top",
        "abc",
        2,
        "R9-H6 sibling ConjLongest subrule greedy quant tail cut ::: on abc -> ab",
    );
    // Control 1: `::` inside inner `Alt` does NOT escape `Alt`, so `"a"?` backtracks to 0 and matches `"abc"`.
    check_grammar_parity(
        &[
            ("sub", r#""a"? [ "abc" | "" :: "z" ]"#, false),
            ("top", r#"[ <sub> | "a" ] | "ab""#, false),
        ],
        "top",
        "abc",
        3,
        "R9-H6 control :: scoped inside inner Alt allows backtrack on abc -> abc",
    );
    // Control 2: `::` directly following `"a"?` (outside inner `Alt`) cuts `"a"?`.
    check_grammar_parity(
        &[("top", r#"[ "a"? "" :: "z" | "a" ] | "ab""#, false)],
        "top",
        "ab",
        2,
        "R9-H6 control :: directly after greedy quant cuts on ab -> ab",
    );

    // End-to-end KikkoScript `grammar do ... end` parity check across all R9-H5 and R9-H6 cases.
    let r9_grammar_script = r#"
g-h5-1 = grammar do
    regex top { [ "a"+: % [ [ "" ["b"*?] "b" | "" ]* ] "ba" | "a" ] | "ab" }
end
g-h5-2 = grammar do
    regex inner { [ "" ["b"*?] "b" | "" ]* }
    token top { [ "a"+ % [ <inner> & <inner> ] "ba" | "a" ] | "ab" }
end
g-h6-1 = grammar do
    regex sub { "a"? [ "abc" | "" ::: "z" ] }
    regex top { [ <sub> | "a" ] | "ab" }
end
g-h6-conj = grammar do
    regex sub { "a"? [ "abc" | "" ::: "z" ] }
    regex top { [ <sub> & <sub> | "a" ] | "ab" }
end
g-h6-ctrl-alt = grammar do
    regex sub { "a"? [ "abc" | "" :: "z" ] }
    regex top { [ <sub> | "a" ] | "ab" }
end
g-h6-ctrl-direct = grammar do
    regex top { [ "a"? "" :: "z" | "a" ] | "ab" }
end
parse-text = g -> s -> match grammar-parse-result g "top" s do
    | Ok (Parse-Node { text, .. }) -> text
    | Err _ -> "err"
end
[
    parse-text g-h5-1 "aba",
    parse-text g-h5-2 "aba",
    parse-text g-h6-1 "abc",
    parse-text g-h6-conj "abc",
    parse-text g-h6-ctrl-alt "abc",
    parse-text g-h6-ctrl-direct "ab",
]
"#;
    let bc_r9 = Host::sandbox(400_000)
        .compile_bytecode(Source::new(r9_grammar_script, Path::new("r9_ltm.kk")))
        .expect("R9 grammar script must compile");
    let res_r9 = Host::sandbox(400_000)
        .run_bytecode(bc_r9)
        .expect("R9 grammar script must run");
    assert_eq!(
        res_r9,
        Data::list(vec![
            Data::string("ab"),
            Data::string("ab"),
            Data::string("ab"),
            Data::string("ab"),
            Data::string("abc"),
            Data::string("ab"),
        ])
    );
}

#[test]
fn wave9b_r10_c1_c2_c3_c4_c5_c6_h1_h2_m1_m2_l1_typechecker_and_interface_regressions() {
    use std::time::Instant;
    let host = Host::sandbox(500_000);

    // --- R10-C1: Budgeted, pointer-deduplicated, memoized `collect_pats_for_portable_params` ---
    // 1. Panel A's exact `type W a = a | a | ... | a` nested 9x inside `type Box a = | Mk (W^9 a)`
    //    (formerly `10^9` calls & OOM because `sub_pats` pushed duplicates without deduplication
    //    or metering) completes in milliseconds with bounded memory and detects non-exhaustiveness.
    let c1_w9_header = "\
type W a = a | a | a | a | a | a | a | a | a | a
type Box a = | Mk (W (W (W (W (W (W (W (W (W a)))))))))
";
    let c1_w9_non_exh = format!(
        "{}mut p = (true, false)\nmatch Mk p do\n    | Mk (true, true) -> 1\nend\n",
        c1_w9_header
    );
    let t_c1 = Instant::now();
    let c1_err = typecheck_with_prelude(Source::source(&c1_w9_non_exh))
        .expect_err("R10-C1 W^9 non-exhaustive match must be rejected cleanly");
    assert!(
        c1_err.to_string().contains("Non-exhaustive") || c1_err.to_string().contains("exhaustive"),
        "R10-C1 W^9 expected non-exhaustive error, got: {}",
        c1_err
    );
    assert!(
        t_c1.elapsed().as_secs() < 5,
        "R10-C1 W^9 non-exhaustive reproducer took too long: {:?}",
        t_c1.elapsed()
    );
    let c1_w9_exh = format!(
        "{}mut p = (true, false)\nmatch Mk p do\n    | Mk (true, true) -> 1\n    | Mk (true, false) -> 2\n    | Mk (false, true) -> 3\n    | Mk (false, false) -> 4\nend\n",
        c1_w9_header
    );
    let t_c1b = Instant::now();
    assert_eq!(
        Host::sandbox(300_000)
            .eval_str(&c1_w9_exh)
            .expect("R10-C1 W^9 exhaustive match must succeed rapidly"),
        Data::Integer(2)
    );
    assert!(
        t_c1b.elapsed().as_secs() < 5,
        "R10-C1 W^9 exhaustive reproducer took too long: {:?}",
        t_c1b.elapsed()
    );
    // 2. Memoization soundness: `type Pair a b = | PMk (W (W a), W (W b))` must propagate patterns
    //    to BOTH `a` and `b` without conflating parameter environments.
    let c1_pair_non_exh = format!(
        "{}type Pair a b = | PMk (W (W a), W (W b))\nmut x = (true, true)\nmut y = (true, true)\nmatch PMk (x, y) do\n    | PMk ((true, true), (true, true)) -> 1\n    | PMk (_, (true, false)) -> 2\n    | PMk (_, (false, _)) -> 3\nend\n",
        c1_w9_header
    );
    assert!(
        typecheck_with_prelude(Source::source(&c1_pair_non_exh)).is_err(),
        "R10-C1 memoization must not drop parameter `a` patterns when `W` is reused for `b`"
    );

    // --- R10-C2: `infer_module_detailed` never zeroes `decl_scope_depth` or wipes outer undo stack ---
    // 1. Panel A Reproducer A: nested `with_decl_scope` + local `trait`/`impl` + `mod` with union annotation.
    let c2_repro_a = r#"
f = () -> do
    trait LocalTag a = do
        local-tag :: a -> Int
    end
    impl LocalTag Int = do
        local-tag = n -> n + 1
    end
    m = mod do
        u :: Int | String
        u = 7
        v = u
    end
    local-tag 41
end
f ()
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(c2_repro_a)
            .expect("R10-C2 Reproducer A must compile and evaluate without slice-OOB panic"),
        Data::Integer(42)
    );
    // 2. Panel A Reproducer B: local contract + `mod` with union annotation must NOT leak `LocalPos`.
    let c2_repro_b = r#"
f = () -> do
    type LocalPos = Int where n -> n > 0
    m = mod do
        u :: Int | String
        u = 1
    end
    x :: LocalPos
    x = 5
    x
end
bad :: LocalPos
bad = 5
bad
"#;
    let c2_b_err = host
        .compile_source(Source::source(c2_repro_b))
        .expect_err("R10-C2 Reproducer B must reject escaped `LocalPos` cleanly without verifier panic");
    assert!(
        c2_b_err.to_string().contains("Unknown type") && c2_b_err.to_string().contains("LocalPos"),
        "R10-C2 Reproducer B expected Unknown type LocalPos error, got: {}",
        c2_b_err
    );
    // 3. Nested lambda inside `mod` inside outer lambda: inner local decl rolls back while mod opaque stays sealed.
    let c2_nested_mod_lambda = r#"
mk = () -> do
    m = mod do
        @pub { Secret, wrap, read }
        opaque type Secret = Int
        helper = () -> do
            type InnerOnly = Int
            x :: InnerOnly
            x = 1
            x
        end
        wrap = n -> (n + helper ()) :: Secret
        read = s -> (s :: Secret) + 0
    end
    m
end
m = mk ()
m.read (m.wrap 41)
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(c2_nested_mod_lambda)
            .expect("R10-C2 nested lambda inside mod inside lambda must succeed"),
        Data::Integer(42)
    );

    // --- R10-C3: `opaque record` and `opaque type` inside a lambda's `mod` stay sealed after scope exit ---
    // 1. Opaque record inside lambda's inline `mod`.
    let c3_opaque_rec_bad = r#"
mk = () -> do
    m = mod do
        @pub { Secret, make }
        opaque record Secret = { x :: Int }
        make = n -> Secret { x = n }
    end
    m.make 7
end
s = mk ()
s.x
"#;
    let c3_rec_err = typecheck_with_prelude(Source::source(c3_opaque_rec_bad))
        .expect_err("R10-C3 opaque record created inside lambda mod must stay sealed outside");
    assert!(
        c3_rec_err.to_string().contains("sealed") || c3_rec_err.to_string().contains("opaque"),
        "R10-C3 opaque record expected sealed error, got: {}",
        c3_rec_err
    );
    // 2. Opaque type alias inside lambda's `mod`.
    let c3_opaque_alias_bad = r#"
mk = () -> do
    m = mod do
        @pub { Secret, make }
        opaque type Secret = Int
        make = n -> n :: Secret
    end
    m.make 7
end
v = mk ()
v + 1
"#;
    let c3_alias_err = typecheck_with_prelude(Source::source(c3_opaque_alias_bad))
        .expect_err("R10-C3 opaque type alias created inside lambda mod must stay sealed outside");
    assert!(
        c3_alias_err.to_string().contains("mismatch")
            || c3_alias_err.to_string().contains("numeric")
            || c3_alias_err.to_string().contains("Secret")
            || c3_alias_err.to_string().contains("unify"),
        "R10-C3 opaque alias expected sealed/type error, got: {}",
        c3_alias_err
    );
    // 3. Existential `@pub { make }` (type name `Secret` not even exported) inside lambda must stay sealed.
    let c3_opaque_inline_bad = r#"
mk = () -> do
    m = mod do
        @pub { make }
        opaque record Secret = { x :: Int }
        make = n -> Secret { x = n }
    end
    m.make 9
end
s = mk ()
s.x
"#;
    let c3_inline_err = typecheck_with_prelude(Source::source(c3_opaque_inline_bad))
        .expect_err("R10-C3 existential opaque record created inside lambda mod must stay sealed outside");
    assert!(
        c3_inline_err.to_string().contains("sealed") || c3_inline_err.to_string().contains("opaque"),
        "R10-C3 existential opaque record expected sealed error, got: {}",
        c3_inline_err
    );
    // 4. Positive control: module-provided accessor works cleanly on sealed value.
    let c3_opaque_ok = r#"
mk = () -> do
    m = mod do
        @pub { Secret, make, get }
        opaque record Secret = { x :: Int }
        make = n -> Secret { x = n }
        get = (Secret { x }) -> x
    end
    (m.make 42, m.get)
end
(s, get) = mk ()
get s
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(c3_opaque_ok)
            .expect("R10-C3 accessor exported from lambda mod must work on sealed value"),
        Data::Integer(42)
    );

    // --- R10-M1: Module-private `trait` inside speculative trail must not poison enclosing `pop_decl_scope` ---
    let m1_exact = r#"
trait MyShow a = do
    my-show :: a -> String
end
impl MyShow Int = do
    my-show = _ -> "int"
end
impl MyShow String = do
    my-show = _ -> "str"
end

f :: (Int -> String) & (String -> String)
f = x -> do
    g = y -> do
        m = mod do
            trait MyShow a = do
                private-show :: a -> Int
            end
            impl MyShow Bool = do
                private-show = _ -> 1
            end
            v = private-show true
        end
        my-show y
    end
    g 1
end
(f 1, f "hi")
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(m1_exact)
            .expect("R10-M1 Panel B mod-private trait inside Castagna intersection arm must succeed"),
        Data::tuple(vec![Data::string("int"), Data::string("int")])
    );
    // Speculative rollback of `mod` inside a failing union/intersection trial must not leak `canonical_type_defs`.
    let m1_rollback = r#"
f :: (Int -> Int) & (String -> Int)
f = x -> match x do
    | n if is-int n -> do
        g = () -> do
            m = mod do
                @pub { T, mk }
                opaque type T = Int
                mk :: Int -> T
                mk = v -> v
            end
            m.mk n
        end
        _ = g ()
        n + 1
    end
    | s -> str-len s
end
u :: String | Int
u = do
    g = () -> do
        m = mod do
            @pub { Leak, mk }
            opaque type Leak = Int
            mk :: Int -> Leak
            mk = v -> v
        end
        m.mk 7
    end
    _ = g ()
    42
end
(f 41, f "abc", match u do | n if is-int n -> n | _ -> 0 end)
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(m1_rollback)
            .expect("R10-M1 mod inside speculative Castagna/union arm must commit and roll back cleanly"),
        Data::tuple(vec![Data::Integer(42), Data::Integer(3), Data::Integer(42)])
    );

    // --- R10-C4: Self-dependency edges in worklist variance table ---
    // 1. Panel A live runtime-crash reproducer #1: `type Bad a = | Leaf a | Wrap (Bad (a -> Int))`.
    let c4_bad_contra = r#"
type Bad a =
    | Leaf a
    | Wrap (Bad (a -> Int))

x :: Bad Int
x = Wrap (Leaf (n -> n + 1))
y :: Bad (Int | String)
y = x
y
"#;
    let c4_bad_err = typecheck_with_prelude(Source::source(c4_bad_contra))
        .expect_err("R10-C4 Bad Int <: Bad (Int | String) must be rejected statically as Invariant");
    assert!(
        c4_bad_err.to_string().contains("mismatch") || c4_bad_err.to_string().contains("unify"),
        "R10-C4 Bad expected type mismatch, got: {}",
        c4_bad_err
    );
    // Positive control: `Bad Int <: Bad Int` stays accepted.
    let c4_bad_ok = r#"
type Bad a =
    | Leaf a
    | Wrap (Bad (a -> Int))

x :: Bad Int
x = Wrap (Leaf (n -> n + 1))
y :: Bad Int
y = x
match y do
    | Leaf n -> n
    | Wrap (Leaf f) -> f 41
    | Wrap (Wrap _) -> 0
end
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(c4_bad_ok)
            .expect("R10-C4 Bad Int <: Bad Int positive control must succeed"),
        Data::Integer(42)
    );
    // 2. Panel A live runtime-crash reproducer #2: `type Swap a b = | MkA a | Flip (Swap b a)`.
    let c4_swap_bad = r#"
type Swap a b =
    | MkA a
    | Flip (Swap b a)

x :: Swap Int (String | Int)
x = Flip (MkA "boom")
y :: Swap Int Bool
y = x
y
"#;
    let c4_swap_err = typecheck_with_prelude(Source::source(c4_swap_bad))
        .expect_err("R10-C4 Swap Int (String | Int) <: Swap Int Bool must be rejected statically");
    assert!(
        c4_swap_err.to_string().contains("mismatch") || c4_swap_err.to_string().contains("unify"),
        "R10-C4 Swap expected type mismatch, got: {}",
        c4_swap_err
    );
    // Positive control: `Swap Int Bool <: Swap (Int | String) (Bool | Int)` stays accepted.
    let c4_swap_ok = r#"
type Swap a b =
    | MkA a
    | Flip (Swap b a)

x :: Swap Int Bool
x = Flip (MkA true)
y :: Swap (Int | String) (Bool | Int)
y = x
match y do
    | MkA _ -> 0
    | Flip (MkA b) -> if is-bool b then 1 else 2
    | Flip (Flip _) -> 3
end
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(c4_swap_ok)
            .expect("R10-C4 Swap covariant widening positive control must succeed"),
        Data::Integer(1)
    );

    // --- R10-C5: Escaping local ADT fails closed to `Variance::Invariant` in `check_subtype` ---
    // Panel B C1 live runtime-crash reproducer.
    let c5_escape_bad = r#"
mk = () -> do
    type Box a = | Box a
    (Box, (Box x) -> x + 1)
end
(box-ctor, unwrap-int) = mk ()
b-str = box-ctor "boom"
f = g -> b -> g (b :: _ | Int)
f unwrap-int b-str
"#;
    let c5_err = typecheck_with_prelude(Source::source(c5_escape_bad))
        .expect_err("R10-C5 Panel B C1 escaping local ADT Box String <: Box Int must be rejected statically");
    assert!(
        c5_err.to_string().contains("mismatch") || c5_err.to_string().contains("unify"),
        "R10-C5 expected type mismatch, got: {}",
        c5_err
    );
    let c5_escape_direct = r#"
mk = () -> do
    type Box a = | Box a
    (Box, (Box x) -> x + 1)
end
(box-ctor, unwrap-int) = mk ()
b-str = box-ctor "boom"
unwrap-int b-str
"#;
    assert!(
        typecheck_with_prelude(Source::source(c5_escape_direct)).is_err(),
        "R10-C5 direct Box String passed to Box Int -> Int must be rejected statically"
    );
    let c5_escape_ok = r#"
mk = () -> do
    type Box a = | Box a
    (Box, (Box x) -> x + 1)
end
(box-ctor, unwrap-int) = mk ()
b-int = box-ctor 41
unwrap-int b-int
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(c5_escape_ok)
            .expect("R10-C5 escaping local ADT with matching Int payload must succeed"),
        Data::Integer(42)
    );

    // --- R10-C6: `PortableTypeExpr::Constrained` (`has_fields` + `constraints`) and unknown `Named` fail closed ---
    // 1. Panel B C2 live runtime-crash reproducer: `r has { f :: a } => r -> Int` (with `r` declared per R18-C4).
    let c6_has_fields_bad = r#"
type Wrap a r = | Wrap (r has { f :: a } => r -> Int)
w-int :: Wrap Int { f :: Int }
w-int = Wrap (r -> r.f + 1)
w-str :: Wrap String { f :: Int } | Bool
w-str = w-int
w-str
"#;
    let c6_has_err = typecheck_with_prelude(Source::source(c6_has_fields_bad))
        .expect_err("R10-C6 Panel B C2 Wrap Int <: Wrap String | Bool via has_fields must be rejected statically");
    assert!(
        c6_has_err.to_string().contains("mismatch") || c6_has_err.to_string().contains("unify"),
        "R10-C6 has_fields expected type mismatch, got: {}",
        c6_has_err
    );
    // 2. Trait constraint variant: `To-String a => () -> Int`.
    let c6_trait_constraint_bad = r#"
type TrWrap a = | TrWrap (To-String a => () -> Int)
w-int :: TrWrap Int
w-int = TrWrap (() -> 1)
w-wide :: TrWrap (Int | String)
w-wide = w-int
w-wide
"#;
    let c6_tr_err = typecheck_with_prelude(Source::source(c6_trait_constraint_bad))
        .expect_err("R10-C6 trait-constrained TrWrap Int <: TrWrap (Int | String) must be rejected statically");
    assert!(
        c6_tr_err.to_string().contains("mismatch") || c6_tr_err.to_string().contains("unify"),
        "R10-C6 trait constraint expected type mismatch, got: {}",
        c6_tr_err
    );
    // 3. Direct `has`-constrained type parameter: `a has { f :: Int } => () -> Int`.
    let c6_direct_has_bad = r#"
type HasWrap a = | HasWrap (a has { f :: Int } => () -> Int)
w-rec :: HasWrap { f :: Int }
w-rec = HasWrap (() -> 1)
w-wide :: HasWrap ({ f :: Int } | String)
w-wide = w-rec
w-wide
"#;
    let c6_dh_err = typecheck_with_prelude(Source::source(c6_direct_has_bad))
        .expect_err("R10-C6 direct has-constrained HasWrap must be Invariant");
    assert!(
        c6_dh_err.to_string().contains("mismatch") || c6_dh_err.to_string().contains("unify"),
        "R10-C6 direct has expected type mismatch, got: {}",
        c6_dh_err
    );
    // 4. Positive control: built-in `Set a` and `Map k v` remain covariant inside ADTs.
    let c6_builtin_containers_ok = r#"
type Bag a = | Bag (Set a)
type Dict k v = | Dict (Map k v)
b :: Bag Int
b = Bag #{1, 2}
b2 :: Bag (Int | String)
b2 = b
widen-dict :: Dict Int Int -> Dict (Int | String) (Int | Bool)
widen-dict = d -> d
(b2, widen-dict)
"#;
    assert!(
        typecheck_with_prelude(Source::source(c6_builtin_containers_ok)).is_ok(),
        "R10-C6 built-in Set and Map inside ADTs must remain covariant"
    );

    // --- R10-H1: Budget `hoist.rs::to_portable_bounded` and `interface_bridge.rs::extract_exports_recursive` ---
    // 1. Separate-compilation 6-level 4-way DAG exporting a 1,500-ctor ADT must hit complexity limit rapidly.
    let mut h1_adt_src = String::from("@pub { m6 }\nm0 = mod do\n    @pub { Big, v }\n    type Big =\n");
    for i in 0..1500 {
        h1_adt_src.push_str(&format!("        | C{}\n", i));
    }
    h1_adt_src.push_str("    v = C0\nend\n");
    for k in 0..6 {
        h1_adt_src.push_str(&format!(
            "m{} = mod do\n    @pub {{ a, b, c, d }}\n    a = m{}\n    b = m{}\n    c = m{}\n    d = m{}\nend\n",
            k + 1, k, k, k, k
        ));
    }
    let h1_mod = Module::from_parts(
        Source::named("use dag.{ m6 }\n1\n", "main.kk"),
        vec![Module::from_parts(Source::named(&h1_adt_src, "dag.kk"), Vec::new()).with_name("dag")],
    );
    let mut h1_cache = ModuleCache::new();
    let t_h1 = Instant::now();
    let h1_err = host
        .compile_module_bytecode_with_cache(&h1_mod, &mut h1_cache)
        .expect_err("R10-H1 6-level 4-way DAG exporting 1,500-ctor ADT must hit complexity limit");
    assert!(
        h1_err.to_string().contains("complexity limit"),
        "R10-H1 expected complexity limit error, got: {}",
        h1_err
    );
    assert!(
        t_h1.elapsed().as_secs() < 5,
        "R10-H1 separate-compilation ADT DAG took too long: {:?}",
        t_h1.elapsed()
    );
    // 2. Separate-compilation 6-level 4-way DAG with 100 `type_exports` hits `to_portable_bounded` budget.
    let mut h1_types_src = String::from("@pub { m6 }\nm0 = mod do\n    @pub { ");
    for i in 0..100 {
        if i > 0 {
            h1_types_src.push_str(", ");
        }
        h1_types_src.push_str(&format!("T{}", i));
    }
    h1_types_src.push_str(" }\n");
    for i in 0..100 {
        h1_types_src.push_str(&format!("    type T{} = Int\n", i));
    }
    h1_types_src.push_str("end\n");
    for k in 0..6 {
        h1_types_src.push_str(&format!(
            "m{} = mod do\n    @pub {{ a, b, c, d }}\n    a = m{}\n    b = m{}\n    c = m{}\n    d = m{}\nend\n",
            k + 1, k, k, k, k
        ));
    }
    let h1_types_mod = Module::from_parts(
        Source::named("use tdag.{ m6 }\n1\n", "main.kk"),
        vec![
            Module::from_parts(Source::named(&h1_types_src, "tdag.kk"), Vec::new())
                .with_name("tdag"),
        ],
    );
    let mut h1_types_cache = ModuleCache::new();
    let t_h1b = Instant::now();
    let h1b_err = host
        .compile_module_bytecode_with_cache(&h1_types_mod, &mut h1_types_cache)
        .expect_err("R10-H1 6-level 4-way DAG with 100 type_exports must hit shape complexity limit");
    assert!(
        h1b_err.to_string().contains("complexity limit"),
        "R10-H1 type_exports DAG expected complexity limit error, got: {}",
        h1b_err
    );
    assert!(
        t_h1b.elapsed().as_secs() < 5,
        "R10-H1 type_exports DAG took too long: {:?}",
        t_h1b.elapsed()
    );
    // 3. Separate-compilation 6-level 4-way DAG exporting a large resolved scheme hits scheme-node budget.
    let mut h1_sch_src = String::from("@pub { m6 }\nm0 = mod do\n    @pub { big }\n    x0 = (1, 2)\n");
    for i in 0..9 {
        h1_sch_src.push_str(&format!("    x{} = (x{}, x{})\n", i + 1, i, i));
    }
    h1_sch_src.push_str("    big = x9\nend\n");
    for k in 0..6 {
        h1_sch_src.push_str(&format!(
            "m{} = mod do\n    @pub {{ a, b, c, d }}\n    a = m{}\n    b = m{}\n    c = m{}\n    d = m{}\nend\n",
            k + 1, k, k, k, k
        ));
    }
    let h1_sch_mod = Module::from_parts(
        Source::named("use sdag.{ m6 }\n1\n", "main.kk"),
        vec![
            Module::from_parts(Source::named(&h1_sch_src, "sdag.kk"), Vec::new())
                .with_name("sdag"),
        ],
    );
    let mut h1_sch_cache = ModuleCache::new();
    let t_h1c = Instant::now();
    let h1c_err = host
        .compile_module_bytecode_with_cache(&h1_sch_mod, &mut h1_sch_cache)
        .expect_err("R10-H1 6-level 4-way DAG exporting large scheme must hit complexity limit");
    assert!(
        h1c_err.to_string().contains("complexity limit"),
        "R10-H1 large scheme DAG expected complexity limit error, got: {}",
        h1c_err
    );
    assert!(
        t_h1c.elapsed().as_secs() < 5,
        "R10-H1 large scheme DAG took too long: {:?}",
        t_h1c.elapsed()
    );

    // --- R10-H2: Struct-variant ADT patterns, non-opaque `TypeDef::Contract`, and `Ty::Neg` pruning ---
    // 1. Panel B H1 #1: struct-variant ADT with boxed tuple payload (direct and nested inside Outer).
    let h2_sv_direct_bad = r#"
type Box a = | Box { val :: (a, Bool) }
mut p = (true, false)
match Box { val = (p, true) } do
    | Box { val = ((true, true), _) } -> 1
end
"#;
    let h2_sv1_err = typecheck_with_prelude(Source::source(h2_sv_direct_bad))
        .expect_err("R10-H2 direct struct-variant Box with boxed tuple payload must detect non-exhaustiveness");
    assert!(
        h2_sv1_err.to_string().contains("Non-exhaustive") || h2_sv1_err.to_string().contains("exhaustive"),
        "R10-H2 direct struct-variant expected non-exhaustive error, got: {}",
        h2_sv1_err
    );
    let h2_sv_nested_bad = r#"
type Box a = | Box { val :: (a, Bool) }
type Outer a = | Outer (Box a)
mut p = (true, false)
match Outer (Box { val = (p, true) }) do
    | Outer (Box { val = ((true, true), _) }) -> 1
end
"#;
    let h2_sv2_err = typecheck_with_prelude(Source::source(h2_sv_nested_bad))
        .expect_err("R10-H2 nested struct-variant Outer (Box ...) must detect non-exhaustiveness");
    assert!(
        h2_sv2_err.to_string().contains("Non-exhaustive") || h2_sv2_err.to_string().contains("exhaustive"),
        "R10-H2 nested struct-variant expected non-exhaustive error, got: {}",
        h2_sv2_err
    );
    let h2_sv_ok = r#"
type Box a = | Box { val :: (a, Bool) }
type Outer a = | Outer (Box a)
mut p = (true, false)
match Outer (Box { val = (p, true) }) do
    | Outer (Box { val = ((true, true), _) }) -> 1
    | Outer (Box { val = ((true, false), _) }) -> 2
    | Outer (Box { val = ((false, true), _) }) -> 3
    | Outer (Box { val = ((false, false), _) }) -> 4
end
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(h2_sv_ok)
            .expect("R10-H2 exhaustive struct-variant nested match must succeed"),
        Data::Integer(2)
    );
    // 2. Panel B H1 #2: non-opaque contract `type NonEmpty a = (a, Bool) where _ -> true` inside Box & Outer.
    let h2_contract_direct_bad = r#"
type NonEmpty a = (a, Bool) where _ -> true
type Box a = | Mk (NonEmpty a)
mut p = (true, false)
match Mk (p, true) do
    | Mk ((true, true), _) -> 1
end
"#;
    let h2_c1_err = typecheck_with_prelude(Source::source(h2_contract_direct_bad))
        .expect_err("R10-H2 non-opaque contract inside Box must detect non-exhaustiveness");
    assert!(
        h2_c1_err.to_string().contains("Non-exhaustive") || h2_c1_err.to_string().contains("exhaustive"),
        "R10-H2 direct contract expected non-exhaustive error, got: {}",
        h2_c1_err
    );
    let h2_contract_nested_bad = r#"
type NonEmpty a = (a, Bool) where _ -> true
type Box a = | Mk (NonEmpty a)
type Outer a = | Outer (Box a)
mut p = (true, false)
match Outer (Mk (p, true)) do
    | Outer (Mk ((true, true), _)) -> 1
end
"#;
    let h2_c2_err = typecheck_with_prelude(Source::source(h2_contract_nested_bad))
        .expect_err("R10-H2 non-opaque contract nested inside Outer (Box ...) must detect non-exhaustiveness");
    assert!(
        h2_c2_err.to_string().contains("Non-exhaustive") || h2_c2_err.to_string().contains("exhaustive"),
        "R10-H2 nested contract expected non-exhaustive error, got: {}",
        h2_c2_err
    );
    let h2_contract_ok = r#"
type NonEmpty a = (a, Bool) where _ -> true
type Box a = | Mk (NonEmpty a)
type Outer a = | Outer (Box a)
mut p = (true, false)
match Outer (Mk (p, true)) do
    | Outer (Mk ((true, true), _)) -> 1
    | Outer (Mk ((true, false), _)) -> 2
    | Outer (Mk ((false, _), _)) -> 3
end
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(h2_contract_ok)
            .expect("R10-H2 exhaustive non-opaque contract nested match must succeed"),
        Data::Integer(2)
    );
    // 3. `Ty::Neg` pruning inside `prune_ty_for_exhaust_inner`: matching a negated type.
    let h2_neg_ok = r#"
f :: (Bool | Int) & (not Bool) -> Int
f = x -> match x do
    | n -> n + 1
end
f 41
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(h2_neg_ok)
            .expect("R10-H2 negated scrutinee match must succeed"),
        Data::Integer(42)
    );

    // --- R10-M2: `recompute_remaining_union` when an unbound union `Ty::Var` links to `Ty::Union` mid-match ---
    // 1. Panel B M2 live counterexample (literal arms covering Bool after `g` links `a` to `Bool | Int`).
    let m2_literal_arms = r#"
f = g -> x -> match (x :: _ | String) do
    | s if is-string s -> do
        _ = g (x :: Bool | Int | String)
        0
    end
    | true -> 1
    | false -> 2
    | n -> n + 1
end
f (_ -> ()) 5
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(m2_literal_arms)
            .expect("R10-M2 literal arms after mid-match union link must narrow `n` to Int"),
        Data::Integer(6)
    );
    // 2. Sibling: `PureTypeGuard` covering `Bool` after an earlier arm links `a` to `Bool | Int`.
    let m2_guard_arms = r#"
f = g -> x -> match (x :: _ | String) do
    | s if is-string s -> do
        _ = g (x :: Bool | Int | String)
        0
    end
    | b if is-bool b -> 1
    | n -> n + 1
end
f (_ -> ()) 5
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(m2_guard_arms)
            .expect("R10-M2 PureTypeGuard after mid-match union link must narrow `n` to Int"),
        Data::Integer(6)
    );
    // 3. Sibling: guarded (`PartialTypeGuard`) arm linking `a` to `Bool | Int` before subsequent arms.
    let m2_partial_guard = r#"
f = g -> x -> match (x :: _ | String) do
    | s if is-string s and (1 == 2) -> do
        _ = g (x :: Bool | Int | String)
        0
    end
    | s if is-string s -> str-len s
    | b if is-bool b -> 1
    | n -> n + 1
end
f (_ -> ()) 5
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(m2_partial_guard)
            .expect("R10-M2 PartialTypeGuard mid-match union link must narrow `n` to Int"),
        Data::Integer(6)
    );
    // 4. Sibling: exercise every branch of the mid-match union-linked match (`"hi"`, `true`, `false`, `5`).
    let m2_all_branches = r#"
f = g -> x -> match (x :: _ | String) do
    | s if is-string s -> do
        _ = g (x :: Bool | Int | String)
        0
    end
    | true -> 1
    | false -> 2
    | n -> n + 1
end
(f (_ -> ()) "hi", f (_ -> ()) true, f (_ -> ()) false, f (_ -> ()) 5)
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(m2_all_branches)
            .expect("R10-M2 all branches of mid-match union-linked match must evaluate accurately"),
        Data::tuple(vec![
            Data::Integer(0),
            Data::Integer(1),
            Data::Integer(2),
            Data::Integer(6),
        ])
    );

    // --- R10-L1: `ensure_variance_table` checks `MAX_UNIFY_STEPS` before allocation loop ---
    let mut l1_src = String::new();
    for i in 0..250 {
        l1_src.push_str(&format!("type T{} a = | C{} a\n", i, i));
    }
    l1_src.push_str("v :: T0 Int\nv = C0 1\nv2 :: T0 (Int | String)\nv2 = v\n42\n");
    assert_eq!(
        Host::sandbox(400_000)
            .eval_str(&l1_src)
            .expect("R10-L1 250-type variance table must succeed well under MAX_UNIFY_STEPS"),
        Data::Integer(42)
    );
}

#[test]
fn wave9b_r10_h3_h4_ltm_tiebreak_atomic_and_cut_rule_regressions() {
    use kikkoscript_common::regex::{
        parse_grammar_spans, CompiledGrammar, GrammarOptions, RegexFlags, RegexProgram,
    };
    use std::collections::BTreeMap;
    use std::path::Path;
    use std::sync::Arc;

    let check_grammar_parity = |rules: &[(&str, &str, bool)],
                                start: &str,
                                input: &str,
                                expected_len: usize,
                                label: &str| {
        let mut g: BTreeMap<String, Arc<RegexProgram>> = BTreeMap::new();
        for &(name, pat, ratchet) in rules {
            let flags = RegexFlags {
                ratchet,
                ..RegexFlags::default()
            };
            let prog = RegexProgram::compile(pat, flags)
                .unwrap_or_else(|e| panic!("{} compile `{}` failed: {:?}", label, name, e));
            g.insert(name.to_string(), Arc::new(prog));
        }
        let mut b_unc = 200_000usize;
        let (res_unc, _) =
            parse_grammar_spans(&g, start, input, GrammarOptions::default(), &mut b_unc, false);
        let span_unc = res_unc
            .unwrap_or_else(|e| panic!("{} uncompiled failed: {:?}", label, e));
        assert_eq!(
            span_unc.end - span_unc.start,
            expected_len,
            "{} uncompiled matched `{}` instead of len {}",
            label,
            &input[span_unc.start..span_unc.end],
            expected_len
        );
        let cg = CompiledGrammar::compile(g)
            .unwrap_or_else(|e| panic!("{} CompiledGrammar failed: {:?}", label, e));
        let mut b_cmp = 200_000usize;
        let res_cmp = cg.parse_spans(start, input, GrammarOptions::default(), &mut b_cmp);
        let span_cmp = res_cmp
            .unwrap_or_else(|e| panic!("{} compiled failed: {:?}", label, e));
        assert_eq!(
            span_cmp.end - span_cmp.start,
            expected_len,
            "{} compiled matched `{}` instead of len {}",
            label,
            &input[span_cmp.start..span_cmp.end],
            expected_len
        );
    };

    // --- R10-H3: Equal-key declaration-order tie-breaking and lower-key non-poisoning ---
    // 1. Panel B Counterexample #1: regex mode equal-key `[ "a" | "a" :: "z" ]` picks `"a"` first.
    check_grammar_parity(
        &[("top", r#""xa" | "x"+ % [ "a" | "a" :: "z" ] "b""#, false)],
        "top",
        "xaxb",
        4,
        "R10-H3 #1 regex equal-key [ a | a :: z ] on xaxb -> xaxb",
    );
    // 2. Panel B Counterexample #2: token (`:ratchet`) mode equal-key `[ "a" | "a" :: "z" ]` picks `"a"` first.
    check_grammar_parity(
        &[("top", r#""xa" | "x"+ % [ "a" | "a" :: "z" ] "b""#, true)],
        "top",
        "xaxb",
        4,
        "R10-H3 #2 token equal-key [ a | a :: z ] on xaxb -> xaxb",
    );
    // 3. Panel B Counterexample #3: lower-key `"" ::: "z"` must not poison higher-key declarative `"b" "c"`.
    check_grammar_parity(
        &[
            ("sub", r#""a"? [ "b" | "" ::: "z" ] "c""#, false),
            ("top", r#""xab" | "x"+: % <sub> "d""#, false),
        ],
        "top",
        "xabcxd",
        6,
        "R10-H3 #3 atomic subrule lower-key cut non-poisoning on xabcxd -> xabcxd",
    );
    // 4. Sibling: `ProtoDispatch` equal-key tie-breaker (`"a"` before `"a" :: "z"`).
    check_grammar_parity(
        &[
            ("sep", "<*>", true),
            ("sep:sym<a>", r#""a""#, true),
            ("sep:sym<b>", r#""a" :: "z""#, true),
            ("top", r#""xa" | "x"+ % <sep> "b""#, true),
        ],
        "top",
        "xaxb",
        4,
        "R10-H3 sibling ProtoDispatch equal-key non-terminated winner on xaxb -> xaxb",
    );
    // 5. Sibling control: `[ "" | "" ["b"*?] "b" ]*` chooses non-terminated Branch 0 before Branch 1.
    check_grammar_parity(
        &[(
            "top",
            r#"[ "a"+: % [ [ "" | "" ["b"*?] "b" ]* ] "ba" | "a" ] | "ab""#,
            false,
        )],
        "top",
        "aba",
        3,
        "R10-H3 control [ '' | '' ['b'*?] 'b' ]* picks non-terminated Branch 0 on aba -> aba",
    );

    // --- R10-H4: `probe_declarative_prefix` `AltLongest` sibling `cut_rule` propagation on procedural winner ---
    // 1. Panel B Counterexample #1: equal-key `"b" ::: "z"` behind procedural `"b" ["x"*?] "d"`.
    check_grammar_parity(
        &[
            ("sub", r#""a"? [ "abc" | "b" ["x"*?] "d" | "b" ::: "z" ]"#, false),
            ("top", r#"[ <sub> | "a" ] | "ab""#, false),
        ],
        "top",
        "abc",
        2,
        "R10-H4 #1 AltLongest equal-key sibling cut_rule on abc -> ab",
    );
    // 2. Panel B Counterexample #2: lower-key `"" ::: "z"` behind procedural `"b" ["x"*?] "d"`.
    check_grammar_parity(
        &[
            ("sub", r#""a"? [ "abc" | "b" ["x"*?] "d" | "" ::: "z" ]"#, false),
            ("top", r#"[ <sub> | "a" ] | "ab""#, false),
        ],
        "top",
        "abc",
        2,
        "R10-H4 #2 AltLongest lower-key sibling cut_rule on abc -> ab",
    );
    // 3. Siblings via `ConjLongest` (`probe_declarative_endpoints` `Seq` path).
    check_grammar_parity(
        &[
            ("sub", r#""a"? [ "abc" | "b" ["x"*?] "d" | "b" ::: "z" ]"#, false),
            ("top", r#"[ <sub> & <sub> | "a" ] | "ab""#, false),
        ],
        "top",
        "abc",
        2,
        "R10-H4 sibling #1 ConjLongest equal-key cut_rule on abc -> ab",
    );
    check_grammar_parity(
        &[
            ("sub", r#""a"? [ "abc" | "b" ["x"*?] "d" | "" ::: "z" ]"#, false),
            ("top", r#"[ <sub> & <sub> | "a" ] | "ab""#, false),
        ],
        "top",
        "abc",
        2,
        "R10-H4 sibling #2 ConjLongest lower-key cut_rule on abc -> ab",
    );

    // End-to-end KikkoScript `grammar do ... end` parity check across ALL 5 Panel B R10-H3/R10-H4 cases.
    let r10_grammar_script = r#"
g-h3-1 = grammar do
    regex top { "xa" | "x"+ % [ "a" | "a" :: "z" ] "b" }
end
g-h3-2 = grammar do
    token top { "xa" | "x"+ % [ "a" | "a" :: "z" ] "b" }
end
g-h3-3 = grammar do
    regex sub { "a"? [ "b" | "" ::: "z" ] "c" }
    regex top { "xab" | "x"+: % <sub> "d" }
end
g-h4-1 = grammar do
    regex sub { "a"? [ "abc" | "b" ["x"*?] "d" | "b" ::: "z" ] }
    regex top { [ <sub> | "a" ] | "ab" }
end
g-h4-2 = grammar do
    regex sub { "a"? [ "abc" | "b" ["x"*?] "d" | "" ::: "z" ] }
    regex top { [ <sub> | "a" ] | "ab" }
end
parse-text = g -> s -> match grammar-parse-result g "top" s do
    | Ok (Parse-Node { text, .. }) -> text
    | Err _ -> "err"
end
[
    parse-text g-h3-1 "xaxb",
    parse-text g-h3-2 "xaxb",
    parse-text g-h3-3 "xabcxd",
    parse-text g-h4-1 "abc",
    parse-text g-h4-2 "abc",
]
"#;
    let bc_r10 = Host::sandbox(400_000)
        .compile_bytecode(Source::new(r10_grammar_script, Path::new("r10_ltm.kk")))
        .expect("R10 grammar script must compile");
    let res_r10 = Host::sandbox(400_000)
        .run_bytecode(bc_r10)
        .expect("R10 grammar script must run");
    assert_eq!(
        res_r10,
        Data::list(vec![
            Data::string("xaxb"),
            Data::string("xaxb"),
            Data::string("xabcxd"),
            Data::string("ab"),
            Data::string("ab"),
        ])
    );
}

#[test]
fn wave9b_r11_c1_c2_c3_c4_h1_h2_typechecker_and_interface_regressions() {
    use std::time::Instant;
    let host = Host::sandbox(500_000);

    // --- R11-C1: Seal ALL module-local opaque `qualified_name`s even when bare names are shadowed ---
    // 1. Opaque type alias shadowed by a later same-module `type` declaration.
    let c1_alias_shadow_bad = r#"
m = mod do
    @pub { mk, S }
    opaque type S = Int
    mk = x -> x :: S
    type S = String
end
(m.mk 42) + 1
"#;
    let c1_err1 = typecheck_with_prelude(Source::source(c1_alias_shadow_bad))
        .expect_err("R11-C1 shadowed opaque type alias S must remain sealed outside module");
    assert!(
        c1_err1.to_string().contains("mismatch")
            || c1_err1.to_string().contains("numeric")
            || c1_err1.to_string().contains("unify")
            || c1_err1.to_string().contains("sealed"),
        "R11-C1 shadowed opaque alias expected type error, got: {}",
        c1_err1
    );

    // 2. Opaque record shadowed by a later same-module `type` declaration.
    let c1_rec_shadow_bad = r#"
m = mod do
    @pub { mk, Secret }
    opaque record Secret = { x :: Int }
    mk = () -> Secret { x = 42 }
    type Secret = String
end
(m.mk ()).x
"#;
    let c1_err2 = typecheck_with_prelude(Source::source(c1_rec_shadow_bad))
        .expect_err("R11-C1 shadowed opaque record Secret must remain sealed outside module");
    assert!(
        c1_err2.to_string().contains("sealed")
            || c1_err2.to_string().contains("opaque")
            || c1_err2.to_string().contains("field"),
        "R11-C1 shadowed opaque record expected sealed error, got: {}",
        c1_err2
    );

    // 3. Opaque record shadowed by a later `use other.{ Secret }` import.
    let c1_rec_use_shadow_bad = r#"
other = mod do
    @pub { Secret }
    record Secret = { pin :: Int }
end
m = mod do
    @pub { mk }
    opaque record Secret = { pin :: Int }
    mk = x -> Secret { pin = x }
    use other.{ Secret }
end
(m.mk 42).pin
"#;
    let c1_err3 = typecheck_with_prelude(Source::source(c1_rec_use_shadow_bad))
        .expect_err("R11-C1 use-shadowed opaque record Secret must remain sealed outside module");
    assert!(
        c1_err3.to_string().contains("sealed")
            || c1_err3.to_string().contains("opaque")
            || c1_err3.to_string().contains("field"),
        "R11-C1 use-shadowed opaque record expected sealed error, got: {}",
        c1_err3
    );

    // 4. Opaque contract shadowed by a later `use other.{ Pos }` import.
    let c1_contract_use_shadow_bad = r#"
other = mod do
    @pub { Pos }
    type Pos = Int
end
m = mod do
    @pub { use-pos }
    opaque type Pos = Int where x -> x > 0
    use-pos = (p :: Pos) -> p
    use other.{ Pos }
end
m.use-pos (-5)
"#;
    let c1_err4 = typecheck_with_prelude(Source::source(c1_contract_use_shadow_bad))
        .expect_err("R11-C1 use-shadowed opaque contract Pos must remain sealed outside module");
    assert!(
        c1_err4.to_string().contains("mismatch")
            || c1_err4.to_string().contains("unify")
            || c1_err4.to_string().contains("sealed")
            || c1_err4.to_string().contains("Pos"),
        "R11-C1 use-shadowed opaque contract expected type error, got: {}",
        c1_err4
    );

    // 5. `narrow.rs` R10-H2 refinement: unsealed opaque alias and contract expand inside their own defining module.
    let c1_unsealed_narrow_bad = r#"
m = mod do
    opaque type PairBox a = (a, Bool)
    type Wrap a = | Mk (PairBox a)
    check-nonexh = () -> do
        mut p = (true, false)
        match Mk (p, true) do
            | Mk ((true, true), _) -> 1
        end
    end
end
1
"#;
    let c1_narrow_err = typecheck_with_prelude(Source::source(c1_unsealed_narrow_bad))
        .expect_err("R11-C1 unsealed opaque alias inside defining module must detect non-exhaustiveness");
    assert!(
        c1_narrow_err.to_string().contains("Non-exhaustive")
            || c1_narrow_err.to_string().contains("exhaustive"),
        "R11-C1 unsealed opaque alias expected non-exhaustive error, got: {}",
        c1_narrow_err
    );
    let c1_unsealed_narrow_ok = r#"
m = mod do
    @pub { run }
    opaque type PairBox a = (a, Bool) where _ -> true
    type Wrap a = | Mk (PairBox a)
    run = () -> do
        mut p = (true, false)
        match Mk (p, true) do
            | Mk ((true, true), _) -> 1
            | Mk ((true, false), _) -> 2
            | Mk ((false, _), _) -> 3
        end
    end
end
m.run ()
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(c1_unsealed_narrow_ok)
            .expect("R11-C1 unsealed opaque contract exhaustive match inside module must succeed"),
        Data::Integer(2)
    );

    // --- R11-C2: Memoized and step-metered `push_shallow_union_members` ---
    // 1. Panel B `mk :: a -> b -> (a | b | Int)` 25-deep binary `Ty::Union` `TyVarState::Link` DAG.
    let mut c2_mk_src = String::from(
        "mk :: a -> b -> (a | b | Int)\n\
mk = _ -> _ -> 1\n\
mut a0 = (1 :: Int | String)\n",
    );
    for i in 0..25 {
        c2_mk_src.push_str(&format!("mut a{} = mk a{} a{}\n", i + 1, i, i));
    }
    c2_mk_src.push_str("match a25 do\n    | n if is-int n -> n\n    | s -> str-len s\nend\n");
    let t_c2_mk = Instant::now();
    let c2_mk_res = Host::sandbox(400_000).eval_str(&c2_mk_src);
    assert!(
        t_c2_mk.elapsed().as_secs() < 5,
        "R11-C2 Panel B mk a0..a25 union DAG took too long: {:?}",
        t_c2_mk.elapsed()
    );
    assert_eq!(
        c2_mk_res.expect("R11-C2 Panel B mk a0..a25 union DAG must evaluate cleanly"),
        Data::Integer(1)
    );

    // 2. Panel A `Inv` `o0..o25` / `p0..p25` 25-deep binary invariant-linked `TyVarState::Link`
    //    union DAG (`2^25` paths) with a single `Bool` leaf at depth 25, plus flat `mk-s` / `mk-b`
    //    `u0..u25` / `v0..v25` 25-deep binary union DAG.
    let mut c2_inv_prefix = String::from(
        "type Inv a = | Inv (a -> Int)\n\
mk-inv :: a -> Inv a\n\
mk-inv = _ -> Inv (_ -> 0)\n\
step-s :: Inv a -> Inv b -> Inv (a | b | String)\n\
step-s = _ -> _ -> Inv (_ -> 0)\n\
step-i :: Inv a -> Inv b -> Inv (a | b | Int)\n\
step-i = _ -> _ -> Inv (_ -> 0)\n\
with-inv :: Inv a -> (a -> Int) -> Int\n\
with-inv = _ -> _ -> 1\n\
mut o0 = mk-inv 1\n\
mut p0 = mk-inv true\n",
    );
    for i in 0..25 {
        c2_inv_prefix.push_str(&format!(
            "mut o{} = step-s o{} p{}\nmut p{} = step-i o{} p{}\n",
            i + 1,
            i,
            i,
            i + 1,
            i,
            i
        ));
    }
    let mut c2_inv_src = c2_inv_prefix.clone();
    c2_inv_src.push_str(
        "with-inv o25 (x -> match x do\n\
    | n if is-int n -> n\n\
    | s if is-string s -> str-len s\n\
    | _ -> 0\n\
end)\n",
    );
    let t_c2_inv = Instant::now();
    let c2_inv_res = Host::sandbox(400_000).eval_str(&c2_inv_src);
    assert!(
        t_c2_inv.elapsed().as_secs() < 5,
        "R11-C2 Panel A Inv o0..o25 union DAG took too long: {:?}",
        t_c2_inv.elapsed()
    );
    assert_eq!(
        c2_inv_res.expect("R11-C2 Panel A Inv o0..o25 union DAG must evaluate cleanly to 1"),
        Data::Integer(1)
    );
    // Negative control: omitting the `Bool` arm must still discover the depth-25 `Bool` leaf.
    let mut c2_inv_missing_bool = c2_inv_prefix;
    c2_inv_missing_bool.push_str(
        "with-inv o25 (x -> match x do\n\
    | n if is-int n -> n\n\
    | s if is-string s -> str-len s\n\
end)\n",
    );
    let t_c2_inv_neg = Instant::now();
    let c2_inv_neg_err = Host::sandbox(400_000)
        .eval_str(&c2_inv_missing_bool)
        .expect_err("R11-C2 Inv o0..o25 missing Bool arm must report non-exhaustive union")
        .to_string();
    assert!(
        t_c2_inv_neg.elapsed().as_secs() < 5,
        "R11-C2 Inv o0..o25 negative control took too long: {:?}",
        t_c2_inv_neg.elapsed()
    );
    assert!(
        c2_inv_neg_err.contains("unhandled type(s): Bool"),
        "R11-C2 Inv o0..o25 must discover depth-25 Bool leaf, got: {}",
        c2_inv_neg_err
    );

    let mut c2_pair_src = String::from(
        "mk-s :: a -> b -> (a | b | String)\n\
mk-s = _ -> _ -> \"x\"\n\
mk-b :: a -> b -> (a | b | Bool)\n\
mk-b = _ -> _ -> true\n\
mut u0 = 1\n\
mut v0 = true\n",
    );
    for i in 0..25 {
        c2_pair_src.push_str(&format!(
            "mut u{} = mk-s u{} v{}\nmut v{} = mk-b u{} v{}\n",
            i + 1,
            i,
            i,
            i + 1,
            i,
            i
        ));
    }
    c2_pair_src.push_str(
        "match u25 do\n\
    | n if is-int n -> n\n\
    | s if is-string s -> str-len s\n\
    | _ -> 0\n\
end\n",
    );
    let t_c2_pair = Instant::now();
    let c2_pair_res = Host::sandbox(400_000).eval_str(&c2_pair_src);
    assert!(
        t_c2_pair.elapsed().as_secs() < 5,
        "R11-C2 u0..u25/v0..v25 undeduplicated union DAG took too long: {:?}",
        t_c2_pair.elapsed()
    );
    assert_eq!(
        c2_pair_res.expect("R11-C2 u0..u25/v0..v25 undeduplicated union DAG must evaluate cleanly"),
        Data::Integer(1)
    );

    // --- R11-C3: Restore overwritten pre-existing `canonical_type_defs` on module exit ---
    // 1. Panel B C1 live counterexample (plain).
    let c3_plain = r#"
m0 = mod do
    @pub { Pos }
    type Pos = Int where x -> x > 0
end
use m0.{ Pos }
m1 = mod do
    local-alias = m0
    use local-alias.{ Pos }
    x :: Pos
    x = 5
    x
end
do
    type Sub-Pos = Pos where x -> x < 10
    y :: Sub-Pos
    y = 5
    y
end
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(c3_plain)
            .expect("R11-C3 Panel B C1 plain contract chain must evaluate cleanly to 5"),
        Data::Integer(5)
    );
    // Negative control: `Sub-Pos` still enforces BOTH `Pos` (> 0) and `< 10` at runtime.
    let c3_contract_fail = r#"
m0 = mod do
    @pub { Pos }
    type Pos = Int where x -> x > 0
end
use m0.{ Pos }
m1 = mod do
    local-alias = m0
    use local-alias.{ Pos }
    x :: Pos
    x = 5
    x
end
do
    type Sub-Pos = Pos where x -> x < 10
    y :: Sub-Pos
    y = -5
    y
end
"#;
    assert!(
        Host::sandbox(200_000).eval_str(c3_contract_fail).is_err(),
        "R11-C3 Sub-Pos must still enforce m0.Pos (> 0) contract at runtime"
    );

    // 2. Panel B C1 inside a speculative `String | Int` union trial rollback.
    let c3_speculative = r#"
m0 = mod do
    @pub { Pos }
    type Pos = Int where x -> x > 0
end
use m0.{ Pos }
u :: String | Int
u = do
    m1 = mod do
        local-alias = m0
        use local-alias.{ Pos }
        x :: Pos
        x = 5
        x
    end
    _ = m1
    1
end
do
    type Sub-Pos = Pos where x -> x < 10
    y :: Sub-Pos
    y = 5
    match u do
        | n if is-int n -> y + n - 1
        | _ -> 0
    end
end
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(c3_speculative)
            .expect("R11-C3 Panel B C1 inside speculative union rollback must evaluate cleanly to 5"),
        Data::Integer(5)
    );

    // 3. `self.instantiate` error path inside `infer_module_detailed` restores all tables cleanly.
    let mut c3_inst_err_src = String::from(
        "m0 = mod do\n    @pub { Pos }\n    type Pos = Int where x -> x > 0\nend\n\
use m0.{ Pos }\n\
u :: Int | String\n\
u = do\n\
    m-big = mod do\n\
        local-alias = m0\n\
        use local-alias.{ Pos }\n\
        dup = x -> (x, x)\n\
        f = a -> do\n\
            v0 = dup a\n",
    );
    for i in 0..17 {
        c3_inst_err_src.push_str(&format!("            v{} = dup v{}\n", i + 1, i));
    }
    c3_inst_err_src.push_str(
        "            v17\n\
        end\n\
    end\n\
    _ = m-big\n\
    1\n\
end\n\
do\n\
    type Sub-Pos = Pos where x -> x < 10\n\
    y :: Sub-Pos\n\
    y = 5\n\
    y\n\
end\n",
    );
    let c3_inst_res = typecheck_with_prelude(Source::source(&c3_inst_err_src));
    assert!(
        c3_inst_res.is_err(),
        "R11-C3 oversized polymorphic module instantiation must hit complexity limit cleanly"
    );

    // --- R11-H2: Zero whole-table cloning in `infer_module_detailed` ---
    // Panel A H4: 1,000-ctor `type Big` + 15-arm intersection + 50 empty `mod do end` blocks.
    let mut h2_src = String::from("type Big =\n");
    for i in 0..1000 {
        h2_src.push_str(&format!("    | BigC{}\n", i));
    }
    h2_src.push_str("f :: ");
    for i in 0..15 {
        if i > 0 {
            h2_src.push_str(" & ");
        }
        h2_src.push_str(&format!("({} -> Int)", i));
    }
    h2_src.push_str("\nf = x -> do\n");
    for _ in 0..50 {
        h2_src.push_str("    _ = mod do end\n");
    }
    h2_src.push_str("    match x do\n");
    for i in 0..15 {
        h2_src.push_str(&format!("        | {} -> 1\n", i));
    }
    h2_src.push_str("    end\nend\nf 0\n");
    let t_h2 = Instant::now();
    let h2_res = Host::sandbox(400_000).eval_str(&h2_src);
    assert!(
        t_h2.elapsed().as_secs() < 5,
        "R11-H2 1,000-ctor ADT + 15-arm intersection + 50 empty mods took too long: {:?}",
        t_h2.elapsed()
    );
    assert_eq!(
        h2_res.expect("R11-H2 1,000-ctor ADT + 15-arm intersection + 50 empty mods must succeed"),
        Data::Integer(1)
    );

    // --- R11-C4: Forward-referenced type variance shadowing soundness ---
    // 1. Panel B C3 live runtime-crash counterexample: earlier `mod` shadows covariant `B`.
    let c4_shadow_bad = r#"
m = mod do
    @pub { bad }
    type B b = | Cov b
    bad :: A Int -> A (Int | String)
    bad = x -> x
end
type A a = | Mk-A (B a)
type B b = | Mk-B (b -> Int)
a-int :: A Int
a-int = Mk-A (Mk-B (n -> n + 1))
a-wide = m.bad a-int
match a-wide do
    | Mk-A (Mk-B f) -> f "boom"
end
"#;
    let c4_err1 = typecheck_with_prelude(Source::source(c4_shadow_bad))
        .expect_err("R11-C4 Panel B C3 forward-ref variance shadowing must be rejected statically");
    assert!(
        c4_err1.to_string().contains("mismatch") || c4_err1.to_string().contains("unify"),
        "R11-C4 Panel B C3 expected type mismatch, got: {}",
        c4_err1
    );

    // 2. Imported `use other.{ B }` + nested `do` block + inner `mod` shadowing `type B`.
    let c4_use_shadow_bad = r#"
other = mod do
    @pub { B }
    type B b = | Mk-B (b -> Int)
end
use other.{ B }
do
    m = mod do
        @pub { bad }
        type B b = | Cov b
        bad :: A Int -> A (Int | String)
        bad = x -> x
    end
    type A a = | Mk-A (B a)
    m.bad
end
"#;
    let c4_err2 = typecheck_with_prelude(Source::source(c4_use_shadow_bad))
        .expect_err("R11-C4 imported B shadowed by inner mod B must be rejected statically");
    assert!(
        c4_err2.to_string().contains("mismatch") || c4_err2.to_string().contains("unify"),
        "R11-C4 imported-B shadow expected type mismatch, got: {}",
        c4_err2
    );

    // 2b. Mutually recursive forward-ref invariant/contravariant ADTs shadowed by covariant `mod` decls.
    let c4_mutual_contra_bad = r#"
m = mod do
    @pub { bad }
    type B b = | Cov b
    bad :: A Int -> A (Int | String)
    bad = x -> x
end
type A a = | Leaf-A a | Wrap-A (B a)
type B b = | Stop-B | Contra-B (A b -> Int)
m.bad
"#;
    let c4_err2b = typecheck_with_prelude(Source::source(c4_mutual_contra_bad))
        .expect_err("R11-C4 mutual contravariant forward-ref shadowed by mod must be rejected");
    assert!(
        c4_err2b.to_string().contains("mismatch") || c4_err2b.to_string().contains("unify"),
        "R11-C4 mutual contravariant shadow expected type mismatch, got: {}",
        c4_err2b
    );

    // 3. Positive control: mutually recursive covariant ADTs still widen covariantly.
    let c4_mutual_cov_ok = r#"
type Even a = | Even-Nil | Even-Cons (a, Odd a)
type Odd a = | Odd-Cons (a, Even a)
e :: Even Int
e = Even-Cons (1, Odd-Cons (2, Even-Nil))
w :: Even (Int | String)
w = e
match w do
    | Even-Nil -> 0
    | Even-Cons (x, _) -> if is-int x then x else 0
end
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(c4_mutual_cov_ok)
            .expect("R11-C4 mutually recursive covariant ADTs must remain covariant"),
        Data::Integer(1)
    );

    // --- R11-H1: Export budget and free-var re-resolution closure in `interface_bridge.rs` & `hoist.rs` ---
    // 1. Panel A H3: 13-level re-export DAG sharing a constrained free `mut` variable tuple `(s0..s4)`.
    let mut h1_mut_src = String::from("@pub { m13 }\nm0 = mod do\n    @pub { bag }\n");
    for s in 0..5 {
        h1_mut_src.push_str(&format!("    mut s{} = x -> x.f0\n", s));
    }
    h1_mut_src.push_str("    mut bag = (s0, s1, s2, s3, s4)\nend\n");
    for k in 0..13 {
        h1_mut_src.push_str(&format!(
            "m{} = mod do\n    @pub {{ a, b }}\n    a = m{}\n    b = m{}\nend\n",
            k + 1,
            k,
            k
        ));
    }
    let h1_mut_mod = Module::from_parts(
        Source::named("use mutdag.{ m13 }\n1\n", "main.kk"),
        vec![
            Module::from_parts(Source::named(&h1_mut_src, "mutdag.kk"), Vec::new())
                .with_name("mutdag"),
        ],
    );
    let mut h1_mut_cache = ModuleCache::new();
    let t_h1_mut = Instant::now();
    let h1_mut_err = host
        .compile_module_bytecode_with_cache(&h1_mut_mod, &mut h1_mut_cache)
        .expect_err("R11-H1 Panel A H3 m0..m13 mut bag DAG must hit export complexity limit");
    assert!(
        h1_mut_err.to_string().contains("complexity limit"),
        "R11-H1 mut bag DAG expected complexity limit error, got: {}",
        h1_mut_err
    );
    assert!(
        t_h1_mut.elapsed().as_secs() < 5,
        "R11-H1 mut bag DAG took too long: {:?}",
        t_h1_mut.elapsed()
    );

    // 2. Shared resolution budget across many constrained record-type variables in a single scheme.
    let mut h1_many_rc_src = String::from("@pub { f }\n");
    h1_many_rc_src.push_str("x0 = (1, 2)\n");
    for i in 0..11 {
        h1_many_rc_src.push_str(&format!("x{} = (x{}, x{})\n", i + 1, i, i));
    }
    h1_many_rc_src.push_str("f = (");
    for i in 0..60 {
        if i > 0 {
            h1_many_rc_src.push_str(", ");
        }
        h1_many_rc_src.push_str(&format!("r{}", i));
    }
    h1_many_rc_src.push_str(") -> do\n");
    for i in 0..60 {
        h1_many_rc_src.push_str(&format!("    _ = [r{}.a, x11]\n", i));
    }
    h1_many_rc_src.push_str("    1\nend\n");
    let h1_rc_mod = Module::from_parts(
        Source::named("use rcbig.{ f }\n1\n", "main.kk"),
        vec![
            Module::from_parts(Source::named(&h1_many_rc_src, "rcbig.kk"), Vec::new())
                .with_name("rcbig"),
        ],
    );
    let mut h1_rc_cache = ModuleCache::new();
    let t_h1_rc = Instant::now();
    let h1_rc_err = host
        .compile_module_bytecode_with_cache(&h1_rc_mod, &mut h1_rc_cache)
        .expect_err("R11-H1 60 constrained vars with large tuple fields must hit shared export budget");
    assert!(
        h1_rc_err.to_string().contains("complexity limit"),
        "R11-H1 shared export budget expected complexity limit error, got: {}",
        h1_rc_err
    );
    assert!(
        t_h1_rc.elapsed().as_secs() < 5,
        "R11-H1 shared export budget took too long: {:?}",
        t_h1_rc.elapsed()
    );

    // 3. Long exported identifier string-weight accounting in `hoist.rs::to_portable_bounded`.
    let long_name = format!("long_{}", "a".repeat(2048));
    let mut h1_str_src = format!(
        "@pub {{ m7 }}\nm0 = mod do\n    @pub {{ {} }}\n    {} = 1\nend\n",
        long_name, long_name
    );
    for k in 0..7 {
        h1_str_src.push_str(&format!(
            "m{} = mod do\n    @pub {{ a, b, c, d }}\n    a = m{}\n    b = m{}\n    c = m{}\n    d = m{}\nend\n",
            k + 1, k, k, k, k
        ));
    }
    let h1_str_mod = Module::from_parts(
        Source::named("use strdag.{ m7 }\n1\n", "main.kk"),
        vec![
            Module::from_parts(Source::named(&h1_str_src, "strdag.kk"), Vec::new())
                .with_name("strdag"),
        ],
    );
    let mut h1_str_cache = ModuleCache::new();
    let t_h1_str = Instant::now();
    let h1_str_err = host
        .compile_module_bytecode_with_cache(&h1_str_mod, &mut h1_str_cache)
        .expect_err("R11-H1 long-name re-export DAG must hit complexity limit rapidly");
    assert!(
        h1_str_err.to_string().contains("complexity limit"),
        "R11-H1 long-name DAG expected complexity limit error, got: {}",
        h1_str_err
    );
    assert!(
        t_h1_str.elapsed().as_secs() < 5,
        "R11-H1 long-name DAG took too long: {:?}",
        t_h1_str.elapsed()
    );
}

#[test]
fn wave9b_r11_h3_h4_h5_ltm_cut_conj_and_quant_regressions() {
    use kikkoscript_common::regex::{
        parse_grammar_spans, CompiledGrammar, GrammarOptions, RegexFlags, RegexProgram,
    };
    use std::collections::BTreeMap;
    use std::path::Path;
    use std::sync::Arc;

    let check_grammar_parity = |rules: &[(&str, &str, bool)],
                                start: &str,
                                input: &str,
                                expected_len: usize,
                                label: &str| {
        let mut g: BTreeMap<String, Arc<RegexProgram>> = BTreeMap::new();
        for &(name, pat, ratchet) in rules {
            let flags = RegexFlags {
                ratchet,
                ..RegexFlags::default()
            };
            let prog = RegexProgram::compile(pat, flags)
                .unwrap_or_else(|e| panic!("{} compile `{}` failed: {:?}", label, name, e));
            g.insert(name.to_string(), Arc::new(prog));
        }
        let mut b_unc = 200_000usize;
        let (res_unc, _) =
            parse_grammar_spans(&g, start, input, GrammarOptions::default(), &mut b_unc, false);
        let span_unc = res_unc
            .unwrap_or_else(|e| panic!("{} uncompiled failed: {:?}", label, e));
        assert_eq!(
            span_unc.end - span_unc.start,
            expected_len,
            "{} uncompiled matched `{}` instead of len {}",
            label,
            &input[span_unc.start..span_unc.end],
            expected_len
        );
        let cg = CompiledGrammar::compile(g)
            .unwrap_or_else(|e| panic!("{} CompiledGrammar failed: {:?}", label, e));
        let mut b_cmp = 200_000usize;
        let res_cmp = cg.parse_spans(start, input, GrammarOptions::default(), &mut b_cmp);
        let span_cmp = res_cmp
            .unwrap_or_else(|e| panic!("{} compiled failed: {:?}", label, e));
        assert_eq!(
            span_cmp.end - span_cmp.start,
            expected_len,
            "{} compiled matched `{}` instead of len {}",
            label,
            &input[span_cmp.start..span_cmp.end],
            expected_len
        );
    };

    // --- R11-H3: `cut_alt` blocks lower-ranked `cut_rule` siblings in `AltLongest` ---
    // 1. Panel B H3 #1 (`probe_declarative_prefix` `AltLongest`).
    check_grammar_parity(
        &[
            ("sub", r#""a"? [ "abc" | "b" :: "z" | "" ::: "w" ]"#, false),
            ("top", r#""ab" | <sub>"#, false),
        ],
        "top",
        "abc",
        3,
        "R11-H3 #1 cut_alt blocks lower-ranked cut_rule in AltLongest on abc -> abc",
    );
    // 2. Panel B H3 #2 (`probe_declarative_endpoints` `AltLongest` via `ConjLongest`).
    check_grammar_parity(
        &[
            (
                "sub",
                r#""a"? [ "abc" | "b" ["x"*?] "d" | "b" :: "z" | "" ::: "w" ]"#,
                false,
            ),
            ("top", r#"[ <sub> & <sub> | "ab" ]"#, false),
        ],
        "top",
        "abc",
        3,
        "R11-H3 #2 cut_alt stops endpoint emission before lower-ranked cut_rule on abc -> abc",
    );
    // 3. Negative control: `cut_rule` ranked ahead of `cut_alt` still cuts `"a"?`.
    check_grammar_parity(
        &[
            (
                "sub",
                r#""a"? [ "abc" | "b" ["x"*?] "d" | "b" ::: "w" | "" :: "z" ]"#,
                false,
            ),
            ("top", r#"[ <sub> | "a" ] | "ab""#, false),
        ],
        "top",
        "abc",
        2,
        "R11-H3 control cut_rule ahead of cut_alt still cuts on abc -> ab",
    );

    // --- R11-H4: `ConjLongest` priority ordering in `probe_declarative_endpoints` ---
    // 1. Panel B H4 #1 (`[ [ "ab" | "a" ::: "z" ] & "ab" ] "c"`).
    check_grammar_parity(
        &[
            ("sub", r#"[ [ "ab" | "a" ::: "z" ] & "ab" ] "c""#, false),
            ("top", r#""xab" | "x"+: % <sub> "d""#, false),
        ],
        "top",
        "xabcxd",
        6,
        "R11-H4 #1 ConjLongest lower-priority fallback cut must not block common ab+c on xabcxd",
    );
    // 2. Panel B H4 #2 (`[ "ab" | "a" ["x"*?] "d" ] & [ "ab" | "a" ]`).
    check_grammar_parity(
        &[
            ("sub", r#"[ "ab" | "a" ["x"*?] "d" ] & [ "ab" | "a" ]"#, false),
            ("top", r#""xab" | "x"+: % <sub> "d""#, false),
        ],
        "top",
        "xabxd",
        5,
        "R11-H4 #2 ConjLongest lower-priority procedural branch must not poison common ab on xabxd",
    );
    // 3. `:ratchet` `ConjLongest` control: non-terminated Branch 0 beats equal-key cut Branch 1.
    check_grammar_parity(
        &[
            ("sub", r#"[ "a" | "a" :: "z" ] & "a""#, true),
            ("top", r#""xa" | "x"+ % <sub> "b""#, true),
        ],
        "top",
        "xaxb",
        4,
        "R11-H4 control ratchet ConjLongest keeps higher-priority non-terminated winner on xaxb",
    );

    // --- R11-H5: Ambiguous quantifier `body`/`sep` fallback cuts preserve greedy priority ---
    // 1. Panel B H5 #1 (`[ "ab" | "a" ::: "z" ]? "c"`).
    check_grammar_parity(
        &[("top", r#""ab" | [ "ab" | "a" ::: "z" ]? "c""#, false)],
        "top",
        "abc",
        3,
        "R11-H5 #1 optional quant body fallback cut must not block ab+c on abc",
    );
    // 2. Panel B H5 #2 (`[ "ab" | "a" ::: "z" ]+ "c"`).
    check_grammar_parity(
        &[("top", r#""abab" | [ "ab" | "a" ::: "z" ]+ "c""#, false)],
        "top",
        "ababc",
        5,
        "R11-H5 #2 plus quant body fallback cut must not block abab+c on ababc",
    );
    // 3. Panel B H5 #3 (`"x"+ % [ "ab" | "a" ::: "z" ] "c"`).
    check_grammar_parity(
        &[("top", r#""xabx" | "x"+ % [ "ab" | "a" ::: "z" ] "c""#, false)],
        "top",
        "xabxc",
        5,
        "R11-H5 #3 sep fallback cut must not block xabx+c on xabxc",
    );
    // 4. Panel B H5 #4 (`probe_declarative_endpoints` `QuantMode::Greedy`).
    check_grammar_parity(
        &[
            ("sub", r#"[ "ab" | "a" ::: "z" ]+ "c""#, false),
            ("top", r#""xabab" | "x"+: % <sub> "d""#, false),
        ],
        "top",
        "xababcxd",
        8,
        "R11-H5 #4 QuantMode::Greedy endpoints must not poison abab with lower-priority cut on xababcxd",
    );
    // 5. Negative control: when iter 2 genuinely hits `"a" ::: "z"` (top-priority at pos 2), it still cuts
    //    backtracking to iter 1 (`"ab"` + `"ac"` = len 4), so literal `"aba"` (len 3) wins over `<sub>`.
    check_grammar_parity(
        &[
            ("sub", r#"[ "ab" | "a" ::: "z" ]+ "ac""#, false),
            ("top", r#"[ <sub> | "a" ] | "aba""#, false),
        ],
        "top",
        "abac",
        3,
        "R11-H5 control genuine iter-2 cut at pos 2 still aborts backtracking on abac -> aba",
    );

    // End-to-end KikkoScript `grammar do ... end` parity check across ALL 8 Panel B R11-H3/H4/H5 cases.
    let r11_grammar_script = r#"
g-h3-1 = grammar do
    regex sub { "a"? [ "abc" | "b" :: "z" | "" ::: "w" ] }
    regex top { "ab" | <sub> }
end
g-h3-2 = grammar do
    regex sub { "a"? [ "abc" | "b" ["x"*?] "d" | "b" :: "z" | "" ::: "w" ] }
    regex top { [ <sub> & <sub> | "ab" ] }
end
g-h4-1 = grammar do
    regex sub { [ [ "ab" | "a" ::: "z" ] & "ab" ] "c" }
    regex top { "xab" | "x"+: % <sub> "d" }
end
g-h4-2 = grammar do
    regex sub { [ "ab" | "a" ["x"*?] "d" ] & [ "ab" | "a" ] }
    regex top { "xab" | "x"+: % <sub> "d" }
end
g-h5-1 = grammar do
    regex top { "ab" | [ "ab" | "a" ::: "z" ]? "c" }
end
g-h5-2 = grammar do
    regex top { "abab" | [ "ab" | "a" ::: "z" ]+ "c" }
end
g-h5-3 = grammar do
    regex top { "xabx" | "x"+ % [ "ab" | "a" ::: "z" ] "c" }
end
g-h5-4 = grammar do
    regex sub { [ "ab" | "a" ::: "z" ]+ "c" }
    regex top { "xabab" | "x"+: % <sub> "d" }
end
parse-text = g -> s -> match grammar-parse-result g "top" s do
    | Ok (Parse-Node { text, .. }) -> text
    | Err _ -> "err"
end
[
    parse-text g-h3-1 "abc",
    parse-text g-h3-2 "abc",
    parse-text g-h4-1 "xabcxd",
    parse-text g-h4-2 "xabxd",
    parse-text g-h5-1 "abc",
    parse-text g-h5-2 "ababc",
    parse-text g-h5-3 "xabxc",
    parse-text g-h5-4 "xababcxd",
]
"#;
    let bc_r11 = Host::sandbox(500_000)
        .compile_bytecode(Source::new(r11_grammar_script, Path::new("r11_ltm.kk")))
        .expect("R11 grammar script must compile");
    let res_r11 = Host::sandbox(500_000)
        .run_bytecode(bc_r11)
        .expect("R11 grammar script must run");
    assert_eq!(
        res_r11,
        Data::list(vec![
            Data::string("abc"),
            Data::string("abc"),
            Data::string("xabcxd"),
            Data::string("xabxd"),
            Data::string("abc"),
            Data::string("ababc"),
            Data::string("xabxc"),
            Data::string("xababcxd"),
        ])
    );
}

#[test]
fn wave9b_r12_c1_c2_c3_h1_m1_l1_typechecker_contract_stack_and_export_regressions() {
    use std::time::Instant;
    let host = Host::sandbox(500_000);

    // --- R12-C1: Immutability of `canonical_type_defs[qname]` across Pass 1b and Pass 2 + statement-index `block_type_qnames` ---
    // 1. Same-block duplicate `type B` must not mutate `type A`'s canonical payload in place.
    let c1_dup_b = r#"
type B = Int
type A = | MkA B
f = () -> MkA 1
type B = String
type A = | MkA B
match f () do
    | MkA s -> str-len s
end
"#;
    let c1_err1 = typecheck_with_prelude(Source::source(c1_dup_b))
        .expect_err("R12-C1 #1: duplicate type B must not forge an Int -> String cast");
    assert!(
        c1_err1.to_string().contains("mismatch")
            || c1_err1.to_string().contains("unify")
            || c1_err1.to_string().contains("Cannot"),
        "R12-C1 #1 expected type error, got: {}",
        c1_err1
    );

    // 2. 8-line `Int -> String` cast via intervening `use m.{ B }` between Pass 1b and Pass 2.
    let c1_use_cast = r#"
m = mod do
    @pub { B }
    type B = String
end
type B = Int
f = () -> MkA 1
use m.{ B }
type A = | MkA B
match f () do
    | MkA s -> str-len s
end
"#;
    let c1_err2 = typecheck_with_prelude(Source::source(c1_use_cast))
        .expect_err("R12-C1 #2: intervening `use m.{ B }` must not mutate Pass-1b `type A`");
    assert!(
        c1_err2.to_string().contains("mismatch")
            || c1_err2.to_string().contains("unify")
            || c1_err2.to_string().contains("Cannot"),
        "R12-C1 #2 expected type error, got: {}",
        c1_err2
    );

    // 3. Forward reference + duplicate `type B` with explicit `cast :: A -> String`.
    let c1_fwd_dup = r#"
type B = Int
f :: Int -> A
f = n -> MkA n
type B = String
type A = | MkA B
cast :: A -> String
cast = a -> match a do | MkA s -> s end
str-len (cast (f 1))
"#;
    let c1_err3 = typecheck_with_prelude(Source::source(c1_fwd_dup))
        .expect_err("R12-C1 #3: forward ref + duplicate type B must be rejected statically");
    assert!(
        c1_err3.to_string().contains("mismatch")
            || c1_err3.to_string().contains("unify")
            || c1_err3.to_string().contains("Cannot"),
        "R12-C1 #3 expected type error, got: {}",
        c1_err3
    );

    // 4. Variance flip via intervening `use m.{ B }` (covariant `B` replaced by contravariant `m.B`).
    let c1_var_flip = r#"
m = mod do
    @pub { B }
    type B b = | MkB (b -> Int)
end
type B b = | Cov b
bad :: A Int -> A (Int | String)
bad = x -> x
use m.{ B }
type A a = | MkA (B a)
a-int :: A Int
a-int = MkA (MkB (n -> n + 1))
a-wide = bad a-int
match a-wide do
    | MkA (MkB g) -> g "boom"
end
"#;
    let c1_err4 = typecheck_with_prelude(Source::source(c1_var_flip))
        .expect_err("R12-C1 #4: variance flip via intervening `use m.{ B }` must be rejected");
    assert!(
        c1_err4.to_string().contains("mismatch")
            || c1_err4.to_string().contains("unify")
            || c1_err4.to_string().contains("Cannot"),
        "R12-C1 #4 expected type error, got: {}",
        c1_err4
    );

    // 5. Macro-generated duplicate-span `TypeDecl`s must receive distinct statement-index qnames.
    let c1_macro_span = r#"
macro emit-two = [_] -> quote (do
    type T = | MkT Int
    f = () -> MkT 1
    type T = | MkT String
    match f () do
        | MkT s -> str-len s
    end
end)
emit-two ()
"#;
    let c1_err5 = typecheck_with_prelude(Source::source(c1_macro_span))
        .expect_err("R12-C1 #5: macro-generated duplicate-span TypeDecls must not collide");
    assert!(
        c1_err5.to_string().contains("mismatch")
            || c1_err5.to_string().contains("unify")
            || c1_err5.to_string().contains("Cannot"),
        "R12-C1 #5 expected type error, got: {}",
        c1_err5
    );

    // 6. Positive controls: valid `use m.{ MyType }; type Wrapper = | Wrap MyType` and mutual recursion.
    let c1_use_ok = r#"
m = mod do
    @pub { MyType }
    type MyType = Int
end
use m.{ MyType }
type Wrapper = | Wrap MyType
match Wrap 42 do
    | Wrap n -> n
end
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(c1_use_ok)
            .expect("R12-C1 positive control: `use m.{ MyType }; type Wrapper` must succeed"),
        Data::Integer(42)
    );

    let c1_mutual_ok = r#"
type A = | StopA | NextA B
type B = | StopB | NextB A
depth-a = a -> match a do
    | StopA -> 0
    | NextA b -> 1 + depth-b b
end
depth-b = b -> match b do
    | StopB -> 0
    | NextB a -> 1 + depth-a a
end
depth-a (NextA (NextB StopA))
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(c1_mutual_ok)
            .expect("R12-C1 positive control: mutually recursive A/B must succeed"),
        Data::Integer(2)
    );

    // 7. Opaque sealing of Pass-2 re-allocated `qname2` after `use m.{ B }` inside a module.
    let c1_opaque_qname2 = r#"
m = mod do
    @pub { B }
    type B = Int
end
vault = mod do
    @pub { mk }
    type B = String
    use m.{ B }
    opaque type Secret = B
    mk = (n :: Int) -> (n :: Secret)
end
(vault.mk 5) + 1
"#;
    typecheck_with_prelude(Source::source(c1_opaque_qname2))
        .expect_err("R12-C1: Pass-2 fresh qname2 for `opaque type Secret` must still be sealed on module exit");

    // --- R12-C2: Rebind ALL `@pub`, nested, private, and private-submodule contracts ---
    // 1. `@pub { Pos, SubPos }` + `use m0.{ SubPos }`.
    let c2_pub_subpos_ok = r#"
m0 = mod do
    @pub { Pos, SubPos }
    type Pos = Int where x -> x > 0
    type SubPos = Pos where x -> x < 10
end
use m0.{ SubPos }
x :: SubPos
x = 5
x
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(c2_pub_subpos_ok)
            .expect("R12-C2 #1: @pub { Pos, SubPos } + use m0.{ SubPos } must evaluate to 5"),
        Data::Integer(5)
    );
    let c2_pub_subpos_bad = c2_pub_subpos_ok.replace("x = 5", "x = -5");
    assert!(
        Host::sandbox(200_000).eval_str(&c2_pub_subpos_bad).is_err(),
        "R12-C2 #1: SubPos must reject -5 at runtime via Pos contract"
    );

    // 2. `@pub { Pos, Box }` + `use outer.{ Box }`.
    let c2_pub_box_ok = r#"
outer = mod do
    @pub { Pos, Box }
    type Pos = Int where x -> x > 0
    type Box = | Box Pos
end
use outer.{ Box }
match Box 5 do
    | Box n -> n
end
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(c2_pub_box_ok)
            .expect("R12-C2 #2: @pub { Pos, Box } + use outer.{ Box } must evaluate to 5"),
        Data::Integer(5)
    );
    let c2_pub_box_bad = c2_pub_box_ok.replace("Box 5", "Box (-1)");
    assert!(
        Host::sandbox(200_000).eval_str(&c2_pub_box_bad).is_err(),
        "R12-C2 #2: Box (-1) must fail Pos contract at runtime"
    );

    // 3. `@pub { Alias-Pos }` with PRIVATE `type Pos = Int where x -> x > 0`.
    let c2_priv_alias_ok = r#"
outer = mod do
    @pub { Alias-Pos }
    type Pos = Int where x -> x > 0
    type Alias-Pos = Pos
end
use outer.{ Alias-Pos }
y :: Alias-Pos
y = 5
y
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(c2_priv_alias_ok)
            .expect("R12-C2 #3: @pub { Alias-Pos } over private Pos must evaluate to 5"),
        Data::Integer(5)
    );
    let c2_priv_alias_bad = c2_priv_alias_ok.replace("y = 5", "y = -5");
    assert!(
        Host::sandbox(200_000).eval_str(&c2_priv_alias_bad).is_err(),
        "R12-C2 #3: Alias-Pos over private Pos must reject -5 at runtime"
    );
    let c2_priv_direct_import = r#"
outer = mod do
    @pub { Alias-Pos }
    type Pos = Int where x -> x > 0
    type Alias-Pos = Pos
end
use outer.{ Pos }
1
"#;
    assert!(
        typecheck_with_prelude(Source::source(c2_priv_direct_import)).is_err(),
        "R12-C2 #3: private Pos must remain unimportable via `use outer.{{ Pos }}`"
    );

    // 4. Nested `@pub { inner, mid }` (`use outer.{ mid }; use mid.{ Alias-Pos }`).
    let c2_nested_mid_ok = r#"
outer = mod do
    @pub { inner, mid }
    inner = mod do
        @pub { Pos }
        type Pos = Int where x -> x > 0
    end
    mid = mod do
        @pub { Alias-Pos }
        use inner.{ Pos }
        type Alias-Pos = Pos
    end
end
use outer.{ mid }
use mid.{ Alias-Pos }
y :: Alias-Pos
y = 5
y
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(c2_nested_mid_ok)
            .expect("R12-C2 #4: nested @pub { inner, mid } Alias-Pos must evaluate to 5"),
        Data::Integer(5)
    );
    let c2_nested_mid_bad = c2_nested_mid_ok.replace("y = 5", "y = -5");
    assert!(
        Host::sandbox(200_000).eval_str(&c2_nested_mid_bad).is_err(),
        "R12-C2 #4: nested Alias-Pos must reject -5 at runtime"
    );

    // 5. Nested `m1 = mod do @pub { m0 } m0 = mod do @pub { Pos, SubPos } ... end end; use m1.m0.{ SubPos }`.
    let c2_nested_m1_m0_ok = r#"
m1 = mod do
    @pub { m0 }
    m0 = mod do
        @pub { Pos, SubPos }
        type Pos = Int where x -> x > 0
        type SubPos = Pos where x -> x < 10
    end
end
use m1.m0.{ SubPos }
x :: SubPos
x = 5
x
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(c2_nested_m1_m0_ok)
            .expect("R12-C2 #5: nested m1.m0.{ SubPos } must evaluate to 5"),
        Data::Integer(5)
    );
    let c2_nested_m1_m0_bad = c2_nested_m1_m0_ok.replace("x = 5", "x = -5");
    assert!(
        Host::sandbox(200_000).eval_str(&c2_nested_m1_m0_bad).is_err(),
        "R12-C2 #5: nested m1.m0.{{ SubPos }} must reject -5 at runtime"
    );

    // 6. Private nested `inner` inside `outer` with `@pub { Alias-Pos }` (neither `inner` nor `Pos` in `@pub`).
    let c2_priv_nested_ok = r#"
outer = mod do
    @pub { Alias-Pos }
    inner = mod do
        @pub { Pos }
        type Pos = Int where x -> x > 0
    end
    use inner.{ Pos }
    type Alias-Pos = Pos
end
use outer.{ Alias-Pos }
y :: Alias-Pos
y = 5
y
"#;
    assert_eq!(
        Host::sandbox(200_000)
            .eval_str(c2_priv_nested_ok)
            .expect("R12-C2 #6: private nested inner behind @pub { Alias-Pos } must evaluate to 5"),
        Data::Integer(5)
    );
    let c2_priv_nested_bad = c2_priv_nested_ok.replace("y = 5", "y = -5");
    assert!(
        Host::sandbox(200_000).eval_str(&c2_priv_nested_bad).is_err(),
        "R12-C2 #6: private nested inner behind Alias-Pos must reject -5 at runtime"
    );
    let c2_priv_nested_import_inner = r#"
outer = mod do
    @pub { Alias-Pos }
    inner = mod do
        @pub { Pos }
        type Pos = Int where x -> x > 0
    end
    use inner.{ Pos }
    type Alias-Pos = Pos
end
use outer.{ inner }
1
"#;
    assert!(
        typecheck_with_prelude(Source::source(c2_priv_nested_import_inner)).is_err(),
        "R12-C2 #6: private submodule `inner` must remain unimportable"
    );

    // 7. Separate-compilation test for private `Pos` behind `@pub { Alias-Pos }`.
    let c2_sep_child = "@pub { Alias-Pos }\ntype Pos = Int where x -> x > 0\ntype Alias-Pos = Pos\n";
    let c2_sep_ok_mod = Module::from_parts(
        Source::named("use privc.{ Alias-Pos }\ny :: Alias-Pos\ny = 5\ny\n", "main.kk"),
        vec![
            Module::from_parts(Source::named(c2_sep_child, "privc.kk"), Vec::new())
                .with_name("privc"),
        ],
    );
    let mut c2_sep_cache = ModuleCache::new();
    let c2_sep_bc = host
        .compile_module_bytecode_with_cache(&c2_sep_ok_mod, &mut c2_sep_cache)
        .expect("R12-C2 #7: separate compilation of @pub { Alias-Pos } over private Pos must compile");
    assert_eq!(
        Host::sandbox(200_000)
            .run_bytecode(c2_sep_bc)
            .expect("R12-C2 #7: separate compilation Alias-Pos = 5 must evaluate to 5"),
        Data::Integer(5)
    );
    let c2_sep_bad_mod = Module::from_parts(
        Source::named("use privc.{ Alias-Pos }\ny :: Alias-Pos\ny = -5\ny\n", "main.kk"),
        vec![
            Module::from_parts(Source::named(c2_sep_child, "privc.kk"), Vec::new())
                .with_name("privc"),
        ],
    );
    let c2_sep_bad_bc = host
        .compile_module_bytecode_with_cache(&c2_sep_bad_mod, &mut c2_sep_cache)
        .expect("R12-C2 #7 negative control must compile for runtime contract check");
    assert!(
        Host::sandbox(200_000).run_bytecode(c2_sep_bad_bc).is_err(),
        "R12-C2 #7: separate compilation Alias-Pos = -5 must fail Pos contract at runtime"
    );
    let c2_sep_priv_mod = Module::from_parts(
        Source::named("use privc.{ Pos }\n1\n", "main.kk"),
        vec![
            Module::from_parts(Source::named(c2_sep_child, "privc.kk"), Vec::new())
                .with_name("privc"),
        ],
    );
    assert!(
        host.compile_module_bytecode_with_cache(&c2_sep_priv_mod, &mut c2_sep_cache)
            .is_err(),
        "R12-C2 #7: separate compilation must still reject importing private Pos"
    );

    // --- R12-C3: Bound recursion depth across ALL `Ty`/`FieldRow` walkers in `unify/` ---
    // Run Panel A's `mut x0 = [1]; ...; mut x2999 = [x2998]` AND `N = 4000` inside a 2 MiB stack thread.
    let c3_handle = std::thread::Builder::new()
        .name("r12-c3-2mib-stack".to_string())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let build_chain = |n: usize, tail: &str| {
                let mut src = String::with_capacity(n * 24 + 32);
                src.push_str("mut x0 = [1]\n");
                for i in 0..n {
                    src.push_str(&format!("mut x{} = [x{}]\n", i + 1, i));
                }
                src.push_str(tail);
                src.push('\n');
                src
            };
            let src_2999 = build_chain(2999, "1");
            match Host::sandbox(2_000_000).eval_str(&src_2999) {
                Ok(val) => assert_eq!(val, Data::Integer(1)),
                Err(e) => assert!(
                    e.to_string().contains("complexity limit")
                        || e.to_string().contains("depth")
                        || e.to_string().contains("nesting"),
                    "R12-C3 N=2999 expected clean Ok(1) or complexity error, got: {}",
                    e
                ),
            }
            let src_4000 = build_chain(4000, "x4000");
            let res_4000 = typecheck_with_prelude(Source::source(&src_4000));
            if let Err(e) = res_4000 {
                assert!(
                    e.to_string().contains("complexity limit")
                        || e.to_string().contains("depth")
                        || e.to_string().contains("nesting"),
                    "R12-C3 N=4000 expected clean complexity error if rejected, got: {}",
                    e
                );
            }
            // Separate-compilation export of a 300-deep nested list must cleanly reject at MAX_TY_WALK_DEPTH.
            let exp_300 = format!("@pub {{ x300 }}\n{}", build_chain(300, "1"));
            let exp_mod = Module::from_parts(
                Source::named("use deep300.{ x300 }\n1\n", "main.kk"),
                vec![
                    Module::from_parts(Source::named(&exp_300, "deep300.kk"), Vec::new())
                        .with_name("deep300"),
                ],
            );
            let mut cache = ModuleCache::new();
            let err_300 = Host::sandbox(500_000)
                .compile_module_bytecode_with_cache(&exp_mod, &mut cache)
                .expect_err("R12-C3: exporting 300-deep nested list must cleanly hit depth limit");
            assert!(
                err_300.to_string().contains("complexity limit")
                    || err_300.to_string().contains("depth"),
                "R12-C3 export depth expected complexity/depth error, got: {}",
                err_300
            );
        })
        .expect("spawn 2 MiB stack thread for R12-C3");
    c3_handle
        .join()
        .expect("R12-C3 2 MiB stack thread must complete without stack overflow");

    // --- R12-H1: Meter ALL embedded string lengths in `interface_bridge.rs` & `resolve_ty_export` ---
    // Panel A: 6-level 4-way re-export DAG with 4 x 256 KiB string-literal type aliases.
    let big_str = "a".repeat(256 * 1024);
    let mut h1_src = String::from("@pub { m6 }\nm0 = mod do\n    @pub { T0, T1, T2, T3 }\n");
    for i in 0..4 {
        h1_src.push_str(&format!("    type T{} = \"{}\"\n", i, big_str));
    }
    h1_src.push_str("end\n");
    for k in 0..6 {
        h1_src.push_str(&format!(
            "m{} = mod do\n    @pub {{ a, b, c, d }}\n    a = m{}\n    b = m{}\n    c = m{}\n    d = m{}\nend\n",
            k + 1, k, k, k, k
        ));
    }
    let h1_mod = Module::from_parts(
        Source::named("use bigstrdag.{ m6 }\n1\n", "main.kk"),
        vec![
            Module::from_parts(Source::named(&h1_src, "bigstrdag.kk"), Vec::new())
                .with_name("bigstrdag"),
        ],
    );
    let mut h1_cache = ModuleCache::new();
    let t_h1 = Instant::now();
    let h1_err = host
        .compile_module_bytecode_with_cache(&h1_mod, &mut h1_cache)
        .expect_err("R12-H1: 6-level 4-way DAG with 4 x 256 KiB string-literal aliases must hit complexity limit");
    assert!(
        h1_err.to_string().contains("complexity limit"),
        "R12-H1 expected complexity limit error, got: {}",
        h1_err
    );
    assert!(
        t_h1.elapsed().as_secs() < 5,
        "R12-H1 4 x 256 KiB string-literal DAG took too long: {:?}",
        t_h1.elapsed()
    );

    // --- R12-M1: Iterative `FieldRow::Extend` spine in `collect_free_vars_in_field_row` ---
    // Separate-compilation export of both a 150-field declared record AND a polymorphic
    // structural-row function projecting all 150 fields (producing a 150-deep `FieldRow::Extend`
    // spine in the exported scheme) must succeed cleanly.
    let mut m1_decl = String::with_capacity(150 * 16);
    let mut m1_init = String::with_capacity(150 * 12);
    let mut m1_proj = String::with_capacity(150 * 24);
    for i in 0..150 {
        if i > 0 {
            m1_decl.push_str(", ");
            m1_init.push_str(", ");
        }
        m1_decl.push_str(&format!("f{} :: Int", i));
        m1_init.push_str(&format!("f{} = {}", i, i));
        if i == 0 {
            m1_proj.push_str("    s0 = r.f0\n");
        } else {
            m1_proj.push_str(&format!("    s{} = s{} + r.f{}\n", i, i - 1, i));
        }
    }
    let m1_child = format!(
        "@pub {{ Wide, rec, sum_wide }}\nrecord Wide = {{ {} }}\nrec = Wide {{ {} }}\nsum_wide = r -> do\n{}    s149\nend\n",
        m1_decl, m1_init, m1_proj
    );
    let m1_mod = Module::from_parts(
        Source::named("use flat150.{ rec, sum_wide }\nsum_wide rec\n", "main.kk"),
        vec![
            Module::from_parts(Source::named(&m1_child, "flat150.kk"), Vec::new())
                .with_name("flat150"),
        ],
    );
    let mut m1_cache = ModuleCache::new();
    let m1_bc = host
        .compile_module_bytecode_with_cache(&m1_mod, &mut m1_cache)
        .expect("R12-M1: exporting 150-field flat record and structural-row function must succeed cleanly");
    assert_eq!(
        Host::sandbox(200_000)
            .run_bytecode(m1_bc)
            .expect("R12-M1: summing 150-field flat record must evaluate to 11175"),
        Data::Integer(149 * 150 / 2)
    );

    // --- R12-L1: Guard `ctor_to_adt` export with `if !adt.sealed` in inline non-`@pub` `mod` ---
    let l1_inline_opaque_ctor = r#"
m = mod do
    opaque type Secret = | Secret Int
    mk = x -> Secret x
end
Secret 1
"#;
    assert!(
        typecheck_with_prelude(Source::source(l1_inline_opaque_ctor)).is_err(),
        "R12-L1: sealed opaque ADT constructor `Secret` must not leak out of inline non-@pub mod"
    );
}

#[test]
fn wave9b_r12_h2_h3_m2_regex_cut_alt_cps_dfs_and_budget_regressions() {
    use kikkoscript_common::regex::{
        parse_grammar_spans, CompiledGrammar, GrammarOptions, ParseErrorKind, RegexFlags,
        RegexProgram,
    };
    use std::collections::BTreeMap;
    use std::path::Path;
    use std::sync::Arc;
    use std::time::Instant;

    let check_grammar_parity = |rules: &[(&str, &str, bool)],
                                start: &str,
                                input: &str,
                                expected_len: Option<usize>,
                                label: &str| {
        let mut g: BTreeMap<String, Arc<RegexProgram>> = BTreeMap::new();
        for &(name, pat, ratchet) in rules {
            let flags = RegexFlags {
                ratchet,
                ..RegexFlags::default()
            };
            let prog = RegexProgram::compile(pat, flags)
                .unwrap_or_else(|e| panic!("{} compile `{}` failed: {:?}", label, name, e));
            g.insert(name.to_string(), Arc::new(prog));
        }
        let mut b_unc = 200_000usize;
        let (res_unc, _) =
            parse_grammar_spans(&g, start, input, GrammarOptions::default(), &mut b_unc, false);
        let cg = CompiledGrammar::compile(g)
            .unwrap_or_else(|e| panic!("{} CompiledGrammar failed: {:?}", label, e));
        let mut b_cmp = 200_000usize;
        let res_cmp = cg.parse_spans(start, input, GrammarOptions::default(), &mut b_cmp);
        match expected_len {
            Some(exp) => {
                let span_unc = res_unc
                    .unwrap_or_else(|e| panic!("{} uncompiled failed: {:?}", label, e));
                let span_cmp = res_cmp
                    .unwrap_or_else(|e| panic!("{} compiled failed: {:?}", label, e));
                assert_eq!(
                    span_unc.end - span_unc.start,
                    exp,
                    "{} uncompiled matched `{}` instead of len {}",
                    label,
                    &input[span_unc.start..span_unc.end],
                    exp
                );
                assert_eq!(
                    span_cmp.end - span_cmp.start,
                    exp,
                    "{} compiled matched `{}` instead of len {}",
                    label,
                    &input[span_cmp.start..span_cmp.end],
                    exp
                );
            }
            None => {
                assert!(
                    res_unc.is_err(),
                    "{} uncompiled expected Err, got {:?}",
                    label,
                    res_unc
                );
                assert!(
                    res_cmp.is_err(),
                    "{} compiled expected Err, got {:?}",
                    label,
                    res_cmp
                );
            }
        }
    };

    // --- R12-H2: `match_quant_compound_greedy` and `Alt*`/`ProtoDispatch` preserve `CutAlt` from `k` ---
    // 1. Panel B H1 #1: `[ "a" | "ax" ]? "b" :: "z" | "a"` on `"ab"` -> Err.
    check_grammar_parity(
        &[("top", r#"[ "a" | "ax" ]? "b" :: "z" | "a""#, false)],
        "top",
        "ab",
        None,
        "R12-H2 #1 quant compound greedy + AltLongest must propagate CutAlt from k on ab -> Err",
    );
    // 2. Panel B H1 #2: nested `sub` with `"c"? [ "cab" | [ "a" | "ax" ]? "b" :: "z" | "" ::: "w" ]` on `"cab"` -> `"cab"`.
    check_grammar_parity(
        &[
            (
                "sub",
                r#""c"? [ "cab" | [ "a" | "ax" ]? "b" :: "z" | "" ::: "w" ]"#,
                false,
            ),
            ("top", r#"[ <sub> | "c" ] | "ca""#, false),
        ],
        "top",
        "cab",
        Some(3),
        "R12-H2 #2 inner CutAlt from k must block lower-priority CutRule sibling on cab -> cab",
    );
    // 3. `CutAlt` failing inside greedy quantifier body before body succeeds (`!body_succeeded`) propagates out.
    check_grammar_parity(
        &[("top", r#"[ "aa" :: "z" ]? "c" | "a""#, false)],
        "top",
        "aab",
        None,
        "R12-H2 #3 quant compound greedy propagates body CutAlt when !body_succeeded on aab -> Err",
    );
    // 4. `CutAlt` inside greedy quantifier body after body succeeds (while `k` returns `Fail`) still permits
    //    quantifier count backtracking (preserving `security_audit_regressions` `[ 'a' :: [ 'b' | 'c' ] ]* 'a' 'b'`).
    check_grammar_parity(
        &[("top", r#"[ "a" :: [ "b" | "c" ] ]* "a" "b""#, false)],
        "top",
        "ab",
        Some(2),
        "R12-H2 #4 body CutAlt after body_succeeded with Fail from k still backtracks quant count on ab -> ab",
    );

    // --- R12-H3: Bounded CPS-DFS greedy quantifier LTM + post-loop `trailing_sep` priority ordering ---
    // 1. Panel B R12-H2 #1 (`probe_seq_declarative` `Quant`).
    check_grammar_parity(
        &[("top", r#"[ "ab" | "a" | "bbx" | "b" ::: "z" ]+ "d" | "abbx""#, false)],
        "top",
        "abbxd",
        Some(4),
        "R12-H3 #1 CPS-DFS greedy quant stops at ab + b:::z cut on abbxd -> abbx",
    );
    // 2. Panel B R12-H2 #2 (`probe_declarative_prefix` `Quant` inside `sub`).
    check_grammar_parity(
        &[
            ("sub", r#"[ "ab" | "a" | "bbx" | "b" ::: "z" ]+ "d""#, false),
            ("top", r#"[ <sub> | "a" ] | "abbx""#, false),
        ],
        "top",
        "abbxd",
        Some(4),
        "R12-H3 #2 sub CPS-DFS greedy quant stops at ab + b:::z cut on abbxd -> abbx",
    );
    // 3. Panel B R12-H2 #3 (`probe_declarative_endpoints` `QuantMode::Greedy` via `ConjLongest`).
    check_grammar_parity(
        &[
            ("sub", r#"[ "ab" | "a" | "bbx" | "b" ::: "z" ]+ "d""#, false),
            ("top", r#"[ <sub> & <sub> | "a" ] | "abbx""#, false),
        ],
        "top",
        "abbxd",
        Some(4),
        "R12-H3 #3 ConjLongest CPS-DFS greedy quant stops at ab + b:::z cut on abbxd -> abbx",
    );
    // 4. Panel B R12-H2 #4 (post-loop `trailing_sep` non-cut `""` beats lower-priority `"" ::: "z"`).
    check_grammar_parity(
        &[("top", r#""ab" | "a" ** 1 %% [ "" | "" ::: "z" ] "bc""#, false)],
        "top",
        "abc",
        Some(3),
        "R12-H3 #4 post-loop trailing_sep non-cut branch first beats fallback cut on abc -> abc",
    );
    // 5. Panel B R12-H2 #5 (`probe_declarative_prefix` post-loop `trailing_sep` non-cut `""` not poisoned).
    check_grammar_parity(
        &[(
            "top",
            r#""xa" | "x"+ % [ "a" ** 1 %% [ "" | "" ::: "z" ] ] "b""#,
            false,
        )],
        "top",
        "xaxb",
        Some(4),
        "R12-H3 #5 probe_declarative_prefix post-loop trailing_sep non-cut not poisoned on xaxb -> xaxb",
    );
    // 6. Negative control: when `"" ::: "z"` IS first in declaration order, post-loop `trailing_sep` still cuts.
    check_grammar_parity(
        &[("top", r#""ab" | "a" ** 1 %% [ "" ::: "z" | "" ] "bc""#, false)],
        "top",
        "abc",
        Some(2),
        "R12-H3 control cut-first post-loop trailing_sep still cuts on abc -> ab",
    );

    // End-to-end KikkoScript `grammar do ... end` parity check across ALL 7 Panel B R12-H2/H3 cases.
    let r12_grammar_script = r#"
g-h2-1 = grammar do
    regex top { [ "a" | "ax" ]? "b" :: "z" | "a" }
end
g-h2-2 = grammar do
    regex sub { "c"? [ "cab" | [ "a" | "ax" ]? "b" :: "z" | "" ::: "w" ] }
    regex top { [ <sub> | "c" ] | "ca" }
end
g-h3-1 = grammar do
    regex top { [ "ab" | "a" | "bbx" | "b" ::: "z" ]+ "d" | "abbx" }
end
g-h3-2 = grammar do
    regex sub { [ "ab" | "a" | "bbx" | "b" ::: "z" ]+ "d" }
    regex top { [ <sub> | "a" ] | "abbx" }
end
g-h3-3 = grammar do
    regex sub { [ "ab" | "a" | "bbx" | "b" ::: "z" ]+ "d" }
    regex top { [ <sub> & <sub> | "a" ] | "abbx" }
end
g-h3-4 = grammar do
    regex top { "ab" | "a" ** 1 %% [ "" | "" ::: "z" ] "bc" }
end
g-h3-5 = grammar do
    regex top { "xa" | "x"+ % [ "a" ** 1 %% [ "" | "" ::: "z" ] ] "b" }
end
parse-text = g -> s -> match grammar-parse-result g "top" s do
    | Ok (Parse-Node { text, .. }) -> text
    | Err _ -> "err"
end
[
    parse-text g-h2-1 "ab",
    parse-text g-h2-2 "cab",
    parse-text g-h3-1 "abbxd",
    parse-text g-h3-2 "abbxd",
    parse-text g-h3-3 "abbxd",
    parse-text g-h3-4 "abc",
    parse-text g-h3-5 "xaxb",
]
"#;
    let bc_r12 = Host::sandbox(500_000)
        .compile_bytecode(Source::new(r12_grammar_script, Path::new("r12_ltm.kk")))
        .expect("R12 grammar script must compile");
    let res_r12 = Host::sandbox(500_000)
        .run_bytecode(bc_r12)
        .expect("R12 grammar script must run");
    assert_eq!(
        res_r12,
        Data::list(vec![
            Data::string("err"),
            Data::string("cab"),
            Data::string("abbx"),
            Data::string("abbx"),
            Data::string("abbx"),
            Data::string("abc"),
            Data::string("xaxb"),
        ])
    );

    // --- R12-M2: Panel A R12-M1 40,000-`"a"` tight-budget reproducer (zero quadratic scan / uncharged sort) ---
    let mut m2_input = String::with_capacity(40_000 + 66);
    for _ in 0..40_000 {
        m2_input.push('a');
    }
    m2_input.push('b');
    for _ in 0..32 {
        m2_input.push('c');
    }
    m2_input.push('d');
    for _ in 0..32 {
        m2_input.push('c');
    }
    let m2_pat = r#""a" | [ "a" | "b" "c"+ "d" "c"+ ]+ "z""#;
    let mut m2_g = BTreeMap::new();
    m2_g.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile(m2_pat, RegexFlags::default()).unwrap()),
    );
    let m2_cg = CompiledGrammar::compile(m2_g.clone()).unwrap();

    // 1. Tight step_budget: must finish rapidly with StepBudget.
    let t_m2_step = Instant::now();
    let mut b_m2_step = 50_000usize;
    let r_m2_step = m2_cg.parse_spans("top", &m2_input, GrammarOptions::default(), &mut b_m2_step);
    assert!(
        t_m2_step.elapsed().as_secs() < 2,
        "R12-M2 40k-a tight step_budget took too long: {:?}",
        t_m2_step.elapsed()
    );
    assert!(
        matches!(&r_m2_step, Err(e) if matches!(e.kind, ParseErrorKind::StepBudget | ParseErrorKind::OutputLimit)),
        "R12-M2 tight step_budget expected clean budget error, got {:?}",
        r_m2_step
    );

    // 2. Generous step_budget + tight alloc_budget (512 KiB): must finish rapidly with OutputLimit
    //    or match `"a"` cleanly without quadratic scan or uncharged sort allocation.
    let t_m2_alloc = Instant::now();
    let mut b_m2_alloc = 2_000_000usize;
    let r_m2_alloc = m2_cg.parse_spans(
        "top",
        &m2_input,
        GrammarOptions {
            max_alloc_bytes: 512 * 1024,
            ..GrammarOptions::default()
        },
        &mut b_m2_alloc,
    );
    assert!(
        t_m2_alloc.elapsed().as_secs() < 2,
        "R12-M2 40k-a tight alloc_budget took too long: {:?}",
        t_m2_alloc.elapsed()
    );
    assert!(
        matches!(&r_m2_alloc, Err(e) if matches!(e.kind, ParseErrorKind::OutputLimit | ParseErrorKind::StepBudget)),
        "R12-M2 tight alloc_budget expected clean OutputLimit/StepBudget, got {:?}",
        r_m2_alloc
    );

    // 3. Generous budgets on both uncompiled and compiled: matches `"a"` rapidly in sub-second time.
    let t_m2_ok = Instant::now();
    let mut b_m2_unc = 2_000_000usize;
    let (r_m2_unc, _) = parse_grammar_spans(
        &m2_g,
        "top",
        &m2_input,
        GrammarOptions {
            max_alloc_bytes: 16 * 1024 * 1024,
            ..GrammarOptions::default()
        },
        &mut b_m2_unc,
        false,
    );
    let mut b_m2_cmp = 2_000_000usize;
    let r_m2_cmp = m2_cg.parse_spans(
        "top",
        &m2_input,
        GrammarOptions {
            max_alloc_bytes: 16 * 1024 * 1024,
            ..GrammarOptions::default()
        },
        &mut b_m2_cmp,
    );
    assert!(
        t_m2_ok.elapsed().as_secs() < 2,
        "R12-M2 40k-a full run (uncompiled + compiled) took too long: {:?}",
        t_m2_ok.elapsed()
    );
    assert_eq!(r_m2_unc.expect("R12-M2 uncompiled match").end, 1);
    assert_eq!(r_m2_cmp.expect("R12-M2 compiled match").end, 1);
}

#[test]
fn wave9b_r13_c1_c2_c3_c4_c5_m1_m2_l1_typechecker_hoist_stack_and_export_regressions() {
    use kikkoscript_common::{EffectRow, EffectTag, FieldRow, RowVarId, Ty};
    use std::collections::{BTreeMap, BTreeSet};
    use std::time::Instant;

    fn compile_standalone(src: &str) -> Result<HostBytecode, kikkoscript::host::HostError> {
        Host::sandbox(500_000).compile_bytecode(Source::source(src))
    }

    // --- R13-C1: Fail-closed iterative `clamp_levels` / `clamp_scheme_free_levels` ---
    // 1. Panel B's live depth-130 `wrap64 (wrap64 (wrap (wrap (make-cell ()))))` counterexample
    //    must never generalize the mutable cell to `forall a` or permit `Int -> String` confusion.
    let r13_c1_wrap130_exploit = r#"
make-cell = () -> do
    mut c = None
    (
        x -> do
            c := Some x
            ()
        end,
        () -> c
    )
end
wrap = x -> (x, 0)
wrap2 = x -> wrap (wrap x)
wrap4 = x -> wrap2 (wrap2 x)
wrap8 = x -> wrap4 (wrap4 x)
wrap16 = x -> wrap8 (wrap8 x)
wrap32 = x -> wrap16 (wrap16 x)
wrap64 = x -> wrap32 (wrap32 x)
unwrap = (x, _) -> x
unwrap2 = p -> unwrap (unwrap p)
unwrap4 = p -> unwrap2 (unwrap2 p)
unwrap8 = p -> unwrap4 (unwrap4 p)
unwrap16 = p -> unwrap8 (unwrap8 p)
unwrap32 = p -> unwrap16 (unwrap16 p)
unwrap64 = p -> unwrap32 (unwrap32 p)

kick = () -> later ()
deep = wrap64 (wrap64 (wrap (wrap (make-cell ()))))
get-cell = () -> unwrap64 (unwrap64 (unwrap (unwrap deep)))
later = () -> 0

(set1, _) = get-cell ()
(_, get2) = get-cell ()
set1 42
match get2 () do
    | Some s -> str-len s
    | None -> 0
end
"#;
    let err_c1_wrap130 = compile_standalone(r13_c1_wrap130_exploit)
        .expect_err("R13-C1 depth-130 wrapped cell Int->String exploit must be rejected statically");
    let msg_c1_wrap130 = format!("{err_c1_wrap130}");
    assert!(
        msg_c1_wrap130.contains("Type mismatch")
            || msg_c1_wrap130.contains("complexity limit")
            || msg_c1_wrap130.contains("nesting depth"),
        "R13-C1 expected static type/complexity rejection on wrap130 exploit, got: {msg_c1_wrap130}"
    );

    // 2. Budget-exhausting expansive type tree (> MAX_RESOLVE_NODES concrete Tuple nodes) must
    //    fail closed in `clamp_levels` with a clean complexity limit error rather than silently
    //    leaving unbound vars unclamped.
    let r13_c1_dag = r#"
make-cell = () -> do
    mut c = None
    (
        x -> do
            c := Some x
            ()
        end,
        () -> c
    )
end
f1 = x -> (x, x)
f2 = x -> f1 (f1 x)
f4 = x -> f2 (f2 x)
f8 = x -> f4 (f4 x)
f12 = x -> f8 (f4 x)
f14 = x -> f12 (f2 x)
kick = () -> later ()
t = (f14 (make-cell ()), f14 (make-cell ()), f14 (make-cell ()))
later = () -> 0
0
"#;
    let err_c1_dag = compile_standalone(r13_c1_dag)
        .expect_err("R13-C1 oversized expansive type tree must fail closed in clamp_levels");
    let msg_c1_dag = format!("{err_c1_dag}");
    assert!(
        msg_c1_dag.contains("complexity limit"),
        "R13-C1 expected complexity limit error on oversized type tree, got: {msg_c1_dag}"
    );

    // --- R13-C2: Local effect escape through depth-65 wrappers and open record constraints ---
    // 1. Panel B live counterexample #1: depth-65 `wrap64 (wrap (() -> Secret ()))`.
    let r13_c2_depth65 = r#"
wrap = x -> [x]
wrap2 = x -> wrap (wrap x)
wrap4 = x -> wrap2 (wrap2 x)
wrap8 = x -> wrap4 (wrap4 x)
wrap16 = x -> wrap8 (wrap8 x)
wrap32 = x -> wrap16 (wrap16 x)
wrap64 = x -> wrap32 (wrap32 x)
do
    effect Secret
    wrap64 (wrap (() -> Secret ()))
end
"#;
    let err_c2_d65 = compile_standalone(r13_c2_depth65)
        .expect_err("R13-C2 depth-65 local effect escape must be rejected statically");
    let msg_c2_d65 = format!("{err_c2_d65}");
    assert!(
        msg_c2_d65.contains("escapes its declaring scope"),
        "R13-C2 expected local effect escape error at depth 65, got: {msg_c2_d65}"
    );

    // 2. Depth-130 local effect wrapper exceeds `MAX_TY_WALK_DEPTH` and fails closed cleanly.
    let r13_c2_depth130 = r#"
wrap = x -> [x]
wrap2 = x -> wrap (wrap x)
wrap4 = x -> wrap2 (wrap2 x)
wrap8 = x -> wrap4 (wrap4 x)
wrap16 = x -> wrap8 (wrap8 x)
wrap32 = x -> wrap16 (wrap16 x)
wrap64 = x -> wrap32 (wrap32 x)
do
    effect Secret
    wrap64 (wrap64 (wrap (wrap (() -> Secret ()))))
end
"#;
    let err_c2_d130 = compile_standalone(r13_c2_depth130)
        .expect_err("R13-C2 depth-130 local effect wrapper must fail closed");
    let msg_c2_d130 = format!("{err_c2_d130}");
    assert!(
        msg_c2_d130.contains("nesting depth")
            || msg_c2_d130.contains("complexity limit")
            || msg_c2_d130.contains("escapes its declaring scope"),
        "R13-C2 expected depth/complexity/escape rejection at depth 130, got: {msg_c2_d130}"
    );

    // 3. Panel B live counterexample #2: depth-1 open record-constrained parameter.
    let r13_c2_record_constraint = r#"
do
    effect Secret
    r -> do
        r.set (() -> Secret ())
        ()
    end
end
"#;
    let err_c2_rc = compile_standalone(r13_c2_record_constraint)
        .expect_err("R13-C2 local effect escape via RecordConstraint must be rejected statically");
    let msg_c2_rc = format!("{err_c2_rc}");
    assert!(
        msg_c2_rc.contains("escapes its declaring scope"),
        "R13-C2 expected local effect escape error via RecordConstraint, got: {msg_c2_rc}"
    );

    // 4. Positive control: returning the local effect handle alongside the closure is accepted.
    let r13_c2_pos = r#"
pair = do
    effect Secret
    (Secret, r -> do
        r.set (() -> Secret ())
        ()
    end)
end
0
"#;
    let bc_c2_pos = compile_standalone(r13_c2_pos)
        .expect("R13-C2 positive control returning handle must compile");
    let val_c2_pos = Host::sandbox(200_000)
        .run_bytecode(bc_c2_pos)
        .expect("R13-C2 positive control must run");
    assert_eq!(val_c2_pos, Data::Integer(0));

    // --- R13-C3: Eliminate O(k^d) + O(K^3) hidden `__contract_*` / `__impl_*` amplification ---
    // 1. Panel A empirical timeout reproducer #1: 8-level 4-way contract `use` DAG (`m0..m8`).
    let mut r13_c3_contract_dag = String::from(
        r#"
m0 = mod do
    @pub { T }
    type Pos = Int where x -> x > 0
    type T = Pos
end
"#,
    );
    for i in 1..=8 {
        let p = i - 1;
        r13_c3_contract_dag.push_str(&format!(
            "m{i} = mod do\n\
             \x20   @pub {{ T }}\n\
             \x20   use m{p}.{{ T as T1 }}\n\
             \x20   use m{p}.{{ T as T2 }}\n\
             \x20   use m{p}.{{ T as T3 }}\n\
             \x20   use m{p}.{{ T as T4 }}\n\
             \x20   type T = T4\n\
             end\n"
        ));
    }
    let r13_c3_ok = format!(
        "{}\nuse m8.{{ T }}\nx :: T\nx = 5\n(x, count (record-keys m8))\n",
        r13_c3_contract_dag
    );
    let t_c3_c = Instant::now();
    let bc_c3_c = compile_standalone(&r13_c3_ok)
        .expect("R13-C3 8-level 4-way contract DAG must compile cleanly");
    assert!(
        t_c3_c.elapsed().as_secs() < 2,
        "R13-C3 8-level 4-way contract DAG must compile sub-second, took {:?}",
        t_c3_c.elapsed()
    );
    let val_c3_c = Host::sandbox(500_000)
        .run_bytecode(bc_c3_c)
        .expect("R13-C3 8-level 4-way contract DAG must evaluate");
    // `m8` exports ONLY the single deduplicated `__contract_Pos` runtime field (`count == 1`).
    assert_eq!(val_c3_c, Data::tuple(vec![Data::Integer(5), Data::Integer(1)]));

    let r13_c3_neg = format!("{}\nuse m8.{{ T }}\nx :: T\nx = -5\nx\n", r13_c3_contract_dag);
    let bc_c3_neg = compile_standalone(&r13_c3_neg)
        .expect("R13-C3 negative contract violation test must compile");
    assert!(
        Host::sandbox(500_000).run_bytecode(bc_c3_neg).is_err(),
        "R13-C3 8-level contract DAG must reject -5 at runtime"
    );

    // 2. Panel A empirical timeout reproducer #2: 7-level 4-way `@pub use` impl DAG (`m0..m7`).
    let mut r13_c3_impl_dag = String::from(
        r#"
trait Tag a do
    tag :: a -> Int
end
m0 = mod do
    @pub { x1 }
    impl Tag Int do
        tag = n -> n + 1
    end
    x1 = 1
end
"#,
    );
    for i in 1..=7 {
        let p = i - 1;
        r13_c3_impl_dag.push_str(&format!(
            "m{i} = mod do\n\
             \x20   @pub use m{p}.{{ x1 as x1 }}\n\
             \x20   @pub use m{p}.{{ x1 as x2 }}\n\
             \x20   @pub use m{p}.{{ x1 as x3 }}\n\
             \x20   @pub use m{p}.{{ x1 as x4 }}\n\
             end\n"
        ));
    }
    r13_c3_impl_dag.push_str("use m7.{ x1 }\n(tag 41, x1, count (record-keys m7))\n");
    let t_c3_i = Instant::now();
    let bc_c3_i = compile_standalone(&r13_c3_impl_dag)
        .expect("R13-C3 7-level 4-way @pub use impl DAG must compile cleanly");
    assert!(
        t_c3_i.elapsed().as_secs() < 2,
        "R13-C3 7-level 4-way @pub use impl DAG must compile sub-second, took {:?}",
        t_c3_i.elapsed()
    );
    let val_c3_i = Host::sandbox(500_000)
        .run_bytecode(bc_c3_i)
        .expect("R13-C3 7-level 4-way @pub use impl DAG must evaluate");
    // `m7` has only `x1..x4` plus 1 deduplicated `__impl_*` field (`count == 5`).
    assert_eq!(
        val_c3_i,
        Data::tuple(vec![
            Data::Integer(42),
            Data::Integer(1),
            Data::Integer(5)
        ])
    );

    // 3. Separate-compilation (`ModuleCache`) 6-level 5-way contract diamond deduplication via
    //    `PortableModuleShape::internal_origins` + `qualify_local_origins`.
    let build_c3_sep_chain = |main_src: &str| {
        let mut child = Module::from_parts(
            Source::named(
                "@pub { T, x1 }\ntype Pos = Int where x -> x > 0\ntype T = Pos\nx1 = 1\n",
                "c0.kk",
            ),
            Vec::new(),
        )
        .with_name("c0");
        for lvl in 1..=6 {
            let prev = lvl - 1;
            let body = format!(
                "@pub use c{prev}.{{ T as T1, x1 as x1 }}\n\
                 @pub use c{prev}.{{ T as T2, x1 as x2 }}\n\
                 @pub use c{prev}.{{ T as T3, x1 as x3 }}\n\
                 @pub use c{prev}.{{ T as T4, x1 as x4 }}\n\
                 @pub use c{prev}.{{ T }}\n"
            );
            child = Module::from_parts(
                Source::named(&body, &format!("c{lvl}.kk")),
                vec![child],
            )
            .with_name(format!("c{lvl}"));
        }
        Module::from_parts(Source::named(main_src, "main.kk"), vec![child])
    };
    let c3_sep_ok_mod = build_c3_sep_chain("use c6.{ T }\nx :: T\nx = 5\nx\n");
    let mut c3_sep_cache = ModuleCache::new();
    let t_c3_sep = Instant::now();
    let c3_sep_ok_bc = Host::sandbox(500_000)
        .compile_module_bytecode_with_cache(&c3_sep_ok_mod, &mut c3_sep_cache)
        .expect("R13-C3 separate-compilation 6-level contract diamond must compile");
    assert!(
        t_c3_sep.elapsed().as_secs() < 2,
        "R13-C3 separate-compilation 6-level contract diamond must finish sub-second, took {:?}",
        t_c3_sep.elapsed()
    );
    let c3_sep_ok_val = Host::sandbox(500_000)
        .run_bytecode(c3_sep_ok_bc)
        .expect("R13-C3 separate-compilation 6-level contract diamond must run");
    assert_eq!(c3_sep_ok_val, Data::Integer(5));
    let c3_sep_bad_mod = build_c3_sep_chain("use c6.{ T }\nx :: T\nx = -5\nx\n");
    let c3_sep_bad_bc = Host::sandbox(500_000)
        .compile_module_bytecode_with_cache(&c3_sep_bad_mod, &mut c3_sep_cache)
        .expect("R13-C3 separate-compilation negative case must compile");
    assert!(
        Host::sandbox(500_000).run_bytecode(c3_sep_bad_bc).is_err(),
        "R13-C3 separate-compilation 6-level contract diamond must reject -5 at runtime"
    );

    // --- R13-C4: Forward enclosing-module private contracts onto nested submodules ---
    let check_c4_contract_pair = |prefix: &str, label: &str| {
        let ok_src = format!("{prefix}\nuse top.{{ sub }}\nuse sub.{{ Alias-Pos }}\nx :: Alias-Pos\nx = 5\nx\n");
        let bc_ok = compile_standalone(&ok_src)
            .unwrap_or_else(|e| panic!("R13-C4 ({label}) ok case must compile: {e}"));
        let val_ok = Host::sandbox(500_000)
            .run_bytecode(bc_ok)
            .unwrap_or_else(|e| panic!("R13-C4 ({label}) ok case must run: {e}"));
        assert_eq!(val_ok, Data::Integer(5), "R13-C4 ({label}) ok result");

        let bad_src = format!("{prefix}\nuse top.{{ sub }}\nuse sub.{{ Alias-Pos }}\nx :: Alias-Pos\nx = -5\nx\n");
        let bc_bad = compile_standalone(&bad_src)
            .unwrap_or_else(|e| panic!("R13-C4 ({label}) bad case must compile: {e}"));
        assert!(
            Host::sandbox(500_000).run_bytecode(bc_bad).is_err(),
            "R13-C4 ({label}) bad case must reject -5 at runtime"
        );
    };

    // 1. Panel A `compile.rs:213` reproducer #1: `use outer.{ sub }`.
    check_c4_contract_pair(
        r#"
top = mod do
    @pub { sub }
    outer = mod do
        @pub { sub }
        type Pos = Int where x -> x > 0
        sub = mod do
            @pub { Alias-Pos }
            type Alias-Pos = Pos
        end
    end
    use outer.{ sub }
end
"#,
        "use outer.{ sub }",
    );

    // 2. Panel A `compile.rs:213` reproducer #2: `sub = outer.sub`.
    check_c4_contract_pair(
        r#"
top = mod do
    @pub { sub }
    outer = mod do
        @pub { sub }
        type Pos = Int where x -> x > 0
        sub = mod do
            @pub { Alias-Pos }
            type Alias-Pos = Pos
        end
    end
    sub = outer.sub
end
"#,
        "sub = outer.sub",
    );

    // 3. Forward declaration order: `type Pos` declared AFTER `sub` inside `outer`.
    check_c4_contract_pair(
        r#"
top = mod do
    @pub { sub }
    outer = mod do
        @pub { sub }
        sub = mod do
            @pub { Alias-Pos }
            type Alias-Pos = Pos
        end
        type Pos = Int where x -> x > 0
    end
    sub = outer.sub
end
"#,
        "type Pos declared after sub",
    );

    // 4. Multi-hop re-export: `top2` -> `top` -> `outer` -> `sub` (only `top2` live at root).
    let r13_c4_multihop_ok = r#"
top2 = mod do
    @pub { sub }
    top = mod do
        @pub { sub }
        outer = mod do
            @pub { sub }
            sub = mod do
                @pub { Alias-Pos }
                type Alias-Pos = Pos
            end
            type Pos = Int where x -> x > 0
        end
        use outer.{ sub }
    end
    sub = top.sub
end
use top2.{ sub }
use sub.{ Alias-Pos }
x :: Alias-Pos
x = 5
x
"#;
    let bc_mh_ok =
        compile_standalone(r13_c4_multihop_ok).expect("R13-C4 multi-hop ok must compile");
    assert_eq!(
        Host::sandbox(500_000).run_bytecode(bc_mh_ok).unwrap(),
        Data::Integer(5)
    );
    let r13_c4_multihop_bad = r13_c4_multihop_ok.replace("x = 5", "x = -5");
    let bc_mh_bad =
        compile_standalone(&r13_c4_multihop_bad).expect("R13-C4 multi-hop bad must compile");
    assert!(Host::sandbox(500_000).run_bytecode(bc_mh_bad).is_err());

    // 5. Forward-declared regex contract declared AFTER `sub` inside `outer`.
    let r13_c4_regex_ok = r#"
top = mod do
    @pub { sub }
    outer = mod do
        @pub { sub }
        sub = mod do
            @pub { Alias-Digits }
            type Alias-Digits = Digits
        end
        type Digits = String where /^ \d+ $/
    end
    sub = outer.sub
end
use top.{ sub }
use sub.{ Alias-Digits }
s :: Alias-Digits
s = "12345"
s
"#;
    let bc_rx_ok = compile_standalone(r13_c4_regex_ok).expect("R13-C4 regex ok must compile");
    assert_eq!(
        Host::sandbox(500_000).run_bytecode(bc_rx_ok).unwrap(),
        Data::string("12345")
    );
    let r13_c4_regex_bad = r13_c4_regex_ok.replace("\"12345\"", "\"abc\"");
    let bc_rx_bad = compile_standalone(&r13_c4_regex_bad).expect("R13-C4 regex bad must compile");
    assert!(Host::sandbox(500_000).run_bytecode(bc_rx_bad).is_err());

    // --- R13-C5: Iterative `Clone`, `PartialEq`, `Eq`, `Debug`, `Drop` on `FieldRow`/`EffectRow` ---
    // Run ALL 3 Panel A empirical stack-overflow reproducers on a tight 2 MiB debug-stack thread.
    let c5_handle = std::thread::Builder::new()
        .name("r13-c5-2mib-stack".to_string())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            // 1. Direct 25,000-field `FieldRow`: construct, clone, eq, debug, drop.
            let mut big_fields = BTreeMap::new();
            for i in 0..25_000 {
                big_fields.insert(format!("f{i:05}"), Ty::Int);
            }
            let row_25k = FieldRow::from_fields(big_fields, Some(RowVarId(1)));
            let row_25k_clone = row_25k.clone();
            assert_eq!(row_25k, row_25k_clone);
            let dbg_len = format!("{:?}", row_25k).len();
            assert!(dbg_len > 25_000);
            drop(row_25k_clone);
            drop(row_25k);

            // 2. Direct 10,000-tag `EffectRow`: construct, clone, eq, debug, drop.
            let mut big_tags = BTreeSet::new();
            for i in 0..10_000u64 {
                big_tags.insert(EffectTag::user(1000 + i, format!("Eff{i:05}")));
            }
            let eff_10k = EffectRow::from_tags(big_tags, Some(RowVarId(2)));
            let eff_10k_clone = eff_10k.clone();
            assert_eq!(eff_10k, eff_10k_clone);
            let eff_dbg_len = format!("{:?}", eff_10k).len();
            assert!(eff_dbg_len > 10_000);
            drop(eff_10k_clone);
            drop(eff_10k);

            // 3. End-to-end 6,000-field KikkoScript record typecheck on 2 MiB stack.
            let mut rec_src = String::with_capacity(6_000 * 32 + 64);
            rec_src.push_str("record Big-Rec = {\n");
            for i in 0..6_000 {
                rec_src.push_str(&format!("  f{i} :: Int,\n"));
            }
            rec_src.push_str("}\nr = Big-Rec {\n");
            for i in 0..6_000 {
                rec_src.push_str(&format!("  f{i} = {i},\n"));
            }
            rec_src.push_str("}\nr.f5999\n");
            let bc_rec = compile_standalone(&rec_src)
                .expect("R13-C5 6,000-field record must compile on 2 MiB stack");
            let val_rec = Host::sandbox(500_000)
                .run_bytecode(bc_rec)
                .expect("R13-C5 6,000-field record must evaluate");
            assert_eq!(val_rec, Data::Integer(5999));

            // 4. End-to-end 10,000-tag effect alias typecheck on 2 MiB stack.
            let mut eff_src = String::with_capacity(10_000 * 24 + 256);
            for i in 0..10_000 {
                eff_src.push_str(&format!("effect E{i}\n"));
            }
            eff_src.push_str("f :: () -> Int can (");
            for i in 0..10_000 {
                if i > 0 {
                    eff_src.push_str(", ");
                }
                eff_src.push_str(&format!("E{i}"));
            }
            eff_src.push_str(")\nf = () -> 1\n0\n");
            let bc_eff = compile_standalone(&eff_src)
                .expect("R13-C5 10,000-tag effect row must compile on 2 MiB stack");
            let val_eff = Host::sandbox(500_000)
                .run_bytecode(bc_eff)
                .expect("R13-C5 10,000-tag effect row must evaluate");
            assert_eq!(val_eff, Data::Integer(0));
        })
        .expect("spawn r13-c5-2mib-stack thread");
    c5_handle
        .join()
        .expect("R13-C5 2 MiB stack thread must finish without stack overflow");

    // --- R13-M1 / R14-M2: Sub-second `r.f0 .. r.f5999` open record-constraint projection ---
    let mut r13_m1_src = String::with_capacity(6_000 * 16 + 64);
    r13_m1_src.push_str("f = r -> do\n");
    for i in 0..6_000 {
        r13_m1_src.push_str(&format!("  _ = r.f{i}\n"));
    }
    r13_m1_src.push_str("  1\nend\n1\n");
    let t_m1 = Instant::now();
    let bc_m1 = compile_standalone(&r13_m1_src)
        .expect("R13-M1 / R14-M2 6,000 field projections must compile cleanly");
    assert!(
        t_m1.elapsed().as_secs() < 2,
        "R13-M1 6,000 field projections must finish sub-second, took {:?}",
        t_m1.elapsed()
    );
    assert_eq!(
        Host::sandbox(500_000)
            .run_bytecode(bc_m1)
            .expect("R13-M1 / R14-M2 6,000 field projections must evaluate"),
        Data::Integer(1)
    );

    // --- R13-M2: Pre-debit `canonical_type_defs` export cost before `.to_portable()` ---
    let big_str_lit: String = "a".repeat(256 * 1024);
    let mut m2_src = String::with_capacity(262_144 + 8192);
    m2_src.push_str("@pub { ");
    for i in 0..64 {
        if i > 0 {
            m2_src.push_str(", ");
        }
        m2_src.push_str(&format!("m{i}"));
    }
    m2_src.push_str(" }\n");
    m2_src.push_str(&format!(
        "type Private-Big = \"{big_str_lit}\" | \"b\" where _ -> true\n"
    ));
    for i in 0..64 {
        m2_src.push_str(&format!(
            "m{i} = mod do\n  @pub {{ Alias-Big }}\n  type Alias-Big = Private-Big\nend\n"
        ));
    }
    let m2_root = Module::from_parts(
        Source::named("use c0.{ m0 }\n0\n", "main.kk"),
        vec![Module::from_parts(Source::named(&m2_src, "c0.kk"), Vec::new()).with_name("c0")],
    );
    let mut m2_cache = ModuleCache::new();
    let t_m2 = Instant::now();
    let res_m2 = compile_module_with_prelude_cache(&m2_root, &mut m2_cache);
    assert!(
        t_m2.elapsed().as_secs() < 5,
        "R13-M2 pre-debited internal_contract_defs export must finish quickly, took {:?}",
        t_m2.elapsed()
    );
    let err_m2 = res_m2.expect_err("R13-M2 oversized internal_contract_defs export must reject cleanly");
    assert!(
        format!("{err_m2}").contains("complexity limit"),
        "R13-M2 expected complexity limit error, got: {err_m2}"
    );

    // --- R13-L1: WAM-trailed `dead_mod_syms` and `contract_sym_to_qname` rollback ---
    let r13_l1_src = r#"
run = (x :: Int) -> do
    val :: String | Int
    val = do
        m = mod do
            @pub { Pos }
            type Pos = Int where n -> n > 0
        end
        use m.{ Pos }
        p :: Pos
        p = x
        p + 1
    end
    val
end
run 4
"#;
    let bc_l1 = compile_standalone(r13_l1_src)
        .expect("R13-L1 speculative union rollback over inner contract mod must compile");
    assert_eq!(
        Host::sandbox(500_000).run_bytecode(bc_l1).unwrap(),
        Data::Integer(5)
    );
    let r13_l1_bad = r13_l1_src.replace("run 4", "run (-4)");
    let bc_l1_bad = compile_standalone(&r13_l1_bad)
        .expect("R13-L1 speculative union rollback negative case must compile");
    assert!(
        Host::sandbox(500_000).run_bytecode(bc_l1_bad).is_err(),
        "R13-L1 contract must remain enforced after speculative union rollback"
    );
}

#[test]
fn wave9b_r13_h1_h2_h3_regex_ltm_trailing_sep_barrier_and_alloc_regressions() {
    use kikkoscript_common::regex::{
        parse_grammar_spans, CompiledGrammar, GrammarOptions, ParseErrorKind, RegexFlags,
        RegexProgram, RegexRuntimeError,
    };
    use std::collections::BTreeMap;
    use std::path::Path;
    use std::sync::Arc;

    let check_grammar_parity = |rules: &[(&str, &str, bool)],
                                entry: &str,
                                input: &str,
                                expected: Option<usize>,
                                label: &str| {
        let mut g = BTreeMap::new();
        for &(name, pat, ratchet) in rules {
            let flags = RegexFlags {
                ratchet,
                ..RegexFlags::default()
            };
            g.insert(
                name.to_string(),
                Arc::new(
                    RegexProgram::compile(pat, flags)
                        .unwrap_or_else(|e| panic!("compile {name} ({label}): {e:?}")),
                ),
            );
        }
        let cg = CompiledGrammar::compile(g.clone())
            .unwrap_or_else(|e| panic!("CompiledGrammar ({label}): {e:?}"));
        let mut b_unc = 500_000usize;
        let (r_unc, _) =
            parse_grammar_spans(&g, entry, input, GrammarOptions::default(), &mut b_unc, false);
        let mut b_cmp = 500_000usize;
        let r_cmp = cg.parse_spans(entry, input, GrammarOptions::default(), &mut b_cmp);
        match expected {
            Some(exp_end) => {
                let u = r_unc.unwrap_or_else(|e| panic!("uncompiled failed ({label}): {e:?}"));
                let c = r_cmp.unwrap_or_else(|e| panic!("compiled failed ({label}): {e:?}"));
                assert_eq!((u.start, u.end), (0, exp_end), "uncompiled span ({label})");
                assert_eq!((c.start, c.end), (0, exp_end), "compiled span ({label})");
            }
            None => {
                assert!(r_unc.is_err(), "uncompiled expected no match ({label}): {r_unc:?}");
                assert!(r_cmp.is_err(), "compiled expected no match ({label}): {r_cmp:?}");
            }
        }
    };

    // --- R13-H1: Preserve intermediate `trailing_sep` (`%%`) candidates in `probe_seq_declarative` ---
    check_grammar_parity(
        &[("top", r#""a"+ %% "b" "ac" | "z""#, false)],
        "top",
        "abac",
        Some(4),
        "R13-H1 #1 deterministic trailing_sep intermediate candidate vs z",
    );
    check_grammar_parity(
        &[("top", r#""a"+ %% "b" "ac" | "aba""#, false)],
        "top",
        "abac",
        Some(4),
        "R13-H1 #2 deterministic trailing_sep intermediate candidate beats aba",
    );
    check_grammar_parity(
        &[("top", r#"[ "a" | "aa" ]+ %% "b" "ac" | "aba""#, false)],
        "top",
        "abac",
        Some(4),
        "R13-H1 #3 ambiguous CPS-DFS trailing_sep intermediate candidate beats aba",
    );

    // --- R13-H2: Record non-cut `terminated` barrier on procedural `sep` for non-ratchet greedy `%` ---
    check_grammar_parity(
        &[("top", r#""a"+ % [ "b" || "bb" ] "c" | "z""#, false)],
        "top",
        "abac",
        Some(4),
        "R13-H2 #1 probe_seq_declarative non-cut procedural sep barrier on abac",
    );
    check_grammar_parity(
        &[("top", r#"[ "a" | "aa" ]+ % [ "b" || "bb" ] "c" | "z""#, false)],
        "top",
        "abac",
        Some(4),
        "R13-H2 #2 probe_quant_greedy_dfs_root non-cut procedural sep barrier on abac",
    );
    check_grammar_parity(
        &[
            ("sub", r#""a"+ % [ "b" || "bb" ]"#, false),
            ("TOP", r#"<sub> "c" | "z""#, false),
        ],
        "TOP",
        "abac",
        Some(4),
        "R13-H2 #3 probe_declarative_prefix subrule non-cut procedural sep barrier on abac",
    );
    // R4-H3 / R5-H2 controls: procedural `sep` barrier must NEVER credit `after_sep` when `!trailing_sep`.
    check_grammar_parity(
        &[("top", r#""a"+ % [ "b" || "bb" ] "x" | "ab""#, false)],
        "top",
        "ab",
        Some(2),
        "R13-H2 control R4-H3/R5-H2 never credit after_sep in probe_seq_declarative",
    );
    check_grammar_parity(
        &[
            ("sub", r#""a"+ % [ "b" || "bb" ]"#, false),
            ("TOP", r#"<sub> "x" | "ab""#, false),
        ],
        "TOP",
        "ab",
        Some(2),
        "R13-H2 control R4-H3/R5-H2 never credit after_sep in probe_declarative_prefix",
    );

    // End-to-end KikkoScript `grammar do ... end` parity check across ALL 6 Panel B R13-H1/H2 cases.
    let r13_grammar_script = r#"
g-h1-1 = grammar do
    regex top { "a"+ %% "b" "ac" | "z" }
end
g-h1-2 = grammar do
    regex top { "a"+ %% "b" "ac" | "aba" }
end
g-h1-3 = grammar do
    regex top { [ "a" | "aa" ]+ %% "b" "ac" | "aba" }
end
g-h2-1 = grammar do
    regex top { "a"+ % [ "b" || "bb" ] "c" | "z" }
end
g-h2-2 = grammar do
    regex top { [ "a" | "aa" ]+ % [ "b" || "bb" ] "c" | "z" }
end
g-h2-3 = grammar do
    regex sub { "a"+ % [ "b" || "bb" ] }
    regex TOP { <sub> "c" | "z" }
end
parse-text = g -> entry -> s -> match grammar-parse-result g entry s do
    | Ok (Parse-Node { text, .. }) -> text
    | Err _ -> "err"
end
[
    parse-text g-h1-1 "top" "abac",
    parse-text g-h1-2 "top" "abac",
    parse-text g-h1-3 "top" "abac",
    parse-text g-h2-1 "top" "abac",
    parse-text g-h2-2 "top" "abac",
    parse-text g-h2-3 "TOP" "abac",
]
"#;
    let bc_r13 = Host::sandbox(500_000)
        .compile_bytecode(Source::new(r13_grammar_script, Path::new("r13_ltm.kk")))
        .expect("R13 grammar script must compile");
    let res_r13 = Host::sandbox(500_000)
        .run_bytecode(bc_r13)
        .expect("R13 grammar script must run");
    assert_eq!(
        res_r13,
        Data::list(vec![
            Data::string("abac"),
            Data::string("abac"),
            Data::string("abac"),
            Data::string("abac"),
            Data::string("abac"),
            Data::string("abac"),
        ])
    );

    // --- R13-H3: Enforce `max_alloc_bytes` across regex CPS-DFS LTM ---
    // 1. Nested ambiguous greedy quantifier under tight 64 KiB `max_alloc_bytes`.
    let h3_nested_pat = r#"[ [ "a" | "aa" ]+ ]+ "z" | "y""#;
    let h3_nested_prog = Arc::new(
        RegexProgram::compile(h3_nested_pat, RegexFlags::default())
            .expect("R13-H3 nested greedy quantifier must compile"),
    );
    let h3_input: String = "a".repeat(48);
    let mut step_b1 = 5_000_000usize;
    let r_h3_nested = h3_nested_prog.match_at_bounded(&h3_input, 0, &mut step_b1, 64 * 1024);
    assert!(
        matches!(r_h3_nested, Err(RegexRuntimeError::OutputLimitExceeded(_))),
        "R13-H3 nested greedy quantifier under 64 KiB must halt with OutputLimitExceeded, got: {r_h3_nested:?}"
    );

    // 2. Same nested ambiguous greedy quantifier inside a grammar rule under 64 KiB `max_alloc_bytes`
    //    across both uncompiled `parse_grammar_spans` and `CompiledGrammar`.
    let mut h3_g = BTreeMap::new();
    h3_g.insert(
        "tail".to_string(),
        Arc::new(RegexProgram::compile(r#""z""#, RegexFlags::default()).unwrap()),
    );
    h3_g.insert(
        "top".to_string(),
        Arc::new(
            RegexProgram::compile(r#"[ [ "a" | "aa" ]+ ]+ <tail> | "y""#, RegexFlags::default())
                .unwrap(),
        ),
    );
    let h3_cg = CompiledGrammar::compile(h3_g.clone()).expect("R13-H3 CompiledGrammar");
    let tight_opts = GrammarOptions {
        max_alloc_bytes: 64 * 1024,
        ..GrammarOptions::default()
    };
    let mut b_unc = 5_000_000usize;
    let (r_h3_unc, _) =
        parse_grammar_spans(&h3_g, "top", &h3_input, tight_opts, &mut b_unc, false);
    assert!(
        matches!(&r_h3_unc, Err(e) if e.kind == ParseErrorKind::OutputLimit),
        "R13-H3 uncompiled grammar under 64 KiB must halt with OutputLimit, got: {r_h3_unc:?}"
    );
    let mut b_cmp = 5_000_000usize;
    let r_h3_cmp = h3_cg.parse_spans("top", &h3_input, tight_opts, &mut b_cmp);
    assert!(
        matches!(&r_h3_cmp, Err(e) if e.kind == ParseErrorKind::OutputLimit),
        "R13-H3 compiled grammar under 64 KiB must halt with OutputLimit, got: {r_h3_cmp:?}"
    );
}

#[test]
fn wave9b_r14_c1_c2_c3_h1_h2_m1_m2_l1_l2_regressions() {
    use kikkoscript::{Data, Host, Session};
    use std::time::Instant;

    fn compile_standalone(src: &str) -> Result<HostBytecode, kikkoscript::host::HostError> {
        Host::sandbox(500_000).compile_bytecode(Source::source(src))
    }

    let run_checked = |src: &str, label: &str| -> Data {
        let bc = compile_standalone(src)
            .unwrap_or_else(|e| panic!("{label} must compile cleanly, got: {e}"));
        Host::sandbox(1_000_000)
            .run_bytecode(bc)
            .unwrap_or_else(|e| panic!("{label} must run cleanly, got: {e}"))
    };

    let expect_contract_failed = |src: &str, label: &str| {
        let bc = compile_standalone(src)
            .unwrap_or_else(|e| panic!("{label} must compile cleanly, got: {e}"));
        let err = Host::sandbox(1_000_000)
            .run_bytecode(bc)
            .expect_err(&format!("{label} must raise :std/contract-failed at runtime"));
        let msg = format!("{err}");
        assert!(
            msg.contains("contract-failed") || msg.contains("Contract"),
            "{label} expected :std/contract-failed runtime error, got: {msg}"
        );
    };

    // --- R14-C1: Shared visited, HashSet<u64> escaping_tags, and unify_steps metering ---
    // 1. Panel A OOM reproducer: M=300 mut vars referencing F=300 1000-byte effect tags.
    let long_prefix: String = "A".repeat(996);
    let mut c1_oom_src = String::with_capacity(400_000);
    for i in 0..300 {
        c1_oom_src.push_str(&format!("effect E{i:03}{long_prefix}\n"));
    }
    c1_oom_src.push_str("f = () -> do\n");
    for i in 0..300 {
        c1_oom_src.push_str(&format!("  _ = E{i:03}{long_prefix} ()\n"));
    }
    c1_oom_src.push_str("  1\nend\n");
    for i in 0..300 {
        c1_oom_src.push_str(&format!("mut m{i} = f\n"));
    }
    c1_oom_src.push_str("do\n  effect Local-E\n  1\nend\n");
    let t_c1_oom = Instant::now();
    let res_c1_oom = compile_standalone(&c1_oom_src);
    assert!(
        t_c1_oom.elapsed().as_secs() < 5,
        "R14-C1 OOM reproducer must finish rapidly, took {:?}",
        t_c1_oom.elapsed()
    );
    match res_c1_oom {
        Ok(bc) => {
            assert_eq!(
                Host::sandbox(500_000).run_bytecode(bc).unwrap(),
                Data::Integer(1)
            );
        }
        Err(e) => {
            let msg = format!("{e}");
            assert!(
                msg.contains("complexity limit"),
                "R14-C1 OOM reproducer unexpected error: {msg}"
            );
        }
    }

    // 2. Panel A cubic CPU reproducer: M=200 mut vars, F=500 fields, B=200 local effect blocks.
    let mut c1_cpu_src = String::with_capacity(200_000);
    c1_cpu_src.push_str("r = mod do\n  @pub { ");
    for i in 0..500 {
        if i > 0 {
            c1_cpu_src.push_str(", ");
        }
        c1_cpu_src.push_str(&format!("f{i}"));
    }
    c1_cpu_src.push_str(" }\n");
    for i in 0..500 {
        c1_cpu_src.push_str(&format!("  f{i} = {i}\n"));
    }
    c1_cpu_src.push_str("end\n");
    for i in 0..200 {
        c1_cpu_src.push_str(&format!("mut m{i} = r\n"));
    }
    for i in 0..200 {
        c1_cpu_src.push_str(&format!("_ = do\n  effect Local-B{i}\n  1\nend\n"));
    }
    c1_cpu_src.push_str("1\n");
    let t_c1_cpu = Instant::now();
    let res_c1_cpu = compile_standalone(&c1_cpu_src);
    assert!(
        t_c1_cpu.elapsed().as_secs() < 5,
        "R14-C1 cubic CPU reproducer must finish rapidly without hanging, took {:?}",
        t_c1_cpu.elapsed()
    );
    match res_c1_cpu {
        Ok(bc) => {
            assert_eq!(
                Host::sandbox(500_000).run_bytecode(bc).unwrap(),
                Data::Integer(1)
            );
        }
        Err(e) => {
            let msg = format!("{e}");
            assert!(
                msg.contains("complexity limit"),
                "R14-C1 cubic CPU reproducer unexpected error: {msg}"
            );
        }
    }

    // 3. Shared-TyVar positive control: 50 `mut` aliases sharing a record-constrained parameter
    //    plus 20 local effect blocks succeed rapidly via shared `visited`.
    let mut c1_shared_src = String::with_capacity(8_192);
    c1_shared_src.push_str("g = r -> do\n");
    for i in 0..50 {
        c1_shared_src.push_str(&format!("  _ = r.f{i}\n"));
    }
    for i in 0..50 {
        c1_shared_src.push_str(&format!("  mut m{i} = r\n"));
    }
    for i in 0..20 {
        c1_shared_src.push_str(&format!("  _ = do\n    effect Local-S{i}\n    1\n  end\n"));
    }
    c1_shared_src.push_str("  1\nend\n1\n");
    assert_eq!(
        run_checked(&c1_shared_src, "R14-C1 shared TyVar pre_mut_syms positive control"),
        Data::Integer(1)
    );

    // --- R14-C2: Polarity-aware Ty::EffectHandle collection ---
    // 1. Panel B `record Sink a b = { h :: [a], set :: b -> () }` open RecordConstraint bypass.
    let c2_sink_rc = r#"
record Sink a b = { h :: [a], set :: b -> () }
leak = do
    effect Secret
    r -> do
        _ = if false then [Secret] else r.h
        r.set (() -> Secret ())
        ()
    end
end
0
"#;
    let err_c2_sink_rc = compile_standalone(c2_sink_rc)
        .expect_err("R14-C2 open RecordConstraint contravariant handle bypass must be rejected");
    assert!(
        format!("{err_c2_sink_rc}").contains("escapes its declaring scope"),
        "R14-C2 expected escape error for Sink RecordConstraint bypass, got: {err_c2_sink_rc}"
    );

    // 2. Direct contravariant nominal `Sink` return bypass.
    let c2_sink_named = r#"
record Sink a b = { h :: [a], set :: b -> () }
leak = do
    effect Secret
    s = Sink {
        h = [],
        set = x -> do
            _ = if false then Secret else x
            ()
        end,
    }
    (s, () -> Secret ())
end
0
"#;
    let err_c2_sink_named = compile_standalone(c2_sink_named)
        .expect_err("R14-C2 contravariant named Sink handle bypass must be rejected");
    assert!(
        format!("{err_c2_sink_named}").contains("escapes its declaring scope"),
        "R14-C2 expected escape error for contravariant Sink bypass, got: {err_c2_sink_named}"
    );

    // 3. Panel B `Ty::Function::arg` `(sink, thunk)` bypass.
    let c2_fn_arg = r#"
leak = do
    effect Secret
    sink = h -> do
        _ = if false then Secret else h
        ()
    end
    (sink, () -> Secret ())
end
0
"#;
    let err_c2_fn_arg = compile_standalone(c2_fn_arg)
        .expect_err("R14-C2 Ty::Function::arg (sink, thunk) bypass must be rejected");
    assert!(
        format!("{err_c2_fn_arg}").contains("escapes its declaring scope"),
        "R14-C2 expected escape error for (sink, thunk) bypass, got: {err_c2_fn_arg}"
    );

    // 4. Double-negated callback bypass (`((EffectHandle Secret -> ()) -> (), thunk)`).
    let c2_double_neg = r#"
leak = do
    effect Secret
    f = cb -> do
        _ = if false then cb Secret else ()
        ()
    end
    (f, () -> Secret ())
end
0
"#;
    let err_c2_double_neg = compile_standalone(c2_double_neg)
        .expect_err("R14-C2 double-negated callback bypass must be rejected");
    assert!(
        format!("{err_c2_double_neg}").contains("escapes its declaring scope"),
        "R14-C2 expected escape error for double-negated callback bypass, got: {err_c2_double_neg}"
    );

    // 5. Bivariant phantom and Invariant ADT parameter bypasses.
    let c2_inv = r#"
type Inv a = | Inv (a -> a)
leak1 = do
    effect Secret
    i = Inv (x -> do
        _ = if false then Secret else x
        x
    end)
    (i, () -> Secret ())
end
0
"#;
    let err_c2_inv = compile_standalone(c2_inv)
        .expect_err("R14-C2 invariant ADT handle bypass must be rejected");
    assert!(
        format!("{err_c2_inv}").contains("escapes its declaring scope"),
        "R14-C2 expected escape error for invariant ADT bypass, got: {err_c2_inv}"
    );

    let c2_phantom = r#"
type Phantom a = | Phantom
mk :: a -> Phantom a
mk = _ -> Phantom
leak2 = do
    effect Secret
    (mk Secret, () -> Secret ())
end
0
"#;
    let err_c2_phantom = compile_standalone(c2_phantom)
        .expect_err("R14-C2 bivariant phantom ADT handle bypass must be rejected");
    assert!(
        format!("{err_c2_phantom}").contains("escapes its declaring scope"),
        "R14-C2 expected escape error for bivariant phantom ADT bypass, got: {err_c2_phantom}"
    );

    // 6. Positive controls: `(Secret, () -> Secret ())` and `Some (Secret, () -> Secret ())`.
    let c2_pos = r#"
p1 = do
    effect Secret
    (Secret, () -> Secret ())
end
(h1, t1) = p1
v1 = handle (t1 ()) with k do
    | h1 () -> k.resume 10
end
p2 = do
    effect Secret
    Some (Secret, () -> Secret ())
end
v2 = match p2 do
    | Some (h2, t2) -> handle (t2 ()) with k do
        | h2 () -> k.resume 32
    end
    | None -> 0
end
v1 + v2
"#;
    assert_eq!(run_checked(c2_pos, "R14-C2 positive controls"), Data::Integer(42));

    // --- R14-C3: Deduplicate boundary contracts by qualified_name, not bare name ---
    // 1. Panel B counterexample #1: `m1.Pos` -> `type Pos = M1Pos where x -> x < 10`.
    let c3_pos_ok = r#"
m1 = mod do
    @pub { Pos }
    type Pos = Int where x -> x > 0
end
use m1.{ Pos as M1Pos }
type Pos = M1Pos where x -> x < 10
x :: Pos
x = 5
x
"#;
    assert_eq!(run_checked(c3_pos_ok, "R14-C3 Pos valid"), Data::Integer(5));

    let c3_pos_fail_upper = r#"
m1 = mod do
    @pub { Pos }
    type Pos = Int where x -> x > 0
end
use m1.{ Pos as M1Pos }
type Pos = M1Pos where x -> x < 10
x :: Pos
x = 100
x
"#;
    expect_contract_failed(c3_pos_fail_upper, "R14-C3 Pos x=100 upper bound");

    let c3_pos_fail_lower = r#"
m1 = mod do
    @pub { Pos }
    type Pos = Int where x -> x > 0
end
use m1.{ Pos as M1Pos }
type Pos = M1Pos where x -> x < 10
x :: Pos
x = -1
x
"#;
    expect_contract_failed(c3_pos_fail_lower, "R14-C3 Pos x=-1 base bound");

    // 2. Panel B counterexample #2: `m1.R` -> `type R = M1R where r -> r.x < 10`.
    let c3_rec_ok = r#"
m1 = mod do
    @pub { R }
    record R = { x :: Int } where r -> r.x > 0
end
use m1.{ R as M1R }
type R = M1R where r -> r.x < 10
v :: R
v = M1R { x = 5 }
v.x
"#;
    assert_eq!(run_checked(c3_rec_ok, "R14-C3 Record R valid"), Data::Integer(5));

    let c3_rec_fail_upper = r#"
m1 = mod do
    @pub { R }
    record R = { x :: Int } where r -> r.x > 0
end
use m1.{ R as M1R }
type R = M1R where r -> r.x < 10
v :: R
v = M1R { x = 100 }
v.x
"#;
    expect_contract_failed(c3_rec_fail_upper, "R14-C3 Record R x=100 upper bound");

    let c3_rec_fail_lower = r#"
m1 = mod do
    @pub { R }
    record R = { x :: Int } where r -> r.x > 0
end
use m1.{ R as M1R }
type R = M1R where r -> r.x < 10
v :: R
v = M1R { x = -1 }
v.x
"#;
    expect_contract_failed(c3_rec_fail_lower, "R14-C3 Record R x=-1 base bound");

    // 3. Cross-module `m2` refining `m1.Pos` into `m2.Pos`.
    let c3_cross_ok = r#"
m1 = mod do
    @pub { Pos }
    type Pos = Int where x -> x > 0
end
m2 = mod do
    @pub { Pos }
    use m1.{ Pos as M1Pos }
    type Pos = M1Pos where x -> x < 10
end
use m2.{ Pos }
x :: Pos
x = 5
x
"#;
    assert_eq!(run_checked(c3_cross_ok, "R14-C3 cross-module m2.Pos valid"), Data::Integer(5));

    let c3_cross_fail_upper = r#"
m1 = mod do
    @pub { Pos }
    type Pos = Int where x -> x > 0
end
m2 = mod do
    @pub { Pos }
    use m1.{ Pos as M1Pos }
    type Pos = M1Pos where x -> x < 10
end
use m2.{ Pos }
x :: Pos
x = 100
x
"#;
    expect_contract_failed(c3_cross_fail_upper, "R14-C3 cross-module m2.Pos x=100");

    let c3_cross_fail_lower = r#"
m1 = mod do
    @pub { Pos }
    type Pos = Int where x -> x > 0
end
m2 = mod do
    @pub { Pos }
    use m1.{ Pos as M1Pos }
    type Pos = M1Pos where x -> x < 10
end
use m2.{ Pos }
x :: Pos
x = -1
x
"#;
    expect_contract_failed(c3_cross_fail_lower, "R14-C3 cross-module m2.Pos x=-1");

    // 4. Local block shadowing of root `type Pos`.
    let c3_shadow_fail = r#"
type Pos = Int where x -> x > 0
do
    type Pos = Int where x -> x < 10
    x :: Pos
    x = 100
    x
end
"#;
    expect_contract_failed(c3_shadow_fail, "R14-C3 shadowed local Pos x=100");

    // --- R14-H1: Arm-scoped contract/impl/use declarations must not leak into ModulePubContext ---
    // 1. Top-level conditional contract + subsequent `sub = mod do ... end`.
    let h1_top_cond = r#"
_ = if false then do
    type Pos = Int where x -> x > 0
    1
end else 0
sub = mod do
    @pub { y }
    y = 1
end
sub.y
"#;
    assert_eq!(
        run_checked(h1_top_cond, "R14-H1 top-level conditional contract + sub"),
        Data::Integer(1)
    );

    // 2. Module-level conditional contract.
    let h1_mod_cond = r#"
m = mod do
    @pub { y }
    _ = if false then do
        type Pos = Int where x -> x > 0
        1
    end else 0
    y = 2
end
m.y
"#;
    assert_eq!(
        run_checked(h1_mod_cond, "R14-H1 module-level conditional contract"),
        Data::Integer(2)
    );

    // 3. Module-level conditional `impl`.
    let h1_mod_impl = r#"
trait Tag a do
    tag :: a -> Int
end
m = mod do
    @pub { y }
    _ = if false then do
        impl Tag for Int do
            tag = x -> x + 1
        end
        1
    end else 0
    y = 3
end
m.y
"#;
    assert_eq!(
        run_checked(h1_mod_impl, "R14-H1 module-level conditional impl"),
        Data::Integer(3)
    );

    // 4. Conditional `use m0.{ Pos }` + subsequent `sub`.
    let h1_cond_use = r#"
m0 = mod do
    @pub { Pos }
    type Pos = Int where x -> x > 0
end
_ = if false then do
    use m0.{ Pos }
    p :: Pos
    p = 1
    p
end else 0
sub = mod do
    @pub { y }
    y = 4
end
sub.y
"#;
    assert_eq!(
        run_checked(h1_cond_use, "R14-H1 conditional use m0.{ Pos } + sub"),
        Data::Integer(4)
    );

    // 5. `match` arm contract + subsequent `sub`.
    let h1_match_arm = r#"
_ = match 0 do
    | 1 -> do
        type Pos = Int where x -> x > 0
        1
    end
    | _ -> 0
end
sub = mod do
    @pub { y }
    y = 5
end
sub.y
"#;
    assert_eq!(
        run_checked(h1_match_arm, "R14-H1 match arm contract + sub"),
        Data::Integer(5)
    );

    // 6. `if/else` where BOTH branches declare a local contract and return a `mod` (tested both ways).
    let h1_both_branches = r#"
pick = flag -> if flag then do
    type Pos = Int where x -> x > 0
    mod do
        @pub { v }
        p :: Pos
        p = 10
        v = p
    end
end else do
    type Neg = Int where x -> x < 0
    mod do
        @pub { v }
        n :: Neg
        n = -20
        v = n
    end
end
(pick true).v + (pick false).v
"#;
    assert_eq!(
        run_checked(h1_both_branches, "R14-H1 if/else both branches declare contract + return mod"),
        Data::Integer(-10)
    );

    // 7. Wildcard `use m0.{..}` inside an `if` arm + subsequent `sub`, and `@pub` inside arm rejected.
    let h1_cond_wildcard_use = r#"
m0 = mod do
    @pub { Pos }
    type Pos = Int where x -> x > 0
end
_ = if false then do
    use m0.{..}
    p :: Pos
    p = 1
    p
end else 0
sub = mod do
    @pub { y }
    y = 6
end
sub.y
"#;
    assert_eq!(
        run_checked(h1_cond_wildcard_use, "R14-H1 conditional wildcard use m0.{..} + sub"),
        Data::Integer(6)
    );

    let h1_arm_pub_err = compile_standalone(
        r#"
m = mod do
    _ = if true then do
        @pub { x }
        x = 1
    end else 0
    1
end
m
"#,
    )
    .expect_err("R14-H1 @pub inside if arm must be rejected");
    assert!(
        format!("{h1_arm_pub_err}").contains("module top level"),
        "R14-H1 expected module top level error for @pub in arm, got: {h1_arm_pub_err}"
    );

    // --- R14-H2: Remove check_sym from upcoming_contracts before walking its own where predicate ---
    // 1. Type contract with inline `mod do ... end` inside `where`.
    let h2_type_ok = r#"
type Pos = Int where do
    sub = mod do
        @pub { y }
        y = 1
    end
    x -> x > sub.y - 1
end
x :: Pos
x = 5
x
"#;
    assert_eq!(run_checked(h2_type_ok, "R14-H2 type where inline mod valid"), Data::Integer(5));

    let h2_type_fail = r#"
type Pos = Int where do
    sub = mod do
        @pub { y }
        y = 1
    end
    x -> x > sub.y - 1
end
x :: Pos
x = -5
x
"#;
    expect_contract_failed(h2_type_fail, "R14-H2 type where inline mod x=-5");

    // 2. Record contract with inline `mod do ... end` inside `where`.
    let h2_rec_ok = r#"
record Pos = { x :: Int } where do
    sub = mod do
        @pub { y }
        y = 1
    end
    r -> r.x > sub.y - 1
end
(Pos { x = 5 }).x
"#;
    assert_eq!(run_checked(h2_rec_ok, "R14-H2 record where inline mod valid"), Data::Integer(5));

    let h2_rec_fail = r#"
record Pos = { x :: Int } where do
    sub = mod do
        @pub { y }
        y = 1
    end
    r -> r.x > sub.y - 1
end
(Pos { x = -5 }).x
"#;
    expect_contract_failed(h2_rec_fail, "R14-H2 record where inline mod x=-5");

    // 3. Inline mod inside `where` followed by a later top-level contract.
    let h2_with_later = r#"
type Pos = Int where do
    sub = mod do
        @pub { y }
        y = 1
    end
    x -> x > sub.y - 1
end
type Small = Int where x -> x < 10
a :: Pos
a = 5
b :: Small
b = 7
a + b
"#;
    assert_eq!(run_checked(h2_with_later, "R14-H2 where inline mod with later contract"), Data::Integer(12));

    // --- R14-M1: Zero-clone two-phase clamp_levels_inner ---
    // 1. Real 4,095-char `opaque type T<4094 A's>` + 8,000-tuple (`mut r`) + 400 `mut m_i = r`.
    let long_type_name = format!("T{}", "A".repeat(4094));
    let mut m1_opaque_src = String::with_capacity(120_000);
    m1_opaque_src.push_str(&format!(
        "opaque type {long_type_name} = Int\nmk :: Int -> {long_type_name}\nmk = x -> x\nv = mk 1\nmut r = ("
    ));
    for i in 0..8000 {
        if i > 0 {
            m1_opaque_src.push_str(", ");
        }
        m1_opaque_src.push('v');
    }
    m1_opaque_src.push_str(")\n");
    for i in 0..400 {
        m1_opaque_src.push_str(&format!("mut m{i} = r\n"));
    }
    m1_opaque_src.push_str("1\n");
    let t_m1_opaque = Instant::now();
    let res_m1_opaque = compile_standalone(&m1_opaque_src);
    assert!(
        t_m1_opaque.elapsed().as_secs() < 5,
        "R14-M1 4095-char opaque + 8000-tuple + 400 mut must fail fast, took {:?}",
        t_m1_opaque.elapsed()
    );
    let err_m1_opaque = res_m1_opaque.expect_err("R14-M1 4095-char opaque 8000-tuple must hit complexity limit");
    assert!(
        format!("{err_m1_opaque}").contains("complexity limit"),
        "R14-M1 4095-char opaque expected complexity limit error, got: {err_m1_opaque}"
    );

    // 2. 3,000-field `@pub` `mod` record + 1,000 `mut m_i = r`.
    let mut m1_rec_src = String::with_capacity(200_000);
    m1_rec_src.push_str("r = mod do\n  @pub { ");
    for i in 0..3000 {
        if i > 0 {
            m1_rec_src.push_str(", ");
        }
        m1_rec_src.push_str(&format!("f{i}"));
    }
    m1_rec_src.push_str(" }\n");
    for i in 0..3000 {
        m1_rec_src.push_str(&format!("  f{i} = {i}\n"));
    }
    m1_rec_src.push_str("end\n");
    for i in 0..1000 {
        m1_rec_src.push_str(&format!("mut m{i} = r\n"));
    }
    m1_rec_src.push_str("1\n");
    let t_m1_rec = Instant::now();
    let res_m1_rec = compile_standalone(&m1_rec_src);
    assert!(
        t_m1_rec.elapsed().as_secs() < 5,
        "R14-M1 3000-field mod + 1000 mut must fail fast, took {:?}",
        t_m1_rec.elapsed()
    );
    let err_m1_rec = res_m1_rec.expect_err("R14-M1 3000-field mod + 1000 mut must hit complexity limit");
    assert!(
        format!("{err_m1_rec}").contains("complexity limit"),
        "R14-M1 3000-field mod expected complexity limit error, got: {err_m1_rec}"
    );

    // 3. `mut v350..mut v0` 500-element tuple chain genuinely exercising `clamp_phase1_collect` worklist cap on `mut m = v0`.
    let mut m1_chain_src = String::with_capacity(600_000);
    m1_chain_src.push_str("mut v350 = 1\n");
    for i in (0..350).rev() {
        let next = i + 1;
        m1_chain_src.push_str(&format!("mut v{i} = ("));
        for j in 0..500 {
            if j > 0 {
                m1_chain_src.push_str(", ");
            }
            if j == 0 {
                m1_chain_src.push_str(&format!("v{next}"));
            } else {
                m1_chain_src.push('1');
            }
        }
        m1_chain_src.push_str(")\n");
    }
    m1_chain_src.push_str("mut m = v0\n1\n");
    let t_m1_chain = Instant::now();
    let res_m1_chain = compile_standalone(&m1_chain_src);
    assert!(
        t_m1_chain.elapsed().as_secs() < 5,
        "R14-M1 500-tuple chain must fail fast with bounded worklist, took {:?}",
        t_m1_chain.elapsed()
    );
    let err_m1_chain = res_m1_chain.expect_err("R14-M1 500-tuple chain must hit complexity limit");
    assert!(
        format!("{err_m1_chain}").contains("complexity limit"),
        "R14-M1 500-tuple chain expected complexity limit error, got: {err_m1_chain}"
    );

    // --- R14-M2: Skip redundant check_record_skolems_and_lower when levels did not decrease ---
    // 1. Generic `impl Dummy for [a]` populates `skolem_levels`, followed by `r.f0..r.f999` AND `r.f0..r.f5999`.
    for n_fields in [1_000usize, 6_000usize] {
        let mut m2_src = String::with_capacity(n_fields * 16 + 256);
        m2_src.push_str(
            "trait Dummy a do\n  dummy :: a -> Int\nend\nimpl Dummy for [a] do\n  dummy = _ -> 1\nend\nf = r -> do\n",
        );
        for i in 0..n_fields {
            m2_src.push_str(&format!("  _ = r.f{i}\n"));
        }
        m2_src.push_str("  1\nend\ndummy [1]\n");
        let t_m2 = Instant::now();
        let val_m2 = run_checked(
            &m2_src,
            &format!("R14-M2 generic impl + {n_fields} open record projections"),
        );
        assert!(
            t_m2.elapsed().as_secs() < 2,
            "R14-M2 {n_fields} open projections after generic impl must finish sub-second, took {:?}",
            t_m2.elapsed()
        );
        assert_eq!(val_m2, Data::Integer(1));
    }

    // 2. Same check inside `Session::with_prelude()` (prelude itself populates `skolem_levels`).
    let mut m2_sess_src = String::with_capacity(1_000 * 16 + 64);
    m2_sess_src.push_str("f = r -> do\n");
    for i in 0..1_000 {
        m2_sess_src.push_str(&format!("  _ = r.f{i}\n"));
    }
    m2_sess_src.push_str("  1\nend\n1\n");
    let mut sess = Session::with_prelude().expect("R14-M2 Session::with_prelude");
    let val_sess = sess
        .eval_str(&m2_sess_src)
        .expect("R14-M2 1,000 projections in Session::with_prelude must succeed");
    assert_eq!(val_sess, Data::Integer(1));

    // --- R14-L1: Linear O(S + C) wrap_forward_exported_contracts and O(log C) upcoming_contracts ---
    let mut l1_src = String::with_capacity(2_000 * 40 + 64);
    for i in 0..2_000 {
        l1_src.push_str(&format!("type C{i} = Int where x -> x > {i}\n"));
    }
    l1_src.push_str("v :: C1999\nv = 2000\nv\n");
    let t_l1 = Instant::now();
    let val_l1 = run_checked(&l1_src, "R14-L1 2,000 boundary contract declarations");
    assert!(
        t_l1.elapsed().as_secs() < 5,
        "R14-L1 2,000 contracts must compile in linear time, took {:?}",
        t_l1.elapsed()
    );
    assert_eq!(val_l1, Data::Integer(2000));
}

#[test]
fn wave9b_r15_c1_c2_c3_c4_c5_c6_h1_m1_m2_l1_regressions() {
    use kikkoscript::{Data, Host};
    use std::time::Instant;

    fn compile_standalone(src: &str) -> Result<HostBytecode, kikkoscript::host::HostError> {
        Host::sandbox(500_000).compile_bytecode(Source::source(src))
    }

    let run_checked = |src: &str, label: &str| -> Data {
        let bc = compile_standalone(src)
            .unwrap_or_else(|e| panic!("{label} must compile cleanly, got: {e}"));
        Host::sandbox(2_000_000)
            .run_bytecode(bc)
            .unwrap_or_else(|e| panic!("{label} must evaluate cleanly, got: {e}"))
    };
    let expect_escape_err = |src: &str, label: &str| {
        let err = compile_standalone(src)
            .expect_err(&format!("{label} must be rejected statically"));
        let msg = format!("{err}");
        assert!(
            msg.contains("escapes its declaring scope"),
            "{label} expected local effect escape error, got: {msg}"
        );
    };
    let expect_skolem_err = |src: &str, label: &str| {
        let err = compile_standalone(src)
            .expect_err(&format!("{label} must be rejected statically"));
        let msg = format!("{err}");
        assert!(
            msg.contains("cannot escape") || msg.contains("Rigid polymorphic"),
            "{label} expected rigid skolem escape error, got: {msg}"
        );
    };
    let expect_contract_failed = |src: &str, label: &str| {
        let bc = compile_standalone(src)
            .unwrap_or_else(|e| panic!("{label} must compile cleanly, got: {e}"));
        let err = Host::sandbox(1_000_000)
            .run_bytecode(bc)
            .expect_err(&format!("{label} must raise :std/contract-failed at runtime"));
        let msg = format!("{err}");
        assert!(
            msg.contains("contract-failed") || msg.contains("Contract"),
            "{label} expected :std/contract-failed runtime error, got: {msg}"
        );
    };

    // --- R15-C1: Unconditional product handle delivery (no algebraic double-negation or opaque wrappers) ---
    // 1. Double-negated callback ADT (`Contravariant.flip() == Covariant` bypass).
    expect_escape_err(
        r#"
type DoubleNeg a = | DN ((a -> ()) -> ())
leak = do
    effect Secret
    dn = DN (cb -> do
        _ = if false then cb Secret else ()
        ()
    end)
    (dn, () -> Secret ())
end
0
"#,
        "R15-C1 DoubleNeg callback ADT bypass",
    );

    // 2. Double-negated type ADT (`not (not a)` bypass).
    expect_escape_err(
        r#"
type DNeg a = | DNeg (not (not a))
leak = do
    effect Secret
    d = DNeg (if false then Secret else Secret)
    (d, () -> Secret ())
end
0
"#,
        "R15-C1 DNeg not (not a) ADT bypass",
    );

    // 3. Sealed `opaque type Box a = a`.
    expect_escape_err(
        r#"
m = mod do
    @pub { Box, mk }
    opaque type Box a = a
    mk :: a -> Box a
    mk = x -> x
end
leak = do
    effect Secret
    (m.mk Secret, () -> Secret ())
end
0
"#,
        "R15-C1 sealed opaque type alias wrapper bypass",
    );

    // 4. Sealed `opaque type SealedBox a = | SealedBox a`.
    expect_escape_err(
        r#"
m = mod do
    @pub { SealedBox, mk }
    opaque type SealedBox a = | SealedBox a
    mk :: a -> SealedBox a
    mk = x -> SealedBox x
end
leak = do
    effect Secret
    (m.mk Secret, () -> Secret ())
end
0
"#,
        "R15-C1 sealed opaque 1-ctor ADT wrapper bypass",
    );

    // 5. Sealed `opaque record SealedRec a = { h :: a }`.
    expect_escape_err(
        r#"
m = mod do
    @pub { SealedRec, mk }
    opaque record SealedRec a = { h :: a }
    mk :: a -> SealedRec a
    mk = x -> SealedRec { h = x }
end
leak = do
    effect Secret
    (m.mk Secret, () -> Secret ())
end
0
"#,
        "R15-C1 sealed opaque record wrapper bypass",
    );

    // 6. Defining-module opaque alias escaping via `@pub` function before sealing.
    expect_escape_err(
        r#"
m = mod do
    @pub { Box, leak }
    opaque type Box a = a
    mk :: a -> Box a
    mk = x -> x
    leak = () -> do
        effect Secret
        (mk Secret, () -> Secret ())
    end
end
0
"#,
        "R15-C1 defining-module opaque alias leak",
    );

    // 7. Positive controls: non-opaque 1-ctor ADT, non-opaque nominal record, and non-opaque alias.
    let c1_pos = r#"
type Box a = | Box a
record Wrap a = { h :: a }
type Id a = a
p1 = do
    effect Secret
    (Box Secret, () -> Secret ())
end
(Box h1, f1) = p1
v1 = handle (f1 ()) with k do
    | h1 () -> k.resume 10
end
p2 = do
    effect Secret
    (Wrap { h = Secret }, () -> Secret ())
end
(w2, f2) = p2
h2 = w2.h
v2 = handle (f2 ()) with k do
    | h2 () -> k.resume 20
end
p3 = do
    effect Secret
    (Secret :: Id _, () -> Secret ())
end
(h3, f3) = p3
v3 = handle (f3 ()) with k do
    | h3 () -> k.resume 12
end
v1 + v2 + v3
"#;
    assert_eq!(run_checked(c1_pos, "R15-C1 unsealed single-ctor product positive controls"), Data::Integer(42));

    // --- R15-C2: Block Function::ret, open RecordConstraint, homogeneous row, Union, and uncoupled containers ---
    // 1. Identity lambda forging handle ownership via `Ty::Function::ret`.
    expect_escape_err(
        r#"
leak = do
    effect Secret
    id_h = x -> do
        _ = if false then Secret else x
        x
    end
    (id_h, () -> Secret ())
end
0
"#,
        "R15-C2 identity lambda Function::ret bypass",
    );

    // 2. Self-raising getter `() -> do Secret (); Secret end`.
    expect_escape_err(
        r#"
leak = do
    effect Secret
    () -> do
        Secret ()
        Secret
    end
end
0
"#,
        "R15-C2 self-raising getter Function::ret bypass",
    );

    // 3. Caller-supplied open record (`TyVarState::Unbound { record: Some(rc) }`).
    expect_escape_err(
        r#"
leak = r -> do
    effect Secret
    _ = if false then Secret else r.h
    (r, () -> Secret ())
end
0
"#,
        "R15-C2 open RecordConstraint handle bypass",
    );

    // 4. Open homogeneous row (`RowVarState::UnboundField { homogeneous: Some(hom) }`).
    expect_escape_err(
        r#"
record A = { a :: Int }
leak = r -> do
    effect Secret
    _ = record-merge (A { a = 1 }) r
    m = record-to-map r
    _ = if false then map-assoc "k" Secret m else m
    (r, () -> Secret ())
end
0
"#,
        "R15-C2 open homogeneous FieldRow handle bypass",
    );

    // 5. `Ty::Union` bypasses (both sibling tuple and disjunctive handle | thunk).
    expect_escape_err(
        r#"
leak = do
    effect Secret
    h_or_int :: _ | Int
    h_or_int = if false then Secret else 1
    (h_or_int, () -> Secret ())
end
0
"#,
        "R15-C2 Ty::Union sibling tuple bypass",
    );
    expect_escape_err(
        r#"
leak = do
    effect Secret
    res :: _ | (() -> () can Secret)
    res = if false then Secret else (() -> Secret ())
    res
end
0
"#,
        "R15-C2 Ty::Union handle-or-thunk bypass",
    );

    // 6. Uncoupled optional/collection/sum containers paired with sibling escaping thunk.
    expect_escape_err(
        r#"
leak = do
    effect Secret
    (if false then Some Secret else None, () -> Secret ())
end
0
"#,
        "R15-C2 uncoupled Option bypass",
    );
    expect_escape_err(
        r#"
leak = do
    effect Secret
    (if false then [Secret] else [], () -> Secret ())
end
0
"#,
        "R15-C2 uncoupled List bypass",
    );
    expect_escape_err(
        r#"
leak = do
    effect Secret
    (if false then Ok Secret else Err 0, () -> Secret ())
end
0
"#,
        "R15-C2 uncoupled Result bypass",
    );
    expect_escape_err(
        r#"
leak = do
    effect Secret
    if false then Ok Secret else Err (() -> Secret ())
end
0
"#,
        "R15-C2 split Ok/Err Result bypass",
    );
    expect_escape_err(
        r#"
leak = do
    effect Secret
    (if false then { "k" Secret } else {}, () -> Secret ())
end
0
"#,
        "R15-C2 uncoupled Map value bypass",
    );
    expect_escape_err(
        r#"
leak = do
    effect Secret
    { Secret (() -> Secret ()) }
end
0
"#,
        "R15-C2 handle in Map key bypass",
    );
    expect_escape_err(
        r#"
leak = do
    effect Secret
    t = () -> Secret ()
    (if false then Some (Secret, t) else None, t)
end
0
"#,
        "R15-C2 shared TyVar DAG between co-located Some and sibling tuple slot",
    );
    expect_escape_err(
        r#"
outer = () -> do
    opt = do
        effect Secret
        Some (Secret, () -> Secret ())
    end
    match opt do
        | Some (_, f) -> f
        | None -> () -> ()
    end
end
0
"#,
        "R15-C2 nested block dropping co-located handle",
    );

    // 7. Co-located positive controls (`Some`, `Ok`, `List`, `Map` value, concrete nominal record).
    let c2_pos = r#"
record Pair a b = { h :: a, f :: b }
p1 = do
    effect Secret
    Pair { h = Secret, f = () -> Secret () }
end
h1 = p1.h
v1 = handle (p1.f ()) with k do
    | h1 () -> k.resume 10
end
p2 = do
    effect Secret
    Some (Secret, () -> Secret ())
end
v2 = match p2 do
    | Some (h2, f2) -> handle (f2 ()) with k do
        | h2 () -> k.resume 11
    end
    | None -> 0
end
p3 = do
    effect Secret
    Ok (Secret, () -> Secret ())
end
v3 = match p3 do
    | Ok (h3, f3) -> handle (f3 ()) with k do
        | h3 () -> k.resume 12
    end
    | Err _ -> 0
end
p4 = do
    effect Secret
    [(Secret, () -> Secret ())]
end
v4 = match p4 do
    | [(h4, f4)] -> handle (f4 ()) with k do
        | h4 () -> k.resume 4
    end
    | _ -> 0
end
p5 = do
    effect Secret
    { "k" (Secret, () -> Secret ()) }
end
v5 = match map-get "k" p5 do
    | Some (h5, f5) -> handle (f5 ()) with k do
        | h5 () -> k.resume 5
    end
    | None -> 0
end
v1 + v2 + v3 + v4 + v5
"#;
    assert_eq!(run_checked(c2_pos, "R15-C2 co-located container positive controls"), Data::Integer(42));

    // --- R15-C3: Scan result_ty and pre_mut_syms BEFORE rolling back probe_mark in speculative arms ---
    // 1. `result_ty` smartmatch inside speculative union arm (`trail_depth > 0`).
    expect_escape_err(
        r#"
f = p -> 1 ~~ p
g :: (Int -> (() -> Bool)) | (String -> Int)
g = _ -> do
    effect Secret
    p = x -> do
        Secret ()
        x == 1
    end
    () -> f p
end
0
"#,
        "R15-C3 speculative union arm result_ty smartmatch escape",
    );

    // 2. `pre_mut_syms` smartmatch inside speculative union arm (`trail_depth > 0`).
    expect_escape_err(
        r#"
f = p -> 1 ~~ p
mut saved = () -> false
g :: (Int -> Int) | (String -> String)
g = x -> do
    _ = do
        effect Secret
        p = y -> do
            Secret ()
            y == 1
        end
        saved := () -> f p
        1
    end
    x
end
0
"#,
        "R15-C3 speculative union arm pre_mut_syms smartmatch escape",
    );

    // 3. Positive control: speculative union arm handling local smartmatch effect internally
    //    (with `f` scoped locally so its monomorphic deferred smartmatch does not leak `Secret`
    //    into an outer top-level unification variable per R18-C1).
    let c3_pos = r#"
val :: String | Bool
val = do
    effect Secret
    f = p -> 1 ~~ p
    handle (f (y -> do
        Secret ()
        y == 1
    end)) with k do
        | Secret _ -> k.resume ()
    end
end
if is-bool val then (if val then 42 else 0) else 0
"#;
    assert_eq!(run_checked(c3_pos, "R15-C3 speculative union arm handled positive control"), Data::Integer(42));

    // --- R15-C4: Level-scoped rigid skolems in infer_impl & infer_contract_decl, SkolemField levels, and impl effect-skolem escape ---
    // 1. `impl Foo for [a]` escaping `Ty::Skolem` into outer `mut`.
    expect_skolem_err(
        r#"
mut saved = None
trait Foo a do
    foo :: a -> Int
end
impl Foo for [a] do
    foo = xs -> do
        saved := Some xs
        0
    end
end
0
"#,
        "R15-C4 impl Foo for [a] Ty::Skolem escape",
    );

    // 2. `impl Foo for { x :: Int, .. }` escaping `RowVarState::SkolemField` into outer `mut`.
    expect_skolem_err(
        r#"
mut saved = None
trait Foo a do
    foo :: a -> Int
end
impl Foo for { x :: Int, .. } do
    foo = r -> do
        saved := Some r
        r.x
    end
end
0
"#,
        "R15-C4 impl Foo for open record SkolemField escape",
    );

    // 3. Parametric `type Box a` contract AND parametric `record Box a` contract escaping `c0` into outer `mut`.
    expect_skolem_err(
        r#"
mut saved = None
type Box a = [a] where xs -> do
    saved := Some xs
    true
end
0
"#,
        "R15-C4 parametric type contract skolem escape",
    );
    expect_skolem_err(
        r#"
mut saved = None
record Box a = { val :: a } where b -> do
    saved := Some b
    true
end
0
"#,
        "R15-C4 parametric record contract skolem escape",
    );

    // 4. `impl Run for (() -> () can e) can e` escaping effect skolem into outer `mut` AND outer effect.
    expect_skolem_err(
        r#"
mut saved = None
trait Run a can e do
    run :: a -> () can e
end
impl Run for (() -> () can e) can e do
    run = f -> do
        saved := Some f
        f ()
    end
end
0
"#,
        "R15-C4 impl effect skolem escape via outer mut",
    );
    expect_skolem_err(
        r#"
effect Save
trait Run a can e do
    run :: a -> () can e
end
impl Run for (() -> () can e) can (Save, ..e) do
    run = f -> do
        Save f
        f ()
    end
end
0
"#,
        "R15-C4 impl effect skolem escape via outer effect handle",
    );

    // 5. Positive controls: valid polymorphic impls and parametric record/type contracts.
    let c4_pos = r#"
trait Foo a do
    foo :: a -> Int
end
impl Foo for [a] do
    foo = xs -> count xs
end
trait HasX a do
    get_x :: a -> Int
end
impl HasX for { x :: Int, .. } do
    get_x = r -> r.x
end
record Pt = { x :: Int, y :: String }
record Box a = { val :: a } where _ -> true
trait Run a can e do
    run :: a -> Int can e
end
impl Run for (() -> Int can e) can e do
    run = f -> f ()
end
b = Box { val = 7 }
foo [1, 2] + get_x (Pt { x = 10, y = "hi" }) + b.val + run (() -> 23)
"#;
    assert_eq!(run_checked(c4_pos, "R15-C4 polymorphic impl & contract positive controls"), Data::Integer(42));

    // --- R15-C5: Metered drain_all_concrete_smartmatches / drain_resolved_smartmatches ---
    // 1. `S=80, B=40` and `S=60, B=60`.
    for (s_cnt, b_cnt) in [(80usize, 40usize), (60usize, 60usize)] {
        let mut src = String::with_capacity(64_000);
        src.push_str("big = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10)\nf = p -> do\n");
        for _ in 0..s_cnt {
            src.push_str("  _ = big ~~ p\n");
        }
        for _ in 0..b_cnt {
            src.push_str("  _ = do\n    effect Local-E\n    1\n  end\n");
        }
        src.push_str("  1\nend\n1\n");
        let t = Instant::now();
        let val = run_checked(&src, &format!("R15-C5 S={s_cnt} B={b_cnt}"));
        assert!(
            t.elapsed().as_secs() < 2,
            "R15-C5 S={s_cnt} B={b_cnt} must finish sub-second, took {:?}",
            t.elapsed()
        );
        assert_eq!(val, Data::Integer(1));
    }

    // 2. `S=40, B=25` inside speculative intersection overload `(Int -> Int) & (String -> String)`.
    {
        let mut src = String::with_capacity(32_000);
        src.push_str(
            "big = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10)\ng :: (Int -> Int) & (String -> String)\ng = x -> if is-int x then do\n  f = p -> do\n",
        );
        for _ in 0..40 {
            src.push_str("    _ = big ~~ p\n");
        }
        for _ in 0..25 {
            src.push_str("    _ = do\n      effect Local-E\n      1\n    end\n");
        }
        src.push_str("    1\n  end\n  _ = f\n  x\nend else x\ng 42\n");
        let t = Instant::now();
        let val = run_checked(&src, "R15-C5 S=40 B=25 speculative intersection");
        assert!(
            t.elapsed().as_secs() < 2,
            "R15-C5 S=40 B=25 speculative intersection must finish sub-second, took {:?}",
            t.elapsed()
        );
        assert_eq!(val, Data::Integer(42));
    }

    // 3. Explicit `Accepts` given dict in scope + giant LHS tuple + 40 local-effect blocks.
    {
        let mut src = String::with_capacity(64_000);
        src.push_str("trait Accepts p v do\n  accepts :: (p, v) -> Bool\nend\nbig0 = (1, 2, 3, 4, 5, 6, 7, 8)\nbig1 = (big0, big0, big0, big0)\nbig2 = (big1, big1, big1, big1)\n");
        src.push_str("f :: Accepts a b => a -> b -> Int\nf = p -> _ -> do\n");
        for _ in 0..40 {
            src.push_str("  _ = big2 ~~ p\n");
        }
        for _ in 0..40 {
            src.push_str("  _ = do\n    effect Local-E\n    1\n  end\n");
        }
        src.push_str("  1\nend\n1\n");
        let t = Instant::now();
        let res = compile_standalone(&src);
        assert!(
            t.elapsed().as_secs() < 2,
            "R15-C5 Accepts given dict + giant LHS must finish sub-second, took {:?}",
            t.elapsed()
        );
        match res {
            Ok(bc) => assert_eq!(Host::sandbox(500_000).run_bytecode(bc).unwrap(), Data::Integer(1)),
            Err(e) => assert!(
                format!("{e}").contains("complexity limit"),
                "R15-C5 Accepts given dict expected Ok or complexity limit, got: {e}"
            ),
        }
    }

    // --- R15-C6 & R15-H1: String-weighted & EffectRow-weighted internal budgets + zero-clone walkers ---
    // 1. 4,095-char `opaque type T<4094 A's>` + 8,000-tuple + 20 immutable & 15 `mut` copies.
    {
        let long_name = format!("T{}", "A".repeat(4094));
        let mut src = String::with_capacity(120_000);
        src.push_str(&format!(
            "opaque type {long_name} = Int\nmk :: Int -> {long_name}\nmk = x -> x\nv = mk 1\nr = ("
        ));
        for i in 0..8000 {
            if i > 0 {
                src.push_str(", ");
            }
            src.push('v');
        }
        src.push_str(")\n");
        for i in 0..20 {
            src.push_str(&format!("c{i} = r\n"));
        }
        for i in 0..15 {
            src.push_str(&format!("mut m{i} = r\n"));
        }
        src.push_str("1\n");
        let t = Instant::now();
        let err = compile_standalone(&src)
            .expect_err("R15-C6 4095-char opaque + 8000-tuple must hit complexity limit");
        assert!(
            t.elapsed().as_secs() < 2,
            "R15-C6 4095-char opaque must fail fast, took {:?}",
            t.elapsed()
        );
        assert!(
            format!("{err}").contains("complexity limit"),
            "R15-C6 4095-char opaque expected complexity limit, got: {err}"
        );
    }

    // 2. 65 KiB monomorphic string singleton x 1,000.
    {
        let big_str = "a".repeat(65_536);
        let mut src = String::with_capacity(160_000);
        src.push_str(&format!("s :: \"{big_str}\"\ns = \"{big_str}\"\n"));
        for _ in 0..1000 {
            src.push_str("_ = s\n");
        }
        src.push_str("1\n");
        let t = Instant::now();
        let err = compile_standalone(&src)
            .expect_err("R15-C6 65 KiB mono string singleton x 1000 must hit complexity limit");
        assert!(
            t.elapsed().as_secs() < 2,
            "R15-C6 65 KiB mono string singleton must fail fast, took {:?}",
            t.elapsed()
        );
        assert!(
            format!("{err}").contains("complexity limit"),
            "R15-C6 65 KiB mono string singleton expected complexity limit, got: {err}"
        );
    }

    // 3. 65 KiB polymorphic string singleton x 1,000.
    {
        let big_str = "b".repeat(65_536);
        let mut src = String::with_capacity(160_000);
        src.push_str(&format!(
            "f :: a -> (a, \"{big_str}\")\nf = x -> (x, \"{big_str}\")\n"
        ));
        for i in 0..1000 {
            src.push_str(&format!("_ = f {i}\n"));
        }
        src.push_str("1\n");
        let t = Instant::now();
        let err = compile_standalone(&src)
            .expect_err("R15-C6 65 KiB poly string singleton x 1000 must hit complexity limit");
        assert!(
            t.elapsed().as_secs() < 2,
            "R15-C6 65 KiB poly string singleton must fail fast, took {:?}",
            t.elapsed()
        );
        assert!(
            format!("{err}").contains("complexity limit"),
            "R15-C6 65 KiB poly string singleton expected complexity limit, got: {err}"
        );
    }

    // 4. 12-var DAG over 32 KiB string singleton.
    {
        let big_str = "c".repeat(32_768);
        let mut src = String::with_capacity(80_000);
        src.push_str(&format!(
            "s :: \"{big_str}\"\ns = \"{big_str}\"\nv0 = (s, s)\n"
        ));
        for i in 1..12 {
            let prev = i - 1;
            src.push_str(&format!("v{i} = (v{prev}, v{prev})\n"));
        }
        src.push_str("1\n");
        let t = Instant::now();
        let err = compile_standalone(&src)
            .expect_err("R15-C6 12-var DAG over 32 KiB string singleton must hit complexity limit");
        assert!(
            t.elapsed().as_secs() < 2,
            "R15-C6 12-var DAG over 32 KiB string singleton must fail fast, took {:?}",
            t.elapsed()
        );
        assert!(
            format!("{err}").contains("complexity limit"),
            "R15-C6 12-var DAG over 32 KiB string singleton expected complexity limit, got: {err}"
        );
    }

    // 5. 10-var DAG over 200-tag 1 KiB effect.
    {
        let pad = "E".repeat(1020);
        let mut src = String::with_capacity(450_000);
        for i in 0..200 {
            src.push_str(&format!("effect E{i:03}{pad}\n"));
        }
        src.push_str("f0 = () -> do\n");
        for i in 0..200 {
            src.push_str(&format!("  _ = E{i:03}{pad} ()\n"));
        }
        src.push_str("  1\nend\nv0 = (f0, f0)\n");
        for i in 1..10 {
            let prev = i - 1;
            src.push_str(&format!("v{i} = (v{prev}, v{prev})\n"));
        }
        src.push_str("1\n");
        let t = Instant::now();
        let err = compile_standalone(&src)
            .expect_err("R15-C6 10-var DAG over 200-tag 1 KiB effect must hit complexity limit");
        assert!(
            t.elapsed().as_secs() < 2,
            "R15-C6 10-var DAG over 200-tag 1 KiB effect must fail fast, took {:?}",
            t.elapsed()
        );
        assert!(
            format!("{err}").contains("complexity limit"),
            "R15-C6 10-var DAG over 200-tag 1 KiB effect expected complexity limit, got: {err}"
        );
    }

    // 6. R15-H1: Depth-100 list around 100-tuple & 200-tag effect must compile and run sub-second.
    {
        let mut src = String::with_capacity(32_000);
        for i in 0..200 {
            src.push_str(&format!("effect Ev{i}\n"));
        }
        src.push_str("f = () -> do\n");
        for i in 0..200 {
            src.push_str(&format!("  _ = Ev{i} ()\n"));
        }
        src.push_str("  1\nend\ntup = (");
        for i in 0..100 {
            if i > 0 {
                src.push_str(", ");
            }
            src.push_str(&format!("{i}"));
        }
        src.push_str(")\nl0 = [(tup, f)]\n");
        for i in 1..100 {
            let prev = i - 1;
            src.push_str(&format!("l{i} = [l{prev}]\n"));
        }
        src.push_str("1\n");
        let t = Instant::now();
        let val = run_checked(&src, "R15-H1 depth-100 list around 100-tuple & 200-tag effect");
        assert!(
            t.elapsed().as_secs() < 2,
            "R15-H1 depth-100 list must compile and run sub-second, took {:?}",
            t.elapsed()
        );
        assert_eq!(val, Data::Integer(1));
    }

    // --- R15-M1: Boundary contracts enforced through unsealed `opaque type` aliases ---
    let m1_pure_err = compile_standalone(
        r#"
m = mod do
    @pub { SecretPos, mk }
    type Pos = Int where x -> x > 0
    opaque type SecretPos = Pos
    mk :: Int -> SecretPos
    mk = x -> x
end
m.mk 5
"#,
    )
    .expect_err("R15-M1 pure constructor without `can Condition` must be rejected statically");
    assert!(
        format!("{m1_pure_err}").contains("Condition"),
        "R15-M1 expected Condition effect requirement, got: {m1_pure_err}"
    );
    let m1_ok = r#"
m = mod do
    @pub { SecretPos, mk }
    type Pos = Int where x -> x > 0
    opaque type SecretPos = Pos
    mk :: Int -> SecretPos can Condition
    mk = x -> x
end
m.mk 5
"#;
    assert_eq!(run_checked(m1_ok, "R15-M1 unsealed opaque alias contract valid"), Data::Integer(5));
    let m1_bad = r#"
m = mod do
    @pub { SecretPos, mk }
    type Pos = Int where x -> x > 0
    opaque type SecretPos = Pos
    mk :: Int -> SecretPos can Condition
    mk = x -> x
end
m.mk (-5)
"#;
    expect_contract_failed(m1_bad, "R15-M1 unsealed opaque alias contract violation");
    let m1_ascribe_ok = r#"
m = mod do
    @pub { SecretPos, mk }
    type Pos = Int where x -> x > 0
    opaque type SecretPos = Pos
    mk = (x :: Int) -> (x :: SecretPos)
end
m.mk 5
"#;
    assert_eq!(
        run_checked(m1_ascribe_ok, "R15-M1 unsealed opaque alias ascription valid"),
        Data::Integer(5)
    );
    let m1_ascribe_bad = r#"
m = mod do
    @pub { SecretPos, mk }
    type Pos = Int where x -> x > 0
    opaque type SecretPos = Pos
    mk = (x :: Int) -> (x :: SecretPos)
end
m.mk (-5)
"#;
    expect_contract_failed(m1_ascribe_bad, "R15-M1 unsealed opaque alias ascription violation");

    // --- R15-M2: O(1) live_mut_syms snapshot eliminates O(M * B) per-block scanning ---
    {
        let mut src = String::with_capacity(120_000);
        src.push_str("mut (");
        for i in 0..3000 {
            if i > 0 {
                src.push_str(", ");
            }
            src.push_str(&format!("m{i}"));
        }
        src.push_str(") = (");
        for i in 0..3000 {
            if i > 0 {
                src.push_str(", ");
            }
            src.push('0');
        }
        src.push_str(")\n");
        for _ in 0..3000 {
            src.push_str("_ = do\n  1\nend\n");
        }
        src.push_str("1\n");
        let t = Instant::now();
        let val = run_checked(&src, "R15-M2 3,000 mut bindings + 3,000 blocks");
        assert!(
            t.elapsed().as_secs() < 2,
            "R15-M2 3,000 mut + 3,000 blocks must run sub-second, took {:?}",
            t.elapsed()
        );
        assert_eq!(val, Data::Integer(1));
    }
}

#[test]
fn wave9b_r16_c1_c2_c3_c4_c5_c6_c7_h1_regressions() {
    use kikkoscript::{Data, Host};
    use std::time::Instant;

    fn compile_standalone(src: &str) -> Result<HostBytecode, kikkoscript::host::HostError> {
        Host::sandbox(500_000).compile_bytecode(Source::source(src))
    }

    let run_checked = |src: &str, label: &str| -> Data {
        let bc = compile_standalone(src)
            .unwrap_or_else(|e| panic!("{label} must compile cleanly, got: {e}"));
        Host::sandbox(2_000_000)
            .run_bytecode(bc)
            .unwrap_or_else(|e| panic!("{label} must evaluate cleanly, got: {e}"))
    };
    let expect_escape_err = |src: &str, label: &str| {
        let err = compile_standalone(src)
            .expect_err(&format!("{label} must be rejected statically"));
        let msg = format!("{err}");
        assert!(
            msg.contains("escapes its declaring scope"),
            "{label} expected local effect escape error, got: {msg}"
        );
    };
    let expect_reject = |src: &str, label: &str| -> String {
        let err = compile_standalone(src)
            .expect_err(&format!("{label} must be rejected statically"));
        format!("{err}")
    };

    // --- R16-C1: Keep `live_mut_syms` intact across non-root `Base::Block` exit ---
    // 1. Panel B C1 live crash counterexample (`infer_block`).
    expect_escape_err(
        r#"
do
    _ = do
        mut slot = None
        ()
    end
    _ = do
        effect Secret
        slot := Some (() -> Secret ())
        ()
    end
    match slot do
        | Some f -> f ()
        | None -> ()
    end
end
"#,
        "R16-C1 non-root Base::Block mut slot local-effect escape (infer_block)",
    );

    // 2. Bidirectional `check_expr` `Base::Block` sibling counterexample.
    expect_escape_err(
        r#"
f :: () -> Int
f = () -> do
    _ = do
        mut slot = None
        ()
    end
    _ = do
        effect Secret
        slot := Some (() -> Secret ())
        ()
    end
    match slot do
        | Some g -> do
            g ()
            1
        end
        | None -> 0
    end
end
f ()
"#,
        "R16-C1 non-root Base::Block mut slot local-effect escape (check_expr)",
    );

    // 3. `impl` effect-skolem escape into a block-declared `mut slot`.
    let c1_impl_msg = expect_reject(
        r#"
do
    _ = do
        mut slot = None
        ()
    end
    trait Run a can e do
        run :: a -> () can e
    end
    impl Run (() -> () can e) can e do
        run = f -> do
            slot := Some f
            ()
        end
    end
    ()
end
"#,
        "R16-C1 impl effect skolem escape into block-declared mut slot",
    );
    assert!(
        c1_impl_msg.contains("cannot escape") || c1_impl_msg.contains("Rigid polymorphic"),
        "R16-C1 impl skolem escape expected skolem error, got: {c1_impl_msg}"
    );

    // 4. Closure-captured `mut` exported from `mod` retains monitoring across scope exit.
    expect_escape_err(
        r#"
cell = mod do
    @pub { set-fn, get-fn }
    mut y = None
    set-fn = f -> y := Some f
    get-fn = () -> y
end
_ = do
    effect Secret
    cell.set-fn (() -> Secret ())
    ()
end
match cell.get-fn () do
    | Some g -> g ()
    | None -> ()
end
"#,
        "R16-C1 closure-captured mut exported from mod local-effect escape",
    );

    // --- R16-C2: `scan_pte_disallowed_only` must query non-cycle named wrappers ---
    // 1. Panel B C2 live counterexample: `type Bad a = | Leaf a | Rec (Bad (OpaqueWrap a))`.
    expect_escape_err(
        r#"
m = mod do
    @pub { OpaqueWrap, wrap }
    opaque type OpaqueWrap a = a
    wrap :: a -> OpaqueWrap a
    wrap = x -> x
end
use m.{ OpaqueWrap }
type Bad a = | Leaf a | Rec (Bad (OpaqueWrap a))
leak = do
    effect Secret
    Rec (Leaf (m.wrap (Secret, () -> Secret ())))
end
0
"#,
        "R16-C2 recursive ADT wrapping param in opaque type inside cycle",
    );

    // 2. Recursive ADT wrapping param in `DoubleNeg` callback inside cycle.
    expect_escape_err(
        r#"
type DoubleNeg a = | DN ((a -> Int) -> Int)
type BadDN a = | LeafDN a | RecDN (BadDN (DoubleNeg a))
leak = do
    effect Secret
    RecDN (LeafDN (DN (k -> k (Secret, () -> Secret ()))))
end
0
"#,
        "R16-C2 recursive ADT wrapping param in DoubleNeg inside cycle",
    );

    // 3. Recursive ADT wrapping param in `Map` key position inside cycle.
    expect_escape_err(
        r#"
type BadMap a = | LeafM a | RecM (BadMap (Map a Int))
leak = do
    effect Secret
    RecM (LeafM { (Secret, () -> Secret ()) 1 })
end
0
"#,
        "R16-C2 recursive ADT wrapping param in Map key inside cycle",
    );

    // 4. Positive control: non-opaque recursive tree co-locating `(Secret, thunk)`.
    let c2_pos = r#"
type Tree a = | TLeaf a | TNode (Tree a, Tree a)
t = do
    effect Secret
    TNode (TLeaf (Secret, () -> Secret ()), TLeaf (Secret, () -> Secret ()))
end
match t do
    | TNode (TLeaf (h, f), _) -> handle (f ()) with k do
        | h () -> k.resume 42
    end
    | _ -> 0
end
"#;
    assert_eq!(
        run_checked(c2_pos, "R16-C2 valid recursive Tree co-located handle"),
        Data::Integer(42)
    );

    // --- R16-C5: Cumulative `depth` across `type_def_handle_delivery_modes` & `scan_pte_*` ---
    // 1. Panel A C1: single-constructor `type T0..T800` chain on a tight 2 MiB stack thread with escaping `Secret`.
    {
        let mut src = String::with_capacity(64_000);
        src.push_str("type T0 a = | C0 a\n");
        for i in 1..=800 {
            let prev = i - 1;
            src.push_str(&format!("type T{i} a = | C{i} (T{prev} a)\n"));
        }
        src.push_str(
            "leak = (x :: T800 _) -> do\n    effect Secret\n    f = () -> Secret ()\n    _ = if false then (x :: T800 (() -> () can Secret)) else x\n    (x, f)\nend\n0\n",
        );
        let handle = std::thread::Builder::new()
            .name("r16-c5-2mib-t800".to_string())
            .stack_size(2 * 1024 * 1024)
            .spawn(move || compile_standalone(&src))
            .expect("spawn 2 MiB stack worker");
        let res = handle.join().expect("R16-C5 2 MiB T0..T800 must not overflow stack");
        let err = res.expect_err("R16-C5 T0..T800 escaping Secret must be rejected statically");
        let msg = format!("{err}");
        assert!(
            msg.contains("nesting depth")
                || msg.contains("escapes its declaring scope")
                || msg.contains("complexity limit"),
            "R16-C5 T0..T800 expected depth/escape/complexity error, got: {msg}"
        );
    }

    // 2. Deep `type T0..T5000` chain with escaping `Secret` must never forge delivery or overflow stack.
    {
        let mut src = String::with_capacity(400_000);
        src.push_str("type T0 a = | C0 a | E0\n");
        for i in 1..=5000 {
            let prev = i - 1;
            src.push_str(&format!("type T{i} a = | C{i} (T{prev} a) | E{i}\n"));
        }
        src.push_str(
            "leak = do\n    effect Secret\n    x :: T5000 _\n    x = if false then C5000 E4999 else E5000\n    (x, () -> Secret ())\nend\n0\n",
        );
        let t = Instant::now();
        let err = compile_standalone(&src)
            .expect_err("R16-C5 T0..T5000 chain with escaping Secret must be rejected statically");
        assert!(
            t.elapsed().as_secs() < 5,
            "R16-C5 T0..T5000 chain must reject quickly, took {:?}",
            t.elapsed()
        );
        let msg = format!("{err}");
        assert!(
            msg.contains("nesting depth")
                || msg.contains("escapes its declaring scope")
                || msg.contains("complexity limit"),
            "R16-C5 T0..T5000 expected depth/escape/complexity error, got: {msg}"
        );
    }

    // --- R16-C3: Generative `EffectTag.id` in `PortableEffectRow` & `Ty::Named` body scanning ---
    // 1. Panel B C3 #1: Local block hiding `Secret` inside zero-arg nominal record `Trap`.
    expect_escape_err(
        r#"
t = do
    effect Secret
    record Trap = { run :: () -> Int can Secret }
    Trap { run = () -> Secret () }
end
t.run ()
"#,
        "R16-C3 local block zero-arg record Trap hiding Secret",
    );

    // 2. Local block hiding `Secret` inside zero-arg ADT, opaque alias, effect alias, and nested record.
    expect_escape_err(
        r#"
t = do
    effect Secret
    type TrapAdt = | MkTrap (() -> Int can Secret)
    MkTrap (() -> Secret ())
end
0
"#,
        "R16-C3 local block zero-arg ADT hiding Secret",
    );
    expect_escape_err(
        r#"
t = do
    effect Secret
    opaque type HiddenFn = () -> Int can Secret
    f :: HiddenFn
    f = () -> Secret ()
    f
end
0
"#,
        "R16-C3 local block opaque alias hiding Secret",
    );
    expect_escape_err(
        r#"
t = do
    effect Secret
    effect SecretAlias = (Secret)
    record Inner = { run :: () -> Int can SecretAlias }
    record Outer = { inner :: Inner }
    Outer { inner = Inner { run = () -> Secret () } }
end
0
"#,
        "R16-C3 local block nested record with effect alias hiding Secret",
    );

    // 3. Panel B C3 #2: Module with private `effect Secret`, exported `Trap` + `mk`, and distinct outer `effect Secret`.
    expect_escape_err(
        r#"
m = mod do
    @pub { Trap, mk }
    effect Secret
    record Trap = { run :: () -> Int can Secret }
    mk = () -> Trap { run = () -> Secret () }
end
effect Secret
handle ((m.mk ()).run ()) with k do
    | Secret () -> k.resume 42
end
"#,
        "R16-C3 module private Secret leaking through Trap with shadowing outer Secret",
    );

    // 4. Even when `m` DOES export `Secret`, an outer distinct `effect Secret` must NOT discharge `m`'s `Secret` inside a pure function.
    let c3_distinct_err = expect_reject(
        r#"
m = mod do
    @pub { Trap, mk, Secret }
    effect Secret
    record Trap = { run :: () -> Int can Secret }
    mk = () -> Trap { run = () -> Secret () }
end
effect Secret
run-pure :: () -> Int
run-pure = () -> handle ((m.mk ()).run ()) with k do
    | Secret () -> k.resume 42
end
run-pure ()
"#,
        "R16-C3 outer distinct Secret must not handle m.Secret inside pure function",
    );
    assert!(
        c3_distinct_err.contains("Secret") || c3_distinct_err.contains("effect"),
        "R16-C3 expected effect mismatch error, got: {c3_distinct_err}"
    );

    // 5. Positive control: `@pub { Trap, mk, Secret }` + `use m.{ Secret }` matches exact generative ID and evaluates to 42.
    let c3_pos = r#"
m = mod do
    @pub { Trap, mk, Secret }
    effect Secret
    record Trap = { run :: () -> Int can Secret }
    mk = () -> Trap { run = () -> Secret () }
end
use m.{ Secret }
run-pure :: () -> Int
run-pure = () -> handle ((m.mk ()).run ()) with k do
    | Secret () -> k.resume 42
end
run-pure ()
"#;
    assert_eq!(
        run_checked(c3_pos, "R16-C3 exported Secret + use m.{ Secret } positive control"),
        Data::Integer(42)
    );

    // 6. Separate-compilation positive and negative controls for `PortableEffectRow::resolved_tags`.
    {
        let mod_src = r#"
@pub { Trap, mk, Secret }
effect Secret
record Trap = { run :: () -> Int can Secret }
mk = () -> Trap { run = () -> Secret () }
"#;
        let main_ok = r#"
use m.{ Trap, mk, Secret }
run-pure :: () -> Int
run-pure = () -> handle ((mk ()).run ()) with k do
    | Secret () -> k.resume 42
end
run-pure ()
"#;
        let main_bad = r#"
use m.{ Trap, mk }
effect Secret
run-pure :: () -> Int
run-pure = () -> handle ((mk ()).run ()) with k do
    | Secret () -> k.resume 42
end
run-pure ()
"#;
        let m_ok = Module::from_parts(
            Source::named(main_ok, "main.kk"),
            vec![Module::from_parts(Source::named(mod_src, "m.kk"), Vec::new()).with_name("m")],
        );
        let mut cache_ok = ModuleCache::new();
        let bc_ok = Host::sandbox(500_000)
            .compile_module_bytecode_with_cache(&m_ok, &mut cache_ok)
            .expect("R16-C3 separate-compile exported Secret must compile");
        assert_eq!(
            Host::sandbox(1_000_000).run_bytecode(bc_ok).unwrap(),
            Data::Integer(42)
        );
        let m_bad = Module::from_parts(
            Source::named(main_bad, "main.kk"),
            vec![Module::from_parts(Source::named(mod_src, "m.kk"), Vec::new()).with_name("m")],
        );
        let mut cache_bad = ModuleCache::new();
        let err_bad = Host::sandbox(500_000)
            .compile_module_bytecode_with_cache(&m_bad, &mut cache_bad)
            .expect_err("R16-C3 separate-compile distinct outer Secret must be rejected");
        assert!(
            format!("{err_bad}").contains("Secret") || format!("{err_bad}").contains("effect"),
            "R16-C3 separate-compile expected effect mismatch, got: {err_bad}"
        );
    }

    // --- R16-C4: Complete skolemization in `infer_impl` and `infer_contract_decl` ---
    // 1. Nested open record tail in `infer_impl` target: mut leak & nonexistent field access.
    let c4_nested_leak = expect_reject(
        r#"
mut slot = None
trait Foo a do
    foo :: a -> Int
end
impl Foo [{ x :: Int, .. }] do
    foo = xs -> do
        slot := Some xs
        0
    end
end
0
"#,
        "R16-C4 nested open record in impl target mut leak",
    );
    assert!(
        c4_nested_leak.contains("cannot escape") || c4_nested_leak.contains("Rigid"),
        "R16-C4 nested open record leak expected skolem error, got: {c4_nested_leak}"
    );
    let _ = expect_reject(
        r#"
trait Foo a do
    foo :: a -> Int
end
impl Foo [{ x :: Int, .. }] do
    foo = xs -> match xs do
        | [r] -> r.nonexistent
        | _ -> 0
    end
end
0
"#,
        "R16-C4 nested open record in impl target nonexistent field",
    );

    // 2. Target-only effect variable in `infer_impl` (`trait Run a` with no trait-level `can e`).
    let c4_target_eff = expect_reject(
        r#"
mut slot = None
trait Run a do
    run :: a -> ()
end
impl Run (() -> () can e) do
    run = f -> do
        slot := Some f
        ()
    end
end
0
"#,
        "R16-C4 target-only effect variable in impl target mut leak",
    );
    assert!(
        c4_target_eff.contains("cannot escape") || c4_target_eff.contains("Rigid"),
        "R16-C4 target-only eff var expected skolem error, got: {c4_target_eff}"
    );

    // 3. Method-local quantified type variable `b` in `trait Poly a` (`f :: a -> b -> b`).
    let _ = expect_reject(
        r#"
trait Poly a do
    f :: a -> b -> b
end
impl Poly Int do
    f = _ -> x -> x + 1
end
0
"#,
        "R16-C4 method-local quantified var b unified with Int",
    );
    let c4_method_leak = expect_reject(
        r#"
mut slot = None
trait Poly a do
    f :: a -> b -> b
end
impl Poly Int do
    f = _ -> x -> do
        slot := Some x
        x
    end
end
0
"#,
        "R16-C4 method-local quantified var b mut leak",
    );
    assert!(
        c4_method_leak.contains("cannot escape") || c4_method_leak.contains("Rigid"),
        "R16-C4 method-local var leak expected skolem error, got: {c4_method_leak}"
    );
    let c4_method_eff_leak = expect_reject(
        r#"
mut slot = None
trait EffPoly a do
    apply :: a -> (() -> Int can e) -> Int can e
end
impl EffPoly Int do
    apply = _ -> g -> do
        slot := Some g
        g ()
    end
end
0
"#,
        "R16-C4 method-local effect var mut leak",
    );
    assert!(
        c4_method_eff_leak.contains("cannot escape") || c4_method_eff_leak.contains("Rigid"),
        "R16-C4 method-local effect var leak expected skolem error, got: {c4_method_eff_leak}"
    );
    let _ = expect_reject(
        r#"
trait OpenPoly a do
    get-x :: a -> { x :: Int, .. } -> Int
end
impl OpenPoly Int do
    get-x = _ -> r -> r.nonexistent
end
0
"#,
        "R16-C4 method-local open record nonexistent field",
    );

    // 4. `infer_contract_decl` base type: effect var (`AnyFn`), open record (`HasX`), wildcard (`Wild`).
    let c4_anyfn = expect_reject(
        r#"
mut slot = None
type AnyFn = (() -> () can e) where f -> do
    slot := Some f
    true
end
0
"#,
        "R16-C4 contract AnyFn effect var mut leak",
    );
    assert!(
        c4_anyfn.contains("cannot escape") || c4_anyfn.contains("Rigid"),
        "R16-C4 contract AnyFn expected skolem error, got: {c4_anyfn}"
    );
    let c4_hasx_leak = expect_reject(
        r#"
mut slot = None
type HasX = { x :: Int, .. } where r -> do
    slot := Some r
    r.x > 0
end
0
"#,
        "R16-C4 contract HasX open record mut leak",
    );
    assert!(
        c4_hasx_leak.contains("cannot escape") || c4_hasx_leak.contains("Rigid"),
        "R16-C4 contract HasX leak expected skolem error, got: {c4_hasx_leak}"
    );
    let _ = expect_reject(
        r#"
type HasX = { x :: Int, .. } where r -> r.nonexistent == 1
0
"#,
        "R16-C4 contract HasX open record nonexistent field",
    );
    let c4_wild_leak = expect_reject(
        r#"
mut slot = None
type Wild = _ where x -> do
    slot := Some x
    true
end
0
"#,
        "R16-C4 contract Wild wildcard mut leak",
    );
    assert!(
        c4_wild_leak.contains("cannot escape") || c4_wild_leak.contains("Rigid"),
        "R16-C4 contract Wild leak expected skolem error, got: {c4_wild_leak}"
    );
    let _ = expect_reject(
        r#"
type Wild = _ where x -> x + 1 > 0
0
"#,
        "R16-C4 contract Wild wildcard unified with Int",
    );

    // 5. Positive controls for R16-C4.
    let c4_pos = r#"
record Pt = { x :: Int, y :: String }
record Pt2 = { x :: Int, z :: Bool }
trait Poly a do
    poly-id :: a -> b -> b
end
impl Poly Int do
    poly-id = _ -> x -> x
end
trait HeadX a do
    head-x :: a -> Int
end
impl HeadX [{ x :: Int, .. }] do
    head-x = xs -> match xs do
        | [r] -> r.x
        | _ -> 0
    end
end
type ValidHasX = { x :: Int, .. } where r -> r.x > 0
check-rec :: ValidHasX -> Int can Condition
check-rec = r -> r.x
a = poly-id 0 20
b = head-x [Pt { x = 12, y = "ok" }]
c = check-rec (Pt2 { x = 10, z = true })
a + b + c
"#;
    assert_eq!(
        run_checked(c4_pos, "R16-C4 valid poly method, nested open record impl, and open record contract"),
        Data::Integer(42)
    );

    // --- R16-C6: Metered & fast-skipped `improve_wanted_slice` / `try_improve_unique_multi_param_impl` ---
    // 1. Panel A C2: `W=50, B=200` single-param `trait Tr a` + monomorphic `mut t0..mut t13` DAG (`box_mono_ty`) finishes sub-second.
    {
        let mut src = String::with_capacity(32_000);
        src.push_str(
            "trait Tr a do\n  tr :: a -> Int\nend\nf = p -> x -> do\n  mut t0 = (x, x)\n",
        );
        for i in 1..=13 {
            let prev = i - 1;
            src.push_str(&format!("  mut t{i} = (t{prev}, t{prev})\n"));
        }
        src.push_str("  _ = 1 ~~ p\n");
        for _ in 0..50 {
            src.push_str("  _ = tr t13\n");
        }
        for _ in 0..200 {
            src.push_str("  _ = do\n    effect Local-E\n    1\n  end\n");
        }
        src.push_str("  1\nend\n1\n");
        let t = Instant::now();
        let err = compile_standalone(&src)
            .expect_err("R16-C6 W=50 B=200 single-param Tr without impl must reject cleanly");
        assert!(
            t.elapsed().as_secs() < 2,
            "R16-C6 W=50 B=200 single-param Tr must finish sub-second, took {:?}",
            t.elapsed()
        );
        let msg = format!("{err}");
        assert!(
            msg.contains("No `impl`") || msg.contains("complexity limit"),
            "R16-C6 W=50 B=200 single-param Tr unexpected error: {msg}"
        );
    }

    // 2. Positive control: `W=50, B=200` single-param `trait Tr a` + `impl Tr (a, b)` + `mut t0..mut t9` compiles and evaluates to 1 sub-second.
    {
        let mut src = String::with_capacity(32_000);
        src.push_str(
            "trait Tr a do\n  tr :: a -> Int\nend\nimpl Tr (a, b) do\n  tr = _ -> 1\nend\nf = p -> do\n  mut t0 = (1, 1)\n",
        );
        for i in 1..=9 {
            let prev = i - 1;
            src.push_str(&format!("  mut t{i} = (t{prev}, t{prev})\n"));
        }
        src.push_str("  _ = 1 ~~ p\n");
        for _ in 0..50 {
            src.push_str("  _ = tr t9\n");
        }
        for _ in 0..200 {
            src.push_str("  _ = do\n    effect Local-E\n    1\n  end\n");
        }
        src.push_str("  1\nend\n1\n");
        let t = Instant::now();
        let val = run_checked(&src, "R16-C6 W=50 B=200 single-param Tr positive control");
        assert!(
            t.elapsed().as_secs() < 2,
            "R16-C6 single-param Tr positive control must finish sub-second, took {:?}",
            t.elapsed()
        );
        assert_eq!(val, Data::Integer(1));
    }

    // 3. Multi-param `trait M a b` sibling test with `W=50, B=200` + monomorphic `mut t0..mut t13` DAG bounded by `MAX_UNIFY_STEPS`.
    {
        let mut src = String::with_capacity(32_000);
        src.push_str(
            "trait M a b do\n  mm :: (a, b) -> Int\nend\nf = p -> q -> x -> do\n  mut t0 = (x, x)\n",
        );
        for i in 1..=13 {
            let prev = i - 1;
            src.push_str(&format!("  mut t{i} = (t{prev}, t{prev})\n"));
        }
        src.push_str("  _ = 1 ~~ p\n");
        for _ in 0..50 {
            src.push_str("  _ = mm (t13, q)\n");
        }
        for _ in 0..200 {
            src.push_str("  _ = do\n    effect Local-E\n    1\n  end\n");
        }
        src.push_str("  1\nend\n1\n");
        let t = Instant::now();
        let err = compile_standalone(&src)
            .expect_err("R16-C6 multi-param M with mut t13 DAG must hit complexity limit");
        assert!(
            t.elapsed().as_secs() < 2,
            "R16-C6 multi-param M must fail fast, took {:?}",
            t.elapsed()
        );
        assert!(
            format!("{err}").contains("complexity limit"),
            "R16-C6 multi-param M expected complexity limit, got: {err}"
        );
    }

    // --- R16-C7: String-weighted `resolve_type_budget` across `resolve_type_expr`, `resolve_portable_type_expr_inner`, and `charge_ty_nodes_budget` ---
    // 1. 10-line `D12 "<65536 bytes>"`.
    {
        let big = "a".repeat(65_536);
        let mut src = String::with_capacity(70_000);
        src.push_str("type D0 a = (a, a)\n");
        for i in 1..=12 {
            let prev = i - 1;
            src.push_str(&format!("type D{i} a = (D{prev} a, D{prev} a)\n"));
        }
        src.push_str(&format!("f :: D12 \"{big}\" -> Int\nf = _ -> 1\n1\n"));
        let t = Instant::now();
        let err = compile_standalone(&src)
            .expect_err("R16-C7 D12 65 KiB LitString must hit resolve_type_budget");
        assert!(
            t.elapsed().as_secs() < 2,
            "R16-C7 D12 65 KiB LitString must fail fast, took {:?}",
            t.elapsed()
        );
        assert!(
            format!("{err}").contains("complexity limit"),
            "R16-C7 D12 65 KiB LitString expected complexity limit, got: {err}"
        );
    }

    // 2. Non-parametric `S0..S12` over 65 KiB string.
    {
        let big = "b".repeat(65_536);
        let mut src = String::with_capacity(70_000);
        src.push_str(&format!("type S0 = \"{big}\"\n"));
        for i in 1..=12 {
            let prev = i - 1;
            src.push_str(&format!("type S{i} = (S{prev}, S{prev})\n"));
        }
        src.push_str("f :: S12 -> Int\nf = _ -> 1\n1\n");
        let t = Instant::now();
        let err = compile_standalone(&src)
            .expect_err("R16-C7 non-parametric S0..S12 65 KiB string must hit resolve_type_budget");
        assert!(
            t.elapsed().as_secs() < 2,
            "R16-C7 S0..S12 must fail fast, took {:?}",
            t.elapsed()
        );
        assert!(
            format!("{err}").contains("complexity limit"),
            "R16-C7 S0..S12 expected complexity limit, got: {err}"
        );
    }

    // 3. 10-line `D12 T<4094 A's>`.
    {
        let long_name = format!("T{}", "A".repeat(4094));
        let mut src = String::with_capacity(16_000);
        src.push_str(&format!("opaque type {long_name} = Int\ntype D0 a = (a, a)\n"));
        for i in 1..=12 {
            let prev = i - 1;
            src.push_str(&format!("type D{i} a = (D{prev} a, D{prev} a)\n"));
        }
        src.push_str(&format!("f :: D12 {long_name} -> Int\nf = _ -> 1\n1\n"));
        let t = Instant::now();
        let err = compile_standalone(&src)
            .expect_err("R16-C7 D12 T<4094 A's> must hit resolve_type_budget");
        assert!(
            t.elapsed().as_secs() < 2,
            "R16-C7 D12 T<4094 A's> must fail fast, took {:?}",
            t.elapsed()
        );
        assert!(
            format!("{err}").contains("complexity limit"),
            "R16-C7 D12 T<4094 A's> expected complexity limit, got: {err}"
        );
    }

    // --- R16-H1: String-weighted `DeferredSmartMatch` metering & zero unconditional `backup` clone ---
    // 1. Panel A H4 #1: non-speculative `S=15, B=500` with 10x 65 KiB strings.
    {
        let big = "x".repeat(65_536);
        let mut src = String::with_capacity(160_000);
        src.push_str(&format!(
            "s :: \"{big}\"\ns = \"{big}\"\nbig = (s, s, s, s, s, s, s, s, s, s)\nf = p -> do\n"
        ));
        for _ in 0..15 {
            src.push_str("  _ = big ~~ p\n");
        }
        for _ in 0..500 {
            src.push_str("  _ = do\n    effect Local-E\n    1\n  end\n");
        }
        src.push_str("  1\nend\n1\n");
        let t = Instant::now();
        let err = compile_standalone(&src)
            .expect_err("R16-H1 non-speculative S=15 B=500 with 10x 65 KiB strings must hit complexity limit");
        assert!(
            t.elapsed().as_secs() < 2,
            "R16-H1 non-speculative S=15 B=500 must fail fast, took {:?}",
            t.elapsed()
        );
        assert!(
            format!("{err}").contains("complexity limit"),
            "R16-H1 non-speculative S=15 B=500 expected complexity limit, got: {err}"
        );
    }

    // 2. Panel A H4 #2: speculative intersection `S=15, B=250` with 10x 65 KiB strings.
    {
        let big = "y".repeat(65_536);
        let mut src = String::with_capacity(160_000);
        src.push_str(&format!(
            "s :: \"{big}\"\ns = \"{big}\"\nbig = (s, s, s, s, s, s, s, s, s, s)\ng :: (Int -> Int) & (String -> String)\ng = x -> if is-int x then do\n  f = p -> do\n"
        ));
        for _ in 0..15 {
            src.push_str("    _ = big ~~ p\n");
        }
        for _ in 0..250 {
            src.push_str("    _ = do\n      effect Local-E\n      1\n    end\n");
        }
        src.push_str("    1\n  end\n  _ = f\n  x\nend else x\ng 42\n");
        let t = Instant::now();
        let err = compile_standalone(&src)
            .expect_err("R16-H1 speculative intersection S=15 B=250 with 10x 65 KiB strings must hit complexity limit");
        assert!(
            t.elapsed().as_secs() < 2,
            "R16-H1 speculative intersection S=15 B=250 must fail fast, took {:?}",
            t.elapsed()
        );
        assert!(
            format!("{err}").contains("complexity limit"),
            "R16-H1 speculative intersection S=15 B=250 expected complexity limit, got: {err}"
        );
    }
}

#[test]
fn wave9b_r17_c1_c2_c3_c4_c5_c6_c7_h1_h2_l1_regressions() {
    use std::path::Path;
    use std::time::Instant;

    let compile_standalone = |code: &str| {
        Host::sandbox(500_000).compile_bytecode(Source::new(code, Path::new("r17_test.kk")))
    };
    let eval_standalone = |code: &str| -> Result<Data, String> {
        let bc = compile_standalone(code).map_err(|e| e.to_string())?;
        Host::sandbox(500_000)
            .run_bytecode(bc)
            .map_err(|e| e.to_string())
    };

    // --- R17-C1: Propagate `effect_scope_stack` tags out of non-scope-closing `Base::Block` ---
    // 1. Panel B C1 #1: nested `do effect Secret; () end` inside lambda returning `() -> Secret ()`.
    let c1_nested_lambda = r#"
make = () -> do
    do
        effect Secret
        ()
    end
    () -> Secret ()
end
make
"#;
    let err_c1_1 = compile_standalone(c1_nested_lambda)
        .expect_err("R17-C1 #1 nested do effect escape from lambda must be rejected");
    assert!(
        format!("{err_c1_1}").contains("escapes its declaring scope"),
        "R17-C1 #1 unexpected error: {err_c1_1}"
    );

    // 2. Panel B C1 #2: nested `do effect Secret; () end` inside `mod` exporting `f = () -> Secret ()`.
    let c1_nested_mod = r#"
m = mod do
    @pub { f }
    do
        effect Secret
        ()
    end
    f = () -> Secret ()
end
m.f
"#;
    let err_c1_2 = compile_standalone(c1_nested_mod)
        .expect_err("R17-C1 #2 nested do effect escape from mod must be rejected");
    assert!(
        format!("{err_c1_2}").contains("escapes its declaring scope"),
        "R17-C1 #2 unexpected error: {err_c1_2}"
    );

    // 3. Panel B C1 #3a: nested `do effect Secret; mut slot = () -> Secret (); () end; slot` (plain).
    let c1_nested_mut_plain = r#"
make = () -> do
    do
        effect Secret
        mut slot = () -> Secret ()
        ()
    end
    slot
end
make
"#;
    let err_c1_3a = compile_standalone(c1_nested_mut_plain)
        .expect_err("R17-C1 #3a nested do mut slot effect escape must be rejected");
    assert!(
        format!("{err_c1_3a}").contains("escapes its declaring scope"),
        "R17-C1 #3a unexpected error: {err_c1_3a}"
    );

    // 4. Panel B C1 #3b: bidirectional `f :: () -> (() -> () can e)` variant.
    let c1_nested_mut_bidir = r#"
f :: () -> (() -> () can e)
f = () -> do
    do
        effect Secret
        mut slot = () -> Secret ()
        ()
    end
    slot
end
f
"#;
    let err_c1_3b = compile_standalone(c1_nested_mut_bidir)
        .expect_err("R17-C1 #3b bidirectional nested do mut slot effect escape must be rejected");
    assert!(
        format!("{err_c1_3b}").contains("escapes its declaring scope"),
        "R17-C1 #3b unexpected error: {err_c1_3b}"
    );

    // 5. Standalone `x = do effect Secret; () -> Secret () end` still fails immediately.
    let err_c1_standalone =
        compile_standalone("x = do\n    effect Secret\n    () -> Secret ()\nend\nx\n")
            .expect_err("R17-C1 standalone non-root do block escape must still fail");
    assert!(
        format!("{err_c1_standalone}").contains("escapes its declaring scope"),
        "R17-C1 standalone unexpected error: {err_c1_standalone}"
    );

    // 6. Positive controls: locally handled nested `do effect Secret` inside lambda and at top level.
    let c1_pos_lambda = r#"
make = () -> do
    do
        effect Secret
        ()
    end
    handle (Secret ()) with k do
        | Secret () -> k.resume 42
    end
end
make ()
"#;
    assert_eq!(
        eval_standalone(c1_pos_lambda)
            .expect("R17-C1 positive control in lambda must evaluate to 42"),
        Data::Integer(42)
    );
    let c1_pos_top = r#"
do
    do
        effect Secret
        ()
    end
    handle (Secret ()) with k do
        | Secret () -> k.resume 42
    end
end
"#;
    assert_eq!(
        eval_standalone(c1_pos_top)
            .expect("R17-C1 positive control at top level must evaluate to 42"),
        Data::Integer(42)
    );

    // --- R17-C2: Recursively scan `nested_modules` `impl`s in `infer_module_detailed` ---
    // 1. Panel B C2 live crash counterexample (1-hop `outer -> sub`).
    let c2_one_hop = r#"
trait Boom a can e = do
    boom :: a -> Int can e
end
outer = mod do
    @pub { sub }
    effect Secret
    sub = mod do
        @pub { x }
        x = 1
        impl Boom Int can Secret = do
            boom = _ -> Secret ()
        end
    end
end
use outer.{ sub }
use sub.{ x }
boom x
"#;
    let err_c2_1 = compile_standalone(c2_one_hop)
        .expect_err("R17-C2 1-hop nested submodule effectful impl must be rejected");
    assert!(
        format!("{err_c2_1}").contains("escapes its declaring scope"),
        "R17-C2 1-hop unexpected error: {err_c2_1}"
    );

    // 2. 2-hop nested submodule variant (`outer -> mid -> sub`).
    let c2_two_hop = r#"
trait Boom a can e = do
    boom :: a -> Int can e
end
outer = mod do
    @pub { mid }
    effect Secret
    mid = mod do
        @pub { sub }
        sub = mod do
            @pub { x }
            x = 1
            impl Boom Int can Secret = do
                boom = _ -> Secret ()
            end
        end
    end
end
use outer.{ mid }
use mid.{ sub }
use sub.{ x }
boom x
"#;
    let err_c2_2 = compile_standalone(c2_two_hop)
        .expect_err("R17-C2 2-hop nested submodule effectful impl must be rejected");
    assert!(
        format!("{err_c2_2}").contains("escapes its declaring scope"),
        "R17-C2 2-hop unexpected error: {err_c2_2}"
    );

    // 3. Positive control: `outer` exports `@pub { sub, Secret }`.
    let c2_pos = r#"
trait Boom a can e = do
    boom :: a -> Int can e
end
outer = mod do
    @pub { sub, Secret }
    effect Secret
    sub = mod do
        @pub { x }
        x = 1
        impl Boom Int can Secret = do
            boom = _ -> Secret ()
        end
    end
end
use outer.{ sub, Secret }
use sub.{ x }
handle (boom x) with k do
    | Secret () -> k.resume 42
end
"#;
    assert_eq!(
        eval_standalone(c2_pos)
            .expect("R17-C2 positive control with exported Secret must evaluate to 42"),
        Data::Integer(42)
    );

    // --- R17-C3: Reject cyclic parameter permutations in `type_def_handle_delivery_modes` ---
    // 1. Panel B C3 live crash counterexample: `Bad a b` with `Swap (Bad b a)` + `HideSnd`.
    let c3_swap_exact = r#"
type HideSnd a = | HideSnd (() -> ())
type Bad a b = | Leaf a | Hidden (HideSnd b) | Swap (Bad b a)
leak = () -> do
    effect Secret
    thunk = () -> Secret ()
    v = if false then Leaf (Secret, thunk) else Swap (Hidden (HideSnd (() -> ())))
    (v, thunk)
end
leak
"#;
    let err_c3_1 = compile_standalone(c3_swap_exact)
        .expect_err("R17-C3 Swap (Bad b a) cycle permutation must be rejected");
    assert!(
        format!("{err_c3_1}").contains("escapes its declaring scope"),
        "R17-C3 Swap unexpected error: {err_c3_1}"
    );

    // Also test direct co-located branch bypass without an outer sibling thunk:
    // `Swap (Hidden (HideSnd ()))` must NOT cancel a co-located thunk via `Bad`'s first param.
    let c3_swap_colocated = r#"
type HideSnd a = | HideSnd (() -> ())
type Bad a b = | Leaf a | Hidden (HideSnd b) | Swap (Bad b a)
leak = () -> do
    effect Secret
    thunk = () -> Secret ()
    if false then Leaf (Secret, thunk) else Swap (Hidden (HideSnd (() -> ())))
end
leak
"#;
    let err_c3_1b = compile_standalone(c3_swap_colocated)
        .expect_err("R17-C3 co-located Swap (Bad b a) must be rejected");
    assert!(
        format!("{err_c3_1b}").contains("escapes its declaring scope"),
        "R17-C3 co-located Swap unexpected error: {err_c3_1b}"
    );

    // 2. Mutually recursive parameter swap (`Even a b` / `Odd b a`).
    let c3_mutual_swap = r#"
type HideSnd a = | HideSnd (() -> ())
type Even a b = | ELeaf a | EToO (Odd b a)
type Odd a b = | OHide (HideSnd b) | OToE (Even a b)
leak = () -> do
    effect Secret
    thunk = () -> Secret ()
    if false then ELeaf (Secret, thunk) else EToO (OHide (HideSnd (() -> ())))
end
leak
"#;
    let err_c3_2 = compile_standalone(c3_mutual_swap)
        .expect_err("R17-C3 mutually recursive Even/Odd parameter swap must be rejected");
    assert!(
        format!("{err_c3_2}").contains("escapes its declaring scope"),
        "R17-C3 mutual swap unexpected error: {err_c3_2}"
    );

    // 3. Positive control: regular identity self-recursive `Tree a` still passes as `CoLocatedBranch`.
    let c3_tree_ok = r#"
type Tree a = | Leaf a | Node (Tree a, Tree a)
mk = () -> do
    effect Secret
    Leaf (Secret, () -> Secret ())
end
match (mk ()) do
    | Leaf (h, f) -> handle (f ()) with k do
        | h () -> k.resume 42
    end
    | Node _ -> 0
end
"#;
    assert_eq!(
        eval_standalone(c3_tree_ok)
            .expect("R17-C3 positive control identity self-recursive Tree must evaluate to 42"),
        Data::Integer(42)
    );

    // --- R17-C4: Reject undeclared vars, `_`, `{ .. }`, and `can e` in nominal declarations ---
    let c4_cases = [
        ("record Cast = { x :: b }\n0\n", "Undeclared type variable"),
        ("type BadAdt = | Box _\n0\n", "Wildcard type"),
        ("record BadOpen = { g :: { x :: Int, .. } }\n0\n", "Open structural record"),
        ("record BadEff = { f :: () -> () can e }\n0\n", "Unbound effect variable"),
        ("type BadAdtEff = | Wrap (() -> () can e)\n0\n", "Unbound effect variable"),
        ("opaque type Box = () -> () can e\n0\n", "Unbound effect variable"),
        (
            "record BadEffC = { f :: () -> () can e } where _ -> true\n0\n",
            "Unbound effect variable",
        ),
        (
            "opaque type Inner a = a\nopaque type Outer = Inner { x :: Int, .. }\n0\n",
            "Open structural record",
        ),
        (
            "type OpenFn = () -> () can e\nrecord Sneaky = { f :: OpenFn }\n0\n",
            "Unbound effect variable",
        ),
    ];
    for (src, expected_msg) in c4_cases {
        let err = compile_standalone(src)
            .expect_err(&format!("R17-C4 nominal decl must be rejected: {src}"));
        assert!(
            format!("{err}").contains(expected_msg),
            "R17-C4 expected `{expected_msg}` for `{src}`, got: {err}"
        );
    }
    // Positive controls for R17-C4 (updated in R18-C4 to bind `r` as a type parameter):
    // closed parametric nominal decl with `has_fields` constraint on declared `r`.
    let c4_pos = r#"
type Wrap a r = | Wrap (r has { f :: a } => r -> Int)
record Boxed = { f :: Int }
w = Wrap (r -> r.f + 1)
match w do
    | Wrap g -> g (Boxed { f = 41 })
end
"#;
    assert_eq!(
        eval_standalone(c4_pos).expect("R17-C4 positive control Wrap with has_fields must pass"),
        Data::Integer(42)
    );

    // --- R17-C5: Cumulative `depth <= MAX_TY_WALK_DEPTH` across alias/contract/cycle walks on a 2 MiB stack ---
    {
        let handle = std::thread::Builder::new()
            .name("r17-c5-2mib-stack".into())
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let make_nested_list = |inner: &str, depth: usize| -> String {
                    let mut s = String::with_capacity(depth * 2 + inner.len());
                    for _ in 0..depth {
                        s.push('[');
                    }
                    s.push_str(inner);
                    for _ in 0..depth {
                        s.push(']');
                    }
                    s
                };
                let run_check = |label: &str, src: &str| {
                    let err = Host::sandbox(500_000)
                        .compile_bytecode(Source::new(src, Path::new("r17_c5.kk")))
                        .expect_err(&format!("R17-C5 {label} must reject at nesting depth"));
                    let msg = format!("{err}");
                    assert!(
                        msg.contains("nesting depth") || msg.contains("complexity limit"),
                        "R17-C5 {label} unexpected diagnostic: {msg}"
                    );
                };

                // 1. Panel A C1 #1: `A0..A4` (5 aliases of 90 nested lists).
                let mut a4 = format!("type A0 = {}\n", make_nested_list("Int", 90));
                for i in 1..=4 {
                    a4.push_str(&format!(
                        "type A{i} = {}\n",
                        make_nested_list(&format!("A{}", i - 1), 90)
                    ));
                }
                a4.push_str("0\n");
                run_check("A0..A4", &a4);

                // 2. Panel A C1 #2: `A0..A19` (20 aliases of 90 nested lists).
                let mut a19 = format!("type A0 = {}\n", make_nested_list("Int", 90));
                for i in 1..=19 {
                    a19.push_str(&format!(
                        "type A{i} = {}\n",
                        make_nested_list(&format!("A{}", i - 1), 90)
                    ));
                }
                a19.push_str("0\n");
                run_check("A0..A19", &a19);

                // 3. Panel A C1 #3: forward contracts `C19..C0`.
                let mut c19 = String::new();
                for i in (1..=19).rev() {
                    c19.push_str(&format!(
                        "type C{i} = {} where _ -> true\n",
                        make_nested_list(&format!("C{}", i - 1), 90)
                    ));
                }
                c19.push_str(&format!(
                    "type C0 = {} where _ -> true\n0\n",
                    make_nested_list("Int", 90)
                ));
                run_check("forward contracts C19..C0", &c19);

                // 4. Panel A C1 #4: 11 `opaque type` aliases `A0..A10`.
                let mut o10 = format!("opaque type A0 = {}\n", make_nested_list("Int", 90));
                for i in 1..=10 {
                    o10.push_str(&format!(
                        "opaque type A{i} = {}\n",
                        make_nested_list(&format!("A{}", i - 1), 90)
                    ));
                }
                o10.push_str("0\n");
                run_check("opaque A0..A10", &o10);
            })
            .expect("spawn r17-c5 2 MiB stack thread");
        handle.join().expect("r17-c5 2 MiB stack thread must not abort");
    }

    // --- R17-C6: Budget `qualify_portable_effect_row`, `qualify_portable_type_expr`, and `register_effect_alias` ---
    // 1. Panel A C2 #1: 28-line `type Big = (() -> () can All, ... 2500x)` effect alias bomb.
    {
        let mut src = String::with_capacity(80_000);
        for i in 0..25 {
            src.push_str(&format!("effect E{i}\n"));
        }
        src.push_str("effect All = (");
        for i in 0..25 {
            if i > 0 {
                src.push_str(", ");
            }
            src.push_str(&format!("E{i}"));
        }
        src.push_str(")\ntype Big = (");
        for i in 0..2500 {
            if i > 0 {
                src.push_str(", ");
            }
            src.push_str("() -> () can All");
        }
        src.push_str(")\n0\n");
        let t = Instant::now();
        let err = compile_standalone(&src)
            .expect_err("R17-C6 28-line type Big effect-alias bomb must hit resolve_type_budget");
        assert!(
            t.elapsed().as_secs() < 2,
            "R17-C6 type Big bomb must fail fast, took {:?}",
            t.elapsed()
        );
        assert!(
            format!("{err}").contains("complexity limit"),
            "R17-C6 type Big bomb expected complexity limit, got: {err}"
        );
    }

    // 2. Panel A C2 #2: 50x 4 KiB effect alias bomb.
    {
        let pad = "A".repeat(4000);
        let mut src = String::with_capacity(250_000);
        for i in 0..50 {
            src.push_str(&format!("effect E{i}{pad}\n"));
        }
        src.push_str("effect A0 = (");
        for i in 0..50 {
            if i > 0 {
                src.push_str(", ");
            }
            src.push_str(&format!("E{i}{pad}"));
        }
        src.push_str(")\n");
        for k in 1..50 {
            src.push_str(&format!("effect A{k} = (A{})\n", k - 1));
        }
        src.push_str("0\n");
        let t = Instant::now();
        let err = compile_standalone(&src)
            .expect_err("R17-C6 50x 4 KiB effect alias bomb must hit resolve_type_budget");
        assert!(
            t.elapsed().as_secs() < 2,
            "R17-C6 50x 4 KiB effect alias bomb must fail fast, took {:?}",
            t.elapsed()
        );
        assert!(
            format!("{err}").contains("complexity limit"),
            "R17-C6 50x 4 KiB effect alias bomb expected complexity limit, got: {err}"
        );
    }

    // --- R17-C7: Eliminate `O(D * M * L)` CPU DoS in `prune_closed_mut_syms_from` ---
    // Panel A C3: `D = 100` nested `if` scopes wrapping `L = 600` chained open `mut` vars.
    {
        let handle = std::thread::Builder::new()
            .name("r17-c7-nested-if".into())
            .stack_size(8 * 1024 * 1024)
            .spawn(|| {
                let eval_c7 = |code: &str| -> Result<Data, String> {
                    let bc = Host::sandbox(500_000)
                        .compile_bytecode(Source::new(code, Path::new("r17_c7.kk")))
                        .map_err(|e| e.to_string())?;
                    Host::sandbox(500_000)
                        .run_bytecode(bc)
                        .map_err(|e| e.to_string())
                };
                let make_nested_if = |depth: usize, chain_len: usize| -> String {
                    let mut src = String::with_capacity(chain_len * 48 + depth * 32);
                    for _ in 0..depth {
                        src.push_str("if true then ");
                    }
                    src.push_str("do\n");
                    for i in 0..chain_len {
                        src.push_str(&format!("mut v{i} = []\n"));
                    }
                    for i in 0..(chain_len - 1) {
                        src.push_str(&format!("_ = if false then v{i} else v{}\n", i + 1));
                    }
                    src.push_str("0\nend");
                    for _ in 0..depth {
                        src.push_str(" else 0");
                    }
                    src.push('\n');
                    src
                };
                let baseline_src = make_nested_if(1, 600);
                assert_eq!(
                    eval_c7(&baseline_src)
                        .expect("R17-C7 D=1 L=600 baseline must evaluate cleanly"),
                    Data::Integer(0)
                );
                let deep_src = make_nested_if(100, 600);
                let t = Instant::now();
                let res = eval_c7(&deep_src);
                assert!(
                    t.elapsed().as_secs() < 3,
                    "R17-C7 D=100 L=600 nested if must finish sub-3s, took {:?}",
                    t.elapsed()
                );
                assert_eq!(
                    res.expect("R17-C7 D=100 L=600 nested if must evaluate cleanly to 0"),
                    Data::Integer(0)
                );
            })
            .expect("spawn r17-c7 thread");
        handle.join().expect("r17-c7 thread must succeed");
    }

    // --- R17-H1: Zero `TypeDef::clone()` / `TraitDef::clone()` in `resolve_type_expr*` ---
    // 1. Panel A H4 #1: 8,000-ctor `Big` ADT + `D0..D11`.
    {
        let mut src = String::with_capacity(120_000);
        src.push_str("type Big =\n");
        for i in 0..8000 {
            src.push_str(&format!("    | C{i}\n"));
        }
        src.push_str("type D0 = (Big, Big)\n");
        for k in 1..=11 {
            src.push_str(&format!("type D{k} = (D{}, D{})\n", k - 1, k - 1));
        }
        src.push_str("f :: D11 -> Int\nf = _ -> 1\n0\n");
        let t = Instant::now();
        let res = compile_standalone(&src);
        assert!(
            t.elapsed().as_secs() < 3,
            "R17-H1 8,000-ctor Big + D0..D11 must finish sub-3s, took {:?}",
            t.elapsed()
        );
        assert!(
            res.is_ok() || format!("{}", res.unwrap_err()).contains("complexity limit"),
            "R17-H1 8,000-ctor Big + D0..D11 must succeed or hit complexity limit cleanly"
        );
    }

    // 2. Panel A H4 #2: 1,000-method `BigTr` trait + `D0..D11`.
    {
        let mut src = String::with_capacity(40_000);
        src.push_str("trait BigTr a = do\n");
        for i in 0..1000 {
            src.push_str(&format!("    m{i} :: a -> Int\n"));
        }
        src.push_str("end\n");
        src.push_str("type D0 a = (BigTr a => a -> Int, BigTr a => a -> Int)\n");
        for k in 1..=11 {
            src.push_str(&format!("type D{k} a = (D{} a, D{} a)\n", k - 1, k - 1));
        }
        src.push_str("f :: D11 Int -> Int\nf = _ -> 1\n0\n");
        let t = Instant::now();
        let res = compile_standalone(&src);
        assert!(
            t.elapsed().as_secs() < 3,
            "R17-H1 1,000-method BigTr + D0..D11 must finish sub-3s, took {:?}",
            t.elapsed()
        );
        assert!(
            res.is_ok() || format!("{}", res.unwrap_err()).contains("complexity limit"),
            "R17-H1 1,000-method BigTr + D0..D11 must succeed or hit complexity limit cleanly"
        );
    }

    // --- R17-H2: String-weighted `ty_node_count_capped` rejects 1 MiB / 2.5 MiB string `Ty::intersection` bombs ---
    for size in [1_048_576usize, 2_621_440usize] {
        let huge = "z".repeat(size);
        let src = format!(
            "f :: (not \"{huge}\" & (Int | String) & (Int | Bool) & (Int | Keyword) & (Int | Float) & (Int | ()) & (String | Bool) -> Int)\nf = _ -> 1\n0\n"
        );
        let t = Instant::now();
        let res = compile_standalone(&src);
        assert!(
            t.elapsed().as_secs() < 3,
            "R17-H2 {size}-byte string Ty::intersection bomb must stay fast and bounded, took {:?}",
            t.elapsed()
        );
        assert!(
            res.is_ok() || format!("{}", res.unwrap_err()).contains("complexity limit"),
            "R17-H2 {size}-byte string bomb must either succeed bounded or fail with complexity limit"
        );
    }

    // --- R17-L1: `infer_contract_decl` `TypeDeclBody::Record` `pre_mut_len` pruning, truncation, and effect scope ---
    let l1_ok = r#"
record Pos = { x :: Int } where r -> do
    mut tmp = r.x
    tmp > 0
end
p = Pos { x = 42 }
p.x
"#;
    assert_eq!(
        eval_standalone(l1_ok).expect("R17-L1 record where predicate with local mut must pass"),
        Data::Integer(42)
    );
    let l1_escape_err = compile_standalone(
        r#"
mut leak-slot = () -> ()
record Bad = { x :: Int } where do
    effect Secret
    leak-slot := () -> Secret ()
    _ -> true
end
0
"#,
    )
    .expect_err("R17-L1 record where predicate leaking local effect into outer mut must fail");
    assert!(
        format!("{l1_escape_err}").contains("escapes its declaring scope"),
        "R17-L1 unexpected error: {l1_escape_err}"
    );
}

#[test]
fn wave9b_r18_c1_c2_c3_c4_a_c1_c2_c3_h1_h2_m1_regressions() {
    use kikkoscript::{Data, Host};
    use std::path::Path;
    use std::time::Instant;

    fn compile_standalone(src: &str) -> Result<HostBytecode, kikkoscript::host::HostError> {
        Host::sandbox(500_000).compile_bytecode(Source::new(src, Path::new("r18.kk")))
    }

    fn eval_standalone(src: &str) -> Result<Data, kikkoscript::host::HostError> {
        let bc = compile_standalone(src)?;
        Host::sandbox(2_000_000).run_bytecode(bc)
    }

    let expect_escape = |label: &str, src: &str| {
        let err = compile_standalone(src)
            .expect_err(&format!("{label} must be rejected statically"));
        let msg = format!("{err}");
        assert!(
            msg.contains("escapes its declaring scope"),
            "{label} expected local-effect escape diagnostic, got: {msg}"
        );
    };

    // --- R18-C1: Local generative `effect` cannot escape through pre-existing outer unification vars ---
    // 1. Panel B #1: outer `EffectHandle` payload leak.
    expect_escape(
        "R18-C1 outer EffectHandle payload leak",
        r#"
effect Global
leaked = handle do
    effect Secret
    Global (() -> Secret ())
    () -> ()
end with do
    | Global f -> f
end
leaked ()
"#,
    );
    // 2. Panel B #2: immutable `make-cell` closure leak (no visible outer `mut` in caller scope).
    expect_escape(
        "R18-C1 make-cell closure leak",
        r#"
make-cell = -> do
    mut slot = None
    ((-> slot), (v -> do slot := Some v end))
end
(get, set) = make-cell ()
_ = do
    effect Secret
    set (() -> Secret ())
end
match get () do
    | Some f -> f ()
    | None -> ()
end
"#,
    );
    // 3. Panel B #3a: lambda `arg_ty` escape (`infer_lambda`).
    expect_escape(
        "R18-C1 infer_lambda arg_ty escape",
        r#"
use-secret = f -> do
    effect Secret
    f (() -> Secret ())
end
id = g -> g
leaked = use-secret id
leaked ()
"#,
    );
    // 4. Panel B #3b: bidirectional `ScopedLambda` `exp_arg` escape (`check_expr`).
    expect_escape(
        "R18-C1 bidirectional ScopedLambda exp_arg escape",
        r#"
use-secret :: ((a -> a) -> a) | Bool
use-secret = f -> do
    effect Secret
    f (() -> Secret ())
end
0
"#,
    );
    // 5. Panel B #4: `handle` arm `k.resume` escape into outer `body_eff` / continuation.
    expect_escape(
        "R18-C1 handle k.resume escape",
        r#"
effect Ask
leaked = handle do
    Ask ()
end with k do
    | Ask _ -> do
        effect Secret
        k.resume (() -> Secret ())
    end
end
leaked ()
"#,
    );
    // 6. Multi-hop pre-effect outer unification variable link (monomorphic `mid` linked
    //    to outer cell BEFORE entering inner `do effect Secret`).
    expect_escape(
        "R18-C1 two-hop pre-effect outer var link",
        r#"
make-cell = -> do
    mut slot = None
    ((-> slot), (v -> do slot := Some v end))
end
(get, set) = make-cell ()
_ = do
    mid = (-> None) ()
    set mid
    _ = do
        effect Secret
        _ = [mid, Some (() -> Secret ())]
        ()
    end
    ()
end
0
"#,
    );
    // 7. Split handle/thunk across two separate outer cells must be rejected.
    expect_escape(
        "R18-C1 split handle and thunk across two outer cells",
        r#"
make-cell = -> do
    mut slot = None
    ((-> slot), (v -> do slot := Some v end))
end
(get-h, set-h) = make-cell ()
(get-f, set-f) = make-cell ()
_ = do
    effect Secret
    set-h Secret
    set-f (() -> Secret ())
end
0
"#,
    );
    // 8. `std.concurrency` soundness regression (`R18-C1` + `R19-B-H1`): leaked `s.yield`
    //    raises `:std/scope-closed` instead of hijacking an unrelated `scope`, and calling
    //    it outside `scope` is statically rejected as unhandled `Coop-Yield`.
    assert_eq!(
        eval_standalone(
            r#"
use std.concurrency.{ scope, yield }
leaked = scope (s1 -> -> yield s1)
scope (s2 -> handle do
    leaked ()
    0
end with do
    | raise :std/scope-closed -> 42
end)
"#,
        )
        .expect("R19-B-H1 std.concurrency leaked yield must raise catchable :std/scope-closed"),
        Data::Integer(42)
    );
    let leaked_err = eval_standalone(
        r#"
use std.concurrency.{ scope, yield }
leaked = scope (s1 -> -> yield s1)
scope (s2 -> do
    leaked ()
    42
end)
"#,
    )
    .expect_err("R19-B-H1 std.concurrency leaked yield must not hijack unrelated scope s2");
    assert!(
        format!("{leaked_err}").contains("std/scope-closed"),
        "R19-B-H1 expected :std/scope-closed on leaked yield, got: {leaked_err}"
    );
    let coop_unhandled = compile_standalone(
        r#"
use std.concurrency.{ scope, yield }
leaked = scope (s1 -> -> yield s1)
pure-caller :: () -> () can ()
pure-caller = -> leaked ()
0
"#,
    )
    .expect_err("R18-C1 std.concurrency leaked yield outside scope must fail pure annotation");
    assert!(
        format!("{coop_unhandled}").contains("Coop-Yield"),
        "R18-C1 std.concurrency expected Coop-Yield effect mismatch, got: {coop_unhandled}"
    );
    // 9. Positive controls: co-located handle through outer `Option` variable & locally handled effect.
    let c1_pos = r#"
res = do
    effect Secret
    Some (Secret, () -> Secret ())
end
match res do
    | Some (h, f) -> handle (f ()) with k do
        | h () -> k.resume 42
    end
    | None -> 0
end
"#;
    assert_eq!(
        eval_standalone(c1_pos).expect("R18-C1 positive co-located handle control must pass"),
        Data::Integer(42)
    );

    // --- R18-C2: Module-private `effect` cannot escape through exported `impl` target/constraints or `mod_traits` ---
    // 1. Exported `impl` `target_template` capturing private `Secret`.
    expect_escape(
        "R18-C2 exported impl target_template",
        r#"
trait Run a do
    run :: a -> Int
end
m = mod do
    @pub { dummy }
    effect Secret
    dummy = 1
    impl Run for (() -> () can Secret) do
        run = _ -> 1
    end
end
0
"#,
    );
    // 2. Exported `impl.constraints` capturing private `Secret`.
    expect_escape(
        "R18-C2 exported impl constraint effect",
        r#"
trait A a can e do
    fa :: a -> () can e
end
trait B a do
    fb :: a -> Int
end
m = mod do
    @pub { dummy }
    effect Secret
    dummy = 1
    impl (A a can Secret) => B for [a] do
        fb = _ -> 1
    end
end
0
"#,
    );
    // 3. Exported `mod_traits.types` alias capturing private `Secret` (no value exported).
    expect_escape(
        "R18-C2 exported type alias capturing private effect",
        r#"
m = mod do
    @pub { Leak }
    effect Secret
    type Leak = () -> () can Secret
end
0
"#,
    );
    // 4. Exported `mod_traits.traits` method signature capturing private `Secret`.
    expect_escape(
        "R18-C2 exported trait capturing private effect",
        r#"
m = mod do
    @pub { Leak-Tr }
    effect Secret
    trait Leak-Tr a do
        go :: a -> () can Secret
    end
end
0
"#,
    );
    // 5. Exported `mod_traits.effect_aliases` capturing private `Secret`.
    expect_escape(
        "R18-C2 exported effect alias capturing private effect",
        r#"
m = mod do
    @pub { Pub-Alias }
    effect Secret
    effect Pub-Alias = (Secret)
end
0
"#,
    );
    // 6. Nested module exporting type/trait/effect-alias/impl-target referencing outer private `Secret`.
    expect_escape(
        "R18-C2 nested module exported type alias capturing outer private effect",
        r#"
outer = mod do
    @pub { sub }
    effect Secret
    sub = mod do
        @pub { Leak }
        type Leak = () -> () can Secret
    end
end
0
"#,
    );
    expect_escape(
        "R18-C2 nested module exported impl target_template capturing outer private effect",
        r#"
trait Run a do
    run :: a -> Int
end
outer = mod do
    @pub { sub }
    effect Secret
    sub = mod do
        @pub { dummy }
        dummy = 1
        impl Run for (() -> () can Secret) do
            run = _ -> 1
        end
    end
end
0
"#,
    );
    // 7. Positive control: exporting `Secret` alongside `Leak`, `Pub-Alias`, and `impl`.
    let c2_pos = r#"
trait Run a do
    run :: a -> Int
end
m = mod do
    @pub { Secret, Leak, Pub-Alias }
    effect Secret
    type Leak = () -> Int can Secret
    effect Pub-Alias = (Secret)
    impl Run for (() -> Int can Secret) do
        run = _ -> 42
    end
end
use m.{ Secret, Leak }
f :: Leak
f = -> Secret ()
run f
"#;
    assert_eq!(
        eval_standalone(c2_pos).expect("R18-C2 positive control with exported Secret must pass"),
        Data::Integer(42)
    );

    // --- R18-C3: `infer_impl`, `infer_contract_decl`, and `hoist` scope isolation + error rollback ---
    // 1. Nested `impl` inside `impl` method body must not leak to outer scope.
    let c3_impl_leak = compile_standalone(
        r#"
trait Outer a do
    o :: a -> Int
end
trait Inner a do
    i :: a -> Int
end
impl Outer for Int do
    o = x -> do
        impl Inner for Int do
            i = y -> y + 1
        end
        i x
    end
end
i 41
"#,
    )
    .expect_err("R18-C3 nested impl inside impl method must not leak out");
    assert!(
        format!("{c3_impl_leak}").contains("No `impl`"),
        "R18-C3 expected No impl error, got: {c3_impl_leak}"
    );
    // 2. Nested `impl` inside `type ... where` contract predicate must not leak out.
    let c3_contract_leak = compile_standalone(
        r#"
trait Inner a do
    i :: a -> Int
end
type Pos = Int where x -> do
    impl Inner for Int do
        i = y -> y + 1
    end
    i (x + 0) > 0
end
i 41
"#,
    )
    .expect_err("R18-C3 nested impl inside contract where predicate must not leak out");
    assert!(
        format!("{c3_contract_leak}").contains("No `impl`"),
        "R18-C3 contract expected No impl error, got: {c3_contract_leak}"
    );
    // 3. Nested `impl` inside `record ... where` predicate must not leak out.
    let c3_rec_leak = compile_standalone(
        r#"
trait Inner a do
    i :: a -> Int
end
record Pos = { x :: Int } where r -> do
    impl Inner for Int do
        i = y -> y + 1
    end
    i r.x > 0
end
i 41
"#,
    )
    .expect_err("R18-C3 nested impl inside record where predicate must not leak out");
    assert!(
        format!("{c3_rec_leak}").contains("No `impl`"),
        "R18-C3 record expected No impl error, got: {c3_rec_leak}"
    );
    // 4. Nested `impl` inside module-top-level `impl` must not be exported by `hoist`.
    let c3_mod_hoist_leak = compile_standalone(
        r#"
trait Outer a do
    o :: a -> Int
end
trait Inner a do
    i :: a -> Int
end
m = mod do
    @pub { dummy }
    dummy = 1
    impl Outer for Int do
        o = x -> do
            impl Inner for Int do
                i = y -> y + 1
            end
            i x
        end
    end
end
use m.{ dummy }
i dummy
"#,
    )
    .expect_err("R18-C3 nested impl inside module impl must not be exported");
    assert!(
        format!("{c3_mod_hoist_leak}").contains("No `impl`"),
        "R18-C3 module hoist expected No impl error, got: {c3_mod_hoist_leak}"
    );
    // 5. Nested `type` inside `impl` method must not leak to outer scope.
    let c3_type_leak = compile_standalone(
        r#"
trait Outer a do
    o :: a -> Int
end
impl Outer for Int do
    o = x -> do
        type Local-Box = | Local-Box Int
        match Local-Box x do
            | Local-Box v -> v
        end
    end
end
Local-Box 1
"#,
    )
    .expect_err("R18-C3 nested type inside impl method must not leak out");
    assert!(
        format!("{c3_type_leak}").contains("Unknown constructor"),
        "R18-C3 nested type expected Unknown constructor, got: {c3_type_leak}"
    );
    // 1b. Non-lambda, non-block direct nested `impl` inside `impl` method (`o = impl Inner ...`)
    //     directly exercises `infer_impl`'s own `with_decl_scope_and_effects_unit` and `hoist_impl`'s `enter_arm`.
    let c3_direct_impl_leak = compile_standalone(
        r#"
trait Outer a do
    o :: a
end
trait Inner a do
    i :: a -> Int
end
impl Outer for () do
    o = impl Inner for Int do
        i = y -> y + 1
    end
end
i 41
"#,
    )
    .expect_err("R18-C3 direct non-lambda nested impl inside impl method must not leak out");
    assert!(
        format!("{c3_direct_impl_leak}").contains("No `impl`"),
        "R18-C3 direct impl expected No impl error, got: {c3_direct_impl_leak}"
    );
    // 1c. Non-lambda `where do impl Inner ...; x -> x > 0 end` directly exercises `infer_contract_decl`'s
    //     own `push_decl_scope`/`pop_decl_scope` and `hoist_type_decl`'s `enter_arm`.
    let c3_direct_where_leak = compile_standalone(
        r#"
trait Inner a do
    i :: a -> Int
end
type Pos = Int where do
    impl Inner for Int do
        i = y -> y + 1
    end
    x -> x > 0
end
i 41
"#,
    )
    .expect_err("R18-C3 direct block nested impl inside contract where must not leak out");
    assert!(
        format!("{c3_direct_where_leak}").contains("No `impl`"),
        "R18-C3 direct contract where expected No impl error, got: {c3_direct_where_leak}"
    );
    let c3_direct_rec_where_leak = compile_standalone(
        r#"
trait Inner a do
    i :: a -> Int
end
record Pos = { x :: Int } where do
    impl Inner for Int do
        i = y -> y + 1
    end
    r -> r.x > 0
end
i 41
"#,
    )
    .expect_err("R18-C3 direct block nested impl inside record where must not leak out");
    assert!(
        format!("{c3_direct_rec_where_leak}").contains("No `impl`"),
        "R18-C3 direct record where expected No impl error, got: {c3_direct_rec_where_leak}"
    );
    // 6. Error rollback: failing `impl` with nested `impl` in `m1` must roll back BOTH
    //    the nested `impl` AND the outer `impl` across REPL `Session` prompts and speculative arms.
    {
        let mut sess = kikkoscript::Session::with_prelude().expect("R18-C3 Session");
        sess.eval_str(
            r#"
trait Two a do
    m1 :: a
    m2 :: a -> Int
end
trait Inner a do
    i :: a -> Int
end
"#,
        )
        .expect("R18-C3 Session trait decls");
        let err = sess
            .eval_str(
                r#"
impl Two for () do
    m1 = impl Inner for Int do
        i = y -> y + 1
    end
    m2 = _ -> "not-an-int"
end
"#,
            )
            .expect_err("R18-C3 failing impl in Session must error at m2");
        assert!(
            format!("{err}").contains("mismatch") || format!("{err}").contains("Int"),
            "R18-C3 Session failing impl unexpected error: {err}"
        );
        let after_outer = sess
            .eval_str("m2 ()")
            .expect_err("R18-C3 outer failed impl Two must not survive in Session");
        assert!(
            format!("{after_outer}").contains("No `impl`"),
            "R18-C3 outer impl rollback unexpected error: {after_outer}"
        );
        let after_inner = sess
            .eval_str("i 1")
            .expect_err("R18-C3 inner nested impl Inner must not survive in Session");
        assert!(
            format!("{after_inner}").contains("No `impl`"),
            "R18-C3 inner impl rollback unexpected error: {after_inner}"
        );
    }
    // 7. Positive control: nested `impl` used locally inside `impl` method and `where` predicate.
    let c3_pos = r#"
trait Outer a do
    o :: a -> Int
end
trait Inner a do
    i :: a -> Int
end
impl Outer for Int do
    o = x -> do
        impl Inner for Int do
            i = y -> y + 1
        end
        i x
    end
end
type Pos = Int where x -> do
    impl Inner for Int do
        i = y -> y + 1
    end
    i (x + 0) > 0
end
p :: Pos
p = o 41
p
"#;
    assert_eq!(
        eval_standalone(c3_pos).expect("R18-C3 positive local nested impl control must pass"),
        Data::Integer(42)
    );

    // --- R18-C4: Reject undeclared `has_fields` variables in nominal declarations ---
    let c4_bad_cases = [
        (
            "Panel B #1 coerce Box",
            "type Box = | Box (r has { f :: Int } => r)\n0\n",
        ),
        (
            "Panel B #2 Wrap a with undeclared r",
            "type Wrap a = | Wrap (r has { f :: a } => r -> Int)\n0\n",
        ),
        (
            "Nominal record with undeclared has_fields r",
            "record Bad-Rec = { fn :: (r has { x :: Int } => r -> Int) }\n0\n",
        ),
        (
            "Opaque alias with undeclared has_fields r",
            "opaque type Bad-Opq = (r has { x :: Int } => r -> Int)\n0\n",
        ),
        (
            "Nominal record referencing transparent alias with undeclared has_fields r",
            "type Open-Has = (r has { x :: Int } => r -> Int)\nrecord Sneaky = { f :: Open-Has }\n0\n",
        ),
    ];
    for (label, src) in c4_bad_cases {
        let err = compile_standalone(src)
            .expect_err(&format!("R18-C4 {label} must be rejected statically"));
        let msg = format!("{err}");
        assert!(
            msg.contains("Undeclared type variable"),
            "R18-C4 {label} expected Undeclared type variable, got: {msg}"
        );
    }
    let c4_pos = r#"
type Wrap a r = | Wrap (r has { f :: a } => r -> Int)
record Boxed = { f :: Int }
w = Wrap (r -> r.f + 1)
match w do
    | Wrap g -> g (Boxed { f = 41 })
end
"#;
    assert_eq!(
        eval_standalone(c4_pos).expect("R18-C4 positive control with declared r must pass"),
        Data::Integer(42)
    );

    // --- R18-A-C1, R18-A-C2, R18-A-H1: 2 MiB debug-stack safety across infix chains, spreads, constraints, and all 6 type shapes ---
    {
        let handle = std::thread::Builder::new()
            .name("r18-2mib-stack".into())
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let run_err = |label: &str, src: &str, needles: &[&str]| {
                    let err = Host::sandbox(500_000)
                        .compile_bytecode(Source::new(src, Path::new("r18_stack.kk")))
                        .expect_err(&format!("{label} must reject cleanly"));
                    let msg = format!("{err}");
                    assert!(
                        needles.iter().any(|n| msg.contains(n)),
                        "{label} unexpected diagnostic: {msg}"
                    );
                };

                // R18-A-C1: 60,000-element union, intersection, arithmetic, and 300-spread chains.
                let union60k = format!("type X = {}\n0\n", vec!["Int"; 60_000].join(" | "));
                run_err("R18-A-C1 union 60k", &union60k, &["complexity limit"]);
                let inter60k = format!("type X = {}\n0\n", vec!["Int"; 60_000].join(" & "));
                run_err("R18-A-C1 inter 60k", &inter60k, &["complexity limit"]);
                let add60k = format!("x = {}\nx\n", vec!["1"; 60_000].join(" + "));
                run_err("R18-A-C1 add 60k", &add60k, &["nesting depth"]);
                let map_spread = format!(
                    "m = {{ \"a\" 1 }}\nx = {{ {} }}\nx\n",
                    vec!["..m"; 300].join(", ")
                );
                run_err("R18-A-C1 map spread 300", &map_spread, &["nesting depth"]);
                let set_spread = format!(
                    "s = #{{ 1 }}\nx = #{{ {} }}\nx\n",
                    vec!["..s"; 300].join(", ")
                );
                run_err("R18-A-C1 set spread 300", &set_spread, &["nesting depth"]);
                let list_spread = format!(
                    "l = [1]\nx = [{}]\nx\n",
                    vec!["..l"; 300].join(", ")
                );
                run_err("R18-A-C1 list spread 300", &list_spread, &["nesting depth"]);

                // R18-A-C2: 64 constraints succeed on 2 MiB debug stack; 65 and 1,000 reject cleanly.
                let mk_c2 = |n: usize| {
                    let cons = vec!["T a"; n].join(", ");
                    format!(
                        "trait T a do\n  m :: a -> Int\nend\nimpl T for Int do\n  m = x -> x\nend\nf :: ({cons}) => a -> Int\nf = x -> m x\nf 42\n"
                    )
                };
                let bc64 = Host::sandbox(500_000)
                    .compile_bytecode(Source::new(&mk_c2(64), Path::new("r18_c2_64.kk")))
                    .expect("R18-A-C2 64 constraints must compile cleanly on 2 MiB debug stack");
                let val64 = Host::sandbox(2_000_000)
                    .run_bytecode(bc64)
                    .expect("R18-A-C2 64 constraints must evaluate cleanly");
                assert_eq!(val64, Data::Integer(42));
                run_err("R18-A-C2 65 constraints", &mk_c2(65), &["Too many trait constraints"]);
                run_err("R18-A-C2 1000 constraints", &mk_c2(1_000), &["Too many trait constraints"]);

                let impl_c2_65 = format!(
                    "trait T a do\n  m :: a -> Int\nend\ntrait U a do\n  u :: a -> Int\nend\nimpl ({}) => U for [a] do\n  u = _ -> 1\nend\n0\n",
                    vec!["T a"; 65].join(", ")
                );
                run_err("R18-A-C2 impl 65 constraints", &impl_c2_65, &["Too many trait constraints"]);

                // R18-A-H1: all 6 Panel A shapes at repro depths (75/90/110) and depth 200.
                let nest_tuple = |d: usize| {
                    let mut s = String::from("Int");
                    for _ in 0..d {
                        s = format!("({s}, Int)");
                    }
                    format!("type T = {s}\n0\n")
                };
                let nest_not = |d: usize| format!("type T = {}Int\n0\n", "not ".repeat(d));
                let nest_rec = |d: usize| {
                    format!("type T = {}Int{}\n0\n", "{ a :: ".repeat(d), " }".repeat(d))
                };
                let nest_list = |d: usize| {
                    format!("type T = {}Int{}\n0\n", "[".repeat(d), "]".repeat(d))
                };
                let nest_arrow = |d: usize| format!("type T = {}Int\n0\n", "Int -> ".repeat(d));
                let nest_box = |d: usize| {
                    format!(
                        "type Box a = | Box a\ntype T = {}Int{}\n0\n",
                        "Box (".repeat(d),
                        ")".repeat(d)
                    )
                };
                for (name, src, must_err) in [
                    ("tuple 75", nest_tuple(75), false),
                    ("tuple 200", nest_tuple(200), true),
                    ("not 75", nest_not(75), false),
                    ("not 200", nest_not(200), true),
                    ("rec 90", nest_rec(90), false),
                    ("rec 200", nest_rec(200), true),
                    ("list 110", nest_list(110), false),
                    ("list 200", nest_list(200), true),
                    ("arrow 75", nest_arrow(75), false),
                    ("arrow 200", nest_arrow(200), true),
                    ("box 90", nest_box(90), true),
                    ("box 200", nest_box(200), true),
                ] {
                    let res = Host::sandbox(500_000)
                        .compile_bytecode(Source::new(&src, Path::new("r18_h1.kk")));
                    if must_err {
                        let msg = format!(
                            "{}",
                            res.expect_err(&format!("R18-A-H1 {name} must reject at depth limit"))
                        );
                        assert!(
                            msg.contains("nesting depth"),
                            "R18-A-H1 {name} unexpected diagnostic: {msg}"
                        );
                    } else {
                        assert!(
                            res.is_ok(),
                            "R18-A-H1 {name} must compile cleanly on 2 MiB stack, got: {:?}",
                            res.err()
                        );
                    }
                }
            })
            .expect("spawn r18-2mib-stack thread");
        handle.join().expect("r18-2mib-stack thread must not overflow stack or panic");
    }

    // --- R18-A-C3: `infer_impl` effect-alias metering & `@pub` / `use` clone budgeting ---
    {
        let names: Vec<String> = (0..25)
            .map(|i| format!("E{i}_{}", "a".repeat(3_900)))
            .collect();
        let top_effs: String = names.iter().map(|n| format!("effect {n}\n")).collect();
        let all_list = names.join(", ");

        // 1. Impl header effect-alias bomb (50x All).
        let impl_hdr_bomb = format!(
            "{top_effs}effect All = ({all_list})\ntrait Tr a can e do\n  run :: a -> () can e\nend\nimpl Tr for Int can ({}) do\n  run = _ -> ()\nend\n0\n",
            vec!["All"; 50].join(", ")
        );
        let err = compile_standalone(&impl_hdr_bomb)
            .expect_err("R18-A-C3 impl header effect-alias bomb must fail at complexity limit");
        assert!(
            format!("{err}").contains("complexity limit"),
            "R18-A-C3 impl header unexpected error: {err}"
        );

        // 2. Impl constraint effect-alias bomb (50x `T a can All`).
        let impl_cons_bomb = format!(
            "{top_effs}effect All = ({all_list})\ntrait T a can e do\n  f :: a -> () can e\nend\ntrait U a can e do\n  g :: a -> () can e\nend\nimpl ({}) => U for [a] can All do\n  g = _ -> ()\nend\n0\n",
            vec!["T a can All"; 50].join(", ")
        );
        let err = compile_standalone(&impl_cons_bomb)
            .expect_err("R18-A-C3 impl constraint effect-alias bomb must fail at complexity limit");
        assert!(
            format!("{err}").contains("complexity limit"),
            "R18-A-C3 impl constraint unexpected error: {err}"
        );

        // 3. `@pub` 1,500x effect-alias re-export bomb.
        let pub_eff_bomb = format!(
            "{top_effs}m = mod do\n  effect All = ({all_list})\n  @pub {{ {} }}\nend\n0\n",
            (0..1_500)
                .map(|i| format!("All as A{i}"))
                .collect::<Vec<_>>()
                .join(", ")
        );
        let err = compile_standalone(&pub_eff_bomb)
            .expect_err("R18-A-C3 @pub effect-alias bomb must fail at complexity limit");
        assert!(
            format!("{err}").contains("complexity limit"),
            "R18-A-C3 @pub effect-alias unexpected error: {err}"
        );

        // 4. `@pub` and `use` 2,000-ctor x 500 ADT re-export bombs.
        let ctors2k = (0..2_000)
            .map(|i| format!("| C{i} Int"))
            .collect::<Vec<_>>()
            .join(" ");
        let pub_adt_bomb = format!(
            "m = mod do\n  type Big = {ctors2k}\n  @pub {{ {} }}\nend\n0\n",
            (0..500)
                .map(|i| format!("Big as B{i}"))
                .collect::<Vec<_>>()
                .join(", ")
        );
        let err = compile_standalone(&pub_adt_bomb)
            .expect_err("R18-A-C3 @pub ADT bomb must fail at complexity limit");
        assert!(
            format!("{err}").contains("complexity limit"),
            "R18-A-C3 @pub ADT unexpected error: {err}"
        );

        let use_adt_bomb = format!(
            "m = mod do\n  type Big = {ctors2k}\n  @pub {{ Big }}\nend\nuse m.{{ {} }}\n0\n",
            (0..500)
                .map(|i| format!("Big as B{i}"))
                .collect::<Vec<_>>()
                .join(", ")
        );
        let err = compile_standalone(&use_adt_bomb)
            .expect_err("R18-A-C3 use ADT bomb must fail at complexity limit");
        assert!(
            format!("{err}").contains("complexity limit"),
            "R18-A-C3 use ADT unexpected error: {err}"
        );
    }

    // --- R18-A-H2: Zero unbudgeted `TypeDef`/`TraitDef` cloning in hot loops ---
    {
        let ctors8k = (0..8_000)
            .map(|i| format!("| C{i} Int"))
            .collect::<Vec<_>>()
            .join(" ");
        let refs4k = (0..4_000)
            .map(|i| format!("x{i} = C0 {i}"))
            .collect::<Vec<_>>()
            .join("\n");
        let h2_adt_src = format!("type Big = {ctors8k}\n{refs4k}\n0\n");
        let t0 = Instant::now();
        assert_eq!(
            eval_standalone(&h2_adt_src).expect("R18-A-H2 8k-ctor ADT + 4k C0 refs must succeed"),
            Data::Integer(0)
        );
        assert!(
            t0.elapsed().as_secs() < 5,
            "R18-A-H2 8k-ctor ADT + 4k refs must stay fast, took {:?}",
            t0.elapsed()
        );

        let methods2k = (0..2_000)
            .map(|i| format!("  m{i} :: a -> Int"))
            .collect::<Vec<_>>()
            .join("\n");
        let cons60 = vec!["BigTr a"; 60].join(", ");
        let mut h2_trait_src = format!("trait BigTr a do\n{methods2k}\nend\n");
        for k in 0..10 {
            h2_trait_src.push_str(&format!("f{k} :: ({cons60}) => a -> Int\nf{k} = x -> m0 x\n"));
        }
        h2_trait_src.push_str("0\n");
        let t1 = Instant::now();
        assert_eq!(
            eval_standalone(&h2_trait_src).expect("R18-A-H2 2k-method trait + 10x60 constraints must succeed"),
            Data::Integer(0)
        );
        assert!(
            t1.elapsed().as_secs() < 5,
            "R18-A-H2 2k-method trait + 10x60 constraints must stay fast, took {:?}",
            t1.elapsed()
        );
    }

    // --- R18-A-M1: Linearithmic `Ty::union`/`Ty::intersection` + pre-charge + `BTreeSet` in `parse_type_constraints` ---
    {
        let big_union = format!(
            "x :: ([|] {})\nx = 0\nx\n",
            (0..24_000).map(|i| i.to_string()).collect::<Vec<_>>().join(" ")
        );
        let t0 = Instant::now();
        let err = compile_standalone(&big_union)
            .expect_err("R18-A-M1 24k-member [|] union must reject at complexity limit");
        assert!(
            format!("{err}").contains("complexity limit"),
            "R18-A-M1 unexpected diagnostic: {err}"
        );
        assert!(
            t0.elapsed().as_secs() < 5,
            "R18-A-M1 24k-member [|] union must fail fast, took {:?}",
            t0.elapsed()
        );

        let has2k = format!(
            "f :: (r has {{ {} }}) => r -> Int\nf = r -> r.f0\n0\n",
            (0..2_000)
                .map(|i| format!("f{i} :: Int"))
                .collect::<Vec<_>>()
                .join(", ")
        );
        let t1 = Instant::now();
        assert_eq!(
            eval_standalone(&has2k).expect("R18-A-M1 2,000-field has_fields must compile cleanly"),
            Data::Integer(0)
        );
        assert!(
            t1.elapsed().as_secs() < 5,
            "R18-A-M1 2,000-field has_fields must stay linearithmic, took {:?}",
            t1.elapsed()
        );
    }
}

/// Wave 9b Round 19 remediation regressions covering every Panel A and Panel B
/// counterexample across local-effect escape soundness, `std.concurrency`
/// structured-scope isolation, 2 MiB debug-stack resilience, nested constraint
/// bounds, trait/impl/contract clone budgeting, exhaustiveness budgeting, and
/// mutation-log step metering.
#[test]
fn wave9b_r19_regressions() {
    use kikkoscript::{Data, Host};
    use std::path::Path;
    use std::time::Instant;

    fn compile_standalone(src: &str) -> Result<HostBytecode, kikkoscript::host::HostError> {
        Host::sandbox(500_000).compile_bytecode(Source::new(src, Path::new("r19.kk")))
    }

    fn eval_standalone(src: &str) -> Result<Data, kikkoscript::host::HostError> {
        let bc = compile_standalone(src)?;
        Host::sandbox(2_000_000).run_bytecode(bc)
    }

    // --- R19-B-C1: Mutated outer TyVars and side-channel local-effect escapes ---
    let expect_local_escape = |label: &str, src: &str| {
        let err = compile_standalone(src)
            .expect_err(&format!("{label} must reject local effect escape statically"));
        let msg = format!("{err}");
        assert!(
            msg.contains("escapes its declaring scope"),
            "{label} expected local effect escape diagnostic, got: {msg}"
        );
    };

    // 1. Sealed opaque `make-box` storing `(Secret, () -> Secret ())` via outer `TyVarId`.
    expect_local_escape(
        "R19-B-C1 sealed opaque make-box",
        r#"
m = mod do
    @pub { make-box }
    opaque type Hidden a = | Box a
    make-box = -> do
        mut slot = None
        setter = v -> do
            slot := Some (Box v)
            ()
        end
        getter = -> slot
        (setter, getter)
    end
end
(set, get) = m.make-box ()
_ = do
    effect Secret
    set (Secret, () -> Secret ())
end
0
"#,
    );

    // 2. Sealed opaque `set-and-return`: returning `(Secret, () -> Secret ())` in
    //    `result_ty` must NEVER excuse the side-channel escape through `mut slot`.
    expect_local_escape(
        "R19-B-C1 sealed opaque set-and-return",
        r#"
m = mod do
    @pub { make-box }
    opaque type Hidden a = | Box a
    make-box = -> do
        mut slot = None
        setter = v -> do
            slot := Some (Box v)
            v
        end
        getter = -> slot
        (setter, getter)
    end
end
(set-and-return, get) = m.make-box ()
_ = do
    effect Secret
    set-and-return (Secret, () -> Secret ())
end
0
"#,
    );

    // 3. Outer `mut` leak combined with returning `Secret` handle in discarded block.
    expect_local_escape(
        "R19-B-C1 mut leak + returned handle",
        r#"
mut leaked = None
_ = do
    effect Secret
    leaked := Some (() -> Secret ())
    Secret
end
0
"#,
    );

    // 4. Outer `EffectHandle` carrying co-located `(Secret, () -> Secret ())`.
    expect_local_escape(
        "R19-B-C1 outer EffectHandle payload",
        r#"
effect Global
handle do
    do
        effect Secret
        Global (Secret, () -> Secret ())
    end
    0
end with k do
    | Global (_, f) -> k.resume ()
end
"#,
    );

    // 5. Outer `mut` cell holding `Some (Secret, () -> Secret ())`.
    expect_local_escape(
        "R19-B-C1 outer mut Some (Secret, thunk)",
        r#"
mut box = None
_ = do
    effect Secret
    box := Some (Secret, () -> Secret ())
end
0
"#,
    );

    // 6. Direct unhandled perform inside block that returns `Secret`.
    expect_local_escape(
        "R19-B-C1 direct perform + returned handle",
        r#"
_ = do
    effect Secret
    _ = Secret ()
    Secret
end
0
"#,
    );

    // Positive controls: returning co-located `Some (Secret, () -> Secret ())`
    // directly or from a `handle` arm without side-channel leaks still succeeds.
    assert_eq!(
        eval_standalone(
            r#"
res = handle (raise :go) with do
    | raise :go -> do
        effect Secret
        Some (Secret, () -> Secret ())
    end
end
match res do
    | Some (h, f) -> handle (f ()) with k do
        | h () -> k.resume 42
    end
    | None -> 0
end
"#,
        )
        .expect("R19-B-C1 positive control returning co-located pair from handle arm"),
        Data::Integer(42)
    );

    // --- R19-B-C2: Untyped dynamic escape payloads (`k.restart`, `k.try-restart`, `raise`, `warn`) ---
    expect_local_escape(
        "R19-B-C2 k.restart",
        r#"
restart do
    handle (raise :go) with k do
        | raise :go -> do
            effect Secret
            k.restart :run (() -> Secret ())
        end
    end
end with do
    | :run f -> f ()
end
"#,
    );
    expect_local_escape(
        "R19-B-C2 k.try-restart",
        r#"
restart do
    handle (raise :go) with k do
        | raise :go -> do
            effect Secret
            k.try-restart :run (() -> Secret ()) 0
        end
    end
end with do
    | :run f -> f ()
end
"#,
    );
    expect_local_escape(
        "R19-B-C2 aliased k.restart",
        r#"
restart do
    handle (raise :go) with k do
        | raise :go -> do
            effect Secret
            r = k.restart
            r :run (() -> Secret ())
        end
    end
end with do
    | :run f -> f ()
end
"#,
    );
    expect_local_escape(
        "R19-B-C2 k.restart co-located payload",
        r#"
restart do
    handle (raise :go) with k do
        | raise :go -> do
            effect Secret
            k.restart :run (Some (Secret, () -> Secret ()))
        end
    end
end with do
    | :run _ -> 0
end
"#,
    );
    expect_local_escape(
        "R19-B-C2 raise direct",
        r#"
handle do
    effect Secret
    raise (() -> Secret ())
    0
end with do
    | raise f -> f ()
end
"#,
    );
    expect_local_escape(
        "R19-B-C2 raise polymorphic helper chain",
        r#"
boom = x -> raise x
boom2 = y -> boom (Some y)
handle do
    effect Secret
    boom2 (() -> Secret ())
    0
end with do
    | raise _ -> 0
end
"#,
    );
    expect_local_escape(
        "R19-B-C2 warn inside annotated function",
        r#"
handle do
    effect Secret
    f :: () -> () can (Warning, Secret)
    f = -> warn (() -> Secret ())
    f ()
    0
end with k do
    | warn g -> do
        _ = g ()
        k.resume ()
    end
end
"#,
    );

    // --- Bonus: Private nested module effect escape ---
    expect_local_escape(
        "R19 bonus private nested module escape",
        r#"
m = mod do
    @pub { boom }
    hidden = mod do
        @pub { Secret }
        effect Secret
    end
    boom = -> hidden.Secret ()
end
0
"#,
    );
    assert_eq!(
        eval_standalone(
            r#"
m = mod do
    @pub { boom, hidden }
    hidden = mod do
        @pub { Secret }
        effect Secret
    end
    boom = -> hidden.Secret ()
end
handle (m.boom ()) with k do
    | m.hidden.Secret () -> k.resume 42
end
"#,
        )
        .expect("R19 bonus exporting nested handle submodule must evaluate cleanly"),
        Data::Integer(42)
    );

    // --- R19-B-H1: `std.concurrency` nested `sub-scope` isolation and hidden protocol ---
    assert_eq!(
        eval_standalone(
            r#"
use std.concurrency.{ scope, sub-scope, fork, await }
scope (s1 -> do
    t1 = fork s1 (-> 42)
    sub-scope s1 (s2 -> await s1 t1)
end)
"#,
        )
        .expect("R19-B-H1 sub-scope must forward parent await cleanly"),
        Data::Integer(42)
    );
    assert_eq!(
        eval_standalone(
            r#"
use std.concurrency.{ scope, sub-scope, fork, make-queue, yield }
scope (s1 -> do
    q = make-queue s1 4
    _ = fork s1 (-> do
        yield s1
        q.send 42
    end)
    sub-scope s1 (s2 -> q.recv ())
end)
"#,
        )
        .expect("R19-B-H1 sub-scope must forward parent queue recv cleanly"),
        Data::label("Some", Data::Integer(42))
    );
    assert_eq!(
        eval_standalone(
            r#"
use std.concurrency.{ scope, fork, await }
scope (s1 -> do
    t1 = fork s1 (-> 42)
    handle (scope (s2 -> await s1 t1)) with do
        | raise :std/scope-closed -> 99
    end
end)
"#,
        )
        .expect("R19-B-H1 independent nested scope must reject foreign handle with :std/scope-closed"),
        Data::Integer(99)
    );
    for (label, src) in [
        (
            "R19-B-H1 global Coop-Yield hidden",
            r#"
use std.concurrency.{ scope, yield }
scope (s -> handle (yield s) with do
    | Coop-Yield () -> 99
end)
"#,
        ),
        (
            "R19-B-H1 wildcard import hides Coop-Yield",
            r#"
use std.concurrency.{ .. }
scope (s -> handle (yield s) with do
    | Coop-Yield () -> 99
end)
"#,
        ),
    ] {
        let err = compile_standalone(src)
            .expect_err(&format!("{label} must fail to resolve Coop-Yield"));
        assert!(
            format!("{err}").contains("Coop-Yield"),
            "{label} unexpected diagnostic: {err}"
        );
    }

    // --- R19-A-C1 & R19-A-H1: 2 MiB debug-stack safety across all syntax/compiler shapes ---
    {
        let handle = std::thread::Builder::new()
            .name("r19-2mib-stack".into())
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let gen_nested = |pre: &str, suf: &str, base: &str, d: usize| {
                    format!("{}{}{}", pre.repeat(d), base, suf.repeat(d))
                };

                // Depth-bounded forms that must never stack-overflow at depths 35, 100, 128, 200.
                let shapes: Vec<(String, String)> = vec![
                    ("map_d40".into(), gen_nested("{ :a ", " }", "1", 40)),
                    ("map_d100".into(), gen_nested("{ :a ", " }", "1", 100)),
                    ("map_d200".into(), gen_nested("{ :a ", " }", "1", 200)),
                    ("set_d100".into(), gen_nested("#{ ", " }", "1", 100)),
                    ("mod_d35".into(), gen_nested("mod do ", " end", "x = 1", 35)),
                    ("mod_d100".into(), gen_nested("mod do ", " end", "x = 1", 100)),
                    ("mod_d128".into(), gen_nested("mod do ", " end", "x = 1", 128)),
                    (
                        "handle_d35".into(),
                        gen_nested("handle do ", " end with do | raise _ -> 0 end", "0", 35),
                    ),
                    (
                        "handle_d100".into(),
                        gen_nested("handle do ", " end with do | raise _ -> 0 end", "0", 100),
                    ),
                    (
                        "handle_arm_d125".into(),
                        gen_nested("handle 0 with do | raise _ -> ", " end", "0", 125),
                    ),
                    ("list_d100".into(), gen_nested("[", "]", "1", 100)),
                    ("tuple_d100".into(), gen_nested("(1, ", ")", "1", 100)),
                    ("block_d100".into(), gen_nested("do ", " end", "1", 100)),
                    ("match_d100".into(), gen_nested("match 0 do | _ -> ", " end", "1", 100)),
                    ("match_d128".into(), gen_nested("match 0 do | _ -> ", " end", "1", 128)),
                    (
                        "match_lam_d128".into(),
                        gen_nested("match 0 do | x -> y -> ", " end", "1", 128),
                    ),
                    ("assign_d100".into(), format!("{}1", "a = ".repeat(100))),
                    ("if_d100".into(), gen_nested("if true then ", " else 0", "1", 100)),
                    ("pow_d100".into(), format!("{}1", "2 ** ".repeat(100))),
                    ("thunk_d100".into(), format!("{}0", "-> ".repeat(100))),
                    ("vlambda_d100".into(), format!("{}x", "x -> ".repeat(100))),
                    (
                        "lpat_d100".into(),
                        format!("match 0 do | {} -> 0 | _ -> 1 end", gen_nested("[", "]", "x", 100)),
                    ),
                    (
                        "paren_ty_d120".into(),
                        format!("f :: {} = x -> x", gen_nested("(", ")", "Int -> Int", 120)),
                    ),
                    (
                        "paren_pat_d120".into(),
                        format!(
                            "match 0 do | x :: {} -> x | _ -> 0 end",
                            gen_nested("(", ")", "Int", 120)
                        ),
                    ),
                ];

                for (name, src) in &shapes {
                    // Must complete cleanly (Ok or Err), never overflow the 2 MiB stack.
                    let _ = Host::sandbox(500_000)
                        .compile_bytecode(Source::new(src, Path::new("r19_stack.kk")));
                    let _ = name;
                }

                // R19-A-C1: `Sugar::Form` call spine, label-pattern spine, curried lambda,
                // multi-arg fn clauses, and stacked block phasers must all reject cleanly
                // at their depth bounds without stack overflow.
                let call_5000 = format!("f = x -> f\nf {}\n", vec!["1"; 5_000].join(" "));
                let label_pat_2000 =
                    format!("match 0 do | {}x -> 0 | _ -> 1 end", "Some ".repeat(2_000));
                let curry_500 = format!("{}-> 0", "x ".repeat(500));
                let fn_500 = format!("f {}= 0", "x ".repeat(500));
                let phaser_500 =
                    format!("do\n{}1\nend", "on-raise do | _ -> 0 end\n".repeat(500));
                for (label, src) in [
                    ("R19-A-C1 call_5000", call_5000),
                    ("R19-A-C1 label_pat_2000", label_pat_2000),
                    ("R19-A-C1 curry_500", curry_500),
                    ("R19-A-C1 fn_500", fn_500),
                    ("R19-A-C1 phaser_500", phaser_500),
                ] {
                    let err = Host::sandbox(500_000)
                        .compile_bytecode(Source::new(&src, Path::new("r19_c1.kk")))
                        .expect_err(&format!("{label} must reject cleanly at nesting depth limit"));
                    let msg = format!("{err}");
                    assert!(
                        msg.contains("nesting depth"),
                        "{label} expected nesting depth error, got: {msg}"
                    );
                }
            })
            .expect("spawn r19-2mib-stack thread");
        handle
            .join()
            .expect("r19-2mib-stack thread must not overflow 2 MiB stack or panic");
    }

    // --- R19-A-C2: Nested `=>` constraint chains bounded iteratively ---
    {
        let c64 = format!("({})", vec!["T a"; 64].join(", "));
        for layers in [4usize, 10, 120] {
            let src = format!(
                "trait T a do\n    m :: a -> Int\nend\nf :: {}a -> Int\nf = x -> m x\n0\n",
                format!("{c64} => ").repeat(layers)
            );
            let t0 = Instant::now();
            let err = compile_standalone(&src)
                .expect_err(&format!("R19-A-C2 {layers}-layer nested => must reject"));
            let msg = format!("{err}");
            assert!(
                msg.contains("Too many trait constraints"),
                "R19-A-C2 {layers}-layer unexpected diagnostic: {msg}"
            );
            assert!(
                t0.elapsed().as_secs() < 5,
                "R19-A-C2 {layers}-layer took too long: {:?}",
                t0.elapsed()
            );
        }
    }

    // --- R19-A-C3: Budgeted `TraitDef` / `ImplDef` / contract rebind cloning ---
    {
        let methods400 = (0..400)
            .map(|i| format!("    m{i} :: a -> Int"))
            .collect::<Vec<_>>()
            .join("\n");
        let impl400 = (0..400)
            .map(|i| format!("    m{i} = x -> x"))
            .collect::<Vec<_>>()
            .join("\n");

        // 1. O(1) dedup for repeated imports of same trait method/impl origin.
        let mut dedup_src = format!(
            "m = mod do\n    @pub {{ Big, m0, v }}\n    trait Big a do\n{methods400}\n    end\n    impl Big for Int do\n{impl400}\n    end\n    v = 1\nend\n"
        );
        for k in 0..200 {
            dedup_src.push_str(&format!("use m.{{ m0 as f{k} }}\n"));
        }
        dedup_src.push_str("0\n");
        let t0 = Instant::now();
        assert_eq!(
            eval_standalone(&dedup_src)
                .expect("R19-A-C3 repeated same-origin method imports must deduplicate in O(1)"),
            Data::Integer(0)
        );
        assert!(t0.elapsed().as_secs() < 5);

        // 2. Distinct local aliases for a huge TraitDef must hit `resolve_type_budget`.
        let mut alias_bomb = format!(
            "m = mod do\n    @pub {{ Big, v }}\n    trait Big a do\n{methods400}\n    end\n    v = 1\nend\n"
        );
        for k in 0..300 {
            alias_bomb.push_str(&format!("use m.{{ Big as Big{k} }}\n"));
        }
        alias_bomb.push_str("0\n");
        let err = compile_standalone(&alias_bomb)
            .expect_err("R19-A-C3 300 distinct Big trait aliases must hit resolve_type_budget");
        assert!(
            format!("{err}").contains("complexity limit"),
            "R19-A-C3 alias bomb unexpected diagnostic: {err}"
        );

        // 3. Repeated aliasing of a contract-carrying record module must skip redundant clones.
        let fields500 = (0..500)
            .map(|i| format!("f{i} :: Int"))
            .collect::<Vec<_>>()
            .join(", ");
        let mut rebind_src = format!(
            "m = mod do\n    @pub {{ Huge, x }}\n    record Huge = {{ {fields500} }} where _ -> true\n    x = 1\nend\n"
        );
        for k in 0..300 {
            rebind_src.push_str(&format!("a{k} = m\n"));
        }
        rebind_src.push_str("0\n");
        let t1 = Instant::now();
        assert_eq!(
            eval_standalone(&rebind_src)
                .expect("R19-A-C3 repeated module aliasing must stay linear and clean"),
            Data::Integer(0)
        );
        assert!(t1.elapsed().as_secs() < 5);
    }

    // --- R19-A-H2: Exhaustiveness ADT constructor cloning budgeted against `resolve_type_budget` ---
    {
        let ctors8k = (0..8_000)
            .map(|i| format!("C{i}"))
            .collect::<Vec<_>>()
            .join(" | ");
        let matches400 = (0..400)
            .map(|k| format!("r{k} = match C0 do | C0 -> 1 | _ -> 2 end"))
            .collect::<Vec<_>>()
            .join("\n");
        let src = format!("type Big = | {ctors8k}\n{matches400}\n0\n");
        let t0 = Instant::now();
        let err = compile_standalone(&src)
            .expect_err("R19-A-H2 8,000-ctor ADT + 400 matches must reject at complexity limit");
        assert!(
            format!("{err}").contains("complexity limit"),
            "R19-A-H2 unexpected diagnostic: {err}"
        );
        assert!(
            t0.elapsed().as_secs() < 5,
            "R19-A-H2 must fail fast, took {:?}",
            t0.elapsed()
        );
    }

    // --- R19-A-L1: Mutation-log scanning stays fast and metered under nested local effects ---
    {
        let mut src = String::from("mut seed = 0\n");
        for i in 0..200 {
            src.push_str(&format!("x{i} = seed + {i}\n"));
        }
        src.push_str("do\n    effect Local\n    handle (Local ()) with k do\n        | Local () -> k.resume 42\n    end\nend\n");
        let t0 = Instant::now();
        assert_eq!(
            eval_standalone(&src)
                .expect("R19-A-L1 metered mutation-log scan must succeed cleanly"),
            Data::Integer(42)
        );
        assert!(t0.elapsed().as_secs() < 5);
    }
}

/// Deterministic regression suite for Wave 9b Round 20 independent verification
/// (Panels A and B, 11 deduplicated findings).
#[test]
fn wave9b_r20_regressions() {
    use kikkoscript::{
        compile_module_with_prelude_cache, inspect::analyze_document, Data, Host, Module,
        ModuleCache, Session,
    };
    use std::path::Path;
    use std::time::Instant;

    fn compile_standalone(src: &str) -> Result<HostBytecode, kikkoscript::host::HostError> {
        Host::sandbox(500_000).compile_bytecode(Source::new(src, Path::new("r20.kk")))
    }

    fn eval_standalone(src: &str) -> Result<Data, kikkoscript::host::HostError> {
        let bc = compile_standalone(src)?;
        Host::sandbox(2_000_000).run_bytecode(bc)
    }

    let expect_local_escape = |label: &str, src: &str| {
        let err = compile_standalone(src)
            .expect_err(&format!("{label} must reject local effect escape statically"));
        let msg = format!("{err}");
        assert!(
            msg.contains("escapes its declaring scope"),
            "{label} expected local effect escape diagnostic, got: {msg}"
        );
    };

    // --- R20-B-C1 / R20-A-C1 / R20-A-H2: Complete, fail-closed, persisted, O(1)-memoized escape-payload tracking ---
    expect_local_escape(
        "R20-B-C1 unannotated row-var raise",
        r#"
f = g -> raise g
handle (do
    effect Secret
    f (-> Secret ())
    42
end) with do
    | raise g -> g ()
end
"#,
    );

    expect_local_escape(
        "R20-B-C1 annotated can e raise",
        r#"
f :: (() -> Int can e) -> () can Condition
f = g -> raise g
handle (do
    effect Secret
    f (-> Secret ())
    42
end) with do
    | raise g -> g ()
end
"#,
    );

    expect_local_escape(
        "R20-B-C1 warn row-var",
        r#"
f = g -> warn g
handle (do
    effect Secret
    f (-> Secret ())
    42
end) with k do
    | warn g -> k.resume (g ())
end
"#,
    );

    expect_local_escape(
        "R20-B-C1 k.restart row-var",
        r#"
f = (r, g) -> r g
restart (handle (raise ()) with k do
    | raise _ -> do
        effect Secret
        f ((x -> k.restart :bail x), (-> Secret ()))
        42
    end
end) with do
    | :bail g -> g ()
end
"#,
    );

    expect_local_escape(
        "R20-B-C1 Castagna intersection row-var",
        r#"
f :: ((() -> Int can e) -> Int can Condition) & (Int -> Int)
f = x -> if is-int x then x else do
    raise x
    0
end
handle (do
    effect Secret
    _ = f (-> Secret () + 0)
    42
end) with do
    | raise g -> g ()
end
"#,
    );

    expect_local_escape(
        "R20-B-C1 trait method impl raise",
        r#"
trait Boom a can e do
    boom :: a -> () can e
end
impl Boom (() -> Int can e) can Condition do
    boom = x -> raise x
end
handle (do
    effect Secret
    boom (-> Secret () + 0)
    42
end) with do
    | raise g -> g ()
end
"#,
    );

    assert_eq!(
        eval_standalone(
            r#"
trait Run a can e do
    run :: a -> Int can e
end
impl Run (() -> Int can e) can e do
    run = f -> f ()
end
do
    effect Ask
    handle (run (-> Ask () + 0)) with do
        | Ask () -> 42
    end
end
"#
        )
        .expect("R20-B-C1 positive non-sink trait Run must evaluate cleanly"),
        Data::Integer(42)
    );

    expect_local_escape(
        "R20-B-C1 prelude unwrap Err",
        r#"
handle (do
    effect Secret
    unwrap (Err (-> Secret ()))
    42
end) with do
    | raise e -> e.error ()
end
"#,
    );

    expect_local_escape(
        "R20-B-C1 prelude ok-unwrap Err",
        r#"
handle (do
    effect Secret
    ok-unwrap (Err (-> Secret ()))
    42
end) with do
    | raise e -> e.error ()
end
"#,
    );

    expect_local_escape(
        "R20-A-C1 4096-leaf tuple raise (p12, y)",
        r#"
f = (x, y) -> do
    p0 = (x, x)
    p1 = (p0, p0)
    p2 = (p1, p1)
    p3 = (p2, p2)
    p4 = (p3, p3)
    p5 = (p4, p4)
    p6 = (p5, p5)
    p7 = (p6, p6)
    p8 = (p7, p7)
    p9 = (p8, p8)
    p10 = (p9, p9)
    p11 = (p10, p10)
    p12 = (p11, p11)
    raise (p12, y)
end
handle (do
    effect Secret
    f (1, (-> Secret ()))
    42
end) with do
    | raise (_, g) -> g ()
end
"#,
    );

    expect_local_escape(
        "R20-A-C1 4096-leaf tuple raise (p12, x)",
        r#"
f = (x, y) -> do
    p0 = (y, y)
    p1 = (p0, p0)
    p2 = (p1, p1)
    p3 = (p2, p2)
    p4 = (p3, p3)
    p5 = (p4, p4)
    p6 = (p5, p5)
    p7 = (p6, p6)
    p8 = (p7, p7)
    p9 = (p8, p8)
    p10 = (p9, p9)
    p11 = (p10, p10)
    p12 = (p11, p11)
    raise (p12, x)
end
handle (do
    effect Secret
    f ((-> Secret ()), 1)
    42
end) with do
    | raise (_, g) -> g ()
end
"#,
    );

    // Separate compilation (`ModuleInterface` / `ModuleCache`) persistence of escape sinks.
    {
        let child = Module::from_parts(
            Source::named("@pub { boom }\nboom = x -> raise x\n", "a.kk"),
            Vec::new(),
        )
        .with_name("a");
        let main_mod = Module::from_parts(
            Source::named(
                "use a.{ boom }\nhandle (do\n    effect Secret\n    boom (-> Secret ())\n    42\nend) with do\n    | raise g -> g ()\nend\n",
                "main.kk",
            ),
            vec![child],
        );
        let mut cache = ModuleCache::new();
        let err = compile_module_with_prelude_cache(&main_mod, &mut cache)
            .expect_err("R20-B-C1 separate-compiled escape sink must reject local effect escape");
        assert!(
            format!("{err}").contains("escapes its declaring scope"),
            "R20-B-C1 separate-compile unexpected diagnostic: {err}"
        );
    }

    // Cross-turn REPL `Session::with_prelude()` and bare `Session::new()` persistence.
    {
        let mut s_pre = Session::with_prelude().expect("Session::with_prelude");
        s_pre
            .eval_str("boom = x -> raise x")
            .expect("define boom in prelude session");
        let err = s_pre
            .eval_str(
                "handle (do\n    effect Secret\n    boom (-> Secret ())\n    42\nend) with do\n    | raise g -> g ()\nend",
            )
            .expect_err("R20-B-C1 cross-turn prelude Session boom must reject local effect escape");
        assert!(
            format!("{err}").contains("escapes its declaring scope"),
            "R20-B-C1 prelude Session unexpected diagnostic: {err}"
        );

        s_pre
            .eval_str("m = mod do\n    @pub { boom }\n    boom = x -> raise x\nend")
            .expect("define module m in prelude session");
        let err_mod = s_pre
            .eval_str(
                "handle (do\n    effect Secret\n    m.boom (-> Secret ())\n    42\nend) with do\n    | raise g -> g ()\nend",
            )
            .expect_err("R20-B-C1 cross-turn prelude Session m.boom must reject local effect escape");
        assert!(
            format!("{err_mod}").contains("escapes its declaring scope"),
            "R20-B-C1 prelude Session m.boom unexpected diagnostic: {err_mod}"
        );

        let mut s_bare = Session::new();
        s_bare
            .eval_str("boom = x -> raise x")
            .expect("define boom in bare session");
        let err_bare = s_bare
            .eval_str(
                "handle (do\n    effect Secret\n    boom (-> Secret ())\n    42\nend) with do\n    | raise g -> g ()\nend",
            )
            .expect_err("R20-B-C1 cross-turn bare Session boom must reject local effect escape");
        assert!(
            format!("{err_bare}").contains("escapes its declaring scope"),
            "R20-B-C1 bare Session unexpected diagnostic: {err_bare}"
        );
    }

    // R20-A-H2: O(1) memoized escape-sink marking on 12,000x `raise v` over 2,048-leaf tuple.
    {
        let mut lines = vec!["f = x -> do".to_string(), "    p0 = (x, x)".to_string()];
        for i in 1..12 {
            lines.push(format!("    p{i} = (p{}, p{})", i - 1, i - 1));
        }
        lines.push("    go = v -> do".to_string());
        for _ in 0..12_000 {
            lines.push("        _ = raise v".to_string());
        }
        lines.push("        0".to_string());
        lines.push("    end".to_string());
        lines.push("    if false then go p11 else 0".to_string());
        lines.push("end".to_string());
        lines.push("f 1".to_string());
        let src = lines.join("\n");
        let t0 = Instant::now();
        assert_eq!(
            eval_standalone(&src)
                .expect("R20-A-H2 12,000x raise v over p11 must compile and run via O(1) memoization"),
            Data::Integer(0)
        );
        assert!(
            t0.elapsed().as_secs() < 5,
            "R20-A-H2 12,000x raise v took too long: {:?}",
            t0.elapsed()
        );
    }

    // --- R20-B-C2: Private/out-of-scope non-opaque ADTs must not deliver handles ---
    expect_local_escape(
        "R20-B-C2 module-private ADT",
        r#"
m = mod do
    @pub { pair }
    type HiddenWrap a b = | HiddenWrap (a, b)
    effect Secret
    pair = HiddenWrap (Secret, (-> Secret ()))
end
0
"#,
    );

    expect_local_escape(
        "R20-B-C2 module-private struct-variant ADT",
        r#"
m = mod do
    @pub { pair }
    type HiddenWrap a b = | HiddenWrap { h :: a, f :: b }
    effect Secret
    pair = HiddenWrap { h = Secret, f = (-> Secret ()) }
end
0
"#,
    );

    expect_local_escape(
        "R20-B-C2 lambda-local ADT",
        r#"
leak = () -> do
    type LocalWrap a b = | LocalWrap (a, b)
    effect Secret
    LocalWrap (Secret, (-> Secret ()))
end
leak ()
0
"#,
    );

    expect_local_escape(
        "R20-B-C2 lambda-local module ADT",
        r#"
leak = () -> do
    inner = mod do
        @pub { Wrap }
        type Wrap a b = | Wrap (a, b)
    end
    use inner.{ Wrap }
    effect Secret
    Wrap (Secret, (-> Secret ()))
end
leak ()
0
"#,
    );

    expect_local_escape(
        "R20-B-C2 cross-module private ADT via ctor fn",
        r#"
m = mod do
    @pub { make-wrap }
    type SecretBox a b = | SecretBox (a, b)
    make-wrap = (h, f) -> SecretBox (h, f)
end
leak = () -> do
    effect Secret
    m.make-wrap (Secret, (-> Secret ()))
end
leak ()
0
"#,
    );

    assert_eq!(
        eval_standalone(
            r#"
m = mod do
    @pub { PublicWrap, pair }
    type PublicWrap a b = | PublicWrap (a, b)
    effect Secret
    pair = PublicWrap (Secret, (-> Secret ()))
end
use m.{ PublicWrap }
match m.pair do
    | PublicWrap (h, f) -> handle (f ()) with do
        | h () -> 42
    end
end
"#
        )
        .expect("R20-B-C2 exported ADT positive control must succeed"),
        Data::Integer(42)
    );

    assert_eq!(
        eval_standalone(
            r#"
m = mod do
    @pub { pair }
    record PrivateRec a b = { h :: a, f :: b }
    effect Secret
    pair = PrivateRec { h = Secret, f = (-> Secret ()) }
end
r = m.pair
h = r.h
handle (r.f ()) with do
    | h () -> 42
end
"#
        )
        .expect("R20-B-C2 non-opaque private record positive control must succeed"),
        Data::Integer(42)
    );

    // --- R20-A-C2 & R21-A-M3: Arc<str> SingletonTy + string-weighted metering avoids OOM amplification ---
    {
        let s256k = "a".repeat(256 * 1024);
        // Small positive control with genuine SingletonTy::String annotation (`v :: "{s256k}"`).
        let mut src_small = format!("id = x -> x\nv :: \"{s256k}\" = \"{s256k}\"\n");
        for _ in 0..40 {
            src_small.push_str("_ = id v\n");
        }
        src_small.push_str("42\n");
        let t_small = Instant::now();
        assert_eq!(
            eval_standalone(&src_small)
                .expect("R20-A-C2/R21-A-M3 annotated 256KiB singleton x 40 id v must succeed"),
            Data::Integer(42)
        );
        assert!(t_small.elapsed().as_secs() < 5);

        // Large annotated singleton amplification must fail fast at the complexity limit with zero OOM.
        let mut src_id = format!("id = x -> x\nv :: \"{s256k}\" = \"{s256k}\"\n");
        for _ in 0..1_200 {
            src_id.push_str("_ = id v\n");
        }
        src_id.push_str("42\n");
        let t0 = Instant::now();
        let err_id = eval_standalone(&src_id)
            .expect_err("R20-A-C2/R21-A-M3 annotated 256KiB singleton x 1200 id v must hit complexity limit")
            .to_string();
        assert!(
            err_id.contains("complexity limit"),
            "expected complexity limit error, got: {err_id}"
        );
        assert!(t0.elapsed().as_secs() < 5);

        let mut src_boom =
            format!("boom = x -> raise x\nv :: \"{s256k}\" = \"{s256k}\"\nf = () -> do\n");
        for _ in 0..600 {
            src_boom.push_str("    _ = boom v\n");
        }
        src_boom.push_str("    0\nend\n42\n");
        let t1 = Instant::now();
        let err_boom = eval_standalone(&src_boom)
            .expect_err("R20-A-C2/R21-A-M3 annotated 256KiB singleton x 600 boom v must hit complexity limit")
            .to_string();
        assert!(
            err_boom.contains("complexity limit"),
            "expected complexity limit error, got: {err_boom}"
        );
        assert!(t1.elapsed().as_secs() < 5);

        // Lambda-parameter annotated singleton variant.
        let mut src_lam = format!("id = x -> x\nf = (v :: \"{s256k}\") -> do\n");
        for _ in 0..1_200 {
            src_lam.push_str("    _ = id v\n");
        }
        src_lam.push_str(&format!("    42\nend\nf \"{s256k}\"\n"));
        let t2 = Instant::now();
        let err_lam = eval_standalone(&src_lam)
            .expect_err("R20-A-C2/R21-A-M3 lambda-param 256KiB singleton x 1200 id v must hit complexity limit")
            .to_string();
        assert!(
            err_lam.contains("complexity limit"),
            "expected complexity limit error, got: {err_lam}"
        );
        assert!(t2.elapsed().as_secs() < 5);
    }

    // --- R20-A-C3 & R20-A-H3: 2 MiB debug-stack safety across typechecker and LSP `analyze_document` ---
    {
        let handle = std::thread::Builder::new()
            .name("r20-2mib-stack".into())
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let mut cases: Vec<(&str, String)> = Vec::new();
                cases.push(("add_120", vec!["1"; 120].join(" + ")));
                let mut s_if = "1".to_string();
                let mut s_match = "1".to_string();
                let mut s_do = "1".to_string();
                let mut s_handle = "1".to_string();
                let mut s_restart = "1".to_string();
                let mut s_uif = "1".to_string();
                let mut s_umatch = "1".to_string();
                for _ in 0..120 {
                    s_if = format!("if true then {s_if} else 0");
                    s_match = format!("match 1 do | 1 -> {s_match} | _ -> 0 end");
                    s_do = format!("do {s_do} end");
                    s_handle = format!("handle ({s_handle}) with do | raise _ -> 0 end");
                    s_restart = format!("restart ({s_restart}) with do | :r _ -> 0 end");
                    s_uif = format!("(if true then {s_uif} else \"a\")");
                    s_umatch = format!("match true do | true -> {s_umatch} | false -> \"a\" end");
                }
                cases.push(("if_120", s_if));
                cases.push(("match_120", s_match));
                cases.push(("do_120", s_do));
                cases.push(("handle_120", s_handle));
                cases.push(("restart_120", s_restart));
                cases.push(("list_120", format!("{}1{}", "[".repeat(120), "]".repeat(120))));
                cases.push((
                    "tuple_120",
                    format!("{}1, 2{}", "(".repeat(120), ")".repeat(120)),
                ));
                cases.push(("union_if_120", format!("x :: Int | String\nx = {s_uif}\n0")));
                cases.push((
                    "union_match_120",
                    format!("x :: Int | String\nx = {s_umatch}\n0"),
                ));
                cases.push((
                    "list_union_100",
                    format!(
                        "x :: {}(Int | String){}\nx = {}1{}\n0",
                        "[".repeat(100),
                        "]".repeat(100),
                        "[".repeat(100),
                        "]".repeat(100)
                    ),
                ));
                let mut ty_tup = "Int".to_string();
                let mut ex_tup = "1".to_string();
                let mut ty_lam = "Int".to_string();
                let mut ex_lam = "1".to_string();
                let mut ty_arr1 = "Int".to_string();
                let mut ty_arr2 = "Int | String".to_string();
                let mut ty_rec1 = "{ a :: Int, b :: Int }".to_string();
                let mut ty_rec2 = "{ a :: Int }".to_string();
                for _ in 0..100 {
                    ty_tup = format!("({ty_tup}, Int | String)");
                    ex_tup = format!("({ex_tup}, 1)");
                    ty_lam = format!("(Int | String) -> {ty_lam}");
                    ex_lam = format!("(_ -> {ex_lam})");
                    ty_arr1 = format!("Int -> {ty_arr1}");
                    ty_arr2 = format!("Int -> {ty_arr2}");
                    ty_rec1 = format!("{{ f :: {ty_rec1}, g :: Int }}");
                    ty_rec2 = format!("{{ f :: {ty_rec2} }}");
                }
                cases.push(("tuple_union_100", format!("x :: {ty_tup}\nx = {ex_tup}\n0")));
                cases.push(("lam_union_100", format!("x :: {ty_lam}\nx = {ex_lam}\n0")));
                cases.push((
                    "subtype_arrows_100",
                    format!("f :: {ty_arr1}\nf = x -> f x\ng :: {ty_arr2}\ng = f\n0"),
                ));
                cases.push((
                    "subtype_records_100",
                    format!("f :: ({ty_rec1}) -> ({ty_rec2})\nf = x -> x\n0"),
                ));

                for (name, src) in &cases {
                    let _ = Host::sandbox(500_000)
                        .compile_bytecode(Source::new(src, Path::new("r20_stack.kk")));
                    let analysis = analyze_document(Source::named(src, &format!("{name}.kk")));
                    let _ = analysis.diagnostics.len() + analysis.symbols.len();
                }
            })
            .expect("spawn r20-2mib-stack thread");
        handle
            .join()
            .expect("R20-A-C3 & R20-A-H3 2 MiB debug-stack thread must complete without stack overflow");
    }

    // --- R20-B-H1 & R20-B-M1: `std.concurrency` in-scope `:std/scope-closed`, LIFO sibling defers & opaque `Scope-Token` ---
    {
        assert_eq!(
            format!(
                "{}",
                eval_standalone(
                    r#"
use std.concurrency.{ scope, sub-scope, fork, await, make-queue }
scope (s1 -> do
    t1 = fork s1 (-> 42)
    q = make-queue s1 8
    q.send 7
    sub-scope s1 (s2 -> (await s1 t1, q.recv ()))
end)
"#
                )
                .expect("R20-B-H1 sub-scope await and queue recv must succeed")
            ),
            "(42, Some 7)"
        );

        assert_eq!(
            format!(
                "{}",
                eval_standalone(
                    r#"
use std.concurrency.{ scope, fork, yield }
mut log = []
res = scope (s1 -> do
    handle (scope (s2 -> do
        _ = fork s2 (-> do
            defer (log := [..log, :s2-child-defer])
            yield s2
            yield s2
        end)
        yield s2
        yield s1
        :ok
    end)) with do
        | raise :std/scope-closed _ -> :caught
    end
end)
(res, log)
"#
                )
                .expect("R20-B-H1 foreign yield must raise :std/scope-closed and cancel s2 children")
            ),
            "(:caught, [:s2-child-defer])"
        );

        assert_eq!(
            format!(
                "{}",
                eval_standalone(
                    r#"
use std.concurrency.{ scope, sub-scope, fork, yield }
mut log = []
res = scope (s0 -> do
    handle (scope (s1 -> do
        _ = fork s1 (-> do
            defer (log := [..log, :s1-child-defer])
            yield s1
            yield s1
            yield s1
            yield s1
            yield s1
            yield s1
        end)
        sub-scope s1 (s2 -> do
            _ = fork s2 (-> do
                defer (log := [..log, :s2-child-defer])
                yield s2
                yield s2
                yield s2
                yield s2
            end)
            yield s2
            yield s0
            :ok
        end)
    end)) with do
        | raise :std/scope-closed _ -> :caught
    end
end)
(res, log)
"#
                )
                .expect("R20-B-H1 nested s0 -> s1 -> sub-scope s1 (yield s0) must run LIFO child defers")
            ),
            "(:caught, [:s2-child-defer, :s1-child-defer])"
        );

        assert_eq!(
            eval_standalone(
                r#"
use std.concurrency.{ scope, yield }
scope (s1 -> scope (s2 -> handle (do
    yield s1
    0
end) with do
    | raise :std/scope-closed _ -> 42
end))
"#
            )
            .expect("R20-B-H1 in-scope handle must catch :std/scope-closed directly"),
            Data::Integer(42)
        );

        let forged_err = compile_standalone(
            r#"
use std.concurrency.{ scope, fork, protocol }
scope (s -> do
    t = fork s (-> 42)
    protocol.Coop-Cancel ((x -> x), t.id)
    0
end)
"#,
        )
        .expect_err("R20-B-M1 forged probe must be statically rejected by opaque Scope-Token");
        assert!(
            format!("{forged_err}").contains("Scope-Token")
                || format!("{forged_err}").to_lowercase().contains("mismatch"),
            "R20-B-M1 unexpected forged-probe diagnostic: {forged_err}"
        );

        assert_eq!(
            format!(
                "{}",
                eval_standalone(
                    r#"
use std.concurrency.{ scope, fork, await, yield, protocol }
mut status = :survived
res = scope (s1 -> do
    stolen = handle (do
        yield s1
        None
    end) with do
        | protocol.Coop-Yield tok -> Some tok
    end
    scope (s2 -> do
        t = fork s2 (-> do
            defer (status := :defer-ran)
            yield s2
            42
        end)
        match stolen do
            | Some tok -> do
                _ = protocol.Coop-Cancel (tok, t.id)
                ()
            end
            | None -> ()
        end
        await s2 t
    end)
end)
(res, status)
"#
                )
                .expect("R20-B-M1 stolen s1 Scope-Token must not cancel s2 task")
            ),
            "(42, :defer-ran)"
        );

        assert_eq!(
            format!(
                "{}",
                eval_standalone(
                    r#"
use std.concurrency.{ scope, fork, await, yield, cancel-task }
scope (s1 -> do
    t = fork s1 (-> do
        yield s1
        42
    end)
    r2 = scope (s2 -> handle (do
        cancel-task s1 t
        :not-raised
    end) with do
        | raise :std/scope-closed _ -> :scope-closed
    end)
    (r2, await s1 t)
end)
"#
                )
                .expect("R20-B-M1 foreign cancel-task must raise :std/scope-closed and leave t alive")
            ),
            "(:scope-closed, 42)"
        );
    }

    // --- R20-A-H1: Zero-alloc borrowed `ExhaustLookup` eliminates O(C * A) / O(R * A) cloning ---
    {
        let sv3k = (0..3_000)
            .map(|i| format!("    | S{i} {{ a :: Int }}"))
            .collect::<Vec<_>>()
            .join("\n");
        let arms3k = (0..3_000)
            .map(|i| format!("    | {i} -> {i}"))
            .collect::<Vec<_>>()
            .join("\n");
        let src_sv = format!("type SV =\n{sv3k}\nf = x -> match x do\n{arms3k}\n    | _ -> 42\nend\nf 9999\n");
        let t0 = Instant::now();
        assert_eq!(
            eval_standalone(&src_sv).expect("R20-A-H1 3k struct-variants + 3k arms must succeed"),
            Data::Integer(42)
        );
        assert!(t0.elapsed().as_secs() < 5);

        let recs2k = (0..2_000)
            .map(|i| format!("record R{i} = {{ x :: Int }}"))
            .collect::<Vec<_>>()
            .join("\n");
        let arms1k = (0..1_000)
            .map(|i| format!("    | R0 {{ x }} if x == {i} -> {i}"))
            .collect::<Vec<_>>()
            .join("\n");
        let src_rec = format!("{recs2k}\nf = r -> match r do\n{arms1k}\n    | R0 {{ x }} -> x\nend\nf (R0 {{ x = 42 }})\n");
        let t1 = Instant::now();
        assert_eq!(
            eval_standalone(&src_rec).expect("R20-A-H1 2k nominal records + 1k arms must succeed"),
            Data::Integer(42)
        );
        assert!(t1.elapsed().as_secs() < 5);
    }

    // --- R20-B-M2: Consistent `ty_canonical_cmp` record row comparison in set operations ---
    {
        assert_eq!(
            eval_standalone(
                r#"
f :: (({ a :: Int, b :: String } & not { b :: String, a :: Int }) | Int) -> Int
f = x -> x + 0
f 42
"#
            )
            .expect("R20-B-M2 equivalent record rows in intersection-negation must collapse to Never"),
            Data::Integer(42)
        );
    }
}

/// Deterministic regression suite for Wave 9b Round 21 independent verification
/// (Panels A and B, 14 deduplicated findings).
#[test]
fn wave9b_r21_regressions() {
    use kikkoscript::{inspect::analyze_document, Data, Host};
    use std::path::Path;
    use std::time::Instant;

    fn eval_standalone(src: &str) -> Result<Data, String> {
        let bc = Host::sandbox(500_000)
            .compile_bytecode(Source::new(src, Path::new("r21.kk")))
            .map_err(|e| e.to_string())?;
        Host::sandbox(2_000_000)
            .run_bytecode(bc)
            .map_err(|e| e.to_string())
    }

    // --- R21-A-C1: String-weighted metering across Ty::Named, Ty::EffectHandle, FieldRow::Extend, EffectRow::Extend ---
    {
        let name_1m = format!("T{}", "a".repeat(1024 * 1024 - 1));
        let name_256k = format!("T{}", "a".repeat(256 * 1024 - 1));
        let fld_1m = format!("f{}", "a".repeat(1024 * 1024 - 1));
        let eff_1m = format!("E{}", "a".repeat(1024 * 1024 - 1));

        // Positive controls with small call counts must still succeed cleanly.
        let small_ok: Vec<(&str, String)> = vec![
            (
                "Named 1MiB small",
                format!("type {name_1m} = | Mk\nid = x -> x\nv = Mk\n_ = id v\n_ = id v\n42\n"),
            ),
            (
                "EffectHandle 1MiB small",
                format!("effect {eff_1m}\nid = x -> x\nv = {eff_1m}\n_ = id v\n_ = id v\n42\n"),
            ),
            (
                "FieldRow 1MiB small",
                format!(
                    "id = x -> x\nf = (v :: {{ {fld_1m} :: Int }}) -> do\n    _ = id v\n    _ = id v\n    42\nend\n42\n"
                ),
            ),
            (
                "EffectRow 1MiB small",
                format!(
                    "effect {eff_1m}\nid = x -> x\nv = () -> {eff_1m} ()\n_ = id v\n_ = id v\n42\n"
                ),
            ),
        ];
        for (label, src) in &small_ok {
            let t0 = Instant::now();
            assert_eq!(
                eval_standalone(src).unwrap_or_else(|e| panic!("R21-A-C1 {label} must succeed: {e}")),
                Data::Integer(42)
            );
            assert!(t0.elapsed().as_secs() < 5, "R21-A-C1 {label} timed out");
        }

        // Amplification cases must hit the complexity limit sub-5s with zero OOM.
        let limit_cases: Vec<(&str, String)> = vec![
            (
                "Named 1MiB 1100x id",
                format!(
                    "type {name_1m} = | Mk\nid = x -> x\nv = Mk\n{}42\n",
                    "_ = id v\n".repeat(1_100)
                ),
            ),
            (
                "Named 1MiB 1100x boom",
                format!(
                    "type {name_1m} = | Mk\nboom = x -> raise x\nv = Mk\nf = () -> do\n{}    0\nend\n42\n",
                    "    _ = boom v\n".repeat(1_100)
                ),
            ),
            (
                "Named 256KiB 4500x id",
                format!(
                    "type {name_256k} = | Mk\nid = x -> x\nv = Mk\n{}42\n",
                    "_ = id v\n".repeat(4_500)
                ),
            ),
            (
                "EffectHandle 1MiB 1100x id",
                format!(
                    "effect {eff_1m}\nid = x -> x\nv = {eff_1m}\n{}42\n",
                    "_ = id v\n".repeat(1_100)
                ),
            ),
            (
                "FieldRow param 1MiB 1100x id",
                format!(
                    "id = x -> x\nf = (v :: {{ {fld_1m} :: Int }}) -> do\n{}    42\nend\n42\n",
                    "    _ = id v\n".repeat(1_100)
                ),
            ),
            (
                "FieldRow record-merge 1MiB 600x id",
                format!(
                    "record A = {{ a :: Int }}\nrecord B = {{ {fld_1m} :: Int }}\nid = x -> x\nv = record-merge (A {{ a = 1 }}) (B {{ {fld_1m} = 2 }})\n{}42\n",
                    "_ = id v\n".repeat(600)
                ),
            ),
            (
                "EffectRow 1MiB 1100x id",
                format!(
                    "effect {eff_1m}\nid = x -> x\nv = () -> {eff_1m} ()\n{}42\n",
                    "_ = id v\n".repeat(1_100)
                ),
            ),
            (
                "Shared-tag EffectRow 1MiB 35000x calls (R22-A-H1)",
                format!(
                    "effect {eff_1m}\nf = () -> {eff_1m} ()\ng = () -> do\n{}    0\nend\n0\n",
                    "    _ = f ()\n".repeat(35_000)
                ),
            ),
        ];
        for (label, src) in &limit_cases {
            let t0 = Instant::now();
            let err = eval_standalone(src)
                .expect_err(&format!("R21-A-C1 {label} must hit complexity limit"));
            assert!(
                err.contains("complexity limit"),
                "R21-A-C1 {label} expected complexity limit, got: {err}"
            );
            assert!(t0.elapsed().as_secs() < 5, "R21-A-C1 {label} timed out");
        }
    }

    // --- R21-A-C2: Bounded memoized trait escape-sink search prevents B^D exponential hang ---
    {
        let gen_trait_tree = |b_width: usize, depth: usize| -> String {
            let mut lines = vec![
                "trait Sink a can e do".to_string(),
                "    sink :: a -> () can e".to_string(),
                "end".to_string(),
                "impl Sink Int can Condition do".to_string(),
                "    sink = x -> raise x".to_string(),
                "end".to_string(),
            ];
            for b in 0..b_width {
                lines.push(format!("type Box{b} a = | Box{b} a"));
            }
            for d in 0..=depth {
                lines.push(format!("trait T{d} a do"));
                lines.push(format!("    t{d} :: a -> Int"));
                lines.push("end".to_string());
            }
            for b in 0..b_width {
                lines.push(format!("impl T{depth} (Box{b} Int) do"));
                lines.push(format!("    t{depth} = _ -> 1"));
                lines.push("end".to_string());
            }
            for d in (0..depth).rev() {
                for b in 0..b_width {
                    lines.push(format!("impl T{} a => T{d} (Box{b} a) do", d + 1));
                    lines.push(format!(
                        "    t{d} = x -> match x do | Box{b} y -> t{} y end",
                        d + 1
                    ));
                    lines.push("end".to_string());
                }
            }
            lines.push("g = x -> do".to_string());
            lines.push("    effect E".to_string());
            lines.push("    _ = t0 x".to_string());
            lines.push("    42".to_string());
            lines.push("end".to_string());
            lines.push("42".to_string());
            lines.join("\n")
        };

        for (b_width, depth) in [(4usize, 13usize), (4, 16), (8, 15)] {
            let src = gen_trait_tree(b_width, depth);
            let t0 = Instant::now();
            assert_eq!(
                eval_standalone(&src)
                    .unwrap_or_else(|e| panic!("R21-A-C2 B={b_width} D={depth} failed: {e}")),
                Data::Integer(42)
            );
            assert!(
                t0.elapsed().as_secs() < 5,
                "R21-A-C2 B={b_width} D={depth} took too long"
            );
        }
    }

    // --- R21-A-C3 / R22-A-C1: 2 MiB debug-stack safety across all 8 unparenthesized hybrid/narrow.rs shapes at depth 120 ---
    {
        let handle = std::thread::Builder::new()
            .name("r22-2mib-stack".into())
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let wrap_n = |n: usize, base: &str, f: &dyn Fn(&str) -> String| -> String {
                    let mut s = base.to_string();
                    for _ in 0..n {
                        s = f(&s);
                    }
                    s
                };
                let d = 120;
                let cases: Vec<(&str, String)> = vec![
                    (
                        "infer_set_match_guard",
                        format!(
                            "f = (x :: Int | String) -> {}\nf 1\n",
                            wrap_n(d, "1", &|inner| format!(
                                "match x do | y if is-int y -> {inner} | _ -> 0 end"
                            ))
                        ),
                    ),
                    (
                        "check_set_match_guard",
                        format!(
                            "f :: (Int | String) -> Int | String\nf = x -> {}\nf 1\n",
                            wrap_n(d, "1", &|inner| format!(
                                "match x do | y if is-int y -> {inner} | _ -> \"a\" end"
                            ))
                        ),
                    ),
                    (
                        "check_union_guard_match",
                        format!(
                            "f :: (Int | String) -> Int | String\nf = x -> {}\nf 1\n",
                            wrap_n(d, "1", &|inner| format!(
                                "match x do | y if is-int y -> {inner} | y if is-string y -> \"b\" end"
                            ))
                        ),
                    ),
                    (
                        "infer_union_guard_match",
                        format!(
                            "f = (x :: Int | String) -> {}\nf 1\n",
                            wrap_n(d, "1", &|inner| format!(
                                "match x do | y if is-int y -> {inner} | y if is-string y -> 0 end"
                            ))
                        ),
                    ),
                    (
                        "check_union_narrow_if",
                        format!(
                            "f :: (Int | String) -> Int | String\nf = x -> {}\nf 1\n",
                            wrap_n(d, "1", &|inner| format!(
                                "if is-int x then {inner} else \"a\""
                            ))
                        ),
                    ),
                    (
                        "castagna_inter_if",
                        format!(
                            "f :: (Int -> Int) & (String -> String)\nf = x -> {}\nf 1\n",
                            wrap_n(d, "1", &|inner| format!(
                                "if is-int x then {inner} else x"
                            ))
                        ),
                    ),
                    (
                        "true_set_match_1_2_string",
                        format!(
                            "f :: (1 | 2 | String) -> Int | String\nf = x -> {}\nf 1\n",
                            wrap_n(d, "1", &|inner| format!(
                                "match x do | y if is-int y -> {inner} | _ -> \"a\" end"
                            ))
                        ),
                    ),
                    (
                        "castagna_inter_guard_match",
                        format!(
                            "f :: (Int -> Int) & (String -> String)\nf = x -> {}\nf 1\n",
                            wrap_n(d, "1", &|inner| format!(
                                "match x do | y if is-int y -> {inner} | y if is-string y -> y end"
                            ))
                        ),
                    ),
                ];

                for (name, src) in &cases {
                    let compiled = Host::sandbox(500_000)
                        .compile_bytecode(Source::new(src, Path::new("r22_stack.kk")));
                    assert!(
                        compiled.is_ok(),
                        "R22-A-C1 {name} depth-120 compile_bytecode failed: {:?}",
                        compiled.err()
                    );
                    let analysis = analyze_document(Source::named(src, &format!("{name}.kk")));
                    assert!(
                        analysis.diagnostics.is_empty(),
                        "R22-A-C1 {name} depth-120 LSP diagnostics must be empty, got: {:?}",
                        analysis.diagnostics
                    );
                }
            })
            .expect("spawn r22-2mib-stack thread");
        handle
            .join()
            .expect("R22-A-C1 2 MiB debug-stack thread must complete without stack overflow");
    }

    // --- R21-A-C4: Inner-scope shadowing into restored_qnames cannot bypass R20-B-C2 ---
    {
        let err = eval_standalone(
            r#"
leak = () -> do
    inner = mod do
        @pub { Wrap }
        type Wrap a = | Wrap a
    end
    use inner.{ Wrap }
    effect Secret
    w = Wrap Secret
    type Wrap = | Dummy
    (w, (-> Secret ()))
end
leak ()
0
"#,
        )
        .expect_err("R21-A-C4 inner-scope shadowing into restored_qnames must be rejected");
        assert!(
            err.contains("escapes its declaring scope"),
            "R21-A-C4 expected local-effect escape error, got: {err}"
        );

        // Opaque outer ADT shadowed by an inner non-opaque type must also stay blocked.
        let err_opaque = eval_standalone(
            r#"
m = mod do
    @pub { Box, mk }
    opaque type Box a = | Box a
    mk = x -> Box x
end
use m.{ Box }
leak = () -> do
    effect Secret
    w = m.mk Secret
    type Box = | Dummy
    (w, (-> Secret ()))
end
leak ()
0
"#,
        )
        .expect_err("R21-A-C4 opaque outer ADT shadowed inside scope must be rejected");
        assert!(
            err_opaque.contains("escapes its declaring scope"),
            "R21-A-C4 opaque outer expected local-effect escape error, got: {err_opaque}"
        );

        // Positive control: genuinely outer exported non-opaque ADT stays accessible outside
        // even when its bare name is shadowed inside the scope.
        assert_eq!(
            eval_standalone(
                r#"
outer = mod do
    @pub { OuterWrap, mk }
    type OuterWrap a = | OuterWrap a
    mk = x -> OuterWrap x
end
use outer.{ OuterWrap }
ok = () -> do
    effect Secret
    w = outer.mk Secret
    type OuterWrap = | Dummy
    (w, (-> Secret ()))
end
(w, f) = ok ()
match w do
    | OuterWrap h -> handle (f ()) with do
        | h () -> 42
    end
end
"#
            )
            .expect("R21-A-C4 outer non-opaque ADT positive control must succeed"),
            Data::Integer(42)
        );
    }

    // --- R21-B-C1: Open FieldRow tails must be linked in check_subtype_record_record / check_subtype_named_record ---
    {
        let c1_rejects: &[(&str, &str)] = &[
            (
                "structural leaked.payload ()",
                r#"
record A = { x :: Int }
record B = { payload :: Int }
record Tag = { t :: Int }
id-open = r -> do
    _ :: Int | String = r.x
    record-merge (Tag { t = 0 }) r
end
s = record-merge (A { x = 1 }) (B { payload = 42 })
leaked = id-open s
leaked.payload ()
"#,
            ),
            (
                "structural leaked.nonexistent + 1",
                r#"
record A = { x :: Int }
record B = { payload :: Int }
record Tag = { t :: Int }
id-open = r -> do
    _ :: Int | String = r.x
    record-merge (Tag { t = 0 }) r
end
s = record-merge (A { x = 1 }) (B { payload = 42 })
leaked = id-open s
leaked.nonexistent + 1
"#,
            ),
            (
                "structural pure local-effect escape",
                r#"
record A = { x :: Int }
record B a = { payload :: a }
record Tag = { t :: Int }
id-open = r -> do
    _ :: Int | String = r.x
    record-merge (Tag { t = 0 }) r
end
leak = () -> do
    effect Secret
    s = record-merge (A { x = 1 }) (B { payload = (-> Secret ()) })
    leaked = id-open s
    g :: () -> ()
    g = leaked.payload
    g
end
leak () ()
"#,
            ),
            (
                "structural FieldRow raise escape-sink",
                r#"
record A = { x :: Int }
record B a = { payload :: a }
record Tag = { t :: Int }
sink = r -> do
    _ :: Int | String = r.x
    m = record-merge (Tag { t = 0 }) r
    raise m
end
handle (do
    effect Secret
    s = record-merge (A { x = 1 }) (B { payload = (-> Secret ()) })
    sink s
    42
end) with do
    | raise rec -> rec.payload ()
end
"#,
            ),
            (
                "nominal leaked.payload ()",
                r#"
record Box = { x :: Int, payload :: Int }
record Tag = { t :: Int }
id-open = r -> do
    _ :: Int | String = r.x
    record-merge (Tag { t = 0 }) r
end
leaked = id-open (Box { x = 1, payload = 42 })
leaked.payload ()
"#,
            ),
            (
                "nominal leaked.nonexistent + 1",
                r#"
record Box = { x :: Int, payload :: Int }
record Tag = { t :: Int }
id-open = r -> do
    _ :: Int | String = r.x
    record-merge (Tag { t = 0 }) r
end
leaked = id-open (Box { x = 1, payload = 42 })
leaked.nonexistent + 1
"#,
            ),
            (
                "nominal pure local-effect escape",
                r#"
record Box a = { x :: Int, payload :: a }
record Tag = { t :: Int }
id-open = r -> do
    _ :: Int | String = r.x
    record-merge (Tag { t = 0 }) r
end
leak = () -> do
    effect Secret
    leaked = id-open (Box { x = 1, payload = (-> Secret ()) })
    g :: () -> ()
    g = leaked.payload
    g
end
leak () ()
"#,
            ),
            (
                "nominal FieldRow raise escape-sink",
                r#"
record Box a = { x :: Int, payload :: a }
record Tag = { t :: Int }
sink = r -> do
    _ :: Int | String = r.x
    m = record-merge (Tag { t = 0 }) r
    raise m
end
handle (do
    effect Secret
    sink (Box { x = 1, payload = (-> Secret ()) })
    42
end) with do
    | raise rec -> rec.payload ()
end
"#,
            ),
        ];
        for (label, src) in c1_rejects {
            let err = eval_standalone(src)
                .expect_err(&format!("R21-B-C1 {label} must fail static typecheck"));
            assert!(
                err.contains("Type mismatch")
                    || err.contains("missing required field")
                    || err.contains("Effect mismatch")
                    || err.contains("escapes its declaring scope"),
                "R21-B-C1 {label} unexpected error: {err}"
            );
        }

        // Positive control: sound open FieldRow merge preserving field types.
        assert_eq!(
            eval_standalone(
                r#"
record Box = { x :: Int, payload :: Int }
record Tag = { t :: Int }
id-open = r -> do
    _ :: Int | String = r.x
    record-merge (Tag { t = 0 }) r
end
ok = id-open (Box { x = 1, payload = 42 })
ok.payload
"#
            )
            .expect("R21-B-C1 positive open FieldRow control must succeed"),
            Data::Integer(42)
        );
    }

    // --- R21-B-C2: Set-theoretic negation and universal-union subsumption cannot erase local effects ---
    {
        let c2_rejects: &[(&str, &str)] = &[
            (
                "mono raise (not Int) -> ()",
                r#"
sink :: not Int -> () can Condition
sink = x -> raise x
handle (do
    effect Secret
    sink (-> Secret ())
    42
end) with do
    | raise g -> g ()
end
"#,
            ),
            (
                "mono warn (not Int) -> ()",
                r#"
sink :: not Int -> () can Warning
sink = x -> warn x
handle (do
    effect Secret
    sink (-> Secret ())
    42
end) with k do
    | warn g -> k.resume (g ())
end
"#,
            ),
            (
                "Castagna intersection (not Int) -> ()",
                r#"
sink :: (Int -> ()) & (not Int -> () can Condition)
sink = x -> if is-int x then () else raise x
handle (do
    effect Secret
    sink (-> Secret ())
    42
end) with do
    | raise g -> g ()
end
"#,
            ),
            (
                "direct (-> Secret ()) :: not Int",
                r#"
leak = () -> do
    effect Secret
    ((-> Secret ()) :: not Int)
end
leak ()
0
"#,
            ),
            (
                "g :: Int -> not Int",
                r#"
leak = () -> do
    effect Secret
    g :: Int -> not Int
    g = _ -> (-> Secret ())
    g
end
leak ()
0
"#,
            ),
            (
                "module export val :: not Int",
                r#"
m = mod do
    @pub { val }
    effect Secret
    val :: not Int
    val = (-> Secret ())
end
0
"#,
            ),
            (
                "outer mut cell :: not Int",
                r#"
mut cell :: not Int = "init"
do
    effect Secret
    cell := ((-> Secret ()) :: not Int)
    42
end
"#,
            ),
            (
                "outer EffectHandle Store",
                r#"
effect Store
handle (do
    effect Secret
    Store ((-> Secret ()) :: not Int)
    42
end) with do
    | Store _ -> 0
end
"#,
            ),
            (
                "list [(-> Secret ()) :: not Int]",
                r#"
leak = () -> do
    effect Secret
    [((-> Secret ()) :: not Int)]
end
leak ()
0
"#,
            ),
            (
                "universal union Int | not Int",
                r#"
leak = () -> do
    effect Secret
    ((-> Secret ()) :: Int | not Int)
end
leak ()
0
"#,
            ),
            (
                "top-level polymorphic hide :: (() -> () can e) -> not Int",
                r#"
hide :: (() -> () can e) -> not Int
hide = f -> f
leak = () -> do
    effect Secret
    hide (-> Secret ())
end
leak ()
0
"#,
            ),
            (
                "R22-B-C1 Repro A: (Option Int -> ()) & (Int -> () can Secret) into Int | not Int",
                r#"
leak = () -> do
    effect Secret
    f :: (Option Int -> ()) & (Int -> () can Secret)
    f = x -> if is-int x then Secret () else ()
    g :: Int | not Int
    g = f
    g
end
leak ()
0
"#,
            ),
            (
                "R22-B-C1 Repro B: (String -> ()) & (Int -> () can Secret) into R | not R",
                r#"
record R = { a :: Int }
leak = () -> do
    effect Secret
    f :: (String -> ()) & (Int -> () can Secret)
    f = x -> if is-int x then Secret () else ()
    g :: R | not R
    g = f
    g
end
leak ()
0
"#,
            ),
            (
                "R22-B-C1 Repro C: (String -> ()) & (Int -> () can Secret) into (String -> ()) | Int",
                r#"
leak = () -> do
    effect Secret
    f :: (String -> ()) & (Int -> () can Secret)
    f = x -> if is-int x then Secret () else ()
    g :: (String -> ()) | Int
    g = f
    g
end
leak ()
0
"#,
            ),
            (
                "R22-B-C1 Repro D: direct arrow subsumption g :: String -> (); g = f into raise g",
                r#"
handle (do
    effect Secret
    f :: (String -> ()) & (Int -> () can Secret)
    f = x -> if is-int x then Secret () else ()
    g :: String -> ()
    g = f
    raise g
    42
end) with do
    | raise h -> h 1
end
"#,
            ),
            (
                "R22-B-C1 Repro E: direct return g :: String -> (); g = f",
                r#"
leak = () -> do
    effect Secret
    f :: (String -> ()) & (Int -> () can Secret)
    f = x -> if is-int x then Secret () else ()
    g :: String -> ()
    g = f
    g
end
leak ()
0
"#,
            ),
            (
                "R22-B-C1 Repro F: top-level poly drop-arm :: ((String -> ()) & (Int -> () can e)) -> (String -> ())",
                r#"
drop-arm :: ((String -> ()) & (Int -> () can e)) -> (String -> ())
drop-arm = f -> f
leak = () -> do
    effect Secret
    f :: (String -> ()) & (Int -> () can Secret)
    f = x -> if is-int x then Secret () else ()
    drop-arm f
end
leak ()
0
"#,
            ),
            (
                "R22-B-C1 Repro G: inter-to-inter dropping conjunct g :: (String -> ()) & (String -> ())",
                r#"
leak = () -> do
    effect Secret
    f :: (String -> ()) & (Int -> () can Secret)
    f = x -> if is-int x then Secret () else ()
    g :: (String -> ()) & (String -> ())
    g = f
    g
end
leak ()
0
"#,
            ),
            (
                "R23-B-C1 Repro 1: tuple-wrapped intersection into (String -> (), true) | (String -> (), false)",
                r#"
leak = () -> do
    effect Secret
    f :: (String -> ()) & (Int -> () can Secret)
    f = x -> if is-int x then Secret () else ()
    b :: Bool = true
    p = (f, b)
    g :: (String -> (), true) | (String -> (), false)
    g = p
    g
end
leak ()
0
"#,
            ),
            (
                "R23-B-C1 Repro 2: nested 4-way tuple-wrapped intersection into 4-way bool union",
                r#"
leak = () -> do
    effect Secret
    f :: (String -> ()) & (Int -> () can Secret)
    f = x -> if is-int x then Secret () else ()
    b1 :: Bool = true
    b2 :: Bool = false
    p = ((f, b1), b2)
    g :: ((String -> (), true), true) | ((String -> (), true), false) | ((String -> (), false), true) | ((String -> (), false), false)
    g = p
    g
end
leak ()
0
"#,
            ),
            (
                "R23-B-C1 Repro 3: concrete_rhs path with nominal record R in RHS union",
                r#"
record R = { a :: Int }
leak = () -> do
    effect Secret
    f :: (String -> ()) & (Int -> () can Secret)
    f = x -> if is-int x then Secret () else ()
    b :: Bool = true
    p = (f, b)
    g :: (String -> (), true) | (String -> (), false) | R
    g = p
    g
end
leak ()
0
"#,
            ),
            (
                "R23-B-C1 Bonus A: apply_intersection_arrows Case 1 concrete fn into not Int",
                r#"
sink :: (Int -> ()) & ((not Int) -> (not Int))
sink = x -> if is-int x then () else x
leak = () -> do
    effect Secret
    f :: () -> () can Secret
    f = () -> Secret ()
    sink f
end
leak ()
0
"#,
            ),
            (
                "R23-B-C1 Bonus B: apply_intersection_arrows Case 1 intersection conjunct drop",
                r#"
sink :: (Int -> ()) & ((String -> ()) -> (String -> ()))
sink = x -> if is-int x then () else x
leak = () -> do
    effect Secret
    f :: (String -> ()) & (Int -> () can Secret)
    f = x -> if is-int x then Secret () else ()
    sink f
end
leak ()
0
"#,
            ),
            (
                "R23-B-C1 Bonus C: apply_intersection_arrows Case 2 tuple-wrapped intersection across bool arms",
                r#"
sink :: ((String -> (), true) -> (String -> (), true)) & ((String -> (), false) -> (String -> (), false))
sink = p -> p
leak = () -> do
    effect Secret
    f :: (String -> ()) & (Int -> () can Secret)
    f = x -> if is-int x then Secret () else ()
    b :: Bool = true
    sink (f, b)
end
leak ()
0
"#,
            ),
        ];
        for (label, src) in c2_rejects {
            let err = eval_standalone(src).expect_err(&format!(
                "R21-B-C2 / R22-B-C1 / R23-B-C1 {label} must reject statically"
            ));
            assert!(
                err.contains("escapes its declaring scope"),
                "R21-B-C2 / R22-B-C1 / R23-B-C1 {label} expected local-effect escape error, got: {err}"
            );
        }

        // Positive controls: non-local values against `not Int`, local non-escaping
        // intersection calls, full-intersection preservation, and non-local tuple-wrapped
        // intersection coercion continue to succeed.
        assert_eq!(
            eval_standalone(
                r#"
a :: not Int = "hello"
b :: not Int = (-> 42)
42
"#
            )
            .expect("R21-B-C2 non-local `not Int` positive controls must succeed"),
            Data::Integer(42)
        );
        assert_eq!(
            eval_standalone(
                r#"
do
    effect Secret
    f :: (String -> ()) & (Int -> () can Secret)
    f = x -> if is-int x then Secret () else ()
    f "hi"
    42
end
"#
            )
            .expect("R22-B-C1 local non-escaping intersection call must succeed"),
            Data::Integer(42)
        );
        assert_eq!(
            eval_standalone(
                r#"
do
    effect Secret
    f :: (String -> ()) & (Int -> () can Secret)
    f = x -> if is-int x then Secret () else ()
    g :: (String -> ()) & (Int -> () can Secret)
    g = f
    g "hi"
    handle (do
        g 1
        0
    end) with do
        | Secret () -> 42
    end
end
"#
            )
            .expect("R22-B-C1 local full-intersection preservation must succeed"),
            Data::Integer(42)
        );
        assert_eq!(
            eval_standalone(
                r#"
f :: (String -> ()) & (Int -> ())
f = x -> if is-int x then () else ()
b :: Bool = true
p = (f, b)
g :: (String -> (), true) | (String -> (), false)
g = p
match g do
    | (h, true) -> do
        h "ok"
        42
    end
    | (h, false) -> do
        h "no"
        0
    end
end
"#
            )
            .expect("R23-B-C1 non-local tuple-wrapped intersection positive control must succeed"),
            Data::Integer(42)
        );
    }

    // --- R21-B-C3: All 3 remaining trait/impl escape-sink bypasses ---
    {
        let c3_rejects: &[(&str, &str)] = &[
            (
                "#1 unannotated helper before impl Boom",
                r#"
trait Boom a can e do
    boom :: a -> b -> () can e
end
helper = tag -> do
    effect Secret
    boom tag (-> Secret () + 0)
    42
end
impl Boom Int can Condition do
    boom = _ f -> raise f
end
handle (helper 1) with do
    | raise g -> g ()
end
"#,
            ),
            (
                "#2a ActiveSelfImpl trigger before sink",
                r#"
trait Boom a can e do
    sink :: a -> b -> () can e
    trigger :: a -> Int can e
end
impl Boom Int can Condition do
    trigger = tag -> do
        effect Secret
        sink tag (-> Secret () + 0)
        42
    end
    sink = _ f -> raise f
end
handle (trigger 1) with do
    | raise g -> g ()
end
"#,
            ),
            (
                "#2b ActiveSelfImpl sink before trigger",
                r#"
trait Boom a can e do
    sink :: a -> b -> () can e
    trigger :: a -> Int can e
end
impl Boom Int can Condition do
    sink = _ f -> raise f
    trigger = tag -> do
        effect Secret
        sink tag (-> Secret () + 0)
        42
    end
end
handle (trigger 1) with do
    | raise g -> g ()
end
"#,
            ),
            (
                "#2c generic impl Boom [a] recursive call",
                r#"
trait Boom a can e do
    sink :: a -> b -> () can e
    trigger :: a -> Int can e
end
impl Boom [a] can Condition do
    trigger = xs -> do
        effect Secret
        sink [1] (-> Secret () + 0)
        42
    end
    sink = _ f -> raise f
end
handle (trigger [1]) with do
    | raise g -> g ()
end
"#,
            ),
            (
                "#3a given_dicts eager g inside constrained fn",
                r#"
trait Boom a can e do
    boom :: a -> b -> () can e
end
f :: Boom a can e => a -> Int can e = tag -> do
    g = x -> boom tag x
    effect Secret
    g (-> Secret () + 0)
    42
end
impl Boom Int can Condition do
    boom = _ x -> raise x
end
handle (f 1) with do
    | raise g -> g ()
end
"#,
            ),
            (
                "#3b given_dicts eager g inside constrained impl",
                r#"
trait Boom a can e do
    boom :: a -> b -> () can e
end
trait Trigger a can e do
    trig :: a -> Int can e
end
impl Boom a can e => Trigger [a] can e do
    trig = xs -> match xs do
        | [tag] -> do
            g = x -> boom tag x
            effect Secret
            g (-> Secret () + 0)
            42
        end
        | _ -> 0
    end
end
impl Boom Int can Condition do
    boom = _ x -> raise x
end
handle (trig [1]) with do
    | raise g -> g ()
end
"#,
            ),
        ];
        for (label, src) in c3_rejects {
            let err = eval_standalone(src)
                .expect_err(&format!("R21-B-C3 {label} must reject statically"));
            assert!(
                err.contains("escapes its declaring scope"),
                "R21-B-C3 {label} expected local-effect escape error, got: {err}"
            );
        }

        // Positive controls: pure/non-sink traits and constrained impls still allow local effects.
        assert_eq!(
            eval_standalone(
                r#"
trait Run a do
    run-it :: a -> (() -> Int can e) -> Int can e
end
impl Run Int do
    run-it = _ f -> f ()
end
impl Run a => Run [a] do
    run-it = xs f -> match xs do
        | [h] -> run-it h f
        | _ -> 0
    end
end
do
    effect Secret
    handle (run-it [1] (-> Secret ())) with do
        | Secret () -> 42
    end
end
"#
            )
            .expect("R21-B-C3 positive pure constrained trait control must succeed"),
            Data::Integer(42)
        );
    }

    // --- R21-B-C4: dead_mod_syms retirement in pop_decl_scope and same-scope module shadowing ---
    {
        let c4_rejects: &[(&str, &str)] = &[
            (
                "#1a exiting lambda mod retired to dead_mod_syms",
                r#"
mk-wrap = (() -> do
    inner = mod do
        @pub { Wrap, mk }
        type Wrap a = | Wrap a
        mk = x -> Wrap x
    end
    inner.mk
end) ()
leak = () -> do
    effect Secret
    (mk-wrap Secret, (-> Secret ()))
end
leak ()
0
"#,
            ),
            (
                "#1b exiting enclosing mod retired to dead_mod_syms",
                r#"
outer = mod do
    @pub { mk-wrap }
    inner = mod do
        @pub { Wrap, mk }
        type Wrap a = | Wrap a
        mk = x -> Wrap x
    end
    mk-wrap = inner.mk
end
leak = () -> do
    effect Secret
    (outer.mk-wrap Secret, (-> Secret ()))
end
leak ()
0
"#,
            ),
            (
                "#2 same-scope m = 42 shadowing retires m",
                r#"
m = mod do
    @pub { Wrap, mk }
    type Wrap a = | Wrap a
    mk = x -> Wrap x
end
mk-wrap = m.mk
m = 42
leak = () -> do
    effect Secret
    (mk-wrap Secret, (-> Secret ()))
end
leak ()
0
"#,
            ),
            (
                "#3 R22-B-C2 same-scope trait method m shadowing retires m",
                r#"
m = mod do
    @pub { Wrap, mk }
    type Wrap a = | Wrap a
    mk = x -> Wrap x
end
mk-wrap = m.mk
trait T a do
    m :: a -> Int
end
leak = () -> do
    effect Secret
    (mk-wrap Secret, (-> Secret ()))
end
leak ()
0
"#,
            ),
        ];
        for (label, src) in c4_rejects {
            let err = eval_standalone(src)
                .expect_err(&format!("R21-B-C4 {label} must reject statically"));
            assert!(
                err.contains("escapes its declaring scope"),
                "R21-B-C4 {label} expected local-effect escape error, got: {err}"
            );
        }

        // Positive control: inner-scope `m = 42` shadow keeps outer `m` live at the enclosing scope.
        assert_eq!(
            eval_standalone(
                r#"
m = mod do
    @pub { Wrap, mk }
    type Wrap a = | Wrap a
    mk = x -> Wrap x
end
mk-wrap = m.mk
ok = () -> do
    m = 42
    effect Secret
    (mk-wrap Secret, (-> Secret ()))
end
use m.{ Wrap }
(w, f) = ok ()
match w do
    | Wrap h -> handle (f ()) with do
        | h () -> 42
    end
end
"#
            )
            .expect("R21-B-C4 inner-scope shadow positive control must succeed"),
            Data::Integer(42)
        );
    }

    // --- R21-B-H1: sub-scope child tasks parked on parent-scope ops honor cancel-task cleanly ---
    {
        assert_eq!(
            format!(
                "{}",
                eval_standalone(
                    r#"
use std.concurrency.{ scope, sub-scope, fork, await, yield, cancel-task, make-queue }
scope (s1 -> do
    q = make-queue s1 1
    mut child-defer = false
    t = fork s1 (-> sub-scope s1 (s2 -> do
        c = fork s2 (-> do
            defer do child-defer := true end
            q.recv ()
        end)
        _ = handle (await s2 c) with do
            | raise :std/task-cancelled -> None
        end
        42
    end))
    yield s1
    yield s1
    yield s1
    yield s1
    cancel-task s1 t
    res = handle (await s1 t) with do
        | raise :std/task-cancelled -> -1
    end
    (child-defer, res)
end)
"#
                )
                .expect("R21-B-H1 child parked on parent q.recv must cancel cleanly")
            ),
            "(true, -1)"
        );

        assert_eq!(
            format!(
                "{}",
                eval_standalone(
                    r#"
use std.concurrency.{ scope, sub-scope, fork, await, yield, cancel-task, make-queue }
scope (s1 -> do
    q = make-queue s1 1
    blocker = fork s1 (-> q.recv ())
    mut child-defer = false
    t = fork s1 (-> sub-scope s1 (s2 -> do
        c = fork s2 (-> do
            defer do child-defer := true end
            await s1 blocker
        end)
        _ = handle (await s2 c) with do
            | raise :std/task-cancelled -> None
        end
        42
    end))
    yield s1
    yield s1
    yield s1
    yield s1
    cancel-task s1 t
    res = handle (await s1 t) with do
        | raise :std/task-cancelled -> -1
    end
    cancel-task s1 blocker
    (child-defer, res)
end)
"#
                )
                .expect("R21-B-H1 child parked on await s1 blocker must cancel cleanly")
            ),
            "(true, -1)"
        );

        assert_eq!(
            format!(
                "{}",
                eval_standalone(
                    r#"
use std.concurrency.{ scope, sub-scope, fork, await, yield, cancel-task }
scope (s1 -> do
    mut child-defer = false
    t = fork s1 (-> sub-scope s1 (s2 -> do
        c = fork s2 (-> do
            defer do child-defer := true end
            spin = n -> if n <= 0 then 99 else do
                yield s1
                spin (n - 1)
            end
            spin 100
        end)
        _ = handle (await s2 c) with do
            | raise :std/task-cancelled -> 0
        end
        42
    end))
    yield s1
    yield s1
    yield s1
    cancel-task s1 t
    res = handle (await s1 t) with do
        | raise :std/task-cancelled -> -1
    end
    (child-defer, res)
end)
"#
                )
                .expect("R21-B-H1 child looping on yield s1 must cancel cleanly")
            ),
            "(true, -1)"
        );

        assert_eq!(
            format!(
                "{}",
                eval_standalone(
                    r#"
use std.concurrency.{ scope, sub-scope, fork, await, yield, cancel-task, make-queue }
scope (s1 -> do
    q1 = make-queue s1 1
    mut log = []
    t = fork s1 (-> sub-scope s1 (s2 -> do
        q2 = make-queue s2 1
        c1 = fork s2 (-> do
            log := [..log, :c1-start]
            defer do log := [..log, :c1-defer] end
            q2.recv ()
        end)
        c2 = fork s2 (-> do
            log := [..log, :c2-start]
            defer do log := [..log, :c2-defer] end
            q1.recv ()
        end)
        await s2 c1
        await s2 c2
        42
    end))
    yield s1
    yield s1
    yield s1
    yield s1
    yield s1
    cancel-task s1 t
    res = handle (await s1 t) with do
        | raise :std/task-cancelled -> -1
    end
    (res, log)
end)
"#
                )
                .expect("R21-B-H1 multi-child sub-scope must cancel without spurious :std/scope-deadlock")
            ),
            "(-1, [:c1-start, :c2-start, :c2-defer, :c1-defer])"
        );

        // Positive control: local cancel-task inside sub-scope still works normally.
        assert_eq!(
            eval_standalone(
                r#"
use std.concurrency.{ scope, sub-scope, fork, await, yield, cancel-task }
scope (s1 -> sub-scope s1 (s2 -> do
    c1 = fork s2 (-> do
        yield s2
        1
    end)
    c2 = fork s2 (-> await s2 c1)
    cancel-task s2 c1
    handle (await s2 c2) with do
        | raise :std/task-cancelled -> 99
    end
end))
"#
            )
            .expect("R21-B-H1 local cancel-task positive control must succeed"),
            Data::Integer(99)
        );
    }

    // --- R21-B-H2: Foreign make-queue and queue methods enforce independent scope boundary ---
    {
        let err = eval_standalone(
            r#"
use std.concurrency.{ scope, make-queue }
scope (s1 -> scope (s2 -> do
    q = make-queue s1 1
    q.send 42
    q.recv ()
end))
"#,
        )
        .expect_err("R21-B-H2 foreign make-queue s1 inside s2 must raise :std/scope-closed");
        assert!(
            err.contains("scope-closed"),
            "R21-B-H2 expected :std/scope-closed, got: {err}"
        );

        assert_eq!(
            format!(
                "{}",
                eval_standalone(
                    r#"
use std.concurrency.{ scope, fork, await, yield, make-queue }
scope (s1 -> do
    q = make-queue s1 2
    t = fork s1 (-> q.recv ())
    yield s1
    scope (s2 -> handle (q.send 10) with do
        | raise :std/scope-closed -> ()
    end)
    q.send 20
    await s1 t
end)
"#
                )
                .expect("R21-B-H2 caught foreign q.send must leave q and pending-wake-recv intact")
            ),
            "Some 20"
        );

        assert_eq!(
            format!(
                "{}",
                eval_standalone(
                    r#"
use std.concurrency.{ scope, make-queue, try-send, try-recv }
scope (s1 -> do
    q = make-queue s1 2
    q.send 7
    r1 = scope (s2 -> handle (do
        _ = q.recv ()
        :bad
    end) with do
        | raise :std/scope-closed -> :ok
    end)
    r2 = scope (s2 -> handle (do
        _ = q.close ()
        :bad
    end) with do
        | raise :std/scope-closed -> :ok
    end)
    r3 = scope (s2 -> handle (do
        _ = try-send q 99
        :bad
    end) with do
        | raise :std/scope-closed -> :ok
    end)
    r4 = scope (s2 -> handle (do
        _ = try-recv q
        :bad
    end) with do
        | raise :std/scope-closed -> :ok
    end)
    (r1, r2, r3, r4, q.recv ())
end)
"#
                )
                .expect("R21-B-H2 foreign recv/close/try-send/try-recv must reject without mutating q")
            ),
            "(:ok, :ok, :ok, :ok, Some 7)"
        );
    }

    // --- R21-A-M1 & R21-A-M2: Linear-time scheme instantiation and cached accessible-ADT escape checks ---
    {
        let args = (0..60)
            .map(|i| format!("x{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        let raises = (0..60)
            .map(|i| format!("    _ = raise x{i}"))
            .collect::<Vec<_>>()
            .join("\n");
        let zeros = vec!["0"; 60].join(", ");
        let mut src_m1 = format!("big = ({args}) -> do\n{raises}\n    0\nend\nf = () -> do\n");
        for _ in 0..40 {
            src_m1.push_str(&format!("    _ = big ({zeros})\n"));
        }
        src_m1.push_str("    0\nend\n42\n");
        let t0 = Instant::now();
        assert_eq!(
            eval_standalone(&src_m1).expect("R21-A-M1 60-var sink scheme x40 must succeed"),
            Data::Integer(42)
        );
        assert!(t0.elapsed().as_secs() < 5);

        let mut lines_m2 = Vec::new();
        for i in 0..150 {
            lines_m2.push(format!("type Outer{i} = | MkOuter{i} Int"));
        }
        lines_m2.push("f = () -> do".to_string());
        for i in 0..150 {
            lines_m2.push(format!("    type Priv{i} = | MkPriv{i} Int"));
        }
        lines_m2.push("    effect LocalE".to_string());
        let tup = (0..150)
            .map(|i| format!("MkPriv{i} {i}"))
            .collect::<Vec<_>>()
            .join(", ");
        lines_m2.push(format!("    ({tup})"));
        lines_m2.push("end".to_string());
        lines_m2.push("_ = f ()".to_string());
        lines_m2.push("42".to_string());
        let t1 = Instant::now();
        assert_eq!(
            eval_standalone(&lines_m2.join("\n"))
                .expect("R21-A-M2 150 returned priv ADTs x 150 outer ADTs must succeed"),
            Data::Integer(42)
        );
        assert!(t1.elapsed().as_secs() < 5);
    }
}
