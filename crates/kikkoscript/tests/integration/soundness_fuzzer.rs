//! Property-based type-soundness fuzzer for KikkoScript's Hybrid B type system
//! and bytecode VM.
//!
//! Generates hundreds of randomized programs spanning:
//! 1. Union `match` exhaustiveness & Castagna structural subtraction across
//!    flat and nested unions (`(Bool, Bool) | String`, `(Int | (), Bool)`,
//!    `Maybe (Int | Bool) | String`, `Rec-A | Rec-B`, `[Int] | [String]`).
//! 2. Flow-sensitive occurrence narrowing (`is-*`, `not`, `and`) and `mut`
//!    non-narrowing soundness.
//! 3. Bidirectional containers (`[U]`, `(U, U)`, `Map String U`, `record-to-map`)
//!    and ADT variance (`Box` covariant, `Sink` contravariant, `Endo` invariant).
//! 4. Algebraic `effect` / `handle` discharge soundness (zero unhandled runtime
//!    effects whenever the type checker reports an empty residual effect row),
//!    including nested `Outer`/`Inner` handles with `k.resume`, `k.decline ()`,
//!    `mut` stash cells, and recursive `Tramp` ADTs.
//! 5. Scalar and non-scalar `where` contracts across `mut` + `:=` reassignments,
//!    forward-referenced `mut` bindings, `(x as y) :: C` / `(x :: C) as y`
//!    aliases, `TypeAscribe`, `NominalRecord`, and `on-raise` + `k.restart :use-value`.
//!
//! Core Progress & Preservation invariant: every generated program accepted by
//! `typecheck_with_prelude` MUST compile cleanly and evaluate across ALL runtime
//! inhabitants without EVER hitting `:std/match-fail` or a runtime type error.

use kikkoscript::{
    compile_with_prelude, format_source, run, typecheck_with_prelude, Data, Host, HostError,
    Source,
};
use proptest::prelude::*;
use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};

fn deterministic_runner(cases: u32) -> TestRunner {
    TestRunner::new_with_rng(
        Config {
            failure_persistence: None,
            ..Config::with_cases(cases)
        },
        TestRng::deterministic_rng(RngAlgorithm::ChaCha),
    )
}

fn run_soundness_case(code: &str) -> Result<Data, String> {
    let closure = compile_with_prelude(Source::source(code))
        .map_err(|e| format!("well-typed program failed compilation: {}\n{}", e, code))?;
    if !closure.lambda.verify() {
        return Err(format!("compiled bytecode failed verification:\n{}", code));
    }
    let mut host = Host::sandbox(200_000);
    host.eval_str(code)
        .map_err(|e| format!("well-typed program crashed at runtime: {}\n{}", e, code))
}

#[test]
fn proptest_union_match_exhaustiveness_and_castagna_soundness() {
    // Catalog of union domains with their exhaustive sets of concrete runtime
    // inhabitants so every well-typed `match` function is executed on EVERY
    // inhabitant of its union type.
    #[derive(Clone, Debug)]
    struct Domain {
        prelude: &'static str,
        ty: &'static str,
        inhabitants: &'static [&'static str],
        arm_pool: &'static [&'static str],
    }

    let domains: Vec<Domain> = vec![
        Domain {
            prelude: "",
            ty: "Int | String | Bool",
            inhabitants: &["0", "42", "\"kikko\"", "true", "false"],
            arm_pool: &[
                "| true -> 1",
                "| false -> 2",
                "| 0 -> 3",
                "| \"kikko\" -> 4",
                "| n if is-int n -> n + 1",
                "| s if is-string s -> str-len s",
                "| b if is-bool b -> if b do 1 else 0 end",
                "| s if is-string s and str-len s > 0 -> str-len s",
                "| x if not (is-int x) -> 7",
                "| _ -> 99",
            ],
        },
        Domain {
            prelude: "",
            ty: "(Bool, Bool) | String",
            inhabitants: &["(true, true)", "(true, false)", "(false, true)", "(false, false)", "\"abc\""],
            arm_pool: &[
                "| (true, true) -> 1",
                "| (true, false) -> 2",
                "| (false, true) -> 3",
                "| (false, false) -> 4",
                "| (false, _) -> 5",
                "| (a, b) -> if a do 10 else if b do 11 else 12 end",
                "| s if is-string s -> str-len s",
                "| s -> str-len s",
                "| _ -> 99",
            ],
        },
        Domain {
            prelude: "",
            ty: "(Int | (), Int) | String",
            inhabitants: &["((), 7)", "(42, 7)", "\"ok\""],
            arm_pool: &[
                "| ((), b) -> b",
                "| (0, b) -> b + 1",
                "| (a, b) -> if is-int a do a + b else b end",
                "| s if is-string s -> str-len s",
                "| _ -> 99",
            ],
        },
        Domain {
            prelude: "type Maybe[a] = | Just a | Nothing\n",
            ty: "Maybe[Bool | ()] | String",
            inhabitants: &["Just true", "Just false", "Just ()", "Nothing", "\"hi\""],
            arm_pool: &[
                "| Just true -> 1",
                "| Just false -> 2",
                "| Just () -> 3",
                "| Just v -> if is-bool v do 4 else 5 end",
                "| Nothing -> 6",
                "| s if is-string s -> str-len s",
                "| s -> str-len s",
                "| _ -> 99",
            ],
        },
        Domain {
            prelude: "record Rec-A = { a :: Int }\nrecord Rec-B = { b :: String }\n",
            ty: "Rec-A | Rec-B",
            inhabitants: &["Rec-A { a = 10 }", "Rec-B { b = \"xyz\" }"],
            arm_pool: &[
                "| Rec-A { a } -> a + 1",
                "| Rec-B { b } -> str-len b",
                "| Rec-A { a = 0 } -> 0",
                "| Rec-A { a, .. } -> a",
                "| r if is-record r -> 5",
                "| _ -> 99",
            ],
        },
        Domain {
            prelude: "",
            ty: "List[Int] | List[String] | String",
            inhabitants: &["[]", "[1, 2]", "[\"ab\"]", "\"cd\""],
            arm_pool: &[
                "| [] -> 0",
                "| [h, .._] -> if is-int h do h else str-len h end",
                "| [..xs] -> count xs",
                "| s if is-string s -> str-len s",
                "| _ -> 99",
            ],
        },
    ];

    let num_domains = domains.len();
    let strategy = (
        0..num_domains,
        prop::collection::vec(0usize..12usize, 1..=6),
    );

    let mut runner = deterministic_runner(200);
    let accepted = std::cell::Cell::new(0usize);
    runner
        .run(&strategy, |(dom_idx, arm_picks)| {
            let dom = &domains[dom_idx];
            let mut chosen_arms = Vec::new();
            for pick in arm_picks {
                let arm = dom.arm_pool[pick % dom.arm_pool.len()];
                if !chosen_arms.contains(&arm) {
                    chosen_arms.push(arm);
                }
            }
            let calls: Vec<String> = dom
                .inhabitants
                .iter()
                .map(|v| format!("f ({})", v))
                .collect();
            let src = format!(
                "{}f = (x :: {}) -> match x do\n{}\nend\n[{}]\n",
                dom.prelude,
                dom.ty,
                chosen_arms.join("\n"),
                calls.join(", ")
            );
            if typecheck_with_prelude(Source::source(&src)).is_ok() {
                accepted.set(accepted.get() + 1);
                let res = run_soundness_case(&src);
                prop_assert!(res.is_ok(), "{}", res.unwrap_err());
            }
            Ok(())
        })
        .expect("union-match proptest soundness fuzzer must never find a runtime crash");
    assert!(
        accepted.get() >= 12,
        "fuzzer should exercise a meaningful number of well-typed union matches (got {})",
        accepted.get()
    );
}

#[test]
fn proptest_occurrence_narrowing_and_mut_soundness() {
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum MutReassignMode {
        NoReassign,
        BeforeCondInDomain,
        InsideCondAfterPred,
        InsideBranchesCross,
        OutOfDomain,
    }

    let strategy = (
        any::<bool>(),
        prop_oneof![
            Just("Int | String"),
            Just("Int | Bool"),
            Just("String | Bool"),
            Just("Int | String | Bool"),
            Just("Int | ()"),
        ],
        prop_oneof![
            Just("is-int"),
            Just("is-string"),
            Just("is-bool"),
            Just("is-unit"),
        ],
        prop_oneof![
            Just("x + 1"),
            Just("str-len x"),
            Just("if x do 1 else 0 end"),
            Just("str-len (inspect x)"),
            Just("0"),
        ],
        prop_oneof![
            Just("x + 2"),
            Just("str-len x"),
            Just("if x do 3 else 4 end"),
            Just("str-len (inspect x)"),
            Just("0"),
        ],
        any::<bool>(),
        prop_oneof![
            1 => Just(MutReassignMode::NoReassign),
            3 => Just(MutReassignMode::BeforeCondInDomain),
            3 => Just(MutReassignMode::InsideCondAfterPred),
            3 => Just(MutReassignMode::InsideBranchesCross),
            1 => Just(MutReassignMode::OutOfDomain),
        ],
        0usize..4usize,
    );

    let mut runner = deterministic_runner(280);
    let accepted = std::cell::Cell::new(0usize);
    let accepted_mut_reassign = std::cell::Cell::new(0usize);
    runner
        .run(
            &strategy,
            |(is_mut, union_ty, pred, then_e, else_e, negated, mut_mode, val_pick)| {
                let cond = if negated {
                    format!("not ({} x)", pred)
                } else {
                    format!("{} x", pred)
                };
                let members: Vec<&str> = union_ty.split('|').map(str::trim).collect();
                let lit_for = |ty: &str| match ty {
                    "Int" => "41",
                    "String" => "\"kikko\"",
                    "Bool" => "true",
                    "()" => "()",
                    _ => "0",
                };
                let inhabitants: Vec<&str> = members.iter().map(|m| lit_for(m)).collect();
                let pred_target = match pred {
                    "is-int" => "Int",
                    "is-string" => "String",
                    "is-bool" => "Bool",
                    "is-unit" => "()",
                    _ => "",
                };
                let in_domain_val = inhabitants[val_pick % inhabitants.len()];
                // Pick an in-domain value whose runtime tag contradicts `pred` so
                // any accidental narrowing on a `mut` binding crashes immediately.
                let cross_val = members
                    .iter()
                    .find(|&&m| m != pred_target)
                    .map(|m| lit_for(m))
                    .unwrap_or(in_domain_val);
                let out_of_domain_val = if !members.contains(&"()") {
                    "()"
                } else if !members.contains(&"Bool") {
                    "true"
                } else {
                    "[1, 2]"
                };

                let body = if is_mut {
                    // Actively mutate `x` before the condition, inside the
                    // condition after the predicate check, and inside branches:
                    // occurrence narrowing MUST remain disabled on `mut` bindings.
                    match mut_mode {
                        MutReassignMode::NoReassign => format!(
                            "f = (init :: {}) -> do\n    mut x :: {} = init\n    if {} do {} else {} end\nend\n",
                            union_ty, union_ty, cond, then_e, else_e
                        ),
                        MutReassignMode::BeforeCondInDomain => format!(
                            "f = (init :: {}) -> do\n    mut x :: {} = init\n    x := {}\n    if {} do {} else {} end\nend\n",
                            union_ty, union_ty, in_domain_val, cond, then_e, else_e
                        ),
                        MutReassignMode::InsideCondAfterPred => format!(
                            "f = (init :: {}) -> do\n    mut x :: {} = init\n    if (do\n        ok = {}\n        x := {}\n        ok\n    end) do\n        {}\n    else\n        {}\n    end\nend\n",
                            union_ty, union_ty, cond, cross_val, then_e, else_e
                        ),
                        MutReassignMode::InsideBranchesCross => format!(
                            "f = (init :: {}) -> do\n    mut x :: {} = init\n    if {} do\n        x := {}\n        {}\n    else\n        x := {}\n        {}\n    end\nend\n",
                            union_ty, union_ty, cond, cross_val, then_e, in_domain_val, else_e
                        ),
                        MutReassignMode::OutOfDomain => format!(
                            "f = (init :: {}) -> do\n    mut x :: {} = init\n    x := {}\n    if {} do {} else {} end\nend\n",
                            union_ty, union_ty, out_of_domain_val, cond, then_e, else_e
                        ),
                    }
                } else {
                    format!(
                        "f = (x :: {}) -> if {} do {} else {} end\n",
                        union_ty, cond, then_e, else_e
                    )
                };
                let calls: Vec<String> =
                    inhabitants.iter().map(|v| format!("f ({})", v)).collect();
                let src = format!("{}[{}]\n", body, calls.join(", "));
                let tc = typecheck_with_prelude(Source::source(&src));
                if is_mut && mut_mode == MutReassignMode::OutOfDomain {
                    prop_assert!(
                        tc.is_err(),
                        "out-of-domain mut reassignment must be rejected statically:\n{}",
                        src
                    );
                }
                if tc.is_ok() {
                    accepted.set(accepted.get() + 1);
                    if is_mut && mut_mode != MutReassignMode::NoReassign {
                        accepted_mut_reassign.set(accepted_mut_reassign.get() + 1);
                    }
                    let res = run_soundness_case(&src);
                    prop_assert!(res.is_ok(), "{}", res.unwrap_err());
                }
                Ok(())
            },
        )
        .expect("occurrence narrowing proptest fuzzer must never find a runtime crash");
    assert!(
        accepted.get() >= 15,
        "occurrence fuzzer should accept meaningful well-typed cases (got {})",
        accepted.get()
    );
    assert!(
        accepted_mut_reassign.get() >= 10,
        "occurrence fuzzer should accept meaningful well-typed mut := reassignment cases (got {})",
        accepted_mut_reassign.get()
    );
}

#[test]
fn proptest_adt_variance_and_bidirectional_containers_soundness() {
    let strategy = (
        prop_oneof![
            Just(("Box", "type Box[a] = | Box a\n", "Box 41", "match dst do | Box v -> inspect v end")),
            Just((
                "Sink",
                "type Sink[a] = | Sink (a -> Int)\n",
                "Sink (n -> n + 1)",
                "match dst do | Sink g -> g \"boom\" end"
            )),
            Just((
                "SinkWide",
                "type Sink[a] = | Sink (a -> Int)\n",
                "Sink (x -> if is-int x do x + 1 else str-len x end)",
                "match dst do | Sink g -> g 41 end"
            )),
            Just((
                "Endo",
                "type Endo[a] = | Endo (a -> a)\n",
                "Endo (n -> n + 1)",
                "match dst do | Endo g -> g \"boom\" end"
            )),
        ],
        prop_oneof![
            Just(("Int", "Int | String")),
            Just(("Int | String", "Int")),
            Just(("Int", "Int")),
            Just(("Int | String", "Int | String")),
        ],
    );

    let mut runner = deterministic_runner(64);
    runner
        .run(&strategy, |((name, decl, ctor_expr, use_expr), (src_arg, dst_arg))| {
            let adt_name = if name == "SinkWide" { "Sink" } else { name };
            let src = format!(
                "{}src :: {}[{}] = {}\ndst :: {}[{}] = src\n{}\n",
                decl, adt_name, src_arg, ctor_expr, adt_name, dst_arg, use_expr
            );
            if typecheck_with_prelude(Source::source(&src)).is_ok() {
                let res = run_soundness_case(&src);
                prop_assert!(res.is_ok(), "{}", res.unwrap_err());
            }
            Ok(())
        })
        .expect("ADT variance proptest fuzzer must reject all unsound coercions");
}

#[test]
fn proptest_effect_handle_discharge_soundness() {
    let strategy = (
        prop_oneof![
            Just("()"),
            Just("42"),
            Just("\"msg\""),
        ],
        prop_oneof![
            Just("_"),
            Just("v"),
            Just("()"),
            Just("0"),
            Just("42"),
        ],
        any::<bool>(),
    );

    let mut runner = deterministic_runner(64);
    runner
        .run(&strategy, |(payload, arm_pat, is_condition)| {
            let src = if is_condition {
                format!(
                    "handle do\n    raise ({})\nend with do\n    | raise {} -> 1\nend\n",
                    payload, arm_pat
                )
            } else {
                format!(
                    "effect Ping\nhandle do\n    Ping ({})\nend with k do\n    | Ping {} -> k.resume 1\nend\n",
                    payload, arm_pat
                )
            };
            if let Ok(inferred) = typecheck_with_prelude(Source::source(&src)) {
                // If static checking claims ZERO residual effects, running the
                // bytecode directly (with no outer host handler) MUST NOT fail
                // with an unhandled effect.
                if inferred.effects.is_empty() {
                    let closure = compile_with_prelude(Source::source(&src))
                        .expect("well-typed handle program must compile");
                    let eval = run(closure);
                    prop_assert!(
                        eval.is_ok(),
                        "type checker claimed empty residual effects, yet runtime failed: {:?}\n{}",
                        eval.err(),
                        src
                    );
                }
            }
            Ok(())
        })
        .expect("effect-discharge soundness fuzzer must never miss an unhandled runtime effect");
}

#[test]
fn proptest_string_interpolation_escape_and_shell_quote_safety() {
    use kikkoscript::{escape_kk_string, format_kk_string_literal, Data, Host};

    // Biased adversarial alphabet combining arbitrary Unicode with KikkoScript
    // interpolation, escape, quote, control, and POSIX shell metacharacters.
    let hostile_token = prop_oneof![
        Just("${raise :pwned 1}".to_string()),
        Just("${= 1 + 2 =}".to_string()),
        Just("\\${raise :pwned 2}".to_string()),
        Just("\\\\${raise :pwned 3}".to_string()),
        Just("${".to_string()),
        Just("}".to_string()),
        Just("\"".to_string()),
        Just("'".to_string()),
        Just("\\".to_string()),
        Just("$".to_string()),
        Just("#".to_string()),
        Just("\n".to_string()),
        Just("\r".to_string()),
        Just("\t".to_string()),
        Just("\0".to_string()),
        Just("\x1b[31m".to_string()),
        Just("; echo injected".to_string()),
        Just("$(whoami)".to_string()),
        Just("`id`".to_string()),
        Just("日本語🚀".to_string()),
        ".{0,12}",
    ];
    let payload_strategy = proptest::collection::vec(hostile_token, 0..10)
        .prop_map(|parts| parts.concat());

    let mut runner = deterministic_runner(128);

    // 0. Backtick command syntax is rejected at lex time.
    let backtick_err = typecheck_with_prelude(Source::source("`echo hi`"))
        .expect_err("backtick command syntax must be rejected");
    assert!(
        backtick_err
            .to_string()
            .contains("not recognized in this context"),
        "expected lex rejection for backtick syntax, got:\n{}",
        backtick_err
    );

    // 1. Property: `format_kk_string_literal(&s)` ALWAYS compiles purely (zero
    //    effects, zero code execution) and evaluates to the exact original `s`.
    runner
        .run(&payload_strategy, |payload| {
            let lit = format_kk_string_literal(&payload);
            let inferred = typecheck_with_prelude(Source::source(&lit));
            prop_assert!(
                inferred.is_ok(),
                "escaped literal failed to typecheck for payload {:?}: {:?}\nsource: {}",
                payload,
                inferred.err(),
                lit
            );
            prop_assert!(
                inferred.unwrap().effects.is_empty(),
                "escaped literal must be strictly pure (no interpolated effects) for {:?}",
                payload
            );
            let mut host = Host::sandbox(50_000);
            let val = host.eval_str(&lit);
            prop_assert_eq!(
                val.ok(),
                Some(Data::string(payload.clone())),
                "round-trip mismatch for payload {:?}",
                payload
            );

            // 2. Single-pass interpolation invariance: splicing a hostile
            //    string variable into `"..."`, `"""..."""`, and `""""...""""` must
            //    NEVER re-interpolate `${...}` inside the runtime value.
            let splice_src = format!(
                "v = {}\n(\n    \"A${{v}}B\",\n    \"\"\"\n      A${{v}}B\n      \"\"\",\n    \"\"\"\"\n      A${{v}}B\n      \"\"\"\"\n)\n",
                lit
            );
            let expected = format!("A{}B", payload);
            let spliced = host.eval_str(&splice_src);
            prop_assert!(
                spliced.is_ok(),
                "splice eval failed for {:?}: {:?}\nsrc:\n{}",
                payload,
                spliced.err(),
                splice_src
            );
            prop_assert_eq!(
                spliced.unwrap(),
                Data::tuple(vec![
                    Data::string(expected.clone()),
                    Data::string(expected.clone()),
                    Data::string(expected),
                ]),
                "interpolation double-evaluated payload {:?}",
                payload
            );

            // 3. Shell-free `std.os.cmd` / `std.os.cmd-in` argv-isolation invariant:
            //    every spliced string occupies a single exact `argv` slot in
            //    `Exec-Proc` with zero shell parsing or word splitting.
            let proc_src = format!(
                "use std.os.{{ cmd, cmd-in }}\nv = {}\n_ = cmd [\"echo\", v]\ncmd-in \"/tmp\" [\"echo\", v]\n",
                lit
            );
            let mut captured_reqs: Vec<(Option<kikkoscript::kernel::ProcCwd>, Vec<String>)> =
                Vec::new();
            {
                let mut sh_host = Host::sandbox(200_000).on_effect::<
                    kikkoscript::kernel::ExecProc,
                    Result<kikkoscript::kernel::ProcOutput, kikkoscript::kernel::ProcError>,
                    _,
                >(|req| {
                    captured_reqs.push((req.cwd, req.argv));
                    Ok(Ok(kikkoscript::kernel::ProcOutput {
                        stdout: kikkoscript::Bytes(Vec::new()),
                        stderr: kikkoscript::Bytes(Vec::new()),
                        exit_code: 0,
                        signal: None,
                    }))
                });
                prop_assert!(
                    sh_host.eval_str(&proc_src).is_ok(),
                    "std.os.cmd / cmd-in Exec-Proc eval failed for {:?}",
                    payload
                );
            }
            prop_assert_eq!(
                captured_reqs,
                vec![
                    (None, vec!["echo".to_string(), payload.clone()]),
                    (
                        Some(kikkoscript::kernel::ProcCwd::Path("/tmp".to_string())),
                        vec!["echo".to_string(), payload.clone()],
                    ),
                ]
            );

            // 4. Nested interpolation with comments and inner strings containing
            //    escaped hostile text must never prematurely close `${...}`.
            let nested_src = format!("\"X${{ ; }}\n  \"{}\"\n}}Y\"", escape_kk_string(&payload));
            let nested_val = host.eval_str(&nested_src);
            prop_assert_eq!(
                nested_val.ok(),
                Some(Data::string(format!("X{}Y", payload))),
                "nested comment/string interpolation broke for {:?}",
                payload
            );

            // 5. Raku single-quoted `'...'` round-trip & interpolation nesting:
            //    escaping ONLY `\` -> `\\` and `'` -> `\'` must preserve every
            //    payload verbatim with zero interpolation, both standalone and
            //    embedded inside `"X${ '...' }Y"` and `"X${= '...' =}Y"`.
            let sq_body = payload.replace('\\', "\\\\").replace('\'', "\\'");
            let sq_src = format!("'{}'", sq_body);
            let sq_ty = typecheck_with_prelude(Source::source(&sq_src));
            prop_assert!(
                sq_ty.as_ref().is_ok_and(|t| t.effects.is_empty()),
                "single-quoted literal must typecheck purely for {:?}: {:?}",
                payload,
                sq_ty
            );
            let sq_val = host.eval_str(&sq_src);
            prop_assert_eq!(
                sq_val.ok(),
                Some(Data::string(payload.clone())),
                "single-quoted round-trip mismatch for {:?}",
                payload
            );
            let sq_interp = format!(
                "(\"X${{ '{}' }}Y\", \"X${{= '{}' =}}Y\")",
                sq_body, sq_body
            );
            let sq_interp_val = host.eval_str(&sq_interp);
            prop_assert_eq!(
                sq_interp_val.ok(),
                Some(Data::tuple(vec![
                    Data::string(format!("X{}Y", payload)),
                    Data::string(format!("X{}Y", payload)),
                ])),
                "single-quoted literal inside interpolation broke for {:?}",
                payload
            );
            Ok(())
        })
        .expect("string interpolation safety QuickCheck smoke test must pass 100%");
}

#[test]
fn proptest_castagna_arbitrary_arity_multi_dispatch() {
    use kikkoscript::{compile_with_prelude_checked, run, Data};

    #[derive(Debug, Clone, Copy)]
    enum ColKind {
        Str,
        Int,
        Bool,
    }

    impl ColKind {
        fn base_ty(self) -> &'static str {
            match self {
                ColKind::Str => "String",
                ColKind::Int => "Int",
                ColKind::Bool => "Bool",
            }
        }

        fn sample_val(self, idx: usize) -> (&'static str, &'static str) {
            // Returns (type/pattern syntax, expression syntax)
            match self {
                ColKind::Str => {
                    const VALS: [&str; 6] = ["\"a\"", "\"b\"", "\"c\"", "\"d\"", "\"e\"", "\"f\""];
                    let v = VALS[idx % VALS.len()];
                    (v, v)
                }
                ColKind::Int => {
                    const TY_VALS: [&str; 6] = ["0", "1", "-1", "2", "-7", "42"];
                    const EXPR_VALS: [&str; 6] = ["0", "1", "(-1)", "2", "(-7)", "42"];
                    (TY_VALS[idx % TY_VALS.len()], EXPR_VALS[idx % EXPR_VALS.len()])
                }
                ColKind::Bool => {
                    if idx % 2 == 0 {
                        ("true", "true")
                    } else {
                        ("false", "false")
                    }
                }
            }
        }

        fn complement_witness(self) -> &'static str {
            match self {
                ColKind::Str => "\"zz\"",
                ColKind::Int => "999",
                ColKind::Bool => "false",
            }
        }
    }

    #[derive(Debug, Clone)]
    struct MultiSpec {
        arity: usize,
        col_kinds: Vec<ColKind>,
        pivot_col: usize,
        num_specific: usize,
        cartesian_split: bool,
        mutate_arm: usize,
        delete_arm_mutation: bool,
    }

    let col_kind_strat = prop_oneof![Just(ColKind::Str), Just(ColKind::Int), Just(ColKind::Bool)];
    let spec_strat = (
        1usize..=4usize,
        proptest::collection::vec(col_kind_strat, 4),
        0usize..4usize,
        1usize..=5usize,
        any::<bool>(),
        0usize..7usize,
        any::<bool>(),
    )
        .prop_map(
            |(arity, mut kinds, pivot_raw, num_specific, cartesian_split, mutate_arm, delete_arm_mutation)| {
                kinds.truncate(arity);
                let pivot_col = pivot_raw % arity;
                // Keep pivot column infinite-domain (`String` or `Int`) so cofinite
                // `& not ...` complements are always inhabited regardless of arm count.
                if matches!(kinds[pivot_col], ColKind::Bool) {
                    kinds[pivot_col] = if pivot_raw % 2 == 0 {
                        ColKind::Str
                    } else {
                        ColKind::Int
                    };
                }
                MultiSpec {
                    arity,
                    col_kinds: kinds,
                    pivot_col,
                    num_specific,
                    cartesian_split: cartesian_split && arity >= 2,
                    mutate_arm,
                    delete_arm_mutation,
                }
            },
        );

    let fmt_tuple = |parts: &[String]| -> String {
        if parts.len() == 1 {
            parts[0].clone()
        } else {
            format!("({})", parts.join(", "))
        }
    };

    let mut runner = deterministic_runner(64);

    runner
        .run(&spec_strat, |spec| {
            // Each arm: (type_dom, match_pat, witness_expr, out_lit)
            let mut arms: Vec<(String, String, String, String)> = Vec::new();
            let mut excluded_pivots: Vec<&'static str> = Vec::new();

            if spec.cartesian_split {
                // Multi-column Cartesian split across arity `k >= 2`:
                // Arm 0: pivot = v0, secondary = s0 -> "arm-0"
                // Arm 1: pivot = v0, secondary = Base_sec & not s0 -> "arm-1"
                // Arm 2..m: pivot = v_i, other cols wildcard -> "arm-i"
                // Final arm: pivot = Base_p & not v0 & not v_i..., other cols base -> "arm-last"
                let sec_col = (spec.pivot_col + 1) % spec.arity;
                let (p0_ty, p0_ex) = spec.col_kinds[spec.pivot_col].sample_val(0);
                excluded_pivots.push(p0_ty);

                let sec_kind = spec.col_kinds[sec_col];
                let (s0_ty, s0_ex) = sec_kind.sample_val(0);
                let (s_comp_ty, s_comp_ex) = match sec_kind {
                    ColKind::Bool => ("false".to_string(), "false"),
                    _ => (
                        format!("{} & not {}", sec_kind.base_ty(), s0_ty),
                        sec_kind.complement_witness(),
                    ),
                };

                // Arm 0: exact (p0, s0, ...)
                let mut t0 = Vec::new();
                let mut pat0 = Vec::new();
                let mut w0 = Vec::new();
                for c in 0..spec.arity {
                    if c == spec.pivot_col {
                        t0.push(p0_ty.to_string());
                        pat0.push(p0_ty.to_string());
                        w0.push(p0_ex.to_string());
                    } else if c == sec_col {
                        t0.push(s0_ty.to_string());
                        pat0.push(s0_ty.to_string());
                        w0.push(s0_ex.to_string());
                    } else {
                        t0.push(spec.col_kinds[c].base_ty().to_string());
                        pat0.push("_".to_string());
                        w0.push(spec.col_kinds[c].sample_val(0).1.to_string());
                    }
                }
                arms.push((
                    fmt_tuple(&t0),
                    fmt_tuple(&pat0),
                    fmt_tuple(&w0),
                    "\"arm-0\"".to_string(),
                ));

                // Arm 1: (p0, not s0, ...) matched by (p0, _, ...)
                let mut t1 = Vec::new();
                let mut pat1 = Vec::new();
                let mut w1 = Vec::new();
                for c in 0..spec.arity {
                    if c == spec.pivot_col {
                        t1.push(p0_ty.to_string());
                        pat1.push(p0_ty.to_string());
                        w1.push(p0_ex.to_string());
                    } else if c == sec_col {
                        t1.push(s_comp_ty.clone());
                        pat1.push("_".to_string());
                        w1.push(s_comp_ex.to_string());
                    } else {
                        t1.push(spec.col_kinds[c].base_ty().to_string());
                        pat1.push("_".to_string());
                        w1.push(spec.col_kinds[c].sample_val(1).1.to_string());
                    }
                }
                arms.push((
                    fmt_tuple(&t1),
                    fmt_tuple(&pat1),
                    fmt_tuple(&w1),
                    "\"arm-1\"".to_string(),
                ));

                // Additional distinct pivot arms up to `num_specific`
                for k in 1..spec.num_specific.min(4) {
                    let (pk_ty, pk_ex) = spec.col_kinds[spec.pivot_col].sample_val(k);
                    excluded_pivots.push(pk_ty);
                    let mut tk = Vec::new();
                    let mut patk = Vec::new();
                    let mut wk = Vec::new();
                    for c in 0..spec.arity {
                        if c == spec.pivot_col {
                            tk.push(pk_ty.to_string());
                            patk.push(pk_ty.to_string());
                            wk.push(pk_ex.to_string());
                        } else {
                            tk.push(spec.col_kinds[c].base_ty().to_string());
                            patk.push("_".to_string());
                            wk.push(spec.col_kinds[c].sample_val(k).1.to_string());
                        }
                    }
                    let arm_no = arms.len();
                    arms.push((
                        fmt_tuple(&tk),
                        fmt_tuple(&patk),
                        fmt_tuple(&wk),
                        format!("\"arm-{}\"", arm_no),
                    ));
                }
            } else {
                // Distinct pivot singletons across 1..=4 arguments.
                for k in 0..spec.num_specific {
                    let (pk_ty, pk_ex) = spec.col_kinds[spec.pivot_col].sample_val(k);
                    excluded_pivots.push(pk_ty);
                    let mut tk = Vec::new();
                    let mut patk = Vec::new();
                    let mut wk = Vec::new();
                    for c in 0..spec.arity {
                        if c == spec.pivot_col {
                            tk.push(pk_ty.to_string());
                            patk.push(pk_ty.to_string());
                            wk.push(pk_ex.to_string());
                        } else {
                            tk.push(spec.col_kinds[c].base_ty().to_string());
                            patk.push("_".to_string());
                            wk.push(spec.col_kinds[c].sample_val(k).1.to_string());
                        }
                    }
                    arms.push((
                        fmt_tuple(&tk),
                        fmt_tuple(&patk),
                        fmt_tuple(&wk),
                        format!("\"arm-{}\"", k),
                    ));
                }
            }

            // Catch-all complement arm: excludes every pivot literal used above.
            let mut pivot_neg = spec.col_kinds[spec.pivot_col].base_ty().to_string();
            for ex in &excluded_pivots {
                pivot_neg.push_str(&format!(" & not {}", ex));
            }
            let mut t_last = Vec::new();
            let mut w_last = Vec::new();
            for c in 0..spec.arity {
                if c == spec.pivot_col {
                    t_last.push(pivot_neg.clone());
                    w_last.push(spec.col_kinds[c].complement_witness().to_string());
                } else {
                    t_last.push(spec.col_kinds[c].base_ty().to_string());
                    w_last.push(spec.col_kinds[c].sample_val(0).1.to_string());
                }
            }
            let last_idx = arms.len();
            arms.push((
                fmt_tuple(&t_last),
                "_".to_string(),
                fmt_tuple(&w_last),
                format!("\"arm-{}\"", last_idx),
            ));

            let n = arms.len();
            let sig_arms: Vec<String> = arms
                .iter()
                .map(|(dom, _, _, out)| format!("({} -> {})", dom, out))
                .collect();
            let sig = format!("([&] {})", sig_arms.join(" "));

            // Property 1: Valid multi-dispatch definition compiles, passes CFG
            // verifier, checks every witness against its exact singleton output
            // type, and evaluates at runtime to those exact outputs.
            let mut valid_src = format!("multi-fn :: {} = x -> match x do\n", sig);
            for (_, pat, _, out) in &arms {
                valid_src.push_str(&format!("    | {} -> {}\n", pat, out));
            }
            valid_src.push_str("end\n");
            let mut call_names = Vec::new();
            for (idx, (_, _, wit, out)) in arms.iter().enumerate() {
                valid_src.push_str(&format!("r{} :: {} = multi-fn {}\n", idx, out, wit));
                call_names.push(format!("r{}", idx));
            }
            valid_src.push_str(&format!("res :: List[String] = [{}]\nres\n", call_names.join(", ")));

            let compiled = compile_with_prelude_checked(Source::source(&valid_src));
            prop_assert!(
                compiled.is_ok(),
                "valid {}-arg {}-arm multi-dispatch failed to typecheck:\n{:?}\nsrc:\n{}",
                spec.arity,
                n,
                compiled.err(),
                valid_src
            );
            let (closure, _) = compiled.unwrap();
            prop_assert!(closure.lambda.verify_detailed().is_ok());
            let expected_list: Vec<Data> = (0..n)
                .map(|i| Data::string(format!("arm-{}", i)))
                .collect();
            prop_assert_eq!(run(closure).unwrap(), Data::list(expected_list));

            // Property 2: Adversarial mutation of any arm MUST be rejected and
            // pinpoint that exact intersection arm (`Intersection arm (bad+1) of n`).
            let bad_idx = spec.mutate_arm % n;
            let mut mutated_src = format!("multi-fn :: {} = x -> match x do\n", sig);
            for (idx, (_, pat, _, out)) in arms.iter().enumerate() {
                if idx == bad_idx {
                    if spec.delete_arm_mutation && bad_idx + 1 < n {
                        // Drop this arm so its domain falls through to a later arm/catch-all
                        // returning a different output.
                        continue;
                    } else {
                        mutated_src.push_str(&format!("    | {} -> \"WRONG\"\n", pat));
                    }
                } else {
                    mutated_src.push_str(&format!("    | {} -> {}\n", pat, out));
                }
            }
            mutated_src.push_str("end\n");

            let mut_err = typecheck_with_prelude(Source::source(&mutated_src));
            prop_assert!(
                mut_err.is_err(),
                "mutated arm {} of {} must be rejected\nsrc:\n{}",
                bad_idx + 1,
                n,
                mutated_src
            );
            let err_text = mut_err.unwrap_err().to_string();
            let expected_arm_tag = format!("Intersection arm {} of {}", bad_idx + 1, n);
            prop_assert!(
                err_text.contains(&expected_arm_tag),
                "expected diagnostic naming `{}` for mutated arm, got:\n{}\nsrc:\n{}",
                expected_arm_tag,
                err_text,
                mutated_src
            );

            // Property 3: Out-of-domain call (`()`) MUST be rejected statically.
            let mut bad_call_src = format!("multi-fn :: {} = x -> match x do\n", sig);
            for (_, pat, _, out) in &arms {
                bad_call_src.push_str(&format!("    | {} -> {}\n", pat, out));
            }
            bad_call_src.push_str("end\nmulti-fn ()\n");
            let dom_err = typecheck_with_prelude(Source::source(&bad_call_src));
            prop_assert!(
                dom_err.is_err(),
                "out-of-domain call `multi-fn ()` must be rejected"
            );
            prop_assert!(
                dom_err
                    .unwrap_err()
                    .to_string()
                    .contains("outside intersection function domain"),
                "out-of-domain call must report domain mismatch"
            );

            Ok(())
        })
        .expect("arbitrary-arity Castagna multi-dispatch QuickCheck suite must pass 100%");
}

#[test]
fn proptest_mut_destructuring_concurrency_and_effects_soundness() {
    // QuickCheck property fuzzer generating random combinations of:
    // - scalar `mut` updates, tuple swaps `(a, b) := (b, a)`, and record-rest `mut` updates,
    // - 2..=4 concurrent `std.concurrency` tasks (`fork`/`yield`/`await`) sharing an outer `mut`
    //   accumulator while maintaining isolated task-local `mut` state and `defer` cleanups,
    // - optional `on-restart` / `on-raise` recovery mutating state in place,
    // verifying exact equivalence against an independent Rust reference oracle.
    let strategy = (
        -50i64..50i64,
        -50i64..50i64,
        prop::collection::vec((-20i64..20i64, 0usize..=2usize, any::<bool>()), 2..=4),
        any::<bool>(),
    );

    let mut runner = deterministic_runner(48);
    runner
        .run(&strategy, |(init_a, init_b, tasks, trigger_restart)| {
            let mut src = String::from(
                "use std.concurrency.{ scope, fork, await, yield }\n",
            );
            src.push_str(&format!("mut (a, b) = ({}, {})\n", init_a, init_b));
            src.push_str("mut total = 0\n");
            src.push_str("mut defers = 0\n");

            // Reference oracle for deterministic totals (addition + defer count are
            // commutative across cooperative task interleaving; swap parity is exact).
            let mut expected_total = 0i64;
            let mut expected_defers = 0i64;
            let mut total_swaps = 0usize;
            let mut expected_task_locals = Vec::with_capacity(tasks.len());

            src.push_str("locals = scope (s -> do\n");
            for (idx, &(delta, yields, do_swap)) in tasks.iter().enumerate() {
                src.push_str(&format!("    t{} = fork s (-> do\n", idx));
                src.push_str("        defer (defers := defers + 1)\n");
                src.push_str(&format!("        mut mine = {}\n", idx as i64));
                src.push_str(&format!("        total := total + ({})\n", delta));
                src.push_str(&format!("        mine := mine + ({})\n", delta));
                expected_total += delta;
                let mut mine = (idx as i64) + delta;
                if do_swap {
                    src.push_str("        (a, b) := (b, a)\n");
                    total_swaps += 1;
                }
                for y in 0..yields {
                    src.push_str("        yield s\n");
                    let bump = (y as i64) + 1;
                    src.push_str(&format!("        mine := mine + {}\n", bump));
                    src.push_str(&format!("        total := total + {}\n", bump));
                    mine += bump;
                    expected_total += bump;
                }
                src.push_str("        mine\n");
                src.push_str("    end)\n");
                expected_defers += 1;
                expected_task_locals.push(mine);
            }
            let awaits: Vec<String> = (0..tasks.len())
                .map(|i| format!("await s t{}", i))
                .collect();
            src.push_str(&format!("    [{}]\n", awaits.join(", ")));
            src.push_str("end)\n");

            if trigger_restart {
                src.push_str(
                    r#"
recovered = do
    on-raise err do
        | :needs-patch n -> do
            total := total + 100
            err.try-restart :use-value (if is-int n do n + 1 else 0 end) 0
        end
    end
    step = v -> do
        on-restart do
            | :use-value fixed -> if is-int fixed do fixed else -1 end
        end
        raise :needs-patch v
    end
    step 7
end
"#,
                );
                expected_total += 100;
            } else {
                src.push_str("recovered = 8\n");
            }

            src.push_str("(a, b, total, defers, recovered, locals)\n");

            let (exp_a, exp_b) = if total_swaps % 2 == 1 {
                (init_b, init_a)
            } else {
                (init_a, init_b)
            };

            let mut host = Host::sandbox(300_000);
            let got = host.eval_str(&src).map_err(|e| {
                proptest::test_runner::TestCaseError::fail(format!(
                    "mut concurrency QuickCheck program failed: {}\nsrc:\n{}",
                    e, src
                ))
            })?;
            let expected = Data::tuple(vec![
                Data::Integer(exp_a),
                Data::Integer(exp_b),
                Data::Integer(expected_total),
                Data::Integer(expected_defers),
                Data::Integer(8),
                Data::list(expected_task_locals.into_iter().map(Data::Integer).collect()),
            ]);
            prop_assert_eq!(got, expected);
            Ok(())
        })
        .expect("mut destructuring + concurrency + effects QuickCheck fuzzer must pass");
}

#[test]
fn proptest_pattern_aliases_field_sections_and_impl_for_soundness() {
    let item_strat = (
        any::<bool>(),
        -50i64..=50i64,
        -50i64..=50i64,
        0usize..=2usize,
    );
    let strat = (
        proptest::collection::vec(item_strat, 1..=6),
        -20i64..=20i64,
        -20i64..=20i64,
        any::<bool>(),
    );

    let mut runner = deterministic_runner(64);

    runner
        .run(&strat, |(items, lo0, hi0, use_constrained_list)| {
            let mut rec_lits = Vec::with_capacity(items.len());
            let mut expected_active_scores = Vec::new();
            let mut expected_weighted_sum = 0i64;
            for (idx, &(active, score, bonus, tag_kind)) in items.iter().enumerate() {
                let tag = match tag_kind {
                    0 => "'alpha'",
                    1 => "'beta'",
                    _ => "'gamma'",
                };
                rec_lits.push(format!(
                    "Item {{ active = {}, tag = {}, meta = Meta {{ score = {}, pair = ({}, {}) }}, idx = {} }}",
                    if active { "true" } else { "false" },
                    tag,
                    score,
                    score,
                    bonus,
                    idx
                ));
                if active {
                    expected_active_scores.push(score);
                    expected_weighted_sum += score + bonus + score;
                }
            }

            let list_expr = format!("[{}]", rec_lits.join(", "));
            let trait_check = if use_constrained_list {
                "tag-of [lo0, hi0]"
            } else {
                "tag-of (Box lo0)"
            };
            let expected_trait_str = if use_constrained_list {
                format!("[I:{},I:{}]", lo0, hi0)
            } else {
                format!("Box(I:{})", lo0)
            };

            let src = format!(
                r#"
record Meta = {{ score :: Int, pair :: (Int, Int) }}
record Item = {{ active :: Bool, tag :: String, meta :: Meta, idx :: Int }}

macro read-score = [rec] -> quote do $rec.meta.score end
macro pick-scores = [xs] -> quote do map .meta.score $xs end

trait Tag[a] = do tag-of :: a -> String end
type Box[a] = | Box a

impl Tag for Int do
    tag-of = n -> "I:" ~ to-string n
end

impl Tag for Box[a] where Tag[a] do
    tag-of = b -> match b do
        | Box inner -> "Box(" ~ tag-of inner ~ ")"
    end
end

impl Tag for List[a] where Tag[a] do
    tag-of = xs -> "[" ~ str-join "," (map tag-of xs) ~ "]"
end

items = {list_expr}

; Prefix `.field` and chained `.a.b` sections
active-items = items |> filter .active
scores-via-sec = active-items |> map .meta.score
scores-via-lam = active-items |> map (r -> r.meta.score)
scores-via-mac = pick-scores active-items

; Postfix whole-pattern `as` aliases across record, nested tuple, list, lambda, match, and mut
describe = Item {{ meta = Meta {{ score, pair = (s0, b0) as p }} as m, idx, .. }} as whole ->
    score + b0 + whole.meta.score + (if m.score == s0 and p == (s0, b0) and idx >= 0 do 0 else 9999 end)

weighted = active-items |> map describe |> sum

first-score = match items do
    | [Item {{ meta = Meta {{ score, .. }}, .. }} as head, .._] as all -> do
        m-score = read-score head
        if count all == count items and m-score == score do score else -9999 end
    end
    | [] -> 0
end

lo0 = {lo0}
hi0 = {hi0}
mut (lo, hi) as span-pair = (lo0, hi0)
(lo, hi) := (hi, lo)
swapped-ok = lo == hi0 and hi == lo0 and span-pair == (lo0, hi0)

trait-out = {trait_check}

(scores-via-sec == scores-via-lam and scores-via-sec == scores-via-mac, scores-via-sec, weighted, first-score, swapped-ok, trait-out)
"#,
                list_expr = list_expr,
                lo0 = lo0,
                hi0 = hi0,
                trait_check = trait_check,
            );

            // 1. Static type-check + bytecode verification + runtime evaluation
            typecheck_with_prelude(Source::source(&src)).map_err(|e| {
                proptest::test_runner::TestCaseError::fail(format!(
                    "typecheck failed: {}\nsrc:\n{}",
                    e, src
                ))
            })?;
            let got = run_soundness_case(&src).map_err(|e| {
                proptest::test_runner::TestCaseError::fail(e)
            })?;

            let expected = Data::tuple(vec![
                Data::Boolean(true),
                Data::list(expected_active_scores.into_iter().map(Data::Integer).collect()),
                Data::Integer(expected_weighted_sum),
                Data::Integer(items[0].1),
                Data::Boolean(true),
                Data::string(expected_trait_str),
            ]);
            prop_assert_eq!(got.clone(), expected);

            // 2. Formatter idempotency & semantic preservation
            let fmt1 = format_source(&src).map_err(|e| {
                proptest::test_runner::TestCaseError::fail(format!(
                    "format_source failed: {}\nsrc:\n{}",
                    e, src
                ))
            })?;
            let fmt2 = format_source(&fmt1).map_err(|e| {
                proptest::test_runner::TestCaseError::fail(format!(
                    "second format_source failed: {}\nfmt1:\n{}",
                    e, fmt1
                ))
            })?;
            prop_assert_eq!(fmt1.as_str(), fmt2.as_str());
            let got_fmt = run_soundness_case(&fmt1).map_err(|e| {
                proptest::test_runner::TestCaseError::fail(format!(
                    "formatted program diverged: {}",
                    e
                ))
            })?;
            prop_assert_eq!(got_fmt, got);
            Ok(())
        })
        .expect("@ aliases, .field sections, and impl-for QuickCheck fuzzer must pass");
}

#[test]
fn proptest_nested_handle_k_resume_decline_and_escape_soundness() {
    #[derive(Clone, Copy, Debug)]
    struct FuzzInnerEff(i64);
    impl kikkoscript::Inject for FuzzInnerEff {
        fn serialize(val: Self) -> Data {
            Data::Integer(val.0)
        }
        fn deserialize(data: Data) -> Option<Self> {
            match data {
                Data::Integer(n) => Some(FuzzInnerEff(n)),
                _ => None,
            }
        }
        fn ty() -> kikkoscript::Ty {
            kikkoscript::Ty::Int
        }
    }
    impl kikkoscript::EffectType for FuzzInnerEff {
        const NAME: &'static str = "Inner";
    }

    #[derive(Clone, Copy, Debug)]
    enum BodyKind {
        InnerOnly,
        InnerThenOuter,
        TwoInners,
        InnerOuterInner,
        OuterOnly,
    }

    #[derive(Clone, Copy, Debug)]
    enum InnerArmMode {
        DirectResume,
        HandleOuterInResume,
        Decline,
        Abort,
        MutStashResumeInferred,
        MutStashResumePureAnnot,
        MutStashDeclineInferred,
        MutStashDeclinePureAnnot,
        TrampResume,
        TrampHandleOuterResume,
        TrampDecline,
    }

    #[derive(Clone, Copy, Debug)]
    enum OuterWrapMode {
        None,
        HandleOuterResume,
        HandleInnerResume,
        HandleBothResume,
        HandleOuterDecline,
        NestedOuterHandlesInnerDeclines,
    }

    #[derive(Clone, Copy, Debug)]
    enum EntryAnnotMode {
        EffectInferred,
        PureCanEmpty,
        InnerOnlyCan,
    }

    let strategy = (
        prop_oneof![
            Just(BodyKind::InnerOnly),
            Just(BodyKind::InnerThenOuter),
            Just(BodyKind::TwoInners),
            Just(BodyKind::InnerOuterInner),
            Just(BodyKind::OuterOnly),
        ],
        prop_oneof![
            Just(InnerArmMode::DirectResume),
            Just(InnerArmMode::HandleOuterInResume),
            Just(InnerArmMode::Decline),
            Just(InnerArmMode::Abort),
            Just(InnerArmMode::MutStashResumeInferred),
            Just(InnerArmMode::MutStashResumePureAnnot),
            Just(InnerArmMode::MutStashDeclineInferred),
            Just(InnerArmMode::MutStashDeclinePureAnnot),
            Just(InnerArmMode::TrampResume),
            Just(InnerArmMode::TrampHandleOuterResume),
            Just(InnerArmMode::TrampDecline),
        ],
        prop_oneof![
            Just(OuterWrapMode::None),
            Just(OuterWrapMode::HandleOuterResume),
            Just(OuterWrapMode::HandleInnerResume),
            Just(OuterWrapMode::HandleBothResume),
            Just(OuterWrapMode::HandleOuterDecline),
            Just(OuterWrapMode::NestedOuterHandlesInnerDeclines),
        ],
        prop_oneof![
            Just(EntryAnnotMode::EffectInferred),
            Just(EntryAnnotMode::PureCanEmpty),
            Just(EntryAnnotMode::InnerOnlyCan),
        ],
        any::<bool>(),
    );

    let mut runner = deterministic_runner(260);
    let accepted_pure = std::cell::Cell::new(0usize);
    let accepted_no_outer_with_inner = std::cell::Cell::new(0usize);
    let rejected_or_retains_outer = std::cell::Cell::new(0usize);

    runner
        .run(
            &strategy,
            |(body_kind, inner_mode, outer_mode, annot_mode, call_outside_outer)| {
                let is_tramp = matches!(
                    inner_mode,
                    InnerArmMode::TrampResume
                        | InnerArmMode::TrampHandleOuterResume
                        | InnerArmMode::TrampDecline
                );
                let is_stash = matches!(
                    inner_mode,
                    InnerArmMode::MutStashResumeInferred
                        | InnerArmMode::MutStashResumePureAnnot
                        | InnerArmMode::MutStashDeclineInferred
                        | InnerArmMode::MutStashDeclinePureAnnot
                );

                let raw_body = match body_kind {
                    BodyKind::InnerOnly => "Inner 1",
                    BodyKind::InnerThenOuter => "x = Inner 1\n    Outer 2 + x",
                    BodyKind::TwoInners => "a = Inner 1\n    b = Inner 2\n    a + b",
                    BodyKind::InnerOuterInner => {
                        "a = Inner 1\n    b = Outer 2\n    c = Inner 3\n    a + b + c"
                    }
                    BodyKind::OuterOnly => "Outer 10",
                };
                let body_expr = if is_tramp {
                    format!("Done (do\n    {}\nend)", raw_body)
                } else {
                    raw_body.to_string()
                };

                let inner_arm = match inner_mode {
                    InnerArmMode::DirectResume => "| Inner n -> k.resume (n + 1)",
                    InnerArmMode::HandleOuterInResume => {
                        "| Inner n -> handle (k.resume (n + 1)) with k2 do\n        | Outer m -> k2.resume (m + 10)\n    end"
                    }
                    InnerArmMode::Decline => "| Inner _ -> k.decline ()",
                    InnerArmMode::Abort => "| Inner n -> n + 100",
                    InnerArmMode::MutStashResumeInferred | InnerArmMode::MutStashResumePureAnnot => {
                        "| Inner n -> do\n        stash := () -> k.resume (n + 1)\n        0\n    end"
                    }
                    InnerArmMode::MutStashDeclineInferred | InnerArmMode::MutStashDeclinePureAnnot => {
                        "| Inner _ -> do\n        stash := k.decline\n        0\n    end"
                    }
                    InnerArmMode::TrampResume => "| Inner n -> More (-> k.resume (n + 1))",
                    InnerArmMode::TrampHandleOuterResume => {
                        "| Inner n -> More (-> handle (k.resume (n + 1)) with k2 do\n        | Outer m -> k2.resume (m + 10)\n    end)"
                    }
                    InnerArmMode::TrampDecline => "| Inner _ -> More (-> k.decline ())",
                };

                let inner_handle = format!(
                    "handle do\n    {}\nend with k do\n    {}\nend",
                    body_expr, inner_arm
                );

                let stash_decl = match inner_mode {
                    InnerArmMode::MutStashResumePureAnnot
                    | InnerArmMode::MutStashDeclinePureAnnot => {
                        "mut stash :: (() -> Int can ()) = () -> 0"
                    }
                    _ => "mut stash = () -> 0",
                };

                let wrap_outer = |expr: &str| -> String {
                    match outer_mode {
                        OuterWrapMode::None => expr.to_string(),
                        OuterWrapMode::HandleOuterResume => format!(
                            "handle do\n    {}\nend with k-out do\n    | Outer m -> k-out.resume (m + 10)\nend",
                            expr
                        ),
                        OuterWrapMode::HandleInnerResume => format!(
                            "handle do\n    {}\nend with k-out do\n    | Inner n -> k-out.resume (n + 20)\nend",
                            expr
                        ),
                        OuterWrapMode::HandleBothResume => format!(
                            "handle do\n    {}\nend with k-out do\n    | Outer m -> k-out.resume (m + 10)\n    | Inner n -> k-out.resume (n + 20)\nend",
                            expr
                        ),
                        OuterWrapMode::HandleOuterDecline => format!(
                            "handle do\n    {}\nend with k-out do\n    | Outer _ -> k-out.decline ()\nend",
                            expr
                        ),
                        OuterWrapMode::NestedOuterHandlesInnerDeclines => format!(
                            "handle do\n    handle do\n        {}\n    end with k-mid do\n        | Inner _ -> k-mid.decline ()\n    end\nend with k-out do\n    | Outer m -> k-out.resume (m + 10)\nend",
                            expr
                        ),
                    }
                };

                let entry_body = if is_stash {
                    if call_outside_outer {
                        let wrapped = wrap_outer(&inner_handle);
                        format!("{}\n_ = {}\nstash ()", stash_decl, wrapped)
                    } else {
                        let inside = format!("{}\n_ = {}\nstash ()", stash_decl, inner_handle);
                        wrap_outer(&inside)
                    }
                } else if is_tramp {
                    if call_outside_outer {
                        let wrapped = wrap_outer(&inner_handle);
                        format!("t = {}\nrun-tramp t", wrapped)
                    } else {
                        let inside = format!("t = {}\nrun-tramp t", inner_handle);
                        wrap_outer(&inside)
                    }
                } else {
                    wrap_outer(&inner_handle)
                };

                let entry_decl = match annot_mode {
                    EntryAnnotMode::EffectInferred => {
                        format!("entry = () -> do\n    {}\nend\nentry ()\n", entry_body)
                    }
                    EntryAnnotMode::PureCanEmpty => format!(
                        "entry :: () -> Int can ()\nentry = () -> do\n    {}\nend\nentry ()\n",
                        entry_body
                    ),
                    EntryAnnotMode::InnerOnlyCan => format!(
                        "entry :: () -> Int can Inner\nentry = () -> do\n    {}\nend\nentry ()\n",
                        entry_body
                    ),
                };

                let src = format!(
                    "effect Outer\neffect Inner\ntype Tramp =\n    | Done Int\n    | More (() -> Tramp)\nrun-tramp = t -> match t do\n    | Done n -> n\n    | More step -> run-tramp (step ())\nend\n{}",
                    entry_decl
                );

                match typecheck_with_prelude(Source::source(&src)) {
                    Err(_) => {
                        rejected_or_retains_outer.set(rejected_or_retains_outer.get() + 1);
                    }
                    Ok(inferred) => {
                        let has_outer = inferred.effects.iter().any(|t| t.name == "Outer");
                        let has_inner = inferred.effects.iter().any(|t| t.name == "Inner");
                        if has_outer {
                            rejected_or_retains_outer.set(rejected_or_retains_outer.get() + 1);
                        } else {
                            let closure = compile_with_prelude(Source::source(&src)).map_err(|e| {
                                proptest::test_runner::TestCaseError::fail(format!(
                                    "well-typed nested handle program failed compilation: {}\n{}",
                                    e, src
                                ))
                            })?;
                            prop_assert!(
                                closure.lambda.verify(),
                                "compiled bytecode failed verification:\n{}",
                                src
                            );
                            if !has_inner {
                                // Neither `Outer` nor `Inner` in residual row: MUST succeed
                                // with ZERO effect handlers installed.
                                accepted_pure.set(accepted_pure.get() + 1);
                                let mut host = Host::sandbox(200_000);
                                let eval = host.run_closure(closure);
                                prop_assert!(
                                    eval.is_ok(),
                                    "inferred row omitted Outer and Inner ({:?}), yet runtime failed: {:?}\n{}",
                                    inferred.effects,
                                    eval.err(),
                                    src
                                );
                                prop_assert!(
                                    matches!(eval.unwrap(), Data::Integer(_)),
                                    "expected Int result for pure nested handle program:\n{}",
                                    src
                                );
                            } else {
                                // Residual row omits `Outer` while permitting `Inner`: MUST
                                // succeed with ONLY an `Inner` handler and NO `Outer` handler.
                                accepted_no_outer_with_inner
                                    .set(accepted_no_outer_with_inner.get() + 1);
                                let mut host = Host::sandbox(200_000)
                                    .on_effect(|FuzzInnerEff(n)| Ok(n + 5));
                                let eval = host.run_closure(closure);
                                prop_assert!(
                                    eval.is_ok(),
                                    "inferred row omitted Outer ({:?}), yet runtime failed with only Inner handler: {:?}\n{}",
                                    inferred.effects,
                                    eval.err(),
                                    src
                                );
                                prop_assert!(
                                    matches!(eval.unwrap(), Data::Integer(_)),
                                    "expected Int result for Inner-only nested handle program:\n{}",
                                    src
                                );
                            }
                        }
                    }
                }
                Ok(())
            },
        )
        .expect("nested handle k.resume/k.decline/escape fuzzer must never miss an unhandled Outer effect");

    assert!(
        accepted_pure.get() >= 25,
        "fuzzer should exercise many pure nested-handle programs (got {})",
        accepted_pure.get()
    );
    assert!(
        accepted_no_outer_with_inner.get() >= 10,
        "fuzzer should exercise Outer-free Inner-residual programs (got {})",
        accepted_no_outer_with_inner.get()
    );
    assert!(
        rejected_or_retains_outer.get() >= 25,
        "fuzzer should also generate adversarial escaping/Outer-retaining cases (got {})",
        rejected_or_retains_outer.get()
    );
}

#[test]
fn proptest_where_contract_mut_alias_and_restart_soundness() {
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum ContractKind {
        ScalarInt,
        ScalarString,
        NonScalarRecord,
        NonScalarFunc,
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum ExerciseKind {
        MutReassign,
        ForwardMut,
        InnerAliasMut,
        OuterAliasMut,
        TypeAscribe,
        NominalRecord,
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum HandlerMode {
        NoHandler,
        RestartOnce,
        TryRestart,
        CheckHasRestart,
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum RestartPayloadKind {
        ValidMatch,
        FailingPredMatch,
        MismatchedScalar,
        MismatchedNonScalar,
    }

    let strategy = (
        prop_oneof![
            Just(ContractKind::ScalarInt),
            Just(ContractKind::ScalarString),
            Just(ContractKind::NonScalarRecord),
            Just(ContractKind::NonScalarFunc),
        ],
        prop_oneof![
            Just(ExerciseKind::MutReassign),
            Just(ExerciseKind::ForwardMut),
            Just(ExerciseKind::InnerAliasMut),
            Just(ExerciseKind::OuterAliasMut),
            Just(ExerciseKind::TypeAscribe),
            Just(ExerciseKind::NominalRecord),
        ],
        prop_oneof![
            Just(HandlerMode::NoHandler),
            Just(HandlerMode::RestartOnce),
            Just(HandlerMode::TryRestart),
            Just(HandlerMode::CheckHasRestart),
        ],
        prop_oneof![
            Just(RestartPayloadKind::ValidMatch),
            Just(RestartPayloadKind::FailingPredMatch),
            Just(RestartPayloadKind::MismatchedScalar),
            Just(RestartPayloadKind::MismatchedNonScalar),
        ],
        any::<bool>(),
        any::<bool>(),
        any::<bool>(),
        0u8..8u8,
    );

    let mut runner = deterministic_runner(260);
    let accepted = std::cell::Cell::new(0usize);
    let scalar_restarts_exercised = std::cell::Cell::new(0usize);
    let non_scalar_restarts_exercised = std::cell::Cell::new(0usize);

    runner
        .run(
            &strategy,
            |(
                contract_kind,
                exercise_kind,
                handler_mode,
                payload_kind,
                init_valid,
                next1_valid,
                next2_valid,
                mismatch_roll,
            )| {
                let static_type_mismatch = mismatch_roll == 0;
                let (c_name, valid_lit, bad_pred_lit, wrong_ty_lit, obs_fn_name) =
                    match contract_kind {
                        ContractKind::ScalarInt => ("Pos", "42", "0", "\"bad\"", "obs-pos"),
                        ContractKind::ScalarString => {
                            ("Non-Blank", "\"kikko\"", "\"\"", "123", "obs-str")
                        }
                        ContractKind::NonScalarRecord => (
                            "Pos-Rec",
                            "Pos-Rec { n = 10 }",
                            "Pos-Rec { n = 0 }",
                            "\"bad\"",
                            "obs-rec",
                        ),
                        ContractKind::NonScalarFunc => (
                            "Pos-Fn",
                            "(n -> n + 5)",
                            "(n -> n - 5)",
                            "999",
                            "obs-fn",
                        ),
                    };

                let init_expr = if static_type_mismatch {
                    wrong_ty_lit
                } else if init_valid {
                    valid_lit
                } else {
                    bad_pred_lit
                };
                let next1_expr = if next1_valid { valid_lit } else { bad_pred_lit };
                let next2_expr = if next2_valid { valid_lit } else { bad_pred_lit };

                // Determine whether this exercise constructs a contracted nominal
                // record directly (`is_scalar_effective` tracks whether the failing
                // contract is scalar and therefore offers `:use-value`).
                let (exercise_code, expects_violation, is_scalar_effective) = match exercise_kind {
                    ExerciseKind::MutReassign => (
                        format!(
                            "mut x :: {c} = {init}\n    x := {next1}\n    {obs} x",
                            c = c_name,
                            init = init_expr,
                            next1 = next1_expr,
                            obs = obs_fn_name
                        ),
                        !init_valid || !next1_valid,
                        matches!(
                            contract_kind,
                            ContractKind::ScalarInt | ContractKind::ScalarString
                        ),
                    ),
                    ExerciseKind::ForwardMut => (
                        format!(
                            "get-x = () -> x\n    mut x :: {c} = {init}\n    set-x = v -> x := v\n    _ = get-x ()\n    set-x {next1}\n    {obs} (get-x ())",
                            c = c_name,
                            init = init_expr,
                            next1 = next1_expr,
                            obs = obs_fn_name
                        ),
                        !init_valid || !next1_valid,
                        matches!(
                            contract_kind,
                            ContractKind::ScalarInt | ContractKind::ScalarString
                        ),
                    ),
                    ExerciseKind::InnerAliasMut => (
                        format!(
                            "mut (x as y) :: {c} = {init}\n    x := {next1}\n    y := {next2}\n    {obs} x and {obs} y",
                            c = c_name,
                            init = init_expr,
                            next1 = next1_expr,
                            next2 = next2_expr,
                            obs = obs_fn_name
                        ),
                        !init_valid || !next1_valid || !next2_valid,
                        matches!(
                            contract_kind,
                            ContractKind::ScalarInt | ContractKind::ScalarString
                        ),
                    ),
                    ExerciseKind::OuterAliasMut => (
                        format!(
                            "mut (x :: {c}) as y = {init}\n    x := {next1}\n    y := {next2}\n    {obs} x and {obs} y",
                            c = c_name,
                            init = init_expr,
                            next1 = next1_expr,
                            next2 = next2_expr,
                            obs = obs_fn_name
                        ),
                        !init_valid || !next1_valid || !next2_valid,
                        matches!(
                            contract_kind,
                            ContractKind::ScalarInt | ContractKind::ScalarString
                        ),
                    ),
                    ExerciseKind::TypeAscribe => (
                        format!(
                            "v = ({init}) :: {c}\n    {obs} v",
                            c = c_name,
                            init = init_expr,
                            obs = obs_fn_name
                        ),
                        !init_valid,
                        matches!(
                            contract_kind,
                            ContractKind::ScalarInt | ContractKind::ScalarString
                        ),
                    ),
                    ExerciseKind::NominalRecord => match contract_kind {
                        ContractKind::NonScalarRecord => {
                            let n0 = if static_type_mismatch {
                                "\"bad\""
                            } else if init_valid {
                                "10"
                            } else {
                                "0"
                            };
                            let n1 = if next1_valid { "20" } else { "-3" };
                            (
                                format!(
                                    "r0 = Pos-Rec {{ n = {n0} }}\n    r1 = Pos-Rec {{ ..r0, n = {n1} }}\n    obs-rec r1"
                                ),
                                !init_valid || !next1_valid,
                                false,
                            )
                        }
                        ContractKind::ScalarInt => (
                            format!(
                                "w0 = Wrap-Int {{ v = {init} }}\n    w1 = Wrap-Int {{ ..w0, v = {next1} }}\n    obs-pos w1.v",
                                init = init_expr,
                                next1 = next1_expr
                            ),
                            !init_valid || !next1_valid,
                            false,
                        ),
                        ContractKind::ScalarString => (
                            format!(
                                "w0 = Wrap-Str {{ v = {init} }}\n    w1 = Wrap-Str {{ ..w0, v = {next1} }}\n    obs-str w1.v",
                                init = init_expr,
                                next1 = next1_expr
                            ),
                            !init_valid || !next1_valid,
                            false,
                        ),
                        ContractKind::NonScalarFunc => (
                            format!(
                                "w0 = Wrap-Fn {{ v = {init} }}\n    w1 = Wrap-Fn {{ ..w0, v = {next1} }}\n    obs-fn w1.v",
                                init = init_expr,
                                next1 = next1_expr
                            ),
                            !init_valid || !next1_valid,
                            false,
                        ),
                    },
                };

                let replacement_expr = match (contract_kind, payload_kind) {
                    (ContractKind::ScalarInt, RestartPayloadKind::ValidMatch) => "7",
                    (ContractKind::ScalarInt, RestartPayloadKind::FailingPredMatch) => "-3",
                    (ContractKind::ScalarInt, RestartPayloadKind::MismatchedScalar) => "\"oops\"",
                    (ContractKind::ScalarInt, RestartPayloadKind::MismatchedNonScalar) => {
                        "Pos-Rec { n = 5 }"
                    }
                    (ContractKind::ScalarString, RestartPayloadKind::ValidMatch) => "\"fixed\"",
                    (ContractKind::ScalarString, RestartPayloadKind::FailingPredMatch) => "\"\"",
                    (ContractKind::ScalarString, RestartPayloadKind::MismatchedScalar) => "999",
                    (ContractKind::ScalarString, RestartPayloadKind::MismatchedNonScalar) => {
                        "(n -> n + 1)"
                    }
                    (ContractKind::NonScalarRecord, RestartPayloadKind::ValidMatch) => {
                        "Pos-Rec { n = 7 }"
                    }
                    (ContractKind::NonScalarRecord, RestartPayloadKind::FailingPredMatch) => {
                        "Fake-Rec { n = 0 }"
                    }
                    (ContractKind::NonScalarRecord, RestartPayloadKind::MismatchedScalar) => "999",
                    (ContractKind::NonScalarRecord, RestartPayloadKind::MismatchedNonScalar) => {
                        "(n -> n + 1)"
                    }
                    (ContractKind::NonScalarFunc, RestartPayloadKind::ValidMatch) => "(n -> n + 9)",
                    (ContractKind::NonScalarFunc, RestartPayloadKind::FailingPredMatch) => {
                        "(n -> n - 9)"
                    }
                    (ContractKind::NonScalarFunc, RestartPayloadKind::MismatchedScalar) => {
                        "\"oops\""
                    }
                    (ContractKind::NonScalarFunc, RestartPayloadKind::MismatchedNonScalar) => {
                        "Pos-Rec { n = 5 }"
                    }
                };

                let body_wrapped = match handler_mode {
                    HandlerMode::NoHandler => format!("do\n    {}\nend\n", exercise_code),
                    HandlerMode::RestartOnce => format!(
                        "mut tried = false\ndo\n    on-raise err do\n        | :std/contract-failed _ -> if not tried do\n            tried := true\n            err.restart :use-value ({})\n        else\n            true\n        end\n    end\n    {}\nend\n",
                        replacement_expr, exercise_code
                    ),
                    HandlerMode::TryRestart => format!(
                        "mut tried = false\ndo\n    on-raise err do\n        | :std/contract-failed _ -> if not tried do\n            tried := true\n            err.try-restart :use-value ({}) true\n        else\n            true\n        end\n    end\n    {}\nend\n",
                        replacement_expr, exercise_code
                    ),
                    HandlerMode::CheckHasRestart => format!(
                        "do\n    on-raise err do\n        | :std/contract-failed _ -> err.has-restart :use-value == {}\n    end\n    {}\nend\n",
                        if is_scalar_effective { "true" } else { "false" },
                        exercise_code
                    ),
                };

                let src = format!(
                    concat!(
                        "type Pos = Int where n -> n > 0\n",
                        "type Non-Blank = String where s -> str-len s > 0\n",
                        "record Pos-Rec = {{ n :: Int }} where r -> r.n > 0\n",
                        "record Fake-Rec = {{ n :: Int }}\n",
                        "type Pos-Fn = Int -> Int where f -> f 1 > 0\n",
                        "record Wrap-Int = {{ v :: Int }} where w -> w.v > 0\n",
                        "record Wrap-Str = {{ v :: String }} where w -> str-len w.v > 0\n",
                        "record Wrap-Fn = {{ v :: Int -> Int }} where w -> w.v 1 > 0\n",
                        "obs-pos = (n :: Int) -> (n + 1) > 1\n",
                        "obs-str = (s :: String) -> str-len s > 0\n",
                        "obs-rec = (r :: Pos-Rec) -> r.n > 0\n",
                        "obs-fn = (f :: (Int -> Int)) -> f 1 > 0\n",
                        "{}"
                    ),
                    body_wrapped
                );

                let tc = typecheck_with_prelude(Source::source(&src));
                if static_type_mismatch {
                    prop_assert!(
                        tc.is_err(),
                        "statically ill-typed contract init must be rejected:\n{}",
                        src
                    );
                    return Ok(());
                }

                prop_assert!(
                    tc.is_ok(),
                    "well-typed contract program failed typecheck: {:?}\n{}",
                    tc.err(),
                    src
                );
                accepted.set(accepted.get() + 1);

                let closure = compile_with_prelude(Source::source(&src)).map_err(|e| {
                    proptest::test_runner::TestCaseError::fail(format!(
                        "well-typed contract program failed compilation: {}\n{}",
                        e, src
                    ))
                })?;
                prop_assert!(
                    closure.lambda.verify(),
                    "compiled contract bytecode failed verification:\n{}",
                    src
                );

                let mut host = Host::sandbox(200_000);
                let eval = host.run_closure(closure);

                match handler_mode {
                    HandlerMode::NoHandler => {
                        if expects_violation {
                            match eval {
                                Err(HostError::Runtime(trace)) => {
                                    prop_assert_eq!(
                                        trace.kind(),
                                        "Condition",
                                        "contract violation must raise Condition, not {}: {}\n{}",
                                        trace.kind(),
                                        trace,
                                        src
                                    );
                                    prop_assert!(
                                        trace.to_string().contains(":std/contract-failed"),
                                        "expected :std/contract-failed, got: {}\n{}",
                                        trace,
                                        src
                                    );
                                }
                                other => prop_assert!(
                                    false,
                                    "where contract violation was silently bypassed or crashed wrongly: {:?}\n{}",
                                    other,
                                    src
                                ),
                            }
                        } else {
                            prop_assert_eq!(
                                eval.ok(),
                                Some(Data::Boolean(true)),
                                "valid contract program must evaluate to true:\n{}",
                                src
                            );
                        }
                    }
                    HandlerMode::RestartOnce => {
                        if expects_violation && !is_scalar_effective {
                            non_scalar_restarts_exercised
                                .set(non_scalar_restarts_exercised.get() + 1);
                            match eval {
                                Err(HostError::Runtime(trace)) => {
                                    prop_assert_eq!(
                                        trace.kind(),
                                        "Restart",
                                        "non-scalar contract must reject :use-value with Restart error, not {}: {}\n{}",
                                        trace.kind(),
                                        trace,
                                        src
                                    );
                                }
                                other => prop_assert!(
                                    false,
                                    "non-scalar contract must not offer :use-value restart: {:?}\n{}",
                                    other,
                                    src
                                ),
                            }
                        } else {
                            if expects_violation && is_scalar_effective {
                                scalar_restarts_exercised.set(scalar_restarts_exercised.get() + 1);
                            }
                            prop_assert_eq!(
                                eval.ok(),
                                Some(Data::Boolean(true)),
                                "scalar restart or valid contract must return true without bypass or type crash:\n{}",
                                src
                            );
                        }
                    }
                    HandlerMode::TryRestart | HandlerMode::CheckHasRestart => {
                        prop_assert_eq!(
                            eval.ok(),
                            Some(Data::Boolean(true)),
                            "try-restart / has-restart contract program must return true cleanly:\n{}",
                            src
                        );
                    }
                }
                Ok(())
            },
        )
        .expect("where-contract mut/alias/restart fuzzer must never silently bypass a contract or crash with a type error");

    assert!(
        accepted.get() >= 180,
        "where-contract fuzzer should exercise broad well-typed coverage (got {})",
        accepted.get()
    );
    assert!(
        scalar_restarts_exercised.get() >= 10,
        "where-contract fuzzer should exercise scalar :use-value restarts (got {})",
        scalar_restarts_exercised.get()
    );
    assert!(
        non_scalar_restarts_exercised.get() >= 10,
        "where-contract fuzzer should exercise non-scalar restart rejection (got {})",
        non_scalar_restarts_exercised.get()
    );
}
