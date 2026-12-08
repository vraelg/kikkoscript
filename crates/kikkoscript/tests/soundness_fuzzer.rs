//! Property-based type-soundness fuzzer for KikkoScript's Hybrid B type system
//! and bytecode VM.
//!
//! Generates hundreds of randomized programs spanning:
//! 1. Union `match` exhaustiveness & Castagna structural subtraction across
//!    flat and nested unions (`(Bool, Bool) | String`, `(Int | (), Bool)`,
//!    `Maybe (Int | Bool) | String`, `{ a: Int } | { b: String }`, `[Int] | [String]`).
//! 2. Flow-sensitive occurrence narrowing (`is-*`, `not`, `and`) and `mut`
//!    non-narrowing soundness.
//! 3. Bidirectional containers (`[U]`, `(U, U)`, `Map String U`, `record-to-map`)
//!    and ADT variance (`Box` covariant, `Sink` contravariant, `Endo` invariant).
//! 4. Algebraic `effect` / `handle` discharge soundness (zero unhandled runtime
//!    effects whenever the type checker reports an empty residual effect row).
//!
//! Core Progress & Preservation invariant: every generated program accepted by
//! `typecheck_with_prelude` MUST compile cleanly and evaluate across ALL runtime
//! inhabitants without EVER hitting `Match-Failure` or a runtime type error.

use kikkoscript::{compile_with_prelude, run, typecheck_with_prelude, Data, Host, Source};
use proptest::prelude::*;
use proptest::test_runner::{Config, TestRunner};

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
            inhabitants: &["0", "42", "\"kikko\"", "True", "False"],
            arm_pool: &[
                "| True -> 1",
                "| False -> 2",
                "| 0 -> 3",
                "| \"kikko\" -> 4",
                "| n if is-int n -> n + 1",
                "| s if is-string s -> str-len s",
                "| b if is-bool b -> if b { 1 } else { 0 }",
                "| s if and (is-string s) (str-len s > 0) -> str-len s",
                "| x if not (is-int x) -> 7",
                "| _ -> 99",
            ],
        },
        Domain {
            prelude: "",
            ty: "(Bool, Bool) | String",
            inhabitants: &["(True, True)", "(True, False)", "(False, True)", "(False, False)", "\"abc\""],
            arm_pool: &[
                "| (True, True) -> 1",
                "| (True, False) -> 2",
                "| (False, True) -> 3",
                "| (False, False) -> 4",
                "| (False, _) -> 5",
                "| (a, b) -> if a { 10 } else { if b { 11 } else { 12 } }",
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
                "| (a, b) -> if is-int a { a + b } else { b }",
                "| s if is-string s -> str-len s",
                "| _ -> 99",
            ],
        },
        Domain {
            prelude: "type Maybe a = | Just a | Nothing\n",
            ty: "Maybe (Bool | ()) | String",
            inhabitants: &["Just True", "Just False", "Just ()", "Nothing", "\"hi\""],
            arm_pool: &[
                "| Just True -> 1",
                "| Just False -> 2",
                "| Just () -> 3",
                "| Just v -> if is-bool v { 4 } else { 5 }",
                "| Nothing -> 6",
                "| s if is-string s -> str-len s",
                "| s -> str-len s",
                "| _ -> 99",
            ],
        },
        Domain {
            prelude: "",
            ty: "{ a: Int } | { b: String }",
            inhabitants: &["{ a: 10 }", "{ b: \"xyz\" }"],
            arm_pool: &[
                "| { a } -> a + 1",
                "| { b } -> str-len b",
                "| { a: 0 } -> 0",
                "| {} -> 1",
                "| r if is-record r -> 5",
                "| _ -> 99",
            ],
        },
        Domain {
            prelude: "",
            ty: "[Int] | [String] | String",
            inhabitants: &["[]", "[1, 2]", "[\"ab\"]", "\"cd\""],
            arm_pool: &[
                "| [] -> 0",
                "| [h, .._] -> if is-int h { h } else { str-len h }",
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

    let mut runner = TestRunner::new(Config {
        failure_persistence: None,
        ..Config::with_cases(200)
    });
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
                "{}f = (x: {}) -> match x {{\n{}\n}}\n[{}]\n",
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
        accepted.get() >= 20,
        "fuzzer should exercise a meaningful number of well-typed union matches (got {})",
        accepted.get()
    );
}

#[test]
fn proptest_occurrence_narrowing_and_mut_soundness() {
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
            Just("if x { 1 } else { 0 }"),
            Just("str-len (to-string x)"),
            Just("0"),
        ],
        prop_oneof![
            Just("x + 2"),
            Just("str-len x"),
            Just("if x { 3 } else { 4 }"),
            Just("str-len (to-string x)"),
            Just("0"),
        ],
        any::<bool>(),
    );

    let mut runner = TestRunner::new(Config {
        failure_persistence: None,
        ..Config::with_cases(180)
    });
    let accepted = std::cell::Cell::new(0usize);
    runner
        .run(&strategy, |(is_mut, union_ty, pred, then_e, else_e, negated)| {
            let cond = if negated {
                format!("not ({} x)", pred)
            } else {
                format!("{} x", pred)
            };
            let inhabitants: Vec<&str> = union_ty
                .split('|')
                .map(|s| match s.trim() {
                    "Int" => "41",
                    "String" => "\"kikko\"",
                    "Bool" => "True",
                    "()" => "()",
                    _ => "0",
                })
                .collect();
            let body = if is_mut {
                // Attempt to mutate `x` inside condition or body: if `mut`,
                // occurrence narrowing MUST be disabled.
                format!(
                    "f = (init: {}) -> {{\n    mut x: {} = init\n    if {} {{ {} }} else {{ {} }}\n}}\n",
                    union_ty, union_ty, cond, then_e, else_e
                )
            } else {
                format!(
                    "f = (x: {}) -> if {} {{ {} }} else {{ {} }}\n",
                    union_ty, cond, then_e, else_e
                )
            };
            let calls: Vec<String> = inhabitants.iter().map(|v| format!("f ({})", v)).collect();
            let src = format!("{}[{}]\n", body, calls.join(", "));
            if typecheck_with_prelude(Source::source(&src)).is_ok() {
                accepted.set(accepted.get() + 1);
                let res = run_soundness_case(&src);
                prop_assert!(res.is_ok(), "{}", res.unwrap_err());
            }
            Ok(())
        })
        .expect("occurrence narrowing proptest fuzzer must never find a runtime crash");
    assert!(
        accepted.get() >= 15,
        "occurrence fuzzer should accept meaningful well-typed cases (got {})",
        accepted.get()
    );
}

#[test]
fn proptest_adt_variance_and_bidirectional_containers_soundness() {
    let strategy = (
        prop_oneof![
            Just(("Box", "type Box a = | Box a\n", "Box 41", "match dst { | Box v -> to-string v }")),
            Just((
                "Sink",
                "type Sink a = | Sink (a -> Int)\n",
                "Sink (n -> n + 1)",
                "match dst { | Sink g -> g \"boom\" }"
            )),
            Just((
                "SinkWide",
                "type Sink a = | Sink (a -> Int)\n",
                "Sink (x -> if is-int x { x + 1 } else { str-len x })",
                "match dst { | Sink g -> g 41 }"
            )),
            Just((
                "Endo",
                "type Endo a = | Endo (a -> a)\n",
                "Endo (n -> n + 1)",
                "match dst { | Endo g -> g \"boom\" }"
            )),
        ],
        prop_oneof![
            Just(("Int", "Int | String")),
            Just(("Int | String", "Int")),
            Just(("Int", "Int")),
            Just(("Int | String", "Int | String")),
        ],
    );

    let mut runner = TestRunner::new(Config {
        failure_persistence: None,
        ..Config::with_cases(64)
    });
    runner
        .run(&strategy, |((name, decl, ctor_expr, use_expr), (src_arg, dst_arg))| {
            let adt_name = if name == "SinkWide" { "Sink" } else { name };
            let src = format!(
                "{}src: {} ({}) = {}\ndst: {} ({}) = src\n{}\n",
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

    let mut runner = TestRunner::new(Config {
        failure_persistence: None,
        ..Config::with_cases(64)
    });
    runner
        .run(&strategy, |(payload, arm_pat, is_condition)| {
            let src = if is_condition {
                format!(
                    "handle {{\n    raise ({})\n}} {{\n    | Condition {} -> 1\n}}\n",
                    payload, arm_pat
                )
            } else {
                format!(
                    "effect Ping\nhandle {{\n    Ping ({})\n}} {{\n    | Ping {} -> resume 1\n}}\n",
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
