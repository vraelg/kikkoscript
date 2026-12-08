//! End-to-end verification of KikkoScript's canonical Dotty-style Hybrid B type
//! system (strict HM + Leijen Scoped Labels + Koka Effect Rows + explicit
//! opt-in `A | B` unions + flow-sensitive occurrence typing + Castagna
//! structural subtraction).

use kikkoscript::{typecheck_source, typecheck_with_prelude, Data, Host, Session, Source};

fn src(code: &str) -> std::sync::Arc<Source> {
    Source::source(code)
}

#[test]
fn hybrid_b_catches_accidental_branch_mismatch_at_definition_site() {
    let buggy = r#"
default-port = custom -> if custom { 443 } else { "8080" }
default-port
"#;
    let err = typecheck_with_prelude(src(buggy))
        .expect_err("Hybrid B must reject accidental unannotated branch mismatch at definition site");
    assert!(
        err.to_string().contains("Int") && err.to_string().contains("String"),
        "expected crisp Int vs String mismatch, got: {}",
        err
    );
}

#[test]
fn hybrid_b_explicit_unions_host_and_session_integration() {
    let union_prog = r#"
type Fact-Val = Int | String | Bool

normalize = (v: Fact-Val) -> match v {
    | True  -> "true"
    | False -> "false"
    | n if is-int n -> to-string n
    | s if is-string s -> s
}

facts: Map String Fact-Val = map-from [("port", 443), ("host", "kikko.local"), ("tls", True)]
host-str = match map-get (facts, "host") {
    | Some v -> normalize v
    | None   -> ""
}
port-str = match map-get (facts, "port") {
    | Some v -> normalize v
    | None   -> ""
}
tls-str = match map-get (facts, "tls") {
    | Some v -> normalize v
    | None   -> ""
}
(host-str, port-str, tls-str)
"#;

    let ty = typecheck_with_prelude(src(union_prog))
        .expect("canonical Hybrid B must accept explicit Fact-Val union");
    assert_eq!(ty.to_string(), "(String, String, String)");

    let mut host = Host::new();
    let val = host
        .eval_str(union_prog)
        .expect("Host::new() must type-check and run Hybrid B programs");
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::string("kikko.local"),
            Data::string("443"),
            Data::string("true"),
        ])
    );

    let mut session = Session::with_prelude().expect("prelude session");
    session
        .eval_str("pick: (Bool -> Int | String) = f -> if f { 42 } else { \"ok\" }")
        .expect("session eval");
    let inferred = session
        .type_of("pick")
        .expect("Session::type_of must infer Hybrid B union types");
    assert_eq!(inferred.to_string(), "Bool -> Int | String");
}

#[test]
fn hybrid_b_soundness_rejects_unnarrowed_operations_and_incomplete_matches() {
    let bad_arith = r#"
pick: (Bool -> Int | String) = flag -> if flag { 42 } else { "oops" }
pick True + 1
"#;
    assert!(
        typecheck_with_prelude(src(bad_arith)).is_err(),
        "Hybrid B must reject arithmetic on un-narrowed Int | String"
    );

    let non_exhaustive = r#"
fmt-val = (x: Int | String | Bool) -> match x {
    | n if is-int n    -> to-string n
    | s if is-string s -> s
}
fmt-val 1
"#;
    let err = typecheck_with_prelude(src(non_exhaustive))
        .expect_err("non-exhaustive union match must be rejected");
    assert!(
        err.to_string().contains("Non-exhaustive") && err.to_string().contains("Bool"),
        "expected missing Bool diagnostic, got: {}",
        err
    );

    let pure_hm = "id = x -> x\n(id 1, id \"ok\")";
    assert_eq!(
        typecheck_source(src(pure_hm)).unwrap().to_string(),
        "(Int, String)"
    );
}

#[test]
fn castagna_subtraction_soundness_on_refutable_unit_nested_unions_and_multi_structural_arms() {
    // 1. Soundness: `Pattern::Lit(Unit)` inside a tuple is REFUTABLE when the
    //    slot type is `Int | ()`, so `((), b)` must NOT subtract `(Int | (), Int)`.
    let bad_unit_tuple = r#"
f = (x: (Int | (), Int) | String) -> match x {
    | ((), b) -> b
    | s if is-string s -> str-len s
}
f (42, 7)
"#;
    assert!(
        typecheck_with_prelude(src(bad_unit_tuple)).is_err(),
        "refutable unit subpattern inside tuple must not falsely cover (Int | (), Int)"
    );

    // 2. Soundness: `[(), .._]` is REFUTABLE on `[Int | ()]`, so `[]` + `[(), .._]`
    //    must NOT falsely mark `[Int | ()]` exhaustive.
    let bad_unit_list = r#"
f = (x: [Int | ()] | String) -> match x {
    | [] -> 0
    | [(), .._] -> 1
    | s if is-string s -> str-len s
}
f [42]
"#;
    assert!(
        typecheck_with_prelude(src(bad_unit_list)).is_err(),
        "refutable unit list head must not falsely cover [Int | ()]"
    );

    // 3. Soundness: `Some ()` is REFUTABLE on `Option (Int | ())`, so `Some ()` + `None`
    //    must NOT falsely cover `Option (Int | ())`.
    let bad_unit_adt = r#"
type Maybe a = | Just a | Nothing
f = (x: Maybe (Int | ()) | String) -> match x {
    | Just () -> 1
    | Nothing -> 0
    | s if is-string s -> str-len s
}
f (Just 42)
"#;
    assert!(
        typecheck_with_prelude(src(bad_unit_adt)).is_err(),
        "refutable unit ADT payload must not falsely cover Maybe (Int | ())"
    );

    // 4. Expressiveness & soundness: disjoint structural records `{ a: Int } | { b: String }`
    //    and multi-member structural tuples `(Int, Int) | (Int, String)` match cleanly.
    let multi_struct = r#"
handle-rec = (x: { a: Int } | { b: String }) -> match x {
    | { a } -> a + 1
    | { b } -> str-len b
}

handle-tup = (x: (Int, Int) | (Int, String)) -> match x {
    | (a, b) -> if is-int b { a + b } else { a + str-len b }
}

handle-list = (x: [Int] | [String]) -> match x {
    | [] -> 0
    | [h, .._] -> if is-int h { h } else { str-len h }
}

(
    handle-rec { a: 41 },
    handle-rec { b: "kikko" },
    handle-tup (10, 32),
    handle-tup (10, "hi"),
    handle-list [7, 8],
    handle-list ["abc"],
)
"#;
    let ty = typecheck_with_prelude(src(multi_struct))
        .expect("multi-member record, tuple, and list union matches must type-check");
    assert_eq!(ty.to_string(), "(Int, Int, Int, Int, Int, Int)");
    let mut host = Host::new();
    assert_eq!(
        host.eval_str(multi_struct).unwrap(),
        Data::tuple(vec![
            Data::Integer(42),
            Data::Integer(5),
            Data::Integer(42),
            Data::Integer(12),
            Data::Integer(7),
            Data::Integer(3),
        ])
    );
}

#[test]
fn hybrid_b_kikko_nixos_config_and_heterogeneous_collections() {
    let nix_pipeline = r#"
type Option-Val = Int | String | Bool | [String]

base-service = {
    name: "kikko-sandbox",
    port: 8443,
    tls: True,
    allowed-hosts: ["127.0.0.1", "::1"],
}

as-map: Map String Option-Val = record-to-map base-service

render-opt = (v: Option-Val) -> match v {
    | True  -> "true"
    | False -> "false"
    | [..items] -> str-join (",", items)
    | n if is-int n -> to-string n
    | s if is-string s -> s
}

rendered = match map-get (as-map, "allowed-hosts") {
    | Some v -> render-opt v
    | None   -> ""
}
rendered
"#;
    let ty = typecheck_with_prelude(src(nix_pipeline))
        .expect("Kikko NixOS record-to-map + Option-Val union must check cleanly");
    assert_eq!(ty.to_string(), "String");
    let mut host = Host::new();
    assert_eq!(
        host.eval_str(nix_pipeline).unwrap(),
        Data::string("127.0.0.1,::1")
    );
}
