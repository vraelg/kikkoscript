//! End-to-end verification of KikkoScript's default Dotty-style Hybrid B type
//! system vs. optional strict pure Hindley-Milner (`--types=hm`).
//!
//! Hybrid B preserves zero-annotation HM inference by default (catching
//! accidental branch mismatches immediately at the definition site) while
//! permitting explicit opt-in set-theoretic unions (`Int | String`,
//! `Map String (Int | String)`), bidirectional checking, and flow-sensitive
//! occurrence typing (`if is-* x`, `not`, `and`, and Castagna structural
//! `match` subtraction).

use kikkoscript::{
    typecheck_source, typecheck_source_hm, typecheck_with_prelude, typecheck_with_prelude_hm, Data,
    Host, Session, Source,
};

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
fn hybrid_b_explicit_unions_host_session_and_strict_hm_opt_in() {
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

    // 1. Default Hybrid B typechecker accepts it cleanly
    let ty = typecheck_with_prelude(src(union_prog))
        .expect("default Hybrid B must accept explicit Fact-Val union");
    assert_eq!(ty.to_string(), "(String, String, String)");

    // 2. Host::new() runs Hybrid B by default and executes cleanly
    let mut host = Host::new();
    let val = host
        .eval_str(union_prog)
        .expect("Host::new() must type-check and run Hybrid B programs by default");
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::string("kikko.local"),
            Data::string("443"),
            Data::string("true"),
        ])
    );

    // 3. Session::type_of uses Hybrid B by default (REPL `:type`)
    let mut session = Session::with_prelude().expect("prelude session");
    session
        .eval_str("pick: (Bool -> Int | String) = f -> if f { 42 } else { \"ok\" }")
        .expect("session eval");
    let inferred = session
        .type_of("pick")
        .expect("Session::type_of must infer Hybrid B union types by default");
    assert_eq!(inferred.to_string(), "Bool -> Int | String");

    // 4. Strict `--types=hm` explicitly rejects `A | B` union annotations
    let hm_err = typecheck_with_prelude_hm(src(union_prog))
        .expect_err("strict --types=hm must reject explicit union annotations");
    assert!(
        hm_err.to_string().contains("--types=hm"),
        "expected strict --types=hm hint, got: {}",
        hm_err
    );
}

#[test]
fn hybrid_b_soundness_rejects_unnarrowed_operations_and_incomplete_matches() {
    // Unnarrowed arithmetic on Int | String must fail
    let bad_arith = r#"
pick: (Bool -> Int | String) = flag -> if flag { 42 } else { "oops" }
pick True + 1
"#;
    assert!(
        typecheck_with_prelude(src(bad_arith)).is_err(),
        "Hybrid B must reject arithmetic on un-narrowed Int | String"
    );

    // Non-exhaustive match on Int | String | Bool missing Bool must fail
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

    // Pure HM expressions work identically under both default Hybrid B and strict HM
    let pure_hm = "id = x -> x\n(id 1, id \"ok\")";
    assert_eq!(
        typecheck_source(src(pure_hm)).unwrap().to_string(),
        "(Int, String)"
    );
    assert_eq!(
        typecheck_source_hm(src(pure_hm)).unwrap().to_string(),
        "(Int, String)"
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
