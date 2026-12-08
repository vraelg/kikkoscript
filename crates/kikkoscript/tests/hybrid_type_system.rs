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

#[test]
fn unified_maranget_nested_union_exhaustiveness_variance_regex_and_handle_soundness() {
    // 1. Nested cross-product exhaustiveness inside a union:
    //    `(True, True)`, `(True, False)`, `(False, _)` fully covers `(Bool, Bool)`,
    //    narrowing the final bare binder `s` to `String` without needing `is-string`.
    let nested_cross_product = r#"
f = (x: (Bool, Bool) | String) -> match x {
    | (True, True)  -> "tt"
    | (True, False) -> "tf"
    | (False, _)    -> "f"
    | s             -> "str:" + s
}
(f (True, True), f (True, False), f (False, True), f "hi")
"#;
    let ty = typecheck_with_prelude(src(nested_cross_product))
        .expect("nested (Bool, Bool) cross-product must subtract cleanly from union");
    assert_eq!(ty.to_string(), "(String, String, String, String)");
    let mut host = Host::new();
    assert_eq!(
        host.eval_str(nested_cross_product).unwrap(),
        Data::tuple(vec![
            Data::string("tt"),
            Data::string("tf"),
            Data::string("f"),
            Data::string("str:hi"),
        ])
    );

    // 2. Missing `(True, False)` in `(Bool, Bool) | String` produces concrete witness.
    let missing_pair = r#"
f = (x: (Bool, Bool) | String) -> match x {
    | (True, True) -> "tt"
    | (False, _)   -> "f"
    | s if is-string s -> s
}
f (True, False)
"#;
    let err = typecheck_with_prelude(src(missing_pair)).unwrap_err();
    assert!(
        err.to_string().contains("(True, False)"),
        "expected concrete witness `(True, False)`, got: {}",
        err
    );

    // 3. Nested union inside ADT payload (`Maybe (Bool | ()) | String`) and
    //    inside non-top-level tuple (`(Int | (), Int)`).
    let nested_adt_and_tuple = r#"
type Maybe a = | Just a | Nothing

g = (x: Maybe (Bool | ()) | String) -> match x {
    | Just True  -> 1
    | Just False -> 2
    | Just ()    -> 3
    | Nothing    -> 4
    | s          -> str-len s
}

h = (p: (Int | (), Int)) -> match p {
    | ((), b) -> b
    | (n, b)  -> if is-int n { n + b } else { b }
}

(g (Just True), g (Just ()), g Nothing, g "kikko", h ((), 7), h (35, 7))
"#;
    assert_eq!(
        typecheck_with_prelude(src(nested_adt_and_tuple))
            .expect("nested Maybe (Bool | ()) and (Int | (), Int) must check")
            .to_string(),
        "(Int, Int, Int, Int, Int, Int)"
    );
    assert_eq!(
        host.eval_str(nested_adt_and_tuple).unwrap(),
        Data::tuple(vec![
            Data::Integer(1),
            Data::Integer(3),
            Data::Integer(4),
            Data::Integer(5),
            Data::Integer(7),
            Data::Integer(42),
        ])
    );

    // 4. Unreachable `is-bool` guard after `True` + `False` must be caught.
    let dead_guard = r#"
f = (x: Bool | Int) -> match x {
    | True -> 1
    | False -> 2
    | b if is-bool b -> 3
    | n if is-int n -> n
}
f True
"#;
    assert!(
        typecheck_with_prelude(src(dead_guard)).is_err(),
        "dead is-bool arm after True and False must fail as unreachable"
    );

    // 5. ADT variance soundness: contravariant `Sink` MUST NOT widen covariantly,
    //    invariant `Endo` MUST stay invariant, covariant `Box` MAY widen.
    let unsound_sink = r#"
type Sink a = | Sink (a -> Int)
f: Sink Int = Sink (n -> n + 1)
g: Sink (Int | String) = f
match g { | Sink h -> h "boom" }
"#;
    assert!(
        typecheck_with_prelude(src(unsound_sink)).is_err(),
        "contravariant Sink Int must NOT widen to Sink (Int | String)"
    );

    let sound_sink = r#"
type Sink a = | Sink (a -> Int)
f: Sink (Int | String) = Sink (x -> if is-int x { x + 1 } else { str-len x })
g: Sink Int = f
match g { | Sink h -> h 41 }
"#;
    assert_eq!(
        typecheck_with_prelude(src(sound_sink))
            .expect("contravariant Sink (Int | String) <: Sink Int must succeed")
            .to_string(),
        "Int"
    );
    assert_eq!(host.eval_str(sound_sink).unwrap(), Data::Integer(42));

    let unsound_endo = r#"
type Endo a = | Endo (a -> a)
e: Endo Int = Endo (n -> n + 1)
bad: Endo (Int | String) = e
bad
"#;
    assert!(
        typecheck_with_prelude(src(unsound_endo)).is_err(),
        "invariant Endo Int must NOT widen to Endo (Int | String)"
    );

    let sound_box = r#"
type Box a = | Box a
b: Box Int = Box 42
w: Box (Int | String) = b
match w { | Box v -> if is-int v { v } else { str-len v } }
"#;
    assert_eq!(
        typecheck_with_prelude(src(sound_box))
            .expect("covariant Box Int <: Box (Int | String) must succeed")
            .to_string(),
        "Int"
    );

    // 6. Regex literal in `match` must NEVER be treated as exhaustive wildcard.
    let non_exhaustive_regex = r#"
f = (r: Regex) -> match r {
    | Qr{'foo'} -> 1
}
f Qr{'bar'}
"#;
    assert!(
        typecheck_with_prelude(src(non_exhaustive_regex)).is_err(),
        "single regex pattern arm must NOT mark match over Regex exhaustive"
    );

    // 7. Refutable `| Condition () -> ...` arm MUST NOT discharge `Condition`.
    let refutable_cond_handle = r#"
handle {
    raise (Div-Zero 1)
} {
    | Condition () -> 0
}
"#;
    let inferred = typecheck_with_prelude(src(refutable_cond_handle))
        .expect("refutable Condition () handle still typechecks with residual Condition");
    assert!(
        inferred
            .effects
            .iter()
            .any(|e| e.name == "Condition"),
        "refutable `Condition ()` arm must NOT statically discharge `Condition`, got effects: {:?}",
        inferred.effects
    );
}

#[test]
fn effect_row_polymorphism_challenge_scenarios() {
    // Contrived Challenge 1 (Effect pollution via row unification):
    // Placing `f-a` (only raises `Eff-A`) and `f-b` (only raises `Eff-B`) into
    // a single homogeneous list forces BOTH callbacks to unify to
    // `() -> Int / <Eff-A, Eff-B | e>`. Calling ONLY `f-a` under a handler that
    // discharges `Eff-A` STILL reports a phantom residual effect `Eff-B`.
    let list_pollution = r#"
effect Eff-A
effect Eff-B

f-a = () -> Eff-A ()
f-b = () -> Eff-B ()

callbacks = [f-a, f-b]
handle {
    match callbacks {
        | [first-cb, .._] -> first-cb ()
        | [] -> 0
    }
} {
    | Eff-A () -> resume 42
}
"#;
    let inferred = typecheck_with_prelude(src(list_pollution))
        .expect("list of heterogeneous effectful closures checks with unified row");
    assert!(
        inferred.effects.iter().any(|e| e.name == "Eff-B"),
        "Koka row unification pollutes `first-cb` with phantom `Eff-B`: {:?}",
        inferred.effects
    );
    // Yet at runtime `first-cb` NEVER actually raises `Eff-B` and returns 42 cleanly.
    let mut host = Host::new();
    assert_eq!(host.eval_str(list_pollution).unwrap(), Data::Integer(42));

    // Contrived Challenge 2 (Open-row union backtracking conflation):
    // Every `/ Eff` annotation currently attaches an open row tail `| e`, and
    // `Ty::union` canonically sorts members (`Cb-A` before `Cb-B`). Passing a
    // callback `(cb: Cb-B)` that ONLY performs `Eff-B` into `u: Cb-A | Cb-B`
    // hits `Cb-A` first during union backtracking; because both rows are open,
    // `unify_effect_row(<Eff-B | e1>, <Eff-A | e2>)` SUCCEEDS and silently
    // pollutes `cb` with phantom `Eff-A`.
    let union_effect_conflation = r#"
effect Eff-A
effect Eff-B

type Cb-A = () -> Int / Eff-A
type Cb-B = () -> Int / Eff-B

use-cb = (cb: Cb-B) -> {
    u: Cb-A | Cb-B = cb
    cb ()
}

handle {
    use-cb (() -> Eff-B ())
} {
    | Eff-B () -> resume 7
}
"#;
    let inferred_u = typecheck_with_prelude(src(union_effect_conflation))
        .expect("open-row union check currently unifies against the first sorted branch");
    assert!(
        inferred_u.effects.iter().any(|e| e.name == "Eff-A"),
        "open-row unification in union backtracking leaked `Eff-A` into `cb`: {:?}",
        inferred_u.effects
    );
}
