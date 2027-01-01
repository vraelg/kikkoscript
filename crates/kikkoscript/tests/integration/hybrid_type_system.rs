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
default-port = custom -> if custom do 443 else "8080" end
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

normalize = (v :: Fact-Val) -> match v do
    | true  -> "true"
    | false -> "false"
    | n if is-int n -> to-string n
    | s if is-string s -> s
end

facts :: Map[String, Fact-Val] = map-from [("port", 443), ("host", "kikko.local"), ("tls", true)]
host-str = match map-get "host" facts do
    | Some v -> normalize v
    | None   -> ""
end
port-str = match map-get "port" facts do
    | Some v -> normalize v
    | None   -> ""
end
tls-str = match map-get "tls" facts do
    | Some v -> normalize v
    | None   -> ""
end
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
        .eval_str("pick :: (Bool -> Int | String) = f -> if f do 42 else \"ok\" end")
        .expect("session eval");
    let inferred = session
        .type_of("pick")
        .expect("Session::type_of must infer Hybrid B union types");
    assert_eq!(inferred.to_string(), "Bool -> Int | String");
}

#[test]
fn hybrid_b_soundness_rejects_unnarrowed_operations_and_incomplete_matches() {
    let bad_arith = r#"
pick :: (Bool -> Int | String) = flag -> if flag do 42 else "oops" end
pick true + 1
"#;
    assert!(
        typecheck_with_prelude(src(bad_arith)).is_err(),
        "Hybrid B must reject arithmetic on un-narrowed Int | String"
    );

    let non_exhaustive = r#"
fmt-val = (x :: Int | String | Bool) -> match x do
    | n if is-int n    -> to-string n
    | s if is-string s -> s
end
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
f = (x :: (Int | (), Int) | String) -> match x do
    | ((), b) -> b
    | s if is-string s -> str-len s
end
f (42, 7)
"#;
    assert!(
        typecheck_with_prelude(src(bad_unit_tuple)).is_err(),
        "refutable unit subpattern inside tuple must not falsely cover (Int | (), Int)"
    );

    // 2. Soundness: `[(), .._]` is REFUTABLE on `List[Int | ()]`, so `[]` + `[(), .._]`
    //    must NOT falsely mark `List[Int | ()]` exhaustive.
    let bad_unit_list = r#"
f = (x :: List[Int | ()] | String) -> match x do
    | [] -> 0
    | [(), .._] -> 1
    | s if is-string s -> str-len s
end
f [42]
"#;
    assert!(
        typecheck_with_prelude(src(bad_unit_list)).is_err(),
        "refutable unit list head must not falsely cover List[Int | ()]"
    );

    // 3. Soundness: `Some ()` is REFUTABLE on `Option[Int | ()]`, so `Some ()` + `None`
    //    must NOT falsely cover `Option[Int | ()]`.
    let bad_unit_adt = r#"
type Maybe[a] = | Just a | Nothing
f = (x :: Maybe[Int | ()] | String) -> match x do
    | Just () -> 1
    | Nothing -> 0
    | s if is-string s -> str-len s
end
f (Just 42)
"#;
    assert!(
        typecheck_with_prelude(src(bad_unit_adt)).is_err(),
        "refutable unit ADT payload must not falsely cover Maybe[Int | ()]"
    );

    // 4. Expressiveness & soundness: disjoint structural records `{ a :: Int } | { b :: String }`
    //    and multi-member structural tuples `(Int, Int) | (Int, String)` match cleanly.
    let multi_struct = r#"
record Rec-A = { a :: Int }
record Rec-B = { b :: String }

handle-rec = (x :: Rec-A | Rec-B) -> match x do
    | Rec-A { a } -> a + 1
    | Rec-B { b } -> str-len b
end

handle-tup = (x :: (Int, Int) | (Int, String)) -> match x do
    | (a, b) -> if is-int b do a + b else a + str-len b end
end

handle-list = (x :: List[Int] | List[String]) -> match x do
    | [] -> 0
    | [h, .._] -> if is-int h do h else str-len h end
end

(
    handle-rec (Rec-A { a = 41 }),
    handle-rec (Rec-B { b = "kikko" }),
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
type Option-Val = Int | String | Bool | List[String]

record Service-Cfg = {
    name :: String,
    port :: Int,
    tls :: Bool,
    allowed-hosts :: List[String],
}

base-service = Service-Cfg {
    name = "kikko-sandbox",
    port = 8443,
    tls = true,
    allowed-hosts = ["127.0.0.1", "::1"],
}

as-map :: Map[String, Option-Val] = record-to-map base-service

render-opt = (v :: Option-Val) -> match v do
    | true  -> "true"
    | false -> "false"
    | [..items] -> str-join "," items
    | n if is-int n -> to-string n
    | s if is-string s -> s
end

rendered = match map-get "allowed-hosts" as-map do
    | Some v -> render-opt v
    | None   -> ""
end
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
    //    `(true, true)`, `(true, false)`, `(false, _)` fully covers `(Bool, Bool)`,
    //    narrowing the final bare binder `s` to `String` without needing `is-string`.
    let nested_cross_product = r#"
f = (x :: (Bool, Bool) | String) -> match x do
    | (true, true)  -> "tt"
    | (true, false) -> "tf"
    | (false, _)    -> "f"
    | s             -> "str:" ~ s
end
(f (true, true), f (true, false), f (false, true), f "hi")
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

    // 2. Missing `(true, false)` in `(Bool, Bool) | String` produces concrete witness.
    let missing_pair = r#"
f = (x :: (Bool, Bool) | String) -> match x do
    | (true, true) -> "tt"
    | (false, _)   -> "f"
    | s if is-string s -> s
end
f (true, false)
"#;
    let err = typecheck_with_prelude(src(missing_pair)).unwrap_err();
    assert!(
        err.to_string().contains("(true, false)"),
        "expected concrete witness `(true, false)`, got: {}",
        err
    );

    // 3. Nested union inside ADT payload (`Maybe[Bool | ()] | String`) and
    //    inside non-top-level tuple (`(Int | (), Int)`).
    let nested_adt_and_tuple = r#"
type Maybe[a] = | Just a | Nothing

g = (x :: Maybe[Bool | ()] | String) -> match x do
    | Just true  -> 1
    | Just false -> 2
    | Just ()    -> 3
    | Nothing    -> 4
    | s          -> str-len s
end

h = (p :: (Int | (), Int)) -> match p do
    | ((), b) -> b
    | (n, b)  -> if is-int n do n + b else b end
end

(g (Just true), g (Just ()), g Nothing, g "kikko", h ((), 7), h (35, 7))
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

    // 4. Unreachable `is-bool` guard after `true` + `false` must be caught.
    let dead_guard = r#"
f = (x :: Bool | Int) -> match x do
    | true -> 1
    | false -> 2
    | b if is-bool b -> 3
    | n if is-int n -> n
end
f true
"#;
    assert!(
        typecheck_with_prelude(src(dead_guard)).is_err(),
        "dead is-bool arm after true and false must fail as unreachable"
    );

    // 5. ADT variance soundness: contravariant `Sink` MUST NOT widen covariantly,
    //    invariant `Endo` MUST stay invariant, covariant `Box` MAY widen.
    let unsound_sink = r#"
type Sink[a] = | Sink (a -> Int)
f :: Sink[Int] = Sink (n -> n + 1)
g :: Sink[Int | String] = f
match g do | Sink h -> h "boom" end
"#;
    assert!(
        typecheck_with_prelude(src(unsound_sink)).is_err(),
        "contravariant Sink[Int] must NOT widen to Sink[Int | String]"
    );

    let sound_sink = r#"
type Sink[a] = | Sink (a -> Int)
f :: Sink[Int | String] = Sink (x -> if is-int x do x + 1 else str-len x end)
g :: Sink[Int] = f
match g do | Sink h -> h 41 end
"#;
    assert_eq!(
        typecheck_with_prelude(src(sound_sink))
            .expect("contravariant Sink[Int | String] <: Sink[Int] must succeed")
            .to_string(),
        "Int"
    );
    assert_eq!(host.eval_str(sound_sink).unwrap(), Data::Integer(42));

    let unsound_endo = r#"
type Endo[a] = | Endo (a -> a)
e :: Endo[Int] = Endo (n -> n + 1)
bad :: Endo[Int | String] = e
bad
"#;
    assert!(
        typecheck_with_prelude(src(unsound_endo)).is_err(),
        "invariant Endo[Int] must NOT widen to Endo[Int | String]"
    );

    let sound_box = r#"
type Box[a] = | Box a
b :: Box[Int] = Box 42
w :: Box[Int | String] = b
match w do | Box v -> if is-int v do v else str-len v end end
"#;
    assert_eq!(
        typecheck_with_prelude(src(sound_box))
            .expect("covariant Box[Int] <: Box[Int | String] must succeed")
            .to_string(),
        "Int"
    );

    // 6. Regex literal in `match` must NEVER be treated as exhaustive wildcard.
    let non_exhaustive_regex = r#"
f = (r :: Regex) -> match r do
    | /'foo'/ -> 1
end
f /'bar'/
"#;
    assert!(
        typecheck_with_prelude(src(non_exhaustive_regex)).is_err(),
        "single regex pattern arm must NOT mark match over Regex exhaustive"
    );

    // 7. Refutable `| raise () -> ...` arm MUST NOT discharge `raise :div-zero`.
    let refutable_cond_handle = r#"
handle do
    raise :div-zero 1
end with do
    | raise () -> 0
end
"#;
    let inferred = typecheck_with_prelude(src(refutable_cond_handle))
        .expect("refutable `raise ()` handle still typechecks with residual condition");
    assert!(
        inferred
            .effects
            .iter()
            .any(|e| e.is_condition()),
        "refutable `raise ()` arm must NOT statically discharge condition, got effects: {:?}",
        inferred.effects
    );
}

#[test]
fn effect_row_polymorphism_challenge_scenarios() {
    // 1. Closed-pure (`can ()`), exact (`can Ask`), and open (`can (Ask, ..e)`)
    //    effect rows plus covariant effect-row subtyping.
    let closed_pure_ok = r#"
effect Ask
effect Write

pure-inc :: (Int -> Int can ()) = x -> x + 1
pure-alt :: (Int -> Int) = x -> x + 2
run-pure = (f :: (() -> Int can ())) -> f ()

;; Calling pure `can ()` functions inside effectful blocks succeeds covariantly:
with-ask = () -> do
    a = Ask ()
    pure-inc a + pure-alt 0 + run-pure (-> 10)
end
handle (with-ask ()) with k do
    | Ask () -> k.resume 29
end
"#;
    let inferred_pure = typecheck_with_prelude(src(closed_pure_ok))
        .expect("closed-pure `can ()` annotations must typecheck");
    assert!(inferred_pure.effects.is_empty());
    let mut host = Host::new();
    assert_eq!(host.eval_str(closed_pure_ok).unwrap(), Data::Integer(42));

    // Rejects effectful body annotated `can ()`:
    let impure_body_rejected = r#"
effect Ask
bad :: (Int -> Int can ()) = x -> do
    Ask ()
    x
end
bad 1
"#;
    assert!(
        typecheck_with_prelude(src(impure_body_rejected)).is_err(),
        "effectful body annotated `can ()` must be rejected statically"
    );

    // Rejects passing effectful callback where `can ()` is required:
    let impure_arg_rejected = r#"
effect Ask
run-pure = (f :: (() -> Int can ())) -> f ()
run-pure (-> Ask ())
"#;
    assert!(
        typecheck_with_prelude(src(impure_arg_rejected)).is_err(),
        "effectful callback passed to `can ()` parameter must be rejected statically"
    );

    // Exact `can Ask` accepts pure `() -> 42` AND `() -> Ask ()`, rejects `() -> do Ask (); Write "x" end`:
    let exact_vs_open = r#"
effect Ask
effect Write

only-ask = (f :: (() -> Int can Ask)) -> handle (f ()) with k do
    | Ask () -> k.resume 10
end
open-ask = (f :: (() -> Int can (Ask, ..e))) -> handle (f ()) with k do
    | Ask () -> k.resume 20
end

pure-cb :: (() -> Int can ()) = () -> 1
a = only-ask pure-cb
b = only-ask (-> Ask ())
c = handle (open-ask (-> do
    Write "hi"
    Ask ()
end)) with k do
    | Write _ -> k.resume ()
end
a + b + c
"#;
    let inferred_exact = typecheck_with_prelude(src(exact_vs_open))
        .expect("exact `can Ask` and open `can (Ask, ..e)` must compose cleanly");
    assert!(inferred_exact.effects.is_empty());
    assert_eq!(host.eval_str(exact_vs_open).unwrap(), Data::Integer(31));

    let exact_rejects_extra = r#"
effect Ask
effect Write
only-ask = (f :: (() -> Int can Ask)) -> handle (f ()) with k do
    | Ask () -> k.resume 10
end
only-ask (-> do
    Write "extra"
    Ask ()
end)
"#;
    assert!(
        typecheck_with_prelude(src(exact_rejects_extra)).is_err(),
        "exact `can Ask` must reject a callback that also performs `Write`"
    );

    // Shared named row variable `(((Int -> Int can e), Int) -> Int can e)`:
    let named_row_var = r#"
effect Ask
apply-eff :: (((Int -> Int can e), Int) -> Int can e) = (f, x) -> f x
handle (apply-eff (n -> n + Ask (), 20)) with k do
    | Ask () -> k.resume 22
end
"#;
    let inferred_named = typecheck_with_prelude(src(named_row_var))
        .expect("named effect row variable `can e` must typecheck");
    assert!(inferred_named.effects.is_empty());
    assert_eq!(host.eval_str(named_row_var).unwrap(), Data::Integer(42));

    // 2. Challenge 1 addressed: monomorphic callbacks with exact closed rows
    //    do NOT get polluted when placed into a wider `[() -> Int can (Eff-A, Eff-B)]`
    //    list (covariant effect subtyping leaves `a`'s own row `can Eff-A` intact).
    let no_monomorphic_pollution = r#"
effect Eff-A
effect Eff-B

use-pair = (a :: (() -> Int can Eff-A), b :: (() -> Int can Eff-B)) -> do
    _callbacks :: List[() -> Int can (Eff-A, Eff-B)] = [a, b]
    a ()
end

handle do
    use-pair (-> Eff-A (), -> Eff-B ())
end with k do
    | Eff-A () -> k.resume 42
end
"#;
    let inferred_isolated = typecheck_with_prelude(src(no_monomorphic_pollution))
        .expect("covariant list placement must not pollute `a` with `Eff-B`");
    assert!(
        inferred_isolated.effects.is_empty(),
        "calling `a ()` after placing `[a, b]` into a wider list must have zero phantom Eff-B, got: {:?}",
        inferred_isolated.effects
    );
    assert_eq!(host.eval_str(no_monomorphic_pollution).unwrap(), Data::Integer(42));

    // Meanwhile, indexing back out of a homogeneous list of mixed-effect closures
    // still soundly carries both effects (fundamental law of homogeneous containers).
    let list_element_union = r#"
effect Eff-A
effect Eff-B

f-a = -> Eff-A ()
f-b = -> Eff-B ()

callbacks = [f-a, f-b]
handle do
    match callbacks do
        | [first-cb, .._] -> first-cb ()
        | [] -> 0
    end
end with k do
    | Eff-A () -> k.resume 42
end
"#;
    let inferred = typecheck_with_prelude(src(list_element_union))
        .expect("list of heterogeneous effectful closures checks with unified row");
    assert!(
        inferred.effects.iter().any(|e| e.name == "Eff-B"),
        "drawing an element back out of a homogeneous mixed-effect list must soundly carry Eff-B: {:?}",
        inferred.effects
    );
    assert_eq!(host.eval_str(list_element_union).unwrap(), Data::Integer(42));

    // 3. Challenge 2 FIXED (BOTH closed exact AND open polymorphic union backtracking):
    //    Checking `cb :: Cb-B` against `u :: Cb-A | Cb-B` rolls back branch 1 cleanly
    //    and matches `Cb-B` with ZERO phantom `Eff-A` pollution.
    let closed_union_no_conflation = r#"
effect Eff-A
effect Eff-B

type Cb-A = () -> Int can Eff-A
type Cb-B = () -> Int can Eff-B

use-cb = (cb :: Cb-B) -> do
    u :: Cb-A | Cb-B = cb
    cb ()
end

handle do
    use-cb (-> Eff-B ())
end with k do
    | Eff-B () -> k.resume 7
end
"#;
    let inferred_closed_u = typecheck_with_prelude(src(closed_union_no_conflation))
        .expect("exact closed effect union must check cleanly");
    assert!(
        inferred_closed_u.effects.is_empty(),
        "exact closed effect union must NOT leak Eff-A into cb, got: {:?}",
        inferred_closed_u.effects
    );
    assert_eq!(host.eval_str(closed_union_no_conflation).unwrap(), Data::Integer(7));

    let open_union_no_conflation = r#"
effect Eff-A
effect Eff-B

type Open-A = () -> Int can (Eff-A, ..e)
type Open-B = () -> Int can (Eff-B, ..e)

use-open = (cb :: Open-B) -> do
    u :: Open-A | Open-B = cb
    cb ()
end

handle do
    use-open (-> Eff-B ())
end with k do
    | Eff-B () -> k.resume 9
end
"#;
    let inferred_open_u = typecheck_with_prelude(src(open_union_no_conflation))
        .expect("open-row union with two-pass transactional backtracking must check cleanly");
    assert!(
        inferred_open_u.effects.is_empty(),
        "two-pass transactional backtracking must match Open-B without leaking Eff-A into cb, got: {:?}",
        inferred_open_u.effects
    );
    assert_eq!(host.eval_str(open_union_no_conflation).unwrap(), Data::Integer(9));
}
