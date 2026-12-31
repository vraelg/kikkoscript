//! Wave 8 integration tests covering:
//! - Deferred `BinOp::SmartMatch` (`~~`) polymorphic dispatch on unresolved `Ty::Var` RHS
//!   (Regex, Set, Map, pure & effectful predicates, `Int-Range`, `Spec`, custom `Accepts`,
//!   `handle` effect discharge, `==` fallback, separate compilation, and soundness rejections)
//! - Tightened compiler diagnostics from the 35-case buggy-script audit pass
//! - `kk doc` / `docgen` stdlib extraction for `prelude.kk` (`trait Arith`), `std-ii.kk`,
//!   `std-spec.kk`, and `std-stream.kk` (`to-sum`, `to-product`)

use std::sync::Arc;

use kikkoscript::{
    common::Data, extract_module_doc, render_module_markdown, typecheck_with_prelude, Host,
    Module, Source,
};

fn eval_kk(src: &str) -> Data {
    Host::new()
        .eval_str(src)
        .unwrap_or_else(|e| panic!("expected script to typecheck and run, got:\n{}", e))
}

fn eval_module(root_src: &str, siblings: &[(&str, &str)]) -> Data {
    let children: Vec<Module> = siblings
        .iter()
        .map(|(name, code)| {
            Module::from_parts(Source::named(code, &format!("{}.kk", name)), Vec::new())
                .with_name(*name)
        })
        .collect();
    let module = Module::from_parts(Source::named(root_src, "main.kk"), children);
    Host::new()
        .eval_module(&module)
        .unwrap_or_else(|e| panic!("expected multi-module program to compile and run, got:\n{}", e))
}

fn expect_type_err(src: &str) -> String {
    match typecheck_with_prelude(Source::source(src)) {
        Ok(ty) => panic!(
            "expected static error, but script typechecked as `{}`:\n{}",
            ty, src
        ),
        Err(err) => err.to_string(),
    }
}

// =============================================================================
// 1. Deferred BinOp::SmartMatch (`~~`) polymorphic dispatch
// =============================================================================

#[test]
fn deferred_smartmatch_higher_order_across_regex_set_map_pred_range_spec_and_custom() {
    let res = eval_kk(
        r#"
use std.pred.{ Accepts, in-range }
use std.spec.{ pred, matching }

record Div-By = { divisor :: Int }
impl Accepts for [Div-By, Int] do
    accepts = pat n -> (n mod pat.divisor) == 0
end

is-even = n -> (n mod 2) == 0
port-spec = matching :net/port "TCP port" (in-range 1 65535)
non-empty-spec = pred :text/non-empty "non-empty string" (s -> str-len s > 0)

r-regex = zip-with (a b -> a ~~ b) ["abc", "123", "xyz"] [/^ <[a..z]>+ $/, /^ \d+ $/, /^ \d+ $/]
r-set   = zip-with (a b -> a ~~ b) [:prod, :dev, :qa] [#{:prod, :staging}, #{:qa}, #{:qa}]
r-map   = zip-with (a b -> a ~~ b) [:a, :z] [{ :a 1, :b 2 }, { :b 2 }]
r-pred  = zip-with (a b -> a ~~ b) [2, 3, 4] [is-even, is-even, (n -> n > 3)]
r-range = zip-with (a b -> a ~~ b) [5, 25] [in-range 1 10, in-range 1 10]
r-spec  = zip-with (a b -> a ~~ b) [443, 0] [port-spec, port-spec]
r-str-s = zip-with (a b -> a ~~ b) ["ok", ""] [non-empty-spec, non-empty-spec]
r-cust  = zip-with (a b -> a ~~ b) [12, 13] [Div-By { divisor = 3 }, Div-By { divisor = 3 }]

(r-regex, r-set, r-map, r-pred, r-range, r-spec, r-str-s, r-cust)
"#,
    );

    let expected = Data::tuple(vec![
        Data::list(vec![Data::Boolean(true), Data::Boolean(true), Data::Boolean(false)]),
        Data::list(vec![Data::Boolean(true), Data::Boolean(false), Data::Boolean(true)]),
        Data::list(vec![Data::Boolean(true), Data::Boolean(false)]),
        Data::list(vec![Data::Boolean(true), Data::Boolean(false), Data::Boolean(true)]),
        Data::list(vec![Data::Boolean(true), Data::Boolean(false)]),
        Data::list(vec![Data::Boolean(true), Data::Boolean(false)]),
        Data::list(vec![Data::Boolean(true), Data::Boolean(false)]),
        Data::list(vec![Data::Boolean(true), Data::Boolean(false)]),
    ]);
    assert_eq!(res, expected);
}

#[test]
fn deferred_smartmatch_let_polymorphism_and_equality_fallback() {
    // Without `std.pred`, a polymorphic helper using `~~` falls back cleanly
    // to value equality across Int, String, and Fractional Rat decimals.
    let eq_only = eval_kk(
        r#"
zip-eq = xs ys -> zip-with (a b -> a ~~ b) xs ys
r-int = zip-eq [1, 2, 3] [1, 9, 3]
r-str = zip-eq ["hi", "bye"] ["hi", "no"]
r-rat = zip-eq [0.1, 0.2] [0.1, 0.3]
(r-int, r-str, r-rat)
"#,
    );
    assert_eq!(
        eq_only,
        Data::tuple(vec![
            Data::list(vec![Data::Boolean(true), Data::Boolean(false), Data::Boolean(true)]),
            Data::list(vec![Data::Boolean(true), Data::Boolean(false)]),
            Data::list(vec![Data::Boolean(true), Data::Boolean(false)]),
        ])
    );

    // With `std.pred.Accepts` in scope, a single unannotated `let`-bound
    // `zip-match` generalizes over `Accepts` and dispatches across multiple
    // unrelated matcher types in the same module.
    let poly = eval_kk(
        r#"
use std.pred.{ Accepts, in-range }

zip-match = xs ys -> zip-with (a b -> a ~~ b) xs ys

r1 = zip-match ["abc", "99"] [/^ <[a..z]>+ $/, /^ \d+ $/]
r2 = zip-match [5, 50] [in-range 1 10, in-range 1 10]
r3 = zip-match [:ok, :err] [#{:ok}, #{:ok}]
(r1, r2, r3)
"#,
    );
    assert_eq!(
        poly,
        Data::tuple(vec![
            Data::list(vec![Data::Boolean(true), Data::Boolean(true)]),
            Data::list(vec![Data::Boolean(true), Data::Boolean(false)]),
            Data::list(vec![Data::Boolean(true), Data::Boolean(false)]),
        ])
    );
}

#[test]
fn deferred_smartmatch_effectful_predicates_and_handle_discharge() {
    let res = eval_kk(
        r#"
use std.pred.{ Accepts }

effect Check-Threshold

record Dynamic-Min = { offset :: Int }
impl Accepts for [Dynamic-Min, Int] can Check-Threshold do
    accepts = pat n -> n >= (Check-Threshold () + pat.offset)
end

run-pure :: () -> (List[Bool], List[Bool]) can ()
run-pure = -> handle do
    a = zip-with (x p -> x ~~ p) [10, 4] [n -> n >= Check-Threshold (), n -> n >= Check-Threshold ()]
    b = zip-with (x p -> x ~~ p) [15, 11] [Dynamic-Min { offset = 2 }, Dynamic-Min { offset = 2 }]
    (a, b)
end with k do
    | Check-Threshold _ -> k.resume 10
end

run-pure ()
"#,
    );
    assert_eq!(
        res,
        Data::tuple(vec![
            Data::list(vec![Data::Boolean(true), Data::Boolean(false)]),
            Data::list(vec![Data::Boolean(true), Data::Boolean(false)]),
        ])
    );

    // Unhandled effect from deferred `~~` inside a `can ()` function must be rejected.
    let err = expect_type_err(
        r#"
effect Audit
bad :: () -> List[Bool] can ()
bad = -> zip-with (x p -> x ~~ p) [1] [n -> do
    Audit n
    n > 0
end]
"#,
    );
    assert!(
        err.contains("Effect mismatch") && err.contains("Audit"),
        "expected unhandled Audit effect error, got:\n{}",
        err
    );
}

#[test]
fn deferred_smartmatch_separate_compilation_equivalence() {
    let matcher_mod = r#"
use std.pred.{ Accepts }

@pub { check-pairs }

check-pairs = xs pats -> zip-with (a b -> a ~~ b) xs pats
"#;
    let main_mod = r#"
use std.pred.{ Accepts, in-range }
use matcher.{ check-pairs }

record Prefix = { p :: String }
impl Accepts for [Prefix, String] do
    accepts = pat s -> str-starts-with pat.p s
end

a = check-pairs ["hello", "world"] [/^ 'he' /, /^ 'he' /]
b = check-pairs [7, 99] [in-range 1 10, in-range 1 10]
c = check-pairs ["kk-lsp", "rustc"] [Prefix { p = "kk-" }, Prefix { p = "kk-" }]
(a, b, c)
"#;
    let res = eval_module(main_mod, &[("matcher", matcher_mod)]);
    assert_eq!(
        res,
        Data::tuple(vec![
            Data::list(vec![Data::Boolean(true), Data::Boolean(false)]),
            Data::list(vec![Data::Boolean(true), Data::Boolean(false)]),
            Data::list(vec![Data::Boolean(true), Data::Boolean(false)]),
        ])
    );
}

#[test]
fn deferred_smartmatch_rejects_mismatched_pattern_and_value_types_with_actionable_diagnostics() {
    let range_err = expect_type_err(
        r#"
use std.pred.{ in-range }
res = zip-with (a b -> a ~~ b) ["foo", "bar"] [in-range 1 10, in-range 2 20]
"#,
    );
    assert!(
        range_err.contains("accepts `Int`, not `String`")
            && range_err.contains("pass a value of type `Int`"),
        "unexpected Int-Range deferred ~~ error:\n{}",
        range_err
    );

    let rx_err = expect_type_err(
        r#"
res = zip-with (a b -> a ~~ b) [1, 2] [/foo/, /bar/]
"#,
    );
    assert!(
        rx_err.contains("cannot unify `Int` with `String`")
            && rx_err.contains("regex smartmatch `~~` requires a `String`"),
        "unexpected Regex deferred ~~ error:\n{}",
        rx_err
    );
}

// =============================================================================
// 2. Tightened Wave 8 compiler diagnostics
// =============================================================================

#[test]
fn wave8_diagnostics_cover_hybrid_traits_contracts_effects_modules_and_typos() {
    // 1. Unannotated `if` branch widening hint.
    let e_if = expect_type_err(r#"f = flag -> if flag do 42 else "nope" end"#);
    assert!(
        e_if.contains("annotate with `Int | String`"),
        "missing union opt-in hint:\n{}",
        e_if
    );

    // 2. Union passed to narrow parameter explains union subtype + narrowing guard.
    let e_union = expect_type_err(
        r#"
take-int :: Int -> Int
take-int = n -> n + 1
f :: (Int | String) -> Int
f = x -> take-int x
"#,
    );
    assert!(
        e_union.contains("union `Int | String` is not a subtype of `Int`")
            && e_union.contains("narrow with `if is-int"),
        "unexpected union narrowing error:\n{}",
        e_union
    );

    // 3. Explicit type annotation omitting required trait bound is rejected (no silent widening).
    let e_bound = expect_type_err(
        r#"
show-twice :: a -> String
show-twice = x -> to-string x ~ to-string x
"#,
    );
    assert!(
        e_bound.contains("Missing trait constraint `To-String`")
            && e_bound.contains("add `To-String[...] =>`"),
        "unexpected missing-bound error:\n{}",
        e_bound
    );

    // 4. `Arith` and `To-String` missing impl hints.
    let e_arith = expect_type_err(r#"x = sum ["a", "b"]"#);
    assert!(
        e_arith.contains("No `impl` of trait `Arith` for `String`")
            && e_arith.contains("Int`, `Rat`, and `Float"),
        "unexpected Arith error:\n{}",
        e_arith
    );
    let e_tostr = expect_type_err(r#"s = to-string (x -> x + 1)"#);
    assert!(
        e_tostr.contains("No `impl` of trait `To-String`") && e_tostr.contains("`inspect`"),
        "unexpected To-String error:\n{}",
        e_tostr
    );

    // 5. Incomplete `impl` lists all missing methods; unknown method suggests typo.
    let e_impl_missing = expect_type_err(
        r#"
record Box = { v :: Int }
impl Arith for Box do
    zero = Box { v = 0 }
    one = Box { v = 1 }
    add = a b -> Box { v = a.v + b.v }
end
"#,
    );
    assert!(
        e_impl_missing.contains("`sub`, `mul`"),
        "expected both missing methods `sub` and `mul`, got:\n{}",
        e_impl_missing
    );
    let e_impl_typo = expect_type_err(
        r#"
record Box = { v :: Int }
impl To-String for Box do
    to-strng = b -> to-string b.v
end
"#,
    );
    assert!(
        e_impl_typo.contains("did you mean `to-string`?"),
        "expected impl method typo hint:\n{}",
        e_impl_typo
    );

    // 6. `where` contract inside `can ()` explains `Condition`.
    let e_contract = expect_type_err(
        r#"
type Port = Int where n -> n >= 1 and n <= 65535
make-port :: Int -> Port can ()
make-port = n -> n
"#,
    );
    assert!(
        e_contract.contains("Effect mismatch: unhandled effect(s) `<Condition>`")
            && e_contract.contains(":std/contract-failed"),
        "expected where-contract Condition hint:\n{}",
        e_contract
    );

    // 7. `effect Name :: ...` gives a targeted syntax hint.
    let e_eff_sig = expect_type_err("effect Ask-Host :: () -> String\n");
    assert!(
        e_eff_sig.contains("write `effect Ask-Host`")
            && e_eff_sig.contains("effect Ask-Host = (Eff1, Eff2)"),
        "expected effect signature hint:\n{}",
        e_eff_sig
    );

    // 8. Private `use` lists `@pub` exports; member typo hides `__*` and suggests closest field.
    let e_pub = expect_type_err(
        r#"
m = module do
    @pub { public-fn }
    secret-fn = x -> x + 1
    public-fn = x -> secret-fn x
end
use m.{ secret-fn }
secret-fn 1
"#,
    );
    assert!(
        e_pub.contains("exported by `m`: `public-fn`") && e_pub.contains("@pub"),
        "expected @pub export list hint:\n{}",
        e_pub
    );
    let e_field = expect_type_err(
        r#"
m = module do
    @pub { compute-total }
    compute-total = x -> x * 2
end
m.compute-totl 5
"#,
    );
    assert!(
        e_field.contains("did you mean `compute-total`?") && !e_field.contains("__"),
        "expected member typo hint without synthetic fields:\n{}",
        e_field
    );

    // 9. Unbound prelude typo suggests `filter` even under separate compilation.
    let e_var = expect_type_err("xs = fliter (n -> n > 0) [1, -2, 3]\n");
    assert!(
        e_var.contains("Variable `fliter` referenced before assignment")
            && e_var.contains("did you mean `filter`?"),
        "expected prelude typo suggestion `filter`, got:\n{}",
        e_var
    );
}

// =============================================================================
// 3. `kk doc` / `docgen` stdlib extraction verification
// =============================================================================

#[test]
fn docgen_cleanly_renders_prelude_arith_std_ii_std_spec_and_std_stream() {
    let cases: &[(&str, &str, &[&str])] = &[
        (
            "crates/kikkoscript/src/prelude.kk",
            include_str!("../../src/prelude.kk"),
            &["### `Arith`", "| `zero` |", "| `one` |", "| `add` |", "| `sub` |", "| `mul` |"],
        ),
        (
            "crates/kikkoscript/src/std-ii.kk",
            include_str!("../../src/std-ii.kk"),
            &["### `II`", "module { ii }", "std.ii.parse", "std.ii.stringify"],
        ),
        (
            "crates/kikkoscript/src/std-spec.kk",
            include_str!("../../src/std-spec.kk"),
            &["### `Spec`", "module { spec }", "std.spec.validate", "std.spec.explain-data"],
        ),
        (
            "crates/kikkoscript/src/std-stream.kk",
            include_str!("../../src/std-stream.kk"),
            &[
                "### `Stream-Step`",
                "module { stream }",
                "std.stream.to-sum",
                "std.stream.to-product",
                "Arith",
            ],
        ),
    ];

    for (path, content, required) in cases {
        let doc = extract_module_doc(Arc::clone(&Source::named(content, path)));
        assert!(
            doc.diagnostics.is_empty(),
            "expected zero docgen diagnostics for {}, got {:?}",
            path,
            doc.diagnostics
        );
        let md = render_module_markdown(&doc);
        assert!(
            !md.contains("__contract_") && !md.contains("__impl_"),
            "synthetic compiler fields leaked in docgen output for {}",
            path
        );
        for needle in *required {
            assert!(
                md.contains(needle),
                "expected `{}` in rendered docs for {}, got excerpt:\n{}",
                needle,
                path,
                &md[..md.len().min(1200)]
            );
        }
    }
}

// =============================================================================
// 4. Wave 8 Round-1 Adversarial Audit Regressions (C1, C2, H1, H2, H3, M5, M6)
// =============================================================================

#[test]
fn wave8_r1_audit_c1_partially_generalized_wanted_cannot_escape_explicit_annotation() {
    // C1a: Partial trait constraint `Secret (a, Int)` must NOT escape `forge :: a -> Int -> Int`.
    let e1 = expect_type_err(
        r#"
trait Secret[a, b] = do
    reveal :: a -> b -> Int
end
forge :: a -> Int -> Int
forge = x n -> reveal x n

record Key = { k :: Int }
impl Secret for [Key, Int] do
    reveal = key n -> key.k + n
end

boom = forge "NOT A KEY" 1
"#,
    );
    assert!(
        e1.contains("Missing trait constraint `Secret`"),
        "expected C1 missing Secret constraint rejection, got:\n{}",
        e1
    );

    // C1b: `To-String[List[a]]` under `show-list :: List[a] -> String` must also be rejected.
    let e2 = expect_type_err(
        r#"
show-list :: List[a] -> String
show-list = xs -> to-string xs
"#,
    );
    assert!(
        e2.contains("Missing trait constraint `To-String`"),
        "expected C1 missing To-String constraint rejection, got:\n{}",
        e2
    );
}

#[test]
fn wave8_r1_audit_c2_intersection_arms_reject_conflicting_smartmatch_dispatch() {
    // C2a: Equality arm + Accepts arm must be rejected.
    let e1 = expect_type_err(
        r#"
use std.pred.{ Accepts, in-range }
f :: Int -> Bool
f :: Int-Range -> Bool
f = p -> 5 ~~ p
f 5
"#,
    );
    assert!(
        e1.contains("Conflicting smartmatch `~~` dispatch"),
        "expected C2 conflicting smartmatch dispatch error (eq then Accepts), got:\n{}",
        e1
    );

    // C2b: Reversed order (Accepts arm + equality arm) must also be rejected.
    let e2 = expect_type_err(
        r#"
use std.pred.{ Accepts, in-range }
f :: Int-Range -> Bool
f :: Int -> Bool
f = p -> 5 ~~ p
f (in-range 1 10)
"#,
    );
    assert!(
        e2.contains("Conflicting smartmatch `~~` dispatch"),
        "expected C2 conflicting smartmatch dispatch error (Accepts then eq), got:\n{}",
        e2
    );

    // C2c: Two distinct Accepts impls on the same `~~` site must be rejected.
    let e3 = expect_type_err(
        r#"
use std.pred.{ Accepts, in-range }
use std.spec.{ is-valid }
f :: Int-Range -> Bool
f :: Spec[Int] -> Bool
f = p -> 5 ~~ p
f (in-range 1 10)
"#,
    );
    assert!(
        e3.contains("Conflicting smartmatch `~~` dispatch"),
        "expected C2 conflicting smartmatch dispatch error (two Accepts), got:\n{}",
        e3
    );

    // Positive control: runtime-dispatched native `Opcode::SmartMatch` across
    // stacked `String -> Bool` / `Regex -> Bool` has zero static conflict and works cleanly.
    let ok = eval_kk(
        r#"
f :: String -> Bool
f :: Regex -> Bool
f = p -> "hello" ~~ p
(f "hello", f "nope", f /^ 'he' /)
"#,
    );
    assert_eq!(
        ok,
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
        ])
    );
}

#[test]
fn wave8_r1_audit_h1_h2_local_effect_escape_and_host_effect_sig_via_deferred_smartmatch() {
    // H1: Escaping block-local effect via outer deferred `~~` must be rejected.
    let e1 = expect_type_err(
        r#"
f = p -> 1 ~~ p
do
    effect Secret
    _ = f (x -> do
        Secret ()
        true
    end)
    ()
end
"#,
    );
    assert!(
        e1.contains("escapes its declaring scope"),
        "expected H1 local effect escape rejection, got:\n{}",
        e1
    );

    // H1 positive control: handling the local effect inside the declaring block still works.
    let ok = eval_kk(
        r#"
do
    effect Secret
    f = p -> 1 ~~ p
    handle (f (x -> do
        Secret ()
        x == 1
    end)) with k do
        | Secret _ -> k.resume ()
    end
end
"#,
    );
    assert_eq!(ok, Data::Boolean(true));

    // H2: Host effect signature verification must catch mismatched payload
    // propagated via top-level deferred `~~`.
    struct AuditMsg(#[allow(dead_code)] String);
    impl kikkoscript::Inject for AuditMsg {
        fn ty() -> kikkoscript::Ty {
            kikkoscript::Ty::String
        }
        fn serialize(v: Self) -> Data {
            String::serialize(v.0)
        }
        fn deserialize(data: Data) -> Option<Self> {
            String::deserialize(data).map(AuditMsg)
        }
    }
    impl kikkoscript::EffectType for AuditMsg {
        const NAME: &'static str = "Audit-Msg";
    }
    let mut host = Host::new().on_effect::<AuditMsg, (), _>(|_| Ok(()));
    let err = host
        .eval_str(
            r#"
effect Audit-Msg
f = p -> 1 ~~ p
f (x -> do
    Audit-Msg x
    true
end)
"#,
        )
        .expect_err("expected H2 host effect signature mismatch on deferred ~~");
    let msg = err.to_string();
    assert!(
        msg.contains("Type mismatch") || msg.contains("Audit-Msg") || msg.contains("String"),
        "unexpected H2 host effect error:\n{}",
        msg
    );
}

#[test]
fn wave8_r1_audit_h3_m5_m6_outer_var_explicit_ann_impl_local_and_multi_accepts() {
    // H3a: Outer-scope variable `p` must bubble out of explicitly annotated `f :: Int -> Bool`.
    let r1 = eval_kk(
        r#"
use std.pred.{ Accepts, in-range }
check = p -> do
    f :: Int -> Bool
    f = x -> x ~~ p
    f 5
end
check (in-range 1 10)
"#,
    );
    assert_eq!(r1, Data::Boolean(true));

    // H3b: Outer-scope variable `p` inside a binding with an unrelated explicit bound.
    let r2 = eval_kk(
        r#"
use std.pred.{ Accepts, in-range }
check = p -> do
    f :: To-String[a] => a -> Bool
    f = x -> do
        _ = to-string x
        5 ~~ p
    end
    f 1
end
check (in-range 1 10)
"#,
    );
    assert_eq!(r2, Data::Boolean(true));

    // H3c: Explicit `Accepts[b, a] => a -> b -> Bool` succeeds; omitting `Accepts` is rejected.
    let r3 = eval_kk(
        r#"
use std.pred.{ Accepts, in-range }
match-with :: Accepts[b, a] => a -> b -> Bool
match-with = x p -> x ~~ p
(match-with 5 (in-range 1 10), match-with 50 (in-range 1 10))
"#,
    );
    assert_eq!(
        r3,
        Data::tuple(vec![Data::Boolean(true), Data::Boolean(false)])
    );

    let e3 = expect_type_err(
        r#"
use std.pred.{ Accepts }
bad-match :: a -> b -> Bool
bad-match = x p -> x ~~ p
"#,
    );
    assert!(
        e3.contains("Missing trait constraint `Accepts`"),
        "expected H3 missing Accepts rejection, got:\n{}",
        e3
    );

    // M6: Concrete pattern with multiple `impl Accepts` defers when LHS is unbound `Ty::Var`.
    let r4 = eval_kk(
        r#"
use std.pred.{ Accepts }
record Wild = { ok :: Bool }
impl Accepts for [Wild, Int] do
    accepts = w n -> w.ok and n > 0
end
impl Accepts for [Wild, String] do
    accepts = w s -> w.ok and str-len s > 0
end
w = Wild { ok = true }
f = x -> x ~~ w
g = s -> s ~~ w
(f 5, f 0, g "hi", g "")
"#,
    );
    assert_eq!(
        r4,
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
        ])
    );
}

// =============================================================================
// 5. Wave 8 Round-2 Adversarial Audit Regressions (R2-C1, R2-C2)
// =============================================================================

#[test]
fn wave8_r2_audit_c1_intersection_arms_reject_deferred_smartmatch_dispatch() {
    // R2-C1a: Higher-order deferred `~~` inside `zip-with` with conflicting
    // intersection arms must be rejected in both arm orders.
    let e1 = expect_type_err(
        r#"
use std.pred.{ Accepts, in-range }
f :: Int -> List[Bool]
f :: Int-Range -> List[Bool]
f = p -> zip-with (a b -> a ~~ b) [5] [p]
f 5
"#,
    );
    assert!(
        e1.contains("Conflicting smartmatch `~~` dispatch across intersection arms"),
        "expected R2-C1 conflict error (Int & Int-Range), got:\n{}",
        e1
    );

    let e2 = expect_type_err(
        r#"
use std.pred.{ Accepts, in-range }
f :: Int-Range -> List[Bool]
f :: Int -> List[Bool]
f = p -> zip-with (a b -> a ~~ b) [5] [p]
f (in-range 1 10)
"#,
    );
    assert!(
        e2.contains("Conflicting smartmatch `~~` dispatch across intersection arms"),
        "expected R2-C1 conflict error (Int-Range & Int), got:\n{}",
        e2
    );

    // R2-C1b: Inner helper `g = q -> 5 ~~ q` bubbling deferred `~~` across
    // conflicting intersection arms must also be rejected in both orders.
    let e3 = expect_type_err(
        r#"
use std.pred.{ Accepts, in-range }
f :: Int -> Bool
f :: Int-Range -> Bool
f = p -> do
    g = q -> 5 ~~ q
    g p
end
f 5
"#,
    );
    assert!(
        e3.contains("Conflicting smartmatch `~~` dispatch across intersection arms"),
        "expected R2-C1 inner helper conflict error, got:\n{}",
        e3
    );

    let e4 = expect_type_err(
        r#"
use std.pred.{ Accepts, in-range }
f :: Int-Range -> Bool
f :: Int -> Bool
f = p -> do
    g = q -> 5 ~~ q
    g p
end
f (in-range 1 10)
"#,
    );
    assert!(
        e4.contains("Conflicting smartmatch `~~` dispatch across intersection arms"),
        "expected R2-C1 reversed inner helper conflict error, got:\n{}",
        e4
    );
}

#[test]
fn wave8_r2_audit_c2_speculative_union_rollback_preserves_deferred_smartmatch() {
    // R2-C2a: Candidate 1 of union check runs `check_no_escaping_local_effects`
    // inside a speculative trail and then rolls back; `f`'s deferred `5 ~~ p`
    // must NOT be lost, so Candidate 2 (`String -> Int`) must reject `5 ~~ p`
    // where `p :: String` (and `f "oops"` must never compile).
    let e1 = expect_type_err(
        r#"
use std.pred.{ Accepts, in-range }
f = p -> 5 ~~ p
g :: (Int-Range -> String) | (String -> Int)
g = x -> do
    _ = do
        effect Dummy
        _ = f x
        ()
    end
    1
end
f "oops"
"#,
    );
    assert!(
        e1.contains("cannot unify `Int` with `String`")
            || e1.contains("cannot unify `String` with `Int`")
            || e1.contains("cannot unify Int with String")
            || e1.contains("cannot unify String with Int"),
        "expected R2-C2 type rejection for `5 ~~ p` with `p :: String`, got:\n{}",
        e1
    );

    // R2-C2b: When Candidate 1 rolls back and Candidate 2 succeeds with `Int-Range`,
    // `f`'s deferred `5 ~~ p` must still elaborate to `Accepts (Int-Range, Int)`.
    let r2 = eval_kk(
        r#"
use std.pred.{ Accepts, in-range }
f = p -> 5 ~~ p
g :: (Int-Range -> String) | (Int-Range -> Int)
g = x -> do
    _ = do
        effect Dummy
        _ = f x
        ()
    end
    1
end
(f (in-range 1 10), f (in-range 10 20))
"#,
    );
    assert_eq!(
        r2,
        Data::tuple(vec![Data::Boolean(true), Data::Boolean(false)])
    );
}

