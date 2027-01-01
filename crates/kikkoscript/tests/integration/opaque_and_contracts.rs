//! End-to-end verification of `opaque type` / `opaque record` module sealing
//! and Nickel-style boundary contract types (`type Name [a ...] = Base where pred-or-regex`,
//! `[opaque] record Name [a ...] = { ... } where pred`).

use kikkoscript::{
    format_source, typecheck_source, typecheck_with_prelude, Data, Host, Session, Source,
};

fn src(code: &str) -> std::sync::Arc<Source> {
    Source::source(code)
}

fn eval_with_prelude(code: &str) -> Result<Data, String> {
    let mut host = Host::new().with_prelude(true);
    host.eval_str(code).map_err(|e| e.to_string())
}

// =============================================================================
// Part 1: `opaque type` in `mod` / `use`
// =============================================================================

#[test]
fn opaque_adt_transparent_inside_mod_and_sealed_outside() {
    let good = r#"
ids = module do
    @pub { User-Id, make, raw }
    opaque type User-Id = | User-Id Int
    make = (n :: Int) -> User-Id n
    raw = (u :: User-Id) -> match u do
        | User-Id n -> n
    end
end
use ids.{ User-Id, make, raw }
u :: User-Id = make 42
raw u
"#;
    let ty = typecheck_with_prelude(src(good)).expect("valid opaque ADT usage must typecheck");
    assert_eq!(ty.to_string(), "Int");
    assert_eq!(eval_with_prelude(good).unwrap(), Data::Integer(42));

    // External construction must be rejected statically.
    let bad_ctor = r#"
ids = module do
    @pub { User-Id, make }
    opaque type User-Id = | User-Id Int
    make = (n :: Int) -> User-Id n
end
use ids.{ User-Id }
User-Id 99
"#;
    let err = typecheck_with_prelude(src(bad_ctor))
        .expect_err("constructing opaque ADT outside its defining module must fail");
    assert!(
        err.to_string().contains("opaque type `User-Id`")
            || err.to_string().contains("Unknown constructor `User-Id`"),
        "expected opaque error, got: {}",
        err
    );

    // External pattern matching on internal constructor must also be rejected.
    let bad_match = r#"
ids = module do
    @pub { User-Id, make }
    opaque type User-Id = | User-Id Int
    make = (n :: Int) -> User-Id n
end
use ids.{ User-Id }
u = ids.make 7
match u do
    | User-Id n -> n
end
"#;
    let err = typecheck_with_prelude(src(bad_match))
        .expect_err("pattern-matching opaque ADT constructor outside defining module must fail");
    assert!(
        err.to_string().contains("opaque type `User-Id`")
            || err.to_string().contains("Unknown constructor `User-Id`"),
        "expected opaque match error, got: {}",
        err
    );

    // External catch-all match works without leaking internal constructors.
    let ok_wildcard = r#"
ids = module do
    @pub { User-Id, make, raw }
    opaque type User-Id = | User-Id Int
    make = (n :: Int) -> User-Id n
    raw = (u :: User-Id) -> match u do | User-Id n -> n end
end
u = ids.make 11
match u do
    | x -> ids.raw x
end
"#;
    assert_eq!(eval_with_prelude(ok_wildcard).unwrap(), Data::Integer(11));

    // External construction inside a bidirectional union check must also be blocked.
    let bad_bidir_ctor = r#"
ids = module do
    @pub { User-Id, make }
    opaque type User-Id = | User-Id Int
    make = (n :: Int) -> User-Id n
end
use ids.{ User-Id }
x :: User-Id | Int = User-Id 5
x
"#;
    let err = typecheck_with_prelude(src(bad_bidir_ctor))
        .expect_err("opaque ADT ctor must remain blocked inside bidirectional union checking");
    assert!(
        err.to_string().contains("opaque type `User-Id`")
            || err.to_string().contains("Unknown constructor `User-Id`"),
        "expected opaque error, got: {}",
        err
    );
}

#[test]
fn constructorless_opaque_type_aliases_and_contracts_are_rejected() {
    for (label, code) in [
        ("opaque alias", "opaque type Secret = Int\n0\n"),
        (
            "opaque parametric alias",
            "opaque type Box[a] = a\n0\n",
        ),
        (
            "opaque contract",
            "opaque type Port = Int where p -> p > 0\n0\n",
        ),
        (
            "opaque regex contract",
            "opaque type Zip = String where /^ \\d ** 5 $/\n0\n",
        ),
        (
            "opaque alias inside mod",
            "m = module do\n    @pub { Secret }\n    opaque type Secret = Int\nend\n0\n",
        ),
        (
            "opaque contract inside mod",
            "m = module do\n    @pub { Port }\n    opaque type Port = Int where p -> p > 0\nend\n0\n",
        ),
    ] {
        let err = typecheck_with_prelude(src(code))
            .expect_err(&format!("{label} must be rejected"));
        let msg = err.to_string();
        assert!(
            msg.contains("must declare at least one `|` constructor"),
            "{label}: expected explicit constructor parse error, got: {msg}"
        );
    }

    // Explicit-constructor `opaque type`, `opaque record ... where ...`, and
    // transparent `type` alias / contract all continue working seamlessly.
    let ok = r#"
type Alias = Int
type Pos = Int where x -> x > 0
box-mod = module do
    @pub { Box, wrap, unwrap }
    opaque type Box[a] = | Box a
    wrap :: a -> Box[a]
    wrap = x -> Box x
    unwrap :: Box[a] -> a
    unwrap = b -> match b do | Box x -> x end
end
net = module do
    @pub { Port, make, raw }
    opaque record Port = { value :: Int } where p -> p.value >= 1
    make :: Int -> Port can Condition
    make = n -> Port { value = n }
    raw :: Port -> Int
    raw = p -> p.value
end
use box-mod.{ Box, wrap, unwrap }
use net.{ Port, make, raw }
a :: Alias = 10
p :: Pos = 5
b :: Box[Int] = wrap a
port :: Port = make 443
unwrap b + p + raw port
"#;
    assert_eq!(eval_with_prelude(ok).unwrap(), Data::Integer(458));

    // External constructor use on `opaque type Box[a] = | Box a` is rejected.
    let bad_box = r#"
box-mod = module do
    @pub { Box, wrap }
    opaque type Box[a] = | Box a
    wrap = x -> Box x
end
use box-mod.{ Box }
Box 1
"#;
    assert!(
        typecheck_with_prelude(src(bad_box)).is_err(),
        "external construction of opaque type Box must be rejected"
    );

    // External construction of `opaque record Port` is rejected.
    let bad_port = r#"
net = module do
    @pub { Port, make }
    opaque record Port = { value :: Int } where p -> p.value >= 1
    make :: Int -> Port can Condition
    make = n -> Port { value = n }
end
use net.{ Port }
Port { value = 80 }
"#;
    assert!(
        typecheck_with_prelude(src(bad_port)).is_err(),
        "external construction of opaque record Port must be rejected"
    );
}

#[test]
fn opaque_adt_nominal_sealing_and_traits() {
    let good = r#"
emails = module do
    @pub { Email, make, upper-domain, raw }
    opaque type Email = | Email String
    make :: (String -> Email) = s -> Email s
    upper-domain = (e :: Email) -> match e do
        | Email s -> str-upper (s ~ ".ok")
    end
    raw :: (Email -> String) = e -> match e do
        | Email s -> s
    end
end
use emails.{ Email, make, upper-domain, raw }

trait Describe[a] = do
    describe :: a -> String
end
impl Describe for String = do
    describe = s -> "str:" ~ s
end
impl Describe for Email = do
    describe = e -> "email:" ~ raw e
end

e = make "a@b.c"
(describe "plain", describe e, upper-domain e)
"#;
    let ty = typecheck_with_prelude(src(good))
        .expect("opaque ADT with distinct trait impl must typecheck");
    assert_eq!(ty.to_string(), "(String, String, String)");
    assert_eq!(
        eval_with_prelude(good).unwrap(),
        Data::tuple(vec![
            Data::string("str:plain"),
            Data::string("email:a@b.c"),
            Data::string("A@B.C.OK"),
        ])
    );

    // Forging an Email from raw String outside `emails` must fail.
    let bad_forge = r#"
emails = module do
    @pub { Email, make }
    opaque type Email = | Email String
    make :: (String -> Email) = s -> Email s
end
use emails.{ Email }
bad :: Email = "raw@example.com"
bad
"#;
    let err = typecheck_with_prelude(src(bad_forge))
        .expect_err("forging opaque ADT outside defining module must fail");
    assert!(
        err.to_string().contains("Email") && err.to_string().contains("String"),
        "expected Email vs String error, got: {}",
        err
    );

    // Treating sealed opaque Email as raw String outside `emails` must fail.
    let bad_unseal = r#"
emails = module do
    @pub { Email, make }
    opaque type Email = | Email String
    make :: (String -> Email) = s -> Email s
end
e = emails.make "a@b.c"
str-len e
"#;
    let err = typecheck_with_prelude(src(bad_unseal))
        .expect_err("calling String function on sealed opaque Email must fail");
    assert!(
        err.to_string().contains("Email") && err.to_string().contains("String"),
        "expected Email vs String error, got: {}",
        err
    );

    // Using `~` on sealed opaque Email outside `emails` must fail.
    let bad_add = r#"
emails = module do
    @pub { Email, make }
    opaque type Email = | Email String
    make :: (String -> Email) = s -> Email s
end
e = emails.make "a@b.c"
e ~ "x"
"#;
    assert!(
        typecheck_with_prelude(src(bad_add)).is_err(),
        "String concatenation `~` must reject sealed opaque Email outside defining module"
    );
}

#[test]
fn opaque_parametric_adt_respects_covariant_and_contravariant_variance() {
    let ok_covariant = r#"
boxes = module do
    @pub { Boxed, wrap }
    opaque type Boxed[a] = | Boxed List[a]
    wrap :: (a -> Boxed[a]) = x -> Boxed [x]
end
use boxes.{ Boxed }
b :: Boxed[Int | String] = boxes.wrap 42
b
"#;
    typecheck_with_prelude(src(ok_covariant))
        .expect("covariant opaque ADT `Boxed[a] = | Boxed List[a]` must allow Boxed[Int] <: Boxed[Int | String]");

    let bad_contravariant = r#"
sinks = module do
    @pub { Sink, make }
    opaque type Sink[a] = | Sink (a -> Int)
    make :: ((a -> Int) -> Sink[a]) = f -> Sink f
end
use sinks.{ Sink }
s :: Sink[Int] = sinks.make (n -> n + 1)
bad :: Sink[Int | String] = s
bad
"#;
    assert!(
        typecheck_with_prelude(src(bad_contravariant)).is_err(),
        "contravariant opaque ADT `Sink a = | Sink (a -> Int)` must reject Sink Int <: Sink (Int | String)"
    );
}

// =============================================================================
// Part 2: Nickel-Style Boundary Contract Types (`where`)
// =============================================================================

#[test]
fn boundary_contract_predicates_and_raku_regexes_enforce_and_recover() {
    let code = r#"
type Port = Int where n -> n >= 1 and n <= 65535
type Zip = String where /^ \d ** 5 $/
type Code = String where /\h+ \d+ '.'/
record Range = { lo :: Int, hi :: Int } where r -> r.lo <= r.hi

p :: Port = 8080
z :: Zip = "94107"
c :: Code = "   42."
rng :: Range = Range { lo = 1, hi = 10 }

recovered = handle do
    bad :: Port = 70000
    bad
end with k do
    | raise :std/contract-failed info if is-record info -> do
        m = record-to-map info
        match (map-get "contract" m, map-get "value" m) do
            | (Some "Port", Some 70000) -> k.restart :use-value 443
            | _                         -> k.restart :use-value 80
        end
    end
end

recovered-zip = handle do
    ("nope" :: Zip)
end with k do
    | raise :std/contract-failed info if is-record info -> do
        m = record-to-map info
        match (map-get "contract" m, map-get "value" m) do
            | (Some "Zip", Some "nope") -> k.restart :use-value "00000"
            | _                         -> k.restart :use-value "99999"
        end
    end
end

(p + 1, z, c, rng.hi - rng.lo, recovered, recovered-zip)
"#;
    let ty = typecheck_with_prelude(src(code)).expect("boundary contracts must typecheck");
    assert_eq!(
        ty.to_string(),
        "(Int, String, String, Int, Int, String) can Condition"
    );
    let val = eval_with_prelude(code).expect("boundary contracts must evaluate");
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::Integer(8081),
            Data::string("94107"),
            Data::string("   42."),
            Data::Integer(9),
            Data::Integer(443),
            Data::string("00000"),
        ])
    );

    // Unhandled violation raises :std/contract-failed condition.
    let unhandled_code = r#"
type Code = String where /\h+ \d+ '.'/
bad :: Code = "abc"
bad
"#;
    let err = eval_with_prelude(unhandled_code)
        .expect_err("violating regex contract without handler must raise :std/contract-failed");
    assert!(
        err.contains(":std/contract-failed") && err.contains("Code"),
        "expected :std/contract-failed for Code, got: {}",
        err
    );
}

#[test]
fn boundary_contract_enforced_at_functions_mut_destruct_adt_ctors_and_chains() {
    let code = r#"
type Positive = Int where n -> n > 0
type Port = Positive where n -> n <= 65535
type Http-Port = Port
type Non-Empty-List[a] = List[a] where xs -> count xs > 0
type Endpoint = | Endpoint Port

connect = (p :: Port) -> "http://localhost:" ~ to-string p
make-port :: Int -> Port can Condition = n -> n
curried :: Port -> (Http-Port -> Int can Condition) can Condition = a -> b -> a + b
first-item = (xs :: Non-Empty-List[Int]) -> match xs do
    | [h, .._] -> h
    | [] -> 0
end

;; 1. Function parameter & return boundaries
ok1 = connect 8080
ok2 = make-port 443
ok3 = curried 80 443
ok4 = first-item [10, 20]

;; 2. Chained contract order: Positive runs before Port on -5, Port fails on 70000
chain-neg = handle do
    x :: Port = -5
    x
end with k do
    | raise :std/contract-failed info if is-record info ->
        k.restart :use-value (match map-get "contract" (record-to-map info) do | Some "Positive" -> 1 | _ -> 2 end)
end
chain-hi = handle do
    x :: Port = 70000
    x
end with k do
    | raise :std/contract-failed info if is-record info ->
        k.restart :use-value (match map-get "contract" (record-to-map info) do | Some "Port" -> 3 | _ -> 4 end)
end

;; 3. `mut` binding reassignment enforces the declared contract
mut-res = handle do
    mut p :: Port = 8080
    p := 99999
    p
end with k do
    | raise :std/contract-failed info if is-record info ->
        k.restart :use-value (match map-get "contract" (record-to-map info) do | Some "Port" -> 8081 | _ -> 0 end)
end

;; 4. Compound destructuring enforces inline typed contracts
destruct-res = handle do
    (a :: Port, b :: Positive) = (80, -3)
    a + b
end with k do
    | raise :std/contract-failed info if is-record info ->
        k.restart :use-value (match map-get "contract" (record-to-map info) do | Some "Positive" -> 7 | _ -> 0 end)
end

;; 5. ADT constructor payload (both direct call and first-class `map`)
ep1 = Endpoint 8080
ep-bad = handle do
    Endpoint 0
end with k do
    | raise :std/contract-failed info if is-record info ->
        k.restart :use-value (match map-get "contract" (record-to-map info) do | Some "Positive" -> 443 | _ -> 0 end)
end
ep-mapped = handle do
    map Endpoint [80, 70000]
end with k do
    | raise :std/contract-failed info if is-record info ->
        k.restart :use-value (match map-get "contract" (record-to-map info) do | Some "Port" -> 443 | _ -> 0 end)
end

ep-num = e -> match e do | Endpoint n -> n end
(ok1, ok2, ok3, ok4, chain-neg, chain-hi, mut-res, destruct-res, ep-num ep1, ep-num ep-bad, map ep-num ep-mapped)
"#;
    let val = eval_with_prelude(code).expect("all contract boundary sites must work");
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::string("http://localhost:8080"),
            Data::Integer(443),
            Data::Integer(523),
            Data::Integer(10),
            Data::Integer(1),
            Data::Integer(3),
            Data::Integer(8081),
            Data::Integer(87),
            Data::Integer(8080),
            Data::Integer(443),
            Data::list(vec![Data::Integer(80), Data::Integer(443)]),
        ])
    );
}

#[test]
fn opaque_boundary_contract_enforces_at_mod_boundary_and_keeps_external_consumers_pure() {
    let code = r#"
net = module do
    @pub { Port, make, raw }
    opaque record Port = { value :: Int } where p -> p.value >= 1 and p.value <= 65535
    make :: (Int -> Port can Condition) = n -> Port { value = n }
    raw :: (Port -> Int can ()) = p -> p.value
end
use net.{ Port, make, raw }

;; External consumer of sealed opaque `Port` is strictly pure `can ()` because
;; every `Port` was already validated inside `net.make`.
format-port :: (Port -> String can ()) = p -> ":" ~ to-string (raw p)

p = make 8080
bad-fallback = handle do
    make 99999
end with do
    | raise :std/contract-failed info if is-record info ->
        match map-get "contract" (record-to-map info) do
            | Some "Port" -> make 443
            | _           -> make 80
        end
end
(format-port p, format-port bad-fallback)
"#;
    let ty = typecheck_with_prelude(src(code))
        .expect("opaque record boundary contract with pure `can ()` external consumer must typecheck");
    assert_eq!(ty.to_string(), "(String, String) can Condition");
    assert_eq!(
        eval_with_prelude(code).unwrap(),
        Data::tuple(vec![Data::string(":8080"), Data::string(":443")])
    );

    // Forging an opaque record contract outside `net` must be rejected statically.
    let bad_forge = r#"
net = module do
    @pub { Port, make }
    opaque record Port = { value :: Int } where p -> p.value >= 1 and p.value <= 65535
    make :: (Int -> Port can Condition) = n -> Port { value = n }
end
use net.{ Port }
bad :: Port = Port { value = 8080 }
bad
"#;
    assert!(
        typecheck_with_prelude(src(bad_forge)).is_err(),
        "forging opaque record contract `Port` outside defining module must fail statically"
    );

    // Transparent (non-opaque) contract exported from `mod` works outside `mod` too.
    let mod_transparent = r#"
net = module do
    @pub { Port, default-port }
    type Port = Int where n -> n >= 1 and n <= 65535
    default-port :: Port = 8080
end
use net.{ Port }
recovered = handle do
    bad :: Port = 0
    bad
end with k do
    | raise :std/contract-failed info if is-record info ->
        k.restart :use-value (match map-get "contract" (record-to-map info) do | Some "Port" -> net.default-port | _ -> 1 end)
end
recovered
"#;
    assert_eq!(eval_with_prelude(mod_transparent).unwrap(), Data::Integer(8080));
}

#[test]
fn boundary_contract_static_type_and_effect_errors() {
    // 1. Predicate not returning Bool.
    let bad_ret = r#"
type Port = Int where n -> n + 1
0
"#;
    assert!(
        typecheck_source(src(bad_ret)).is_err(),
        "contract predicate returning Int instead of Bool must fail"
    );

    // 2. Regex predicate on non-String base type.
    let bad_rx = r#"
type Num-Zip = Int where /^ \d ** 5 $/
0
"#;
    let err = typecheck_source(src(bad_rx))
        .expect_err("regex boundary contract on Int must fail statically");
    assert!(
        err.to_string().contains("String"),
        "expected String base error for regex contract, got: {}",
        err
    );

    // 3. Unhandled user effect inside contract predicate.
    let bad_eff = r#"
effect Ask
type Port = Int where n -> do
    Ask ()
    n > 0
end
0
"#;
    let err = typecheck_source(src(bad_eff))
        .expect_err("contract predicate performing arbitrary user effect must fail");
    assert!(
        err.to_string().contains("Ask"),
        "expected unhandled Ask effect error, got: {}",
        err
    );

    // 4. Function taking transparent contract claiming closed-pure `can ()`.
    let bad_pure = r#"
type Port = Int where n -> n > 0
f :: (Port -> Int can ()) = p -> p + 1
f
"#;
    let err = typecheck_source(src(bad_pure))
        .expect_err("transparent contract boundary requires Condition and cannot claim `can ()`");
    assert!(
        err.to_string().contains("Condition"),
        "expected Condition effect mismatch, got: {}",
        err
    );

    // 5. Parametric contract predicate trying to assume `a = Int` must be rejected by rigid Skolem.
    let bad_poly = r#"
type Non-Empty[a] = List[a] where xs -> match xs do
    | [h, .._] -> h + 1 > 0
    | [] -> false
end
0
"#;
    assert!(
        typecheck_source(src(bad_poly)).is_err(),
        "parametric contract predicate must not assume concrete type for polymorphic parameter"
    );
}

#[test]
fn boundary_contracts_persist_across_repl_session_prompts() {
    let mut session = Session::with_prelude().expect("prelude session");
    session
        .eval_str("type Port = Int where n -> n >= 1 and n <= 65535")
        .expect("declare Port contract");
    session
        .eval_str(r#"type Zip = String where /^ \d ** 5 $/"#)
        .expect("declare Zip regex contract");

    let ok_p = session.eval_str("p :: Port = 8080\np").expect("valid Port");
    assert_eq!(ok_p, Data::Integer(8080));

    let ok_z = session
        .eval_str("z :: Zip = \"94107\"\nz")
        .expect("valid Zip");
    assert_eq!(ok_z, Data::string("94107"));

    let recovered = session
        .eval_str(
            r#"
handle do
    bad :: Port = 70000
    bad
end with k do
    | raise :std/contract-failed info if is-record info ->
        k.restart :use-value (match map-get "contract" (record-to-map info) do | Some "Port" -> 443 | _ -> 0 end)
end
"#,
        )
        .expect("recover from contract failure across prompts");
    assert_eq!(recovered, Data::Integer(443));

    assert!(
        session.eval_str(r#"bad-z :: Zip = "abc""#).is_err(),
        "unhandled Zip contract failure across prompts must error"
    );
}

#[test]
fn format_source_handles_opaque_type_and_where_contracts_idempotently() {
    let raw = r#"net = module do
opaque record Port = { value :: Int } where p -> p.value >= 1 and p.value <= 65535
opaque type Box[a] = | Box a
type Zip = String where /^ \d ** 5 $/
make :: (Int -> Port can Condition) = n -> Port { value = n }
end
"#;
    let once = format_source(raw).expect("format_source must succeed");
    let twice = format_source(&once).expect("second format_source must succeed");
    assert_eq!(once, twice, "formatting must be idempotent");
    assert!(once.contains("opaque record Port ="));
    assert!(once.contains("opaque type Box[a] = | Box a"));
    assert!(once.contains("type Zip = String where /^"));
}

#[test]
fn adversarial_opaque_union_nested_mod_named_pred_and_shadowing() {
    // 1. Opaque ADT wrapping an explicit union gets full occurrence typing inside `mod`
    //    and remains completely sealed outside `mod`.
    let opaque_union = r#"
cfg = module do
    @pub { Config-Val, from-int, from-str, render }
    opaque type Config-Val = | Config-Val (Int | String)
    from-int :: (Int -> Config-Val) = n -> Config-Val n
    from-str :: (String -> Config-Val) = s -> Config-Val s
    render :: (Config-Val -> String) = v -> match v do
        | Config-Val inner -> match inner do
            | n if is-int n -> "int:" ~ to-string n
            | s if is-string s -> "str:" ~ s
        end
    end
end
(cfg.render (cfg.from-int 42), cfg.render (cfg.from-str "hi"))
"#;
    assert_eq!(
        eval_with_prelude(opaque_union).unwrap(),
        Data::tuple(vec![Data::string("int:42"), Data::string("str:hi")])
    );

    // 2. Nested module sealing: `outer` cannot forge `inner`'s opaque `Key`.
    let nested_bad = r#"
outer = module do
    @pub { inner, forged }
    inner = module do
        @pub { Key, make }
        opaque type Key = | Key String
        make :: (String -> Key) = s -> Key s
    end
    use inner.{ Key }
    forged :: Key = Key "raw"
    forged
end
outer
"#;
    assert!(
        typecheck_with_prelude(src(nested_bad)).is_err(),
        "outer module must not forge inner module's opaque type"
    );

    // 3. Named predicate function, regex variable, and shadowing immunity.
    let named_and_shadow = r#"
valid-port = n -> n >= 1 and n <= 65535
zip-rx = /^ \d ** 5 $/
type Port = Int where valid-port
type Zip = String where zip-rx
valid-port = n -> false
zip-rx = /^ "never" $/

use-port = (p :: Port) -> p + 1
recovered = handle do
    use-port 70000
end with k do
    | raise :std/contract-failed info if is-record info ->
        k.restart :use-value (match map-get "contract" (record-to-map info) do | Some "Port" -> 443 | _ -> 0 end)
end
z :: Zip = "94107"
(use-port 8080, recovered, z)
"#;
    assert_eq!(
        eval_with_prelude(named_and_shadow).unwrap(),
        Data::tuple(vec![
            Data::Integer(8081),
            Data::Integer(444),
            Data::string("94107"),
        ])
    );
}

