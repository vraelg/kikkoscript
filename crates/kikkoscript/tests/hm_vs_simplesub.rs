//! Head-to-head empirical split-test comparing KikkoScript's two static type
//! checkers over the exact same hoisted `SST` IR:
//!
//! 1. **HM + Rémy Open Rows + Koka Effect Rows** (`typecheck_source` /
//!    `typecheck_with_prelude` via [`kikkoscript::Unifier`]), vs.
//! 2. **Polar Algebraic Subtyping (`Simple-Sub`)** (`typecheck_source_union` /
//!    `typecheck_with_prelude_union` via [`kikkoscript::UnionChecker`]),
//!    implementing Rich Hickey–aligned set-theoretic `(A | B)` unions.

use kikkoscript::{
    compile_with_prelude, run, typecheck_source, typecheck_source_hybrid, typecheck_source_union,
    typecheck_source_union_strict, typecheck_with_prelude, typecheck_with_prelude_hybrid,
    typecheck_with_prelude_union, typecheck_with_prelude_union_strict, Data, Source, UnionTy,
};

fn src(code: &str) -> std::sync::Arc<Source> {
    Source::source(code)
}

#[test]
fn split_heterogeneous_if_branch_union_vs_hm() {
    let code = r#"
pick = flag -> if flag { 42 } else { "fallback" }
pick True
"#;
    // HM rejects mismatched branch types without a nominal wrapper.
    assert!(
        typecheck_source(src(code)).is_err(),
        "HM should reject Int vs String branches without a wrapper ADT"
    );

    // Simple-Sub accepts and infers the exact commutative union `Int | String`
    let union_ty = typecheck_source_union(src(code)).expect("Simple-Sub should infer Int | String");
    assert_eq!(union_ty.ty, UnionTy::Union(vec![UnionTy::Int, UnionTy::String]));
    assert_eq!(union_ty.to_string(), "Int | String");

    // And the runtime executes it identically.
    let val = run(compile_with_prelude(src(code)).unwrap()).unwrap();
    assert_eq!(val, Data::Integer(42));
}

#[test]
fn split_heterogeneous_collections_list_and_map() {
    let list_code = r#"[1, "two", True]"#;
    assert!(typecheck_source(src(list_code)).is_err());
    let u_list = typecheck_source_union(src(list_code)).expect("heterogeneous list");
    assert_eq!(u_list.to_string(), "[Int | Bool | String]");

    let map_code = r#"
m = map-from [("port", 8080), ("host", "localhost"), ("tls", True)]
m
"#;
    assert!(typecheck_source(src(map_code)).is_err());
    let u_map = typecheck_source_union(src(map_code)).expect("heterogeneous map");
    assert_eq!(u_map.to_string(), "Map String (Int | Bool | String)");
}

#[test]
fn split_union_commutativity_and_idempotence() {
    let a = typecheck_source_union(src(r#"if True { 1 } else { "x" }"#)).unwrap();
    let b = typecheck_source_union(src(r#"if True { "x" } else { 1 }"#)).unwrap();
    assert_eq!(a.ty, b.ty, "Set-theoretic unions must be commutative");

    let idem = typecheck_source_union(src(r#"if True { 1 } else { 2 }"#)).unwrap();
    assert_eq!(idem.ty, UnionTy::Int, "Int | Int must simplify to Int");
}

#[test]
fn split_sound_rejection_of_real_bugs() {
    // 1. Direct operator misuse
    assert!(typecheck_source_union(src(r#"1 + "nope""#)).is_err());

    // 2. Missing required record field
    assert!(typecheck_source_union(src(r#"({ a: 1 }).missing"#)).is_err());

    // 3. Using an un-narrowed `Int | String` union where only `Int | Float` is valid.
    let leaked_union = r#"
pick = flag -> if flag { 42 } else { "oops" }
(pick False) + 1
"#;
    assert!(
        typecheck_source_union(src(leaked_union)).is_err(),
        "Simple-Sub MUST reject arithmetic on Int | String because String </: Int | Float"
    );

    // 4. Calling a non-function value
    assert!(typecheck_source_union(src("42 10")).is_err());
}

#[test]
fn split_record_update_preservation_hm_vs_simplesub_tradeoff() {
    // Classic Kikko / NixOS config update: polymorphic function updates `port`
    // while callers expect untouched fields (`host`) to remain statically known.
    let code = r#"
bump-port = cfg -> { ..cfg, port: cfg.port + 1 }
updated = bump-port { host: "web-01", port: 8080 }
updated.host
"#;

    // HM + Leijen Scoped Labels preserves `host : String` cleanly.
    let hm_res = typecheck_source(src(code)).expect("HM + Scoped Labels must preserve .host");
    assert_eq!(hm_res.to_string(), "String");

    // Simple-Sub + polar `RecordOverlay` ALSO preserves `host : String` cleanly
    // without HM row variables.
    let sub_res = typecheck_source_union(src(code))
        .expect("Simple-Sub with polar RecordOverlay must preserve .host");
    assert_eq!(sub_res.to_string(), "String");
}

#[test]
fn split_injected_bug_definition_site_vs_call_site() {
    // Subtle bug: developer forgot to parse `"8080"` into an Int in the else branch.
    // Nobody calls `default-port` inside this module yet.
    let def_only = r#"
default-port = custom -> if custom { 8080 } else { "8080" }
default-port
"#;

    // HM flags the typo IMMEDIATELY at definition time.
    assert!(typecheck_source(src(def_only)).is_err());

    // Simple-Sub accepts it as `Bool -> Int | String` (delayed until a caller
    // tries numeric arithmetic on the return value).
    let sub_ty = typecheck_source_union(src(def_only)).expect("Simple-Sub accepts union return");
    assert_eq!(sub_ty.to_string(), "Bool -> Int | String");
}

#[test]
fn split_prelude_checks_under_both_hm_and_simplesub() {
    let code = r#"
nums = [1, 2, 3, 4, 5]
kept = filter (x -> x > 2, nums)
scaled = map (x -> x * 10, kept)
fold (0, ((acc, x) -> acc + x), scaled)
"#;
    let hm = typecheck_with_prelude(src(code)).expect("HM + prelude");
    assert_eq!(hm.to_string(), "Int");

    let sub = typecheck_with_prelude_union(src(code)).expect("Simple-Sub + prelude");
    assert_eq!(sub.to_string(), "Int");

    let val = run(compile_with_prelude(src(code)).unwrap()).unwrap();
    assert_eq!(val, Data::Integer(120));
}

#[test]
fn split_odoyle_rules_and_json_style_heterogeneous_facts() {
    // Rich Hickey / O'Doyle Rules style: heterogeneous fact records in one list
    // WITHOUT defining a closed `type Fact = Player ... | Enemy ...` wrapper.
    let open_facts = r#"
facts = [
    { kind: "player", id: 1, x: 10 },
    { kind: "enemy", id: 2, hp: 50 },
    { kind: "pickup", id: 3, item: "key" }
]
ids = map (f -> f.id, facts)
ids
"#;
    // HM rejects heterogeneous record shapes in one list without a wrapper ADT.
    assert!(typecheck_with_prelude(src(open_facts)).is_err());

    // Simple-Sub accepts heterogeneous records AND proves every element has `.id : Int`
    let sub = typecheck_with_prelude_union(src(open_facts))
        .expect("Simple-Sub should infer [Int] from heterogeneous records sharing .id");
    assert_eq!(sub.to_string(), "[Int]");

    let val = run(compile_with_prelude(src(open_facts)).unwrap()).unwrap();
    assert_eq!(
        val,
        Data::list(vec![
            Data::Integer(1),
            Data::Integer(2),
            Data::Integer(3),
        ])
    );
}

#[test]
fn tier0_test_a_recipe_bookmark_tag_cloud_hm_vs_simplesub() {
    // Test A (Hickey / messy-data sweet spot): Normalize partially well-formed
    // recipe bookmarks into a tag-cloud frequency map + image count.

    // Version 1: Idiomatic HM + Rémy rows (uses nominal `Tag-Field` ADT for mixed
    // scalar-vs-list tags + uniform `meta: Map String String` for extra keys).
    let hm_code = r#"
type Tag-Field =
    | One-Tag String
    | Many-Tags [String]

normalize-tags = tf -> match tf {
    | One-Tag t    -> [str-lower (str-trim t)]
    | Many-Tags ts -> map (t -> str-lower (str-trim t), ts)
}

bookmarks = [
    { url: "https://a.ex/pasta", title: "Cacio e Pepe", tags: Many-Tags ["Pasta", " quick "], image: Some "pasta.jpg", meta: map-from [("rating", "5")] },
    { url: "https://b.ex/soup",  title: "Miso Soup",    tags: One-Tag "Quick",                image: None,             meta: map-from [("source", "blog")] },
    { url: "https://c.ex/ramen", title: "Shoyu Ramen",  tags: Many-Tags ["soup", "pasta"],    image: Some "ramen.png", meta: map-empty () },
]

bump = (counts, tag) -> {
    cur = match map-get (counts, tag) {
        | Some n -> n
        | None   -> 0
    }
    map-assoc (counts, tag, cur + 1)
}

all-tags = mapcat (b -> normalize-tags b.tags, bookmarks)
cloud = reduce (map-empty (), bump, all-tags)
with-img = count (filter (b -> is-some b.image, bookmarks))
(map-get (cloud, "pasta"), map-get (cloud, "quick"), with-img)
"#;

    // Version 2: Idiomatic Simple-Sub with flow-sensitive occurrence typing
    // (`if is-string tf { ... } else { ... }`) + open heterogeneous records
    // carrying arbitrary per-item extra fields (`rating`, `source`, `featured`).
    // Zero wrapper ADTs, zero protocols, 100% statically sound.
    let sub_code = r#"
normalize-tags = tf -> if is-string tf {
    [str-lower (str-trim tf)]
} else {
    map (t -> str-lower (str-trim t), tf)
}

bookmarks = [
    { url: "https://a.ex/pasta", title: "Cacio e Pepe", tags: ["Pasta", " quick "], image: Some "pasta.jpg", rating: 5 },
    { url: "https://b.ex/soup",  title: "Miso Soup",    tags: "Quick",              image: None,             source: "blog" },
    { url: "https://c.ex/ramen", title: "Shoyu Ramen",  tags: ["soup", "pasta"],    image: Some "ramen.png", featured: True },
]

bump = (counts, tag) -> {
    cur = match map-get (counts, tag) {
        | Some n -> n
        | None   -> 0
    }
    map-assoc (counts, tag, cur + 1)
}

all-tags = mapcat (b -> normalize-tags b.tags, bookmarks)
cloud = reduce (map-empty (), bump, all-tags)
with-img = count (filter (b -> is-some b.image, bookmarks))
(map-get (cloud, "pasta"), map-get (cloud, "quick"), with-img)
"#;

    let hm_loc = hm_code.lines().filter(|l| !l.trim().is_empty()).count();
    let sub_loc = sub_code.lines().filter(|l| !l.trim().is_empty()).count();

    let hm_ty = typecheck_with_prelude(src(hm_code)).expect("Test A HM version must check in HM");
    let sub_ty_on_hm = typecheck_with_prelude_union(src(hm_code))
        .expect("Test A HM version also checks in Simple-Sub");

    // Note: Simple-Sub version fails HM (mixed record shapes + mixed String/[String] tags)
    assert!(
        typecheck_with_prelude(src(sub_code)).is_err(),
        "HM must reject open heterogeneous bookmark records & untagged String/[String] tags"
    );
    let sub_ty = typecheck_with_prelude_union(src(sub_code))
        .expect("Test A Simple-Sub version must check in Simple-Sub");

    let hm_val = run(compile_with_prelude(src(hm_code)).unwrap()).unwrap();
    let sub_val = run(compile_with_prelude(src(sub_code)).unwrap()).unwrap();
    assert_eq!(hm_val, sub_val);
    assert_eq!(
        hm_val,
        Data::tuple(vec![
            Data::label("Some", Data::Integer(2)),
            Data::label("Some", Data::Integer(2)),
            Data::Integer(2),
        ])
    );

    println!(
        "\n=== TEST A (Recipe Tag Cloud) ===\nHM version: {} LOC -> HM: {} | Simple-Sub: {}\nSimple-Sub version: {} LOC -> Simple-Sub: {}\n",
        hm_loc, hm_ty, sub_ty_on_hm, sub_loc, sub_ty
    );
}

#[test]
fn tier0_test_b_kikko_nixos_config_pipeline_hm_vs_simplesub() {
    // Test B1 (Kikko/NixOS polymorphic override pipeline): Each stage overrides
    // known config fields on an open record while callers carry arbitrary extra
    // untouched fields (`host`, `workers`, `region`, `env`) across all 3 stages.
    let override_pipeline = r#"
with-tls = cfg -> { ..cfg, tls: True, port: 443 }
with-metrics = cfg -> { ..cfg, metrics-port: 9090, metrics-enabled: True }
with-firewall = cfg -> { ..cfg, allowed-ports: [cfg.port, cfg.metrics-port] }

base = {
    host: "api.kikko.internal",
    port: 80,
    tls: False,
    metrics-port: 0,
    metrics-enabled: False,
    allowed-ports: [],
    workers: 8,
    region: "eu-west",
}

final-cfg = base |> with-tls |> with-metrics |> with-firewall
(final-cfg.host, final-cfg.workers, final-cfg.region, final-cfg.port, final-cfg.tls, final-cfg.allowed-ports)
"#;

    let hm_b1 = typecheck_with_prelude(src(override_pipeline))
        .expect("HM + Scoped Labels must preserve all extra untouched fields through 3-stage override pipeline");
    assert_eq!(hm_b1.to_string(), "(String, Int, String, Int, Bool, [Int])");

    let sub_b1 = typecheck_with_prelude_union(src(override_pipeline))
        .expect("Simple-Sub + polar RecordOverlay must preserve all extra untouched fields through 3-stage override pipeline");
    assert_eq!(sub_b1.to_string(), "(String, Int, String, Int, Bool, [Int])");

    let val = run(compile_with_prelude(src(override_pipeline)).unwrap()).unwrap();
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::String("api.kikko.internal".into()),
            Data::Integer(8),
            Data::String("eu-west".into()),
            Data::Integer(443),
            Data::Boolean(true),
            Data::list(vec![Data::Integer(443), Data::Integer(9090)]),
        ])
    );

    // Test B2 (3-stage polymorphic brand-new field EXTENSION): `base` does NOT
    // declare `tls`, `metrics-port`, `metrics-enabled`, or `allowed-ports`
    // upfront — each stage adds brand-new fields to an abstract open `cfg`
    let extend_pipeline = r#"
with-tls = cfg -> { ..cfg, tls: True, port: 443 }
with-metrics = cfg -> { ..cfg, metrics-port: 9090, metrics-enabled: True }
with-firewall = cfg -> { ..cfg, allowed-ports: [cfg.port, cfg.metrics-port] }

base = { host: "api.kikko.internal", port: 80, workers: 8, region: "eu-west" }
final-cfg = base |> with-tls |> with-metrics |> with-firewall
(final-cfg.host, final-cfg.workers, final-cfg.region, final-cfg.port, final-cfg.tls, final-cfg.allowed-ports)
"#;
    let hm_b2 = typecheck_with_prelude(src(extend_pipeline))
        .expect("HM with Leijen Scoped Labels must handle 3-stage polymorphic record extension");
    assert_eq!(hm_b2.to_string(), "(String, Int, String, Int, Bool, [Int])");

    let sub_b2 = typecheck_with_prelude_union(src(extend_pipeline))
        .expect("Simple-Sub with polar RecordOverlay must handle 3-stage polymorphic record extension");
    assert_eq!(sub_b2.to_string(), "(String, Int, String, Int, Bool, [Int])");

    // Both checkers still catch a typo `final-cfg.hsot` after all 3 stages.
    let extend_typo = format!("{}\nfinal-cfg.hsot\n", extend_pipeline);
    assert!(typecheck_with_prelude(src(&extend_typo)).is_err());
    assert!(typecheck_with_prelude_union(src(&extend_typo)).is_err());

    println!(
        "\n=== TEST B (Kikko/NixOS 3-Stage Config Pipeline) ===\n[B1 Override Pipeline]\n  HM inferred:         {}\n  Simple-Sub inferred: {}\n[B2 3-Stage Polymorphic Extension Pipeline]\n  HM inferred:         {}\n  Simple-Sub inferred: {}\n",
        hm_b1, sub_b1, hm_b2, sub_b2,
    );
}

#[test]
fn tier0_test_c_error_message_ux_audit() {
    // Test C: Compare exact verbatim error messages emitted by HM vs. Simple-Sub
    // on 5 realistic beginner typos.
    let cases: &[(&str, &str)] = &[
        (
            "1. Misspelled record field (`cfg.hsot`)",
            r#"
cfg = { host: "kikko.local", port: 8080 }
cfg.hsot
"#,
        ),
        (
            "2. Wrong branch return type (`\"8080\"` vs `443`)",
            r#"
pick-port = prod -> if prod { 443 } else { "8080" }
pick-port True + 1
"#,
        ),
        (
            "3. Swapped arguments to `map` (`map ([1, 2, 3], x -> x + 1)`)",
            r#"
map ([1, 2, 3], x -> x + 1)
"#,
        ),
        (
            "4. Mismatched `match` arm return type (`Int` vs `String`)",
            r#"
f = opt -> match opt {
    | Some x -> x + 1
    | None   -> "missing"
}
(f (Some 5)) * 2
"#,
        ),
        (
            "5. Forgotten `await` on `fork` (`t + 1`)",
            r#"
use std.concurrency.{..}
scope (s -> {
    t = fork (s, () -> 42)
    t + 1
})
"#,
        ),
    ];

    println!("\n=== TEST C (Verbatim Error Message UX Audit) ===");
    for (label, code) in cases {
        let hm = typecheck_with_prelude(src(code));
        let sub = typecheck_with_prelude_union(src(code));
        assert!(hm.is_err(), "HM should reject case: {}", label);
        assert!(sub.is_err(), "Simple-Sub should reject case: {}", label);
        println!(
            "\n--- {} ---\n[HM]\n{}\n[Simple-Sub]\n{}",
            label,
            hm.unwrap_err(),
            sub.unwrap_err()
        );
    }
}

#[test]
fn simplesub_full_feature_parity_soundness_suite() {
    use kikkoscript::{
        common::ty::{EffectRow, RowVarId, Ty},
        compiler::{Desugarer, Expander, Hoister, Lexer, Parser, Reader, UnionChecker},
    };
    use std::collections::BTreeMap;

    // 1. `TypeDecl`: nominal ADT payload checking, transparent type alias,
    //    cyclic alias rejection, and shared `TypeExpr::Var` scope.
    let adt_ok = typecheck_with_prelude_union(src(
        r#"
type Tree a = {
    | Leaf a
    | Branch [Tree a]
}
type Pair a = (a, a)
p: Pair Int = (1, 2)
t = Branch [Leaf 1, Leaf "mixed"]
(p, t)
"#,
    ))
    .expect("covariant parametric ADT + alias must check in Simple-Sub");
    assert_eq!(adt_ok.to_string(), "((Int, Int), Tree (Int | String))");

    assert!(
        typecheck_with_prelude_union(src(
            "type Person = | Person { name: String }\nPerson 42"
        ))
        .is_err(),
        "Simple-Sub must reject wrong ADT constructor payload"
    );
    assert!(
        typecheck_with_prelude_union(src("type Loop = Loop\nx: Loop = 1")).is_err(),
        "Simple-Sub must reject cyclic type aliases"
    );

    // 2. `Protocol` & `Extend` with rigid skolems (parity with HM)
    for (desc, bad_ext) in [
        (
            "unknown protocol method",
            "protocol P = { f: a -> String }\nextend Int with P { g = _ -> \"no\" }",
        ),
        (
            "missing protocol method",
            "protocol P = { f: a -> String, g: a -> Int }\nextend Int with P { f = _ -> \"ok\" }",
        ),
        (
            "extend Any assuming Int",
            "protocol P = { f: a -> Int }\nextend Any with P { f = (x: Int) -> x + 1 }",
        ),
        (
            "extend List assuming String elements",
            "protocol P = { f: a -> [String] }\nextend List with P { f = xs -> map (str-trim, xs) }",
        ),
        (
            "extend Record assuming `.foo` field",
            "protocol P = { f: a -> Int }\nextend Record with P { f = r -> r.foo }",
        ),
        (
            "extend ADT assuming Int payload",
            "type Box a = | Box a\nprotocol P = { f: a -> Int }\nextend Box with P { f = b -> match b { | Box v -> v + 1 } }",
        ),
    ] {
        assert!(
            typecheck_with_prelude_union(src(bad_ext)).is_err(),
            "Simple-Sub must reject unsound protocol extend ({})",
            desc
        );
    }

    typecheck_with_prelude_union(src(
        r#"
protocol Size = { size-of: a -> Int }
extend Any with Size { size-of = _ -> 0 }
extend List with Size { size-of = xs -> count xs }
extend Record with Size { size-of = r -> count (record-keys r) }
(size-of 1, size-of [1, "a"], size-of { a: 1, b: True })
"#,
    ))
    .expect("valid polymorphic extend Any/List/Record must check in Simple-Sub");

    // 3. Maranget exhaustiveness & redundancy in Simple-Sub.
    assert!(
        typecheck_with_prelude_union(src(
            "type Color = | Red | Blue\nmatch Red { | Red -> 1 }"
        ))
        .is_err(),
        "Simple-Sub must reject non-exhaustive ADT match"
    );
    assert!(
        typecheck_with_prelude_union(src("f = b -> match b { | True -> 1 }\nf True")).is_err(),
        "Simple-Sub must reject non-exhaustive Bool match"
    );
    assert!(
        typecheck_with_prelude_union(src(
            "match True { | _ -> 1 | True -> 2 }"
        ))
        .is_err(),
        "Simple-Sub must reject unreachable redundant match arm"
    );

    // 4. Effect rows & irrefutable `handle` discharge in Simple-Sub.
    let partial = typecheck_with_prelude_union(src(
        r#"
effect Ask
f = () -> handle (Ask 1) {
    | Ask 0 -> resume 42
}
f
"#,
    ))
    .expect("partial handle arm checks cleanly");
    assert!(
        partial.to_string().contains("Ask"),
        "partial pattern `| Ask 0` must NOT discharge `Ask`, got: {}",
        partial
    );
    let full = typecheck_with_prelude_union(src(
        r#"
effect Ask
f = () -> handle (Ask 1) {
    | Ask _ -> resume 42
}
f
"#,
    ))
    .expect("irrefutable handle arm checks cleanly");
    assert!(
        !full.to_string().contains("Ask"),
        "irrefutable `| Ask _` must discharge `Ask`, got: {}",
        full
    );
    let defer_eff = typecheck_with_prelude_union(src(
        "effect Close\nf = () -> { defer (Close ()); 1 }\nf",
    ))
    .unwrap();
    assert!(
        defer_eff.to_string().contains("Close"),
        "defer effects must appear on enclosing function, got: {}",
        defer_eff
    );

    // 5. Flow-sensitive occurrence typing (`if is-*` AND `match` guards)
    let match_narrow = typecheck_with_prelude_union(src(
        r#"
norm = x -> match x {
    | s if is-string s -> [str-lower s]
    | ts if is-list ts -> map (str-lower, ts)
}
(norm "HI", norm ["A", "B"], norm (if True { "X" } else { ["Y"] }))
"#,
    ))
    .expect("flow-sensitive match guard narrowing must check exhaustively");
    assert_eq!(match_narrow.to_string(), "([String], [String], [String])");

    assert!(
        typecheck_with_prelude_union(src(
            r#"
norm = x -> match x {
    | s if is-string s -> [str-lower s]
    | ts if is-list ts -> map (str-lower, ts)
}
norm 42
"#
        ))
        .is_err(),
        "occurrence-typed match MUST reject uncovered union member `Int`"
    );
    assert!(
        typecheck_with_prelude_union(src(
            r#"
norm = tf -> if is-string tf {
    [str-lower tf]
} else {
    map (str-lower, tf)
}
norm [1, 2]
"#
        ))
        .is_err(),
        "occurrence-typed `if is-string` MUST reject `[Int]` flowing into `map(str-lower, ...)`"
    );

    // 6. Exact union `record-to-map` + polymorphic `mod { ... }` exports.
    let rtm = typecheck_with_prelude_union(src(
        r#"
m = mod {
    id = x -> x
}
use m.{id}
(id 1, id "hi", record-to-map { a: 1, b: "two" })
"#,
    ))
    .expect("polymorphic module exports + exact union record-to-map must check");
    assert_eq!(rtm.to_string(), "(Int, String, Map String (Int | String))");

    // 7. Static Host FFI typing via `UnionChecker::check_with_global_tys`
    let mut globals = BTreeMap::new();
    globals.insert(
        "slugify".to_string(),
        Ty::Function {
            arg: Box::new(Ty::String),
            ret: Box::new(Ty::String),
            effect: EffectRow::Var(RowVarId(0)),
        },
    );
    let check_with_slug = |code: &str| {
        let wrapped = format!("slugify -> {{ {} }}", code);
        let tokens = Lexer::lex(src(&wrapped)).unwrap();
        let tree = Reader::read(tokens).unwrap();
        let expanded = Expander::expand(tree).unwrap();
        let (ast, syms) = Parser::parse(expanded).unwrap();
        let cst = Desugarer::desugar(ast).unwrap();
        let (sst, _, meta) = Hoister::hoist_with_meta(cst, syms).unwrap();
        UnionChecker::check_with_global_tys(&sst, &meta, &globals)
    };
    assert_eq!(check_with_slug("slugify \"HI\"").unwrap().to_string(), "String");
    assert!(
        check_with_slug("slugify 123").is_err(),
        "Simple-Sub check_with_global_tys must statically reject `slugify 123`"
    );
}

#[test]
fn simplesub_adt_variance_soundness_and_strict_exports_lint() {
    // 1. ADT variance inference in Simple-Sub:
    //    `Sink a` is contravariant, `Box a` is covariant, `Cell a` is invariant.
    let sink_contra_ok = r#"
type Sink a = | Sink (a -> ())
feed-int = (s: Sink Int) -> match s { | Sink f -> f 42 }
any-sink: Sink (Int | String) = Sink (x -> { _ = to-string x; () })
feed-int any-sink
"#;
    typecheck_with_prelude_union(src(sink_contra_ok))
        .expect("Sink (Int | String) <: Sink Int must succeed (contravariant)");

    let sink_unsound_cov = r#"
type Sink a = | Sink (a -> ())
feed-mixed = (s: Sink (Int | String)) -> match s { | Sink f -> { f 1; f "boom" } }
int-sink: Sink Int = Sink (n -> { _ = n + 1; () })
feed-mixed int-sink
"#;
    assert!(
        typecheck_with_prelude_union(src(sink_unsound_cov)).is_err(),
        "Sink Int must NOT be a subtype of Sink (Int | String) (contravariant soundness)"
    );

    let cell_invariant = r#"
type Cell a = | Cell (a -> a)
use-mixed = (c: Cell (Int | String)) -> match c { | Cell f -> f "oops" }
int-cell: Cell Int = Cell (n -> n + 1)
use-mixed int-cell
"#;
    assert!(
        typecheck_with_prelude_union(src(cell_invariant)).is_err(),
        "Cell Int must NOT be a subtype of Cell (Int | String) (invariant soundness)"
    );

    // 2. `--strict-exports` catches silent unannotated widening at top-level and in `mod`,
    //    while accepting explicitly annotated unions and clean polymorphic/tagged sums.
    let silent_widening = r#"
default-port = custom -> if custom { 443 } else { "8080" }
default-port True
"#;
    assert!(
        typecheck_with_prelude_union(src(silent_widening)).is_ok(),
        "unrestricted Simple-Sub allows unannotated Int | String widening"
    );
    let strict_err = typecheck_with_prelude_union_strict(src(silent_widening))
        .expect_err("strict-exports must reject unannotated widening on default-port");
    assert!(
        strict_err.to_string().contains("Strict exports")
            && strict_err.to_string().contains("default-port"),
        "unexpected strict-exports error:\n{}",
        strict_err
    );

    let mod_widening = r#"
cfg-mod = mod {
    bad-port = flag -> if flag { 443 } else { "8080" }
}
cfg-mod.bad-port True
"#;
    assert!(
        typecheck_with_prelude_union_strict(src(mod_widening)).is_err(),
        "strict-exports must reject unannotated widening exported from `mod`"
    );

    // Explicitly annotated union export passes `--strict-exports`.
    let annotated_union = r#"
default-port: (Bool -> Int | String) = custom -> if custom { 443 } else { "8080" }
safe-opt = flag -> if flag { Some 443 } else { None }
bump-port = cfg -> { ..cfg, port: cfg.port + 1 }
(default-port True, safe-opt False, (bump-port { host: "kikko", port: 80 }).host)
"#;
    typecheck_with_prelude_union_strict(src(annotated_union))
        .expect("explicitly annotated unions, tagged sums, and row-polymorphic records pass strict-exports");
}

#[test]
fn four_way_split_test_hm_vs_hybrid_a_vs_strict_a_vs_hybrid_b() {
    // Scenario 1: Accidental unannotated branch mismatch (`443` vs `"8080"`).
    //   - HM:              REJECTED
    //   - Hybrid A:        silently accepted (`Bool -> Int | String`)
    //   - Hybrid A Strict: REJECTED (`--strict-exports`)
    //   - Hybrid B:        REJECTED (strict HM default)
    let accidental_bug = r#"
default-port = custom -> if custom { 443 } else { "8080" }
default-port
"#;
    assert!(typecheck_source(src(accidental_bug)).is_err());
    assert!(typecheck_source_union(src(accidental_bug)).is_ok());
    assert!(typecheck_source_union_strict(src(accidental_bug)).is_err());
    assert!(typecheck_source_hybrid(src(accidental_bug)).is_err());

    // Scenario 2: Intentional explicitly-annotated union (`Bool -> Int | String`).
    //   - HM:              REJECTED (no untagged unions)
    //   - Hybrid A:        ACCEPTED
    //   - Hybrid A Strict: ACCEPTED
    //   - Hybrid B:        ACCEPTED
    let intentional_union = r#"
pick: (Bool -> Int | String) = flag -> if flag { 42 } else { "fallback" }
to-len = (x: Int | String) -> if is-int x {
    x + 1
} else {
    str-len x
}
(to-len (pick True), to-len (pick False))
"#;
    assert!(typecheck_with_prelude(src(intentional_union)).is_err());
    typecheck_with_prelude_union(src(intentional_union)).expect("Hybrid A intentional union");
    typecheck_with_prelude_union_strict(src(intentional_union))
        .expect("Hybrid A Strict intentional union");
    let hb_ty =
        typecheck_with_prelude_hybrid(src(intentional_union)).expect("Hybrid B intentional union");
    assert_eq!(hb_ty.to_string(), "(Int, Int)");
    assert_eq!(
        run(compile_with_prelude(src(intentional_union)).unwrap()).unwrap(),
        Data::tuple(vec![Data::Integer(43), Data::Integer(8)])
    );

    // Scenario 3: Hybrid B occurrence-typed `match` guards + exhaustiveness + soundness.
    let hybrid_b_match = r#"
type Tag-Input = String | [String]

normalize-tags = (raw: Tag-Input) -> match raw {
    | s if is-string s -> [str-lower (str-trim s)]
    | ts if is-list ts -> map (t -> str-lower (str-trim t), ts)
}

(
    normalize-tags "  Rust ",
    normalize-tags [" Nix ", "Kikko"],
)
"#;
    let hb_match_ty =
        typecheck_with_prelude_hybrid(src(hybrid_b_match)).expect("Hybrid B match narrowing");
    assert_eq!(hb_match_ty.to_string(), "([String], [String])");
    typecheck_with_prelude_union_strict(src(hybrid_b_match))
        .expect("Hybrid A Strict accepts the exact same annotated match narrowing");
    assert_eq!(
        run(compile_with_prelude(src(hybrid_b_match)).unwrap()).unwrap(),
        Data::tuple(vec![
            Data::list(vec![Data::string("rust")]),
            Data::list(vec![Data::string("nix"), Data::string("kikko")]),
        ])
    );

    // Hybrid B rejects invalid argument outside annotated union (`Int` </: `String | [String]`).
    let bad_arg = r#"
type Tag-Input = String | [String]
normalize-tags = (raw: Tag-Input) -> match raw {
    | s if is-string s -> [str-lower s]
    | ts if is-list ts -> map (str-lower, ts)
}
normalize-tags 42
"#;
    assert!(typecheck_with_prelude_hybrid(src(bad_arg)).is_err());

    // Hybrid B rejects non-exhaustive match on `Int | String | Bool` missing `Bool`.
    let non_exhaustive_union = r#"
fmt-val = (x: Int | String | Bool) -> match x {
    | n if is-int n -> to-string (n + 1)
    | s if is-string s -> str-upper s
}
fmt-val 1
"#;
    let ne_err = typecheck_with_prelude_hybrid(src(non_exhaustive_union))
        .expect_err("Hybrid B must reject non-exhaustive union match");
    assert!(
        ne_err.to_string().contains("Non-exhaustive match on union")
            && ne_err.to_string().contains("Bool"),
        "unexpected non-exhaustive union error:\n{}",
        ne_err
    );

    // Hybrid B rejects un-narrowed arithmetic on `Int | String`.
    let unnarrowed_add = r#"
pick: (Bool -> Int | String) = flag -> if flag { 42 } else { "oops" }
(pick False) + 1
"#;
    assert!(
        typecheck_with_prelude_hybrid(src(unnarrowed_add)).is_err(),
        "Hybrid B must reject arithmetic on un-narrowed Int | String"
    );

    // Scenario 4: O'Doyle Rules heterogeneous facts & Kikko/NixOS record pipeline in Hybrid B
    //   - Zero wrapper ADTs needed for `Fact-Val = Int | String | Bool`
    //   - Polymorphic record extension preserves untouched `.host` / `.workers` via Leijen Scoped Labels
    //   - Explicit heterogeneous `record-to-map` succeeds when annotated, rejected when unannotated
    let hybrid_b_flagship = r#"
type Fact-Val = Int | String | Bool

facts: Map String Fact-Val = map-from [
    ("hp", 100),
    ("name", "hero"),
    ("alive", True),
]

describe-fact = (v: Fact-Val) -> if is-int v {
    "int:#{v + 1}"
} else if is-string v {
    "str:#{str-upper v}"
} else {
    if v { "bool:yes" } else { "bool:no" }
}

with-tls = cfg -> { ..cfg, tls: True, port: 443 }
with-metrics = cfg -> { ..cfg, metrics: "/metrics" }
with-firewall = cfg -> { ..cfg, firewall: if cfg.tls { [cfg.port] } else { [80] } }
final-cfg = { host: "kikko.local", port: 80, workers: 4 } |> with-tls |> with-metrics |> with-firewall

cfg-map: Map String Fact-Val = record-to-map { host: "kikko.local", port: 443, tls: True }

hp-str = match map-get (facts, "hp") {
    | Some v -> describe-fact v
    | None -> "missing"
}
name-str = match map-get (facts, "name") {
    | Some v -> describe-fact v
    | None -> "missing"
}

(hp-str, name-str, final-cfg.host, final-cfg.workers, final-cfg.firewall, map-has (cfg-map, "port"))
"#;
    let flagship_ty =
        typecheck_with_prelude_hybrid(src(hybrid_b_flagship)).expect("Hybrid B flagship pipeline");
    assert_eq!(
        flagship_ty.to_string(),
        "(String, String, String, Int, [Int], Bool)"
    );
    typecheck_with_prelude_union_strict(src(hybrid_b_flagship))
        .expect("Hybrid A Strict also accepts the annotated flagship pipeline");
    assert_eq!(
        run(compile_with_prelude(src(hybrid_b_flagship)).unwrap()).unwrap(),
        Data::tuple(vec![
            Data::string("int:101"),
            Data::string("str:HERO"),
            Data::string("kikko.local"),
            Data::Integer(4),
            Data::list(vec![Data::Integer(443)]),
            Data::Boolean(true),
        ])
    );

    // Unannotated heterogeneous `record-to-map` is still rejected by Hybrid B (no silent widening).
    assert!(
        typecheck_with_prelude_hybrid(src(r#"record-to-map { host: "kikko", port: 443 }"#))
            .is_err(),
        "unannotated heterogeneous record-to-map must still fail in Hybrid B"
    );

    // Scenario 5: Internal (non-exported) accidental widening caught by HM and Hybrid B,
    //   missed by Hybrid A AND even by Hybrid A `--strict-exports` when hidden inside a function.
    let internal_widening = r#"
with-firewall = cfg -> { ..cfg, firewall: if cfg.tls { [cfg.port] } else { [80] } }
render-summary = () -> {
    bad = with-firewall { tls: True, port: "oops" }
    to-string bad.firewall
}
render-summary ()
"#;
    assert!(typecheck_with_prelude(src(internal_widening)).is_err());
    assert!(typecheck_with_prelude_hybrid(src(internal_widening)).is_err());
    assert!(typecheck_with_prelude_union(src(internal_widening)).is_ok());
    assert!(typecheck_with_prelude_union_strict(src(internal_widening)).is_ok());
}
