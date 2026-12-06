//! Head-to-head empirical split-test comparing KikkoScript's two static type
//! checkers over the exact same hoisted `SST` IR:
//!
//! 1. **HM + Rémy Open Rows + Koka Effect Rows** (`typecheck_source` /
//!    `typecheck_with_prelude` via [`kikkoscript::Unifier`]), vs.
//! 2. **Polar Algebraic Subtyping (`Simple-Sub`)** (`typecheck_source_union` /
//!    `typecheck_with_prelude_union` via [`kikkoscript::UnionChecker`]),
//!    implementing Rich Hickey–aligned set-theoretic `(A | B)` unions.

use kikkoscript::{
    compile_with_prelude, run, typecheck_source, typecheck_source_union, typecheck_with_prelude,
    typecheck_with_prelude_union, Data, Source, UnionTy,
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

    // Simple-Sub accepts and infers the exact commutative union `Int | String`!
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

    // 3. Using an un-narrowed `Int | String` union where only `Int | Float` is valid!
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

    // HM + Rémy open row polymorphism preserves `host : String` cleanly!
    let hm_res = typecheck_source(src(code)).expect("HM + Rémy rows should preserve .host");
    assert_eq!(hm_res.to_string(), "String");

    // Plain Simple-Sub (width subtyping WITHOUT row variables) forgets untouched
    // fields across a polymorphic `{ ..cfg, port: ... }` update!
    // This empirically demonstrates why pure width-subtyping alone loses
    // functional-record-update ergonomics unless combined with row polymorphism.
    let sub_res = typecheck_source_union(src(code));
    assert!(
        sub_res.is_err(),
        "Pure width-subtyping Simple-Sub loses abstract untouched fields across RecordUpdate; got {:?}",
        sub_res
    );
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

    // Simple-Sub accepts heterogeneous records AND proves every element has `.id : Int`!
    let sub = typecheck_with_prelude_union(src(open_facts))
        .expect("Simple-Sub should infer [Int] from heterogeneous records sharing .id");
    assert_eq!(sub.to_string(), "[Int]");

    let val = run(compile_with_prelude(src(open_facts)).unwrap()).unwrap();
    assert_eq!(
        val,
        Data::List(std::sync::Arc::new(vec![
            Data::Integer(1),
            Data::Integer(2),
            Data::Integer(3),
        ]))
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

    // Version 2: Idiomatic Simple-Sub (open heterogeneous records with different
    // extra keys per item + heterogeneous `Map String (Int | Bool | String)` meta,
    // and using an open `protocol` to normalize `String | [String]` tags without
    // a wrapper ADT!).
    let sub_code = r#"
protocol To-Tags = {
    to-tags: a -> [String]
}
extend String with To-Tags {
    to-tags = s -> [str-lower (str-trim s)]
}
extend List with To-Tags {
    to-tags = xs -> map (t -> str-lower (str-trim t), xs)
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

all-tags = mapcat (b -> to-tags b.tags, bookmarks)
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
        Data::Tuple(vec![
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
        .expect("HM + Rémy rows must preserve all extra untouched fields through 3-stage override pipeline");
    assert_eq!(hm_b1.to_string(), "(String, Int, String, Int, Bool, [Int])");

    let sub_b1_err = typecheck_with_prelude_union(src(override_pipeline))
        .expect_err("Pure Simple-Sub loses untouched fields across polymorphic RecordUpdate");

    let val = run(compile_with_prelude(src(override_pipeline)).unwrap()).unwrap();
    assert_eq!(
        val,
        Data::Tuple(vec![
            Data::String("api.kikko.internal".into()),
            Data::Integer(8),
            Data::String("eu-west".into()),
            Data::Integer(443),
            Data::Boolean(true),
            Data::list(vec![Data::Integer(443), Data::Integer(9090)]),
        ])
    );

    // Test B2 (Polymorphic brand-new field EXTENSION): `base` does NOT declare `tls`
    // upfront; `with-tls` tries to add a brand-new field to an abstract open `cfg`.
    let extend_pipeline = r#"
with-tls = cfg -> { ..cfg, tls: True, port: 443 }
base = { host: "api.kikko.internal", port: 80, workers: 8 }
final-cfg = base |> with-tls
(final-cfg.host, final-cfg.tls)
"#;
    let hm_b2 = typecheck_with_prelude(src(extend_pipeline));
    let sub_b2 = typecheck_with_prelude_union(src(extend_pipeline));
    assert!(
        hm_b2.is_err(),
        "Current Rémy row-splitting HM requires updated keys on abstract `cfg` to pre-exist (no lacks constraints yet)"
    );
    assert!(
        sub_b2.is_err(),
        "Pure Simple-Sub also loses `.host` across polymorphic RecordUpdate"
    );

    println!(
        "\n=== TEST B (Kikko/NixOS 3-Stage Config Pipeline) ===\n[B1 Override Pipeline]\n  HM inferred: {}\n  Simple-Sub error:\n{}\n[B2 Polymorphic Extension Pipeline]\n  HM error:\n{}\n  Simple-Sub error:\n{}\n",
        hm_b1,
        sub_b1_err,
        hm_b2.unwrap_err(),
        sub_b2.unwrap_err(),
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
