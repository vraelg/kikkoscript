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
