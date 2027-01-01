//! Wave 11a integration tests for:
//! 1. Deferred `TupleIndexConstraint` (unannotated `.0`, `.1`, `.0.1`, `.coords.1`, `.0.name`, `t -> t.0`)
//! 2. Option 2 Pattern `|` Or-Patterns (same-line, nested, stacked cross-line,
//!    binding-set equality & type joining, lazy Maranget exhaustiveness,
//!    O(pattern size) join-point bytecode with 0 new opcodes, LSP/formatter/kkb v2).

use kikkoscript::{
    common::{Data, Source},
    format::format_source,
    host::{Host, HostBytecode},
    inspect::{analyze_document, OccurrenceRole, SEMANTIC_TOKEN_TYPES},
    session::is_balanced_input,
};
use std::path::Path;
use std::time::Instant;

fn eval(src: &str) -> Data {
    let bc = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(src, Path::new("wave11a.kk")))
        .unwrap_or_else(|e| panic!("expected compilation to succeed, got:\n{e}\nsource:\n{src}"));
    Host::sandbox(5_000_000)
        .run_bytecode(bc)
        .unwrap_or_else(|e| panic!("expected evaluation to succeed, got:\n{e}\nsource:\n{src}"))
}

fn compile_err(src: &str) -> String {
    let err = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(src, Path::new("wave11a_err.kk")))
        .expect_err(&format!("expected compile error for:\n{src}"));
    format!("{err}")
}

fn eval_with_kkb_roundtrip(src: &str) -> Data {
    let bc = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(src, Path::new("wave11a_kkb.kk")))
        .unwrap_or_else(|e| panic!("compile failed: {e}"));
    let raw = bc.to_bytes().expect("encode .kkb v2");
    let decoded =
        HostBytecode::from_bytes_untrusted(&raw).expect("decode and verify untrusted .kkb v2");
    Host::sandbox(5_000_000)
        .run_bytecode(decoded)
        .expect("run decoded .kkb v2")
}

#[test]
fn tuple_index_constraint_positive_pipelines_and_chains() {
    let src = r#"
record User = { name :: String, coords :: (Int, Int) }
record Named = { name :: String, score :: Int }

pairs = [(1, "a"), (2, "b"), (3, "c")]
xs = pairs |> map .0
ys = pairs |> map .1

nested = [((10, 20), 30), ((40, 50), 60)]
inner-snd = nested |> map .0.1
outer-snd = nested |> map .1

users = [
    User { name = "ada", coords = (3, 7) },
    User { name = "lin", coords = (8, 9) },
]
y-coords = users |> map .coords.1

named-pairs = [
    (Named { name = "alpha", score = 1 }, true),
    (Named { name = "beta", score = 2 }, false),
]
names = named-pairs |> map .0.name

first-fn = t -> t.0
called-first = first-fn (99, "ok")

filtered = pairs |> filter (p -> p.0 > 1) |> map .1

nested-lam = pairs |> map (p -> do
    a = p.0
    b = p.1
    (a * 10, b)
end)

(xs, ys, inner-snd, outer-snd, y-coords, names, called-first, filtered, nested-lam |> map .0)
"#;
    let out = eval_with_kkb_roundtrip(src);
    assert_eq!(
        format!("{out}"),
        "([1, 2, 3], [a, b, c], [20, 50], [30, 60], [7, 9], [alpha, beta], 99, [b, c], [10, 20, 30])"
    );
}

#[test]
fn tuple_index_constraint_negative_oob_nontuple_and_unresolved() {
    // Out of bounds index on a 2-tuple via deferred .2
    let err = compile_err("[(1, 2), (3, 4)] |> map .2");
    assert!(
        err.contains("out of bounds") || err.contains("2-tuple"),
        "expected out-of-bounds diagnostic, got: {err}"
    );

    // Non-tuple targets: Int, record, list
    let err_int = compile_err("[1, 2, 3] |> map .0");
    assert!(
        err_int.contains("tuple") || err_int.contains("Tuple"),
        "expected tuple mismatch on Int, got: {err_int}"
    );
    let err_rec = compile_err(
        r#"
record P = { x :: Int }
[P { x = 1 }] |> map .0
"#,
    );
    assert!(
        err_rec.contains("tuple") || err_rec.contains("Tuple"),
        "expected tuple mismatch on record, got: {err_rec}"
    );
    let err_list = compile_err("[[1, 2]] |> map .0");
    assert!(
        err_list.contains("tuple") || err_list.contains("Tuple"),
        "expected tuple mismatch on List, got: {err_list}"
    );

    // Unresolved top-level tuple projection must fail cleanly
    let err_top = compile_err(
        r#"
f = t -> t.0
0
"#,
    );
    assert!(
        err_top.contains("tuple") || err_top.contains("Tuple") || err_top.contains("annotate"),
        "expected unresolved tuple index diagnostic, got: {err_top}"
    );

    // Annotated polymorphic parameter cannot hide an unresolved tuple index
    let err_poly = compile_err(
        r#"
bad :: a -> Int
bad = t -> t.0
bad (1, 2)
"#,
    );
    assert!(
        err_poly.contains("tuple") || err_poly.contains("Tuple") || err_poly.contains("polymorphic"),
        "expected polymorphic tuple index rejection, got: {err_poly}"
    );

    // Conflicting field + tuple access on the same unannotated parameter must reject
    let err_conflict = compile_err(
        r#"
bad = x -> (x.name, x.0)
bad (1, 2)
"#,
    );
    assert!(
        err_conflict.contains("tuple") || err_conflict.contains("Tuple") || err_conflict.contains("record"),
        "expected conflict diagnostic between record field and tuple index, got: {err_conflict}"
    );

    // Unresolved deferred tuple index escaping a `mod` boundary must fail cleanly
    let err_mod = compile_err(
        r#"
m = module do
    @pub { f }
    f = t -> t.0
end
m.f (1, 2)
"#,
    );
    assert!(
        err_mod.contains("tuple") || err_mod.contains("Tuple") || err_mod.contains("annotate"),
        "expected module-boundary unresolved tuple index rejection, got: {err_mod}"
    );

    // Monomorphic `f = t -> t.0` cannot be unsoundly reused across incompatible tuple shapes
    let err_mono = compile_err(
        r#"
f = t -> t.0
a = f (1, "x")
b = f (true, 2, 3)
(a, b)
"#,
    );
    assert!(
        err_mono.contains("mismatch") || err_mono.contains("Tuple") || err_mono.contains("tuple") || err_mono.contains("Cannot unify"),
        "expected monomorphic tuple shape mismatch, got: {err_mono}"
    );
}

#[test]
fn tuple_index_constraint_backtracking_in_traits_and_unions() {
    let src = r#"
;; Union / intersection resolution with speculative rollback + deferred tuple projection
tag-of :: (Int, String) -> Int
tag-of :: (String, Int) -> String
tag-of = p -> p.0

a = tag-of (7, "hi")
b = tag-of ("ok", 9)

;; Chained inside generic higher-order combinator + independent `.0` sections on distinct tuple shapes
apply-to = f x -> f x
c = apply-to .1 ("left", 42)
d = apply-to .0.1 ((1, 88), 3)
e1 = [(1, "a"), (2, "b")] |> map .0
e2 = [(true, 2, 3), (false, 4, 5)] |> map .0

(a, b, c, d, e1, e2)
"#;
    assert_eq!(
        eval(src),
        Data::tuple(vec![
            Data::Integer(7),
            Data::string("ok"),
            Data::Integer(42),
            Data::Integer(88),
            Data::list(vec![Data::Integer(1), Data::Integer(2)]),
            Data::list(vec![Data::Boolean(true), Data::Boolean(false)]),
        ])
    );
}

#[test]
fn tuple_index_constraint_lsp_hover() {
    let src = "pairs = [(1, \"a\"), (2, \"b\")]\nxs = pairs |> map .0\nxs\n";
    let analysis = analyze_document(Source::new(src, Path::new("tuple_hover.kk")));
    assert!(
        analysis.diagnostics.is_empty(),
        "unexpected LSP diagnostics: {:?}",
        analysis.diagnostics
    );
    // Line 1: `xs = pairs |> map .0` -> `.0` starts at column 18
    let hover = analysis.hover_at(1, 18).or_else(|| analysis.hover_at(1, 19));
    assert!(
        hover.is_some(),
        "expected hover info for deferred `.0` section"
    );
}

#[test]
fn or_patterns_same_line_nested_stacked_and_body_union() {
    let src = r#"
type Key = | Key-Down | Key-Up | Key-Char String
type Ev = | Ev-Key Key | Ev-Quit
type Tok = | Tok-Plus | Tok-Minus | Tok-Star | Tok-Num Int
type Shape = | Circle { r :: Int } | Square { r :: Int, tag :: String }
record Node = { kind :: Tok, value :: Int }

small = n -> match n do
    | 1 | 2 | 3 -> :small
    | _ -> :other
end

opt-small = o -> match o do
    | Some 1 | Some 2 -> :ok
    | Some _ | None -> :nope
end

nav = ev -> match ev do
    | Ev-Key (Key-Down | Key-Char "j") -> :down
    | Ev-Key (Key-Up | Key-Char "k") -> :up
    | Ev-Key _ | Ev-Quit -> :stay
end

is-help = args -> match args do
    | ["-h" | "--help", ..] -> true
    | _ -> false
end

pair-ok = p -> match p do
    | (1 | 2, "a" | "b") -> true
    | _ -> false
end

node-val = n -> match n do
    | Node { kind = Tok-Plus | Tok-Minus, value = v } -> v
    | _ -> 0
end

shape-r = s -> match s do
    | Circle { r } | Square { r, .. } -> r
end

tok-class = t -> match t do
    | Tok-Plus
    | Tok-Minus -> :additive
    | Tok-Star -> :mult
    | Tok-Num _ -> :num
end

pos-val = r -> match r do
    | Ok x
    | Err x if x > 0 -> x
    | _ -> -1
end

alias-val = x -> match x do
    | (1 | 2) as v -> v * 10
    | _ -> 0
end

;; Arm body with inline union type annotation followed on next line by another or-pattern arm
body-union :: Int -> Int | String
body-union = n -> match n do
    | 0 -> 10 :: Int | String
    | 1 | 2 -> "hit"
    | _ -> 0
end

(
    small 2,
    small 9,
    opt-small (Some 2),
    opt-small None,
    nav (Ev-Key (Key-Char "j")),
    nav (Ev-Key Key-Up),
    is-help ["--help", "extra"],
    pair-ok (2, "b"),
    node-val (Node { kind = Tok-Minus, value = 77 }),
    shape-r (Square { r = 12, tag = "s" }),
    tok-class Tok-Minus,
    pos-val (Err 5),
    pos-val (Err -3),
    alias-val 2,
    body-union 2,
)
"#;
    let out = eval_with_kkb_roundtrip(src);
    assert_eq!(
        format!("{out}"),
        "(:small, :other, :ok, :nope, :down, :up, true, true, 77, 12, :additive, 5, -1, 20, hit)"
    );
}

#[test]
fn or_patterns_shared_binder_type_joining_and_hybrid_b_typed() {
    let src = r#"
;; Shared binder across distinct concrete payload types joins to Int | String
extract :: Result[Int, String] -> Int | String
extract = r -> match r do
    | Ok x | Err x -> x
end

;; Parenthesized typed or-pattern covering union Int | String
id-union :: Int | String -> Int | String
id-union = v -> match v do
    | (x :: Int) | (x :: String) -> x
end

;; Unparenthesized `x :: Int | String` remains a single pattern with union type
id-single :: Int | String -> Int | String
id-single = v -> match v do
    | x :: Int | String -> x
end

;; Exhaustiveness on finite 2-variant ADT via single or-pattern arm
type Color = | Red | Blue
is-color = c -> match c do
    | Red | Blue -> true
end

;; Union narrowing subtraction with literal or-pattern
narrow-union :: 1 | 2 | "done" -> String
narrow-union = v -> match v do
    | 1 | 2 -> "num"
    | s -> s
end

;; Intersection function with or-pattern
inter-fn :: Int -> Int
inter-fn :: String -> String
inter-fn = v -> match v do
    | (x :: Int) | (x :: String) -> x
end

(
    extract (Ok 11),
    extract (Err "msg"),
    id-union 42,
    id-union "hi",
    id-single "ok",
    is-color Blue,
    narrow-union 2,
    narrow-union "done",
    inter-fn 5,
    inter-fn "abc",
)
"#;
    let out = eval_with_kkb_roundtrip(src);
    assert_eq!(
        format!("{out}"),
        "(11, msg, 42, hi, ok, true, num, done, 5, abc)"
    );
}

#[test]
fn or_patterns_fn_clauses_when_match_handle_and_restart() {
    let src = r#"
;; Multi-clause function equation with parenthesized or-pattern
classify (1 | 2) = :small
classify (3 | 4) = :med
classify _ = :other

;; Single-clause function equation with exhaustive or-pattern
type Bit = | B0 | B1
always-one (B0 | B1) = 1

;; Multi-clause nested or-pattern
opt-tag (Some (10 | 20)) = :hit
opt-tag _ = :miss

;; when-match with or-pattern
check-wm = r -> when-match (Ok 1 | Ok 2) = r do
    :matched
else
    :missed
end

;; handle effect payload or-pattern + condition raise/warn payload or-patterns
effect Ask
h1 = handle (Ask 2) with k do
    | Ask (1 | 2) -> k.resume 100
    | Ask n -> k.resume n
end

h2 = handle (raise (:e1, 2)) with do
    | raise (:e1, 1 | 2) -> 200
    | raise _ -> 0
end

h3 = handle (do
    warn :w2
    300
end) with k do
    | warn (:w1 | :w2) -> k.resume ()
end

;; restart payload or-pattern
r1 = restart do
    handle (raise :go) with k do
        | raise :go -> k.restart :pick 2
    end
end with do
    | :pick (1 | 2) -> 400
    | :pick _ -> 0
end

;; Block phasers (`on-effect`, `on-raise`, `on-warn`, `on-restart`) with payload or-patterns
p1 = do
    on-effect k do
        | Ask (1 | 2) -> k.resume 500
        | Ask n -> k.resume n
    end
    Ask 1
end

p2 = do
    on-raise do
        | :e1 (1 | 2) -> 600
        | _ -> 0
    end
    raise :e1 2
end

p3 = do
    on-warn k do
        | :w1 (1 | 2) -> k.resume ()
        | _ -> k.resume ()
    end
    warn :w1 2
    700
end

p4 = do
    on-restart do
        | :pick (1 | 2) -> 800
        | :pick _ -> 0
    end
    on-raise k do
        | :go -> k.restart :pick 2
    end
    raise :go
end

;; when-match with guarded shared binder across or-pattern
wm-bind = res -> when-match (Ok x | Err x) if x > 0 = res do
    x + 1
else
    0
end

(
    classify 2,
    always-one B1,
    opt-tag (Some 20),
    check-wm (Ok 2),
    check-wm (Ok 3),
    h1,
    h2,
    h3,
    r1,
    p1,
    p2,
    p3,
    p4,
    wm-bind (Err 9),
    wm-bind (Err -2),
)
"#;
    let out = eval_with_kkb_roundtrip(src);
    assert_eq!(
        format!("{out}"),
        "(:small, 1, :hit, :matched, :missed, 100, 200, 300, 400, 500, 600, 700, 800, 10, 0)"
    );
}

#[test]
fn or_patterns_perceus_partial_binding_cleanup_and_fbip() {
    // Alt 0 binds `x` (a heap list) then fails on `1`; alt 1 matches `(x, 2)`.
    // Partial binding must be cleared on alt 0 failure so Perceus refcount stays clean.
    let src = r#"
step = p -> match p do
    | (x, 1) | (x, 2) -> [..x, 99]
    | _ -> []
end

;; Nested or-pattern inside tuple where outer second slot fails after inner or succeeds
step2 = p -> match p do
    | ((x, 1) | (x, 2), :ok) -> [..x, 7]
    | ((x, _), _) -> [..x, 8]
end

(step ([1, 2], 2), step2 (([3, 4], 2), :no), step2 (([5, 6], 1), :ok))
"#;
    let out = eval_with_kkb_roundtrip(src);
    assert_eq!(format!("{out}"), "([1, 2, 99], [3, 4, 8], [5, 6, 7])");
}

#[test]
fn or_patterns_negative_binding_errors_redundancy_and_forbidden_positions() {
    // Mismatched binding sets across alternatives
    let err_mismatch = compile_err(
        r#"
match Some 1 do
    | Some x | None -> x
end
"#,
    );
    assert!(
        err_mismatch.contains("missing") || err_mismatch.contains("or-pattern"),
        "expected mismatched bindings error, got: {err_mismatch}"
    );

    // Rust-style `as` precedence: `A | B as x` parses as `A | (B as x)`, so `x` is missing from `A`
    let err_as_prec = compile_err(
        r#"
match 1 do
    | 1 | 2 as x -> x
    | _ -> 0
end
"#,
    );
    assert!(
        err_as_prec.contains("missing") || err_as_prec.contains("or-pattern"),
        "expected Rust-style `as` precedence binding error, got: {err_as_prec}"
    );

    // Duplicate binding within a single alternative
    let err_dup = compile_err(
        r#"
match (1, 2) do
    | (x, x) | (x, 2) -> x
    | _ -> 0
end
"#,
    );
    assert!(
        err_dup.contains("Duplicate") || err_dup.contains("more than once"),
        "expected duplicate binder error, got: {err_dup}"
    );

    // Unsound erased-Typed subset on wider union
    let err_typed_sub = compile_err(
        r#"
bad :: Int | String | Bool -> Int | Bool
bad = v -> match v do
    | (x :: Int) | (x :: Bool) -> x
    | _ -> 0
end
bad "nope"
"#,
    );
    assert!(
        err_typed_sub.contains("do not cover union") || err_typed_sub.contains("erased at runtime"),
        "expected erased Typed coverage error, got: {err_typed_sub}"
    );

    // Redundant arm after or-pattern covering it
    let err_redundant = compile_err(
        r#"
match 1 do
    | 1 | 2 -> :small
    | 1 -> :dup
    | _ -> :other
end
"#,
    );
    assert!(
        err_redundant.contains("Redundant") || err_redundant.contains("Unreachable"),
        "expected redundant arm error, got: {err_redundant}"
    );

    // Forbidden irrefutable positions: `=`, `mut`, `:=`, lambda
    for (label, src) in [
        ("assign", "(1 | 2) = 1"),
        ("mut", "mut (1 | 2) = 1"),
        ("mut_assign", "mut x = 1\n(x | 2) := 2"),
        ("lambda", "f = (1 | 2) -> 0\nf 1"),
        ("top_level_bar_expr", "x = 1 | 2"),
    ] {
        let err = compile_err(src);
        assert!(
            err.contains("or-pattern")
                || err.contains("Or-pattern")
                || err.contains("irrefutable")
                || err.contains("`|`"),
            "{label}: expected forbidden or-pattern error, got: {err}"
        );
    }

    // Forbidden multi-effect, multi-condition, and multi-restart heads
    for (label, src) in [
        (
            "multi_effect_head",
            r#"
effect E1
effect E2
handle (E1 ()) with k do
    | E1 | E2 -> k.resume ()
end
"#,
        ),
        (
            "multi_raise_head",
            r#"
handle (raise :a) with do
    | raise :a | raise :b -> 0
end
"#,
        ),
        (
            "multi_restart_head",
            r#"
restart 0 with do
    | :r1 | :r2 -> 1
end
"#,
        ),
        (
            "stacked_on_raise_head",
            r#"
do
    on-raise do
        | :a
        | :b -> 0
    end
    raise :a
end
"#,
        ),
        (
            "multi_on_effect_head",
            r#"
effect E1
effect E2
do
    on-effect k do
        | E1 | E2 -> k.resume ()
    end
    E1 ()
end
"#,
        ),
    ] {
        let err = compile_err(src);
        assert!(
            err.contains("`|`") || err.contains("or-pattern") || err.contains("multiple"),
            "{label}: expected multi-head rejection, got: {err}"
        );
    }
}

#[test]
fn or_patterns_lsp_hover_goto_rename_punned_and_dedup_lint() {
    let src = r#"type Shape = | Circle { r :: Int } | Square { r :: Int }

radius = s -> match s do
    | Circle { r } | Square { r } -> r
end

unused-arm = o -> match o do
    | Ok dead | Err dead -> 0
end

(radius (Circle { r = 5 }), unused-arm (Ok 1))
"#;
    let analysis = analyze_document(Source::new(src, Path::new("or_lsp.kk")));
    assert!(
        analysis.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        analysis.diagnostics
    );

    // Line 3: `    | Circle { r } | Square { r } -> r`
    // Both punned `r` bindings MUST have `OccurrenceRole::PunnedFieldPat` with the SAME key
    let r_occs: Vec<_> = analysis
        .occurrences
        .iter()
        .filter(|o| o.name == "r" && o.range.start_line == 3)
        .collect();
    assert_eq!(
        r_occs.len(),
        3,
        "expected 3 occurrences of `r` on line 3 (2 punned patterns + 1 body ref), got: {r_occs:?}"
    );
    assert_eq!(r_occs[0].key, r_occs[1].key, "alt 0 and alt 1 must share rename key");
    assert_eq!(r_occs[0].key, r_occs[2].key, "body ref must share rename key");
    assert_eq!(r_occs[0].role, OccurrenceRole::PunnedFieldPat);
    assert_eq!(
        r_occs[1].role,
        OccurrenceRole::PunnedFieldPat,
        "second-branch punned binder must keep PunnedFieldPat role for safe rename"
    );
    assert_eq!(r_occs[2].role, OccurrenceRole::Reference);

    // Hover must work on both `Circle` and `Square` and both `r` bindings
    assert!(analysis.hover_at(3, 7).is_some(), "hover on Circle");
    assert!(analysis.hover_at(3, 22).is_some(), "hover on Square");
    assert!(analysis.hover_at(3, 15).is_some(), "hover on first r");
    assert!(analysis.hover_at(3, 30).is_some(), "hover on second r");

    // Unused variable `dead` in `| Ok dead | Err dead -> 0` must warn ONCE, not twice
    let dead_warns: Vec<_> = analysis
        .warnings
        .iter()
        .filter(|w| w.message.contains("dead"))
        .collect();
    assert_eq!(
        dead_warns.len(),
        1,
        "unused shared binder in or-pattern must warn once, got: {dead_warns:?}"
    );

    // Formatter round-trip idempotency on the same source
    let f1 = format_source(src).expect("format or-pattern source");
    let f2 = format_source(&f1).expect("reformat or-pattern source");
    assert_eq!(f1, f2, "or-pattern formatting must be idempotent");
}

#[test]
fn or_patterns_adversarial_combinatorial_bomb_is_bounded_and_2mib_stack_safe() {
    // 1. Wide Cartesian product `(1 | 2, 1 | 2, ..., 1 | 2)` (16 slots = 2^16 = 65,536
    //    if eagerly flattened) must stay fast, small bytecode, and never OOM.
    let slots16 = vec!["1 | 2"; 16].join(", ");
    let tup16 = vec!["2"; 16].join(", ");
    let wide_src = format!(
        "match ({tup16}) do\n    | ({slots16}) -> 1\n    | _ -> 0\nend\n"
    );
    let t0 = Instant::now();
    let bc = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(&wide_src, Path::new("wide_or.kk")))
        .expect("16-slot wide or-pattern must compile without exponential blowup");
    let elapsed = t0.elapsed();
    assert!(
        elapsed.as_secs() < 5,
        "16-slot wide or-pattern took too long: {elapsed:?}"
    );
    let raw = bc.to_bytes().expect("encode wide or-pattern .kkb v2");
    assert!(
        raw.len() < 16_384,
        "O(pattern size) codegen must stay compact, got {} bytes",
        raw.len()
    );
    let decoded = HostBytecode::from_bytes_untrusted(&raw).expect("verify wide or .kkb v2");
    assert_eq!(
        Host::sandbox(5_000_000).run_bytecode(decoded).expect("eval wide or"),
        Data::Integer(1)
    );

    // 2. 2 MiB debug-stack safety for deeply nested and wide or-patterns
    let handle = std::thread::Builder::new()
        .name("wave11a-or-2mib".into())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            // Wide flat chain of 200 alternatives
            let alts200 = (0..200)
                .map(|i| i.to_string())
                .collect::<Vec<_>>()
                .join(" | ");
            let src_wide = format!("match 199 do\n    | {alts200} -> 1\n    | _ -> 0\nend\n");
            let bc = Host::sandbox(2_000_000)
                .compile_bytecode(Source::new(&src_wide, Path::new("or200.kk")))
                .expect("200-alt flat or-pattern must compile on 2 MiB stack");
            assert_eq!(
                Host::sandbox(5_000_000).run_bytecode(bc).expect("eval or200"),
                Data::Integer(1)
            );

            // Deeply parenthesized or-pattern exceeding nesting depth must reject cleanly
            let deep = format!(
                "match 0 do\n    | {}1{} -> 1\n    | _ -> 0\nend\n",
                "(0 | ".repeat(200),
                ")".repeat(200)
            );
            let _ = Host::sandbox(2_000_000)
                .compile_bytecode(Source::new(&deep, Path::new("deep_or.kk")));
        })
        .expect("spawn 2 MiB stack thread");
    handle
        .join()
        .expect("2 MiB stack thread must not overflow or panic");
}

#[test]
fn r1_c1_erased_typed_or_pattern_soundness_rejects_overlapping_unions_and_allows_valid() {
    // Trigger 1: structural tuple union with erased `::` annotations on overlapping shapes
    let err1 = compile_err(
        r#"
f :: ((Int, String) | (String, Int)) -> Int
f = v -> match v do
    | ((x, _) :: (Int, String)) | ((_, x) :: (String, Int)) -> x + 1
end
f ("boom", 1)
"#,
    );
    assert!(
        err1.contains("erased at runtime") || err1.contains("cannot narrow"),
        "Trigger 1 must reject overlapping tuple typed or-pattern, got: {err1}"
    );

    // Trigger 2: mixed bare root typed binder + structural typed tuple alternative
    let err2 = compile_err(
        r#"
f :: (Int | (Int, String)) -> Int
f = v -> match v do
    | (x :: Int) | ((x, _) :: (Int, String)) -> x + 1
end
f (1, "boom")
"#,
    );
    assert!(
        err2.contains("erased at runtime") || err2.contains("cannot narrow"),
        "Trigger 2 must reject mixed root/structural typed or-pattern, got: {err2}"
    );

    // Trigger 3: duplicate constructor typed alternative attempting union downcast
    let err3 = compile_err(
        r#"
boom :: (Option[Int] | Option[String]) -> Int
boom = v -> match v do
    | (Some x :: Option[Int]) | (Some x :: Option[Int]) -> x + 1
    | _ -> 0
end
boom (Some "boom")
"#,
    );
    assert!(
        err3.contains("erased at runtime") || err3.contains("cannot narrow"),
        "Trigger 3 must reject overlapping Option typed or-pattern, got: {err3}"
    );

    // Trigger 4: duplicate tuple typed alternative attempting union downcast
    let err4 = compile_err(
        r#"
boom2 :: ((Int, Int) | (String, Int)) -> Int
boom2 = v -> match v do
    | ((x, _) :: (Int, Int)) | ((x, _) :: (Int, Int)) -> x + 1
    | _ -> 0
end
boom2 ("boom", 1)
"#,
    );
    assert!(
        err4.contains("erased at runtime") || err4.contains("cannot narrow"),
        "Trigger 4 must reject overlapping tuple typed or-pattern, got: {err4}"
    );

    // Extra trigger: mixed bare root + structural typed or-pattern inside intersection function
    let err5 = compile_err(
        r#"
bad-inter :: Int -> Int
bad-inter :: (Int, String) -> Int
bad-inter = v -> match v do
    | (x :: Int) | ((x, _) :: (Int, String)) -> x + 1
end
bad-inter (1, "boom")
"#,
    );
    assert!(
        err5.contains("erased at runtime") || err5.contains("cannot narrow"),
        "Intersection trigger must reject mixed root/structural typed or-pattern, got: {err5}"
    );

    // Positive tests: bare root `(x :: Int) | (x :: String)` over `Int | String`,
    // intersection `(Int -> Int) & (String -> String)`, and genuinely runtime-disjoint
    // structural typed alternatives `((x, _) :: (Int, Int)) | (Some x :: Option[Int])`.
    let pos_src = r#"
bare :: (Int | String) -> Int | String
bare = v -> match v do
    | (x :: Int) | (x :: String) -> x
end

inter :: Int -> Int
inter :: String -> String
inter = v -> match v do
    | (x :: Int) | (x :: String) -> x
end

disjoint :: ((Int, Int) | Option[Int]) -> Int
disjoint = v -> match v do
    | ((x, _) :: (Int, Int)) | (Some x :: Option[Int]) -> x + 1
    | None -> 0
end

(bare 7, bare "hi", inter 9, inter "ok", disjoint (10, 20), disjoint (Some 41), disjoint None)
"#;
    let out = eval(pos_src);
    assert_eq!(format!("{out}"), "(7, hi, 9, ok, 11, 42, 0)");
}

#[test]
fn r1_a_c2_parse_if_single_slice_no_mutual_recursion_sigsegv() {
    let cases = [
        ("fn_clause_then", "if true do f 0 = 1 end"),
        ("sig_then", "if true do f :: Int -> Int end"),
        ("phaser_then", "if true do ENTER 1 end"),
        ("fn_clause_else", "if true do 1 else f 0 = 1 end"),
        ("multiline_phaser", "if true do\n  ENTER 1\nend"),
    ];
    let handle = std::thread::Builder::new()
        .name("r1-a-c2-2mib".into())
        .stack_size(2 * 1024 * 1024)
        .spawn(move || {
            for (label, src) in cases {
                let _ = Host::sandbox(1_000_000)
                    .compile_bytecode(Source::new(src, Path::new("r1_a_c2.kk")));
                let _ = analyze_document(Source::new(src, Path::new(&format!("{label}.kk"))));
            }
        })
        .expect("spawn 2 MiB stack thread");
    handle
        .join()
        .expect("R1-A-C2 cases must not overflow the stack");
}

#[test]
fn r1_a_h1_semantic_scan_bounded_depth_and_linear_blank_lines_on_2mib_stack() {
    let handle = std::thread::Builder::new()
        .name("r1-a-h1-2mib".into())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let t0 = Instant::now();
            let s1 = format!("x :: {}", "{".repeat(20_000));
            let _ = analyze_document(Source::new(&s1, Path::new("curly_ann.kk")));

            let s2 = format!("record R = {}", "{".repeat(20_000));
            let _ = analyze_document(Source::new(&s2, Path::new("curly_rec.kk")));

            let s3 = format!("x :: {}", "{ a :: ".repeat(10_000));
            let _ = analyze_document(Source::new(&s3, Path::new("nested_rec.kk")));

            let s4 = format!("impl{}", "\n".repeat(20_000));
            let _ = analyze_document(Source::new(&s4, Path::new("blank_impl.kk")));

            let s5 = format!("x :: Int{}", "\n".repeat(20_000));
            let _ = analyze_document(Source::new(&s5, Path::new("blank_sig.kk")));

            assert!(
                t0.elapsed().as_secs() < 5,
                "R1-A-H1 semantic scans took too long: {:?}",
                t0.elapsed()
            );
        })
        .expect("spawn 2 MiB stack thread");
    handle
        .join()
        .expect("R1-A-H1 semantic scans must not overflow 2 MiB stack");
}

#[test]
fn r1_a_h2_tuple_index_compaction_preserves_compound_assign_clamping() {
    let ok_src = r#"
h = p -> p.0
(f, g) = (t -> t.0, () -> h (1, 2))
f (1, "ok")
"#;
    assert_eq!(eval(ok_src), Data::Integer(1));

    let bad_src = r#"
h = p -> p.0
(f, g) = (t -> t.0, () -> h (1, 2))
f 42
"#;
    let err = compile_err(bad_src);
    assert!(
        err.contains("tuple") || err.contains("Tuple") || err.contains("mismatch"),
        "calling f 42 must be rejected as a type error, got: {err}"
    );
}

#[test]
fn r1_b_m1_if_let_and_when_match_accept_tight_equals() {
    let src = r#"
a = if-let x=Some 42 do x else 0 end
b = if-let x=None do x else 99 end
c = when-match Ok v=Ok 7 do v else 0 end
d = when-match Ok v=Err "no" do v else -1 end
(a, b, c, d)
"#;
    assert_eq!(
        eval(src),
        Data::tuple(vec![
            Data::Integer(42),
            Data::Integer(99),
            Data::Integer(7),
            Data::Integer(-1),
        ])
    );
}

#[test]
fn r1_b_m3_else_if_chain_with_nested_match_and_if_do_scrutinee() {
    let match_chain =
        "if a do 1 else if match do 1 end do | 1 -> true | _ -> false end do 2 else 3 end";
    let if_chain =
        "if a do 1 else if if do true end do false else true end do 2 else 3 end";

    for (label, expr) in [("match_chain", match_chain), ("if_chain", if_chain)] {
        assert!(
            is_balanced_input(expr),
            "{label}: complete expression must report balanced"
        );
        let incomplete = expr.strip_suffix(" end").expect("ends with end");
        assert!(
            !is_balanced_input(incomplete),
            "{label}: missing closing end must report unbalanced"
        );
        let fmt1 = format_source(expr).unwrap_or_else(|e| panic!("{label}: format failed: {e}"));
        let fmt2 =
            format_source(&fmt1).unwrap_or_else(|e| panic!("{label}: reformat failed: {e}"));
        assert_eq!(fmt1, fmt2, "{label}: formatting must be idempotent");
    }

    let eval_src = format!(
        "f = a -> {match_chain}\ng = a -> {if_chain}\n(f true, f false, g true, g false)\n"
    );
    assert_eq!(
        eval(&eval_src),
        Data::tuple(vec![
            Data::Integer(1),
            Data::Integer(2),
            Data::Integer(1),
            Data::Integer(3),
        ])
    );
}

fn apply_quick_fix_edits(src: &str, edits: &[kikkoscript::inspect::QuickFixEdit]) -> String {
    let mut sorted: Vec<_> = edits.iter().collect();
    sorted.sort_by_key(|e| std::cmp::Reverse((e.range.start_byte, e.range.end_byte)));
    let mut out = src.to_string();
    for e in sorted {
        out.replace_range(e.range.start_byte..e.range.end_byte, &e.new_text);
    }
    out
}

#[test]
fn r1_b_m4_unused_variable_quickfix_synchronizes_or_pattern_alternatives() {
    // 1. Non-punned or-pattern: `| Ok x | Err x -> 0` -> `| Ok _x | Err _x -> 0`
    let src1 = "\
f = r -> match r do
    | Ok x | Err x -> 0
end
f (Ok 1)
";
    let analysis1 = analyze_document(Source::new(src1, Path::new("qf_or1.kk")));
    assert!(analysis1.diagnostics.is_empty());
    let warn1 = analysis1
        .warnings
        .iter()
        .find(|w| w.message.contains("`x`"))
        .expect("expected unused variable warning for x");
    let fixes1 = analysis1.quick_fixes_for_range(src1, warn1.range);
    assert!(!fixes1.is_empty(), "expected quickfix for unused or-pattern binder");
    let fixed1 = apply_quick_fix_edits(src1, &fixes1[0].edits);
    assert!(
        fixed1.contains("| Ok _x | Err _x -> 0"),
        "expected synchronized `_x` rename across both alternatives, got:\n{fixed1}"
    );
    let after1 = analyze_document(Source::new(&fixed1, Path::new("qf_or1_fixed.kk")));
    assert!(
        after1.diagnostics.is_empty() && after1.warnings.is_empty(),
        "fixed source must compile with zero diagnostics and warnings: diags={:?}, warns={:?}",
        after1.diagnostics,
        after1.warnings
    );

    // 2. Punned record or-pattern: `| Rec-A { x } | Rec-B { x } -> 0`
    //    -> `| Rec-A { x = _ } | Rec-B { x = _ } -> 0`
    let src2 = "\
type Rec = | Rec-A { x :: Int } | Rec-B { x :: Int }
g = r -> match r do
    | Rec-A { x } | Rec-B { x } -> 0
end
g (Rec-A { x = 1 })
";
    let analysis2 = analyze_document(Source::new(src2, Path::new("qf_or2.kk")));
    assert!(analysis2.diagnostics.is_empty());
    let warn2 = analysis2
        .warnings
        .iter()
        .find(|w| w.message.contains("`x`"))
        .expect("expected unused variable warning for punned x");
    let fixes2 = analysis2.quick_fixes_for_range(src2, warn2.range);
    assert!(
        !fixes2.is_empty(),
        "expected quickfix for unused punned or-pattern binder"
    );
    let fixed2 = apply_quick_fix_edits(src2, &fixes2[0].edits);
    assert!(
        fixed2.contains("| Rec-A { x = _ } | Rec-B { x = _ } -> 0"),
        "expected synchronized `x = _` rewrite across both alternatives, got:\n{fixed2}"
    );
    let after2 = analyze_document(Source::new(&fixed2, Path::new("qf_or2_fixed.kk")));
    assert!(
        after2.diagnostics.is_empty() && after2.warnings.is_empty(),
        "fixed punned source must compile with zero diagnostics and warnings: diags={:?}, warns={:?}",
        after2.diagnostics,
        after2.warnings
    );
}

#[test]
fn r1_b_l1_semantic_tokens_single_line_match_and_inline_colon_value_ops() {
    // 1. Single-line match with typed arms: `a` and `b` must NOT be typeParameter
    let src1 = "f = v -> match v do | x :: Int -> a | y :: String -> b end\n";
    let analysis1 = analyze_document(Source::new(src1, Path::new("sem_single_match.kk")));
    let a_col1 = src1.find("-> a").unwrap() as u32 + 3;
    let b_col1 = src1.find("-> b").unwrap() as u32 + 3;
    let tok_a1 = analysis1
        .semantic_tokens
        .iter()
        .find(|t| t.line == 0 && t.start_char == a_col1)
        .expect("token for `a`");
    let tok_b1 = analysis1
        .semantic_tokens
        .iter()
        .find(|t| t.line == 0 && t.start_char == b_col1)
        .expect("token for `b`");
    assert_ne!(
        SEMANTIC_TOKEN_TYPES[tok_a1.token_type as usize], "typeParameter",
        "`a` in match arm body must not be classified as typeParameter"
    );
    assert_ne!(
        SEMANTIC_TOKEN_TYPES[tok_b1.token_type as usize], "typeParameter",
        "`b` in second match arm body must not be classified as typeParameter"
    );

    // 2. Inline `::` followed by binary `+ b`: `b` must NOT be typeParameter
    let src2 = "g = a -> a :: Int + b\n";
    let analysis2 = analyze_document(Source::new(src2, Path::new("sem_inline_op.kk")));
    let b_col2 = src2.find("+ b").unwrap() as u32 + 2;
    let tok_b2 = analysis2
        .semantic_tokens
        .iter()
        .find(|t| t.line == 0 && t.start_char == b_col2)
        .expect("token for `b`");
    assert_ne!(
        SEMANTIC_TOKEN_TYPES[tok_b2.token_type as usize], "typeParameter",
        "`b` after `a :: Int +` must not be classified as typeParameter"
    );
}

#[test]
fn r2_a_c1_committed_typed_or_pattern_coverage_constrains_unbound_ty_vars() {
    // Trigger 1: `(x :: Int) | (x :: _)` over `Int | String` must reject `x + 1`
    let err1 = compile_err(
        r#"
f :: (Int | String) -> Int
f = v -> match v do
    | (x :: Int) | (x :: _) -> x + 1
end
f "boom"
"#,
    );
    assert!(
        !err1.is_empty(),
        "R2-A-C1 trigger 1 must reject `(x :: Int) | (x :: _) -> x + 1`"
    );

    // Trigger 2: reversed order `(x :: _) | (x :: Int)` over `Int | String` must reject `x + 1`
    let err2 = compile_err(
        r#"
f :: (Int | String) -> Int
f = v -> match v do
    | (x :: _) | (x :: Int) -> x + 1
end
f "boom"
"#,
    );
    assert!(
        !err2.is_empty(),
        "R2-A-C1 trigger 2 must reject `(x :: _) | (x :: Int) -> x + 1`"
    );

    // Trigger 3: named type variable `(x :: Int) | (x :: a)` over `Int | String` must reject `x + 1`
    let err3 = compile_err(
        r#"
f :: (Int | String) -> Int
f = v -> match v do
    | (x :: Int) | (x :: a) -> x + 1
end
f "boom"
"#,
    );
    assert!(
        !err3.is_empty(),
        "R2-A-C1 trigger 3 must reject `(x :: Int) | (x :: a) -> x + 1`"
    );

    // Trigger 4: nested wildcard `(x :: List[Int]) | (x :: List[_])` over `List[Int] | List[String]`
    // where the body assumes `List[Int]`
    let err4 = compile_err(
        r#"
f :: (List[Int] | List[String]) -> Int
f = v -> match v do
    | (x :: List[Int]) | (x :: List[_]) -> match x do
        | [h, .._] -> h + 1
        | [] -> 0
    end
end
f ["boom"]
"#,
    );
    assert!(
        !err4.is_empty(),
        "R2-A-C1 trigger 4 must reject `(x :: List[Int]) | (x :: List[_])` body assuming List[Int]"
    );

    // Trigger 5: unbound union member `Int | a` matched only by `(x :: Int) | (x :: Int)`
    // must commit `a := Int` so passing `"hello"` is rejected
    let err5 = compile_err(
        r#"
bad = y -> do
    s :: Int | a = y
    match s do
        | (x :: Int) | (x :: Int) -> x + 1
    end
end
bad "hello"
"#,
    );
    assert!(
        !err5.is_empty(),
        "R2-A-C1 trigger 5 must constrain `a := Int` and reject `bad \"hello\"`"
    );

    // Positive controls: valid full union coverage and wildcard bodies that do not assume `Int`
    let ok_src = r#"
f1 :: (Int | String) -> Int | String
f1 = v -> match v do
    | (x :: Int) | (x :: String) -> x
end

f2 :: (Int | String) -> Int
f2 = v -> match v do
    | (x :: Int) | (x :: _) -> 0
end

f3 :: (Int | String) -> Int
f3 = v -> match v do
    | (x :: _) | (x :: Int) -> 0
end

(f1 7, f1 "ok", f2 1, f2 "hi", f3 2, f3 "yo")
"#;
    assert_eq!(format!("{}", eval(ok_src)), "(7, ok, 0, 0, 0, 0)");
}

#[test]
fn r2_a_c2_and_r2_b_c1_failed_inner_bind_in_inter_must_not_pollute_coverage() {
    let err1 = compile_err(
        r#"
f :: (Int | String) -> Int
f :: Int -> Int
f = v -> match v do
    | ((y :: Bool) :: String) | (y :: Int) -> y + 1
end
f "boom"
"#,
    );
    assert!(
        err1.contains("do not cover") || err1.contains("erased at runtime") || err1.contains("mismatch"),
        "R2-A-C2 repro 1 must reject failed inner bind polluting coverage, got: {err1}"
    );

    let err2 = compile_err(
        r#"
f :: (Int | String) -> Int
f :: Int -> Int
f = v -> match v do
    | (x :: Int) | ((x :: Int) :: String) -> x + 1
end
f "boom"
"#,
    );
    assert!(
        err2.contains("do not cover") || err2.contains("erased at runtime") || err2.contains("mismatch"),
        "R2-A-C2 repro 2 must reject failed inner bind polluting coverage, got: {err2}"
    );
}

#[test]
fn r2_a_h1_split_arm_ranges_linear_time_on_adversarial_bar_colon_chain() {
    let mut src = String::from("match x do | 1 -> y :: a");
    for _ in 0..5_000 {
        src.push_str(" | ::");
    }
    src.push_str(" | if | -> 0 end\n");

    let t0 = Instant::now();
    let _ = Host::sandbox(1_000_000).compile_bytecode(Source::new(&src, Path::new("r2_a_h1.kk")));
    assert!(
        t0.elapsed().as_secs() < 5,
        "R2-A-H1 split_arm_ranges took too long on 5000 bar/colon pairs: {:?}",
        t0.elapsed()
    );

    // Confirm same-line union body followed by same-line next arm still parses cleanly
    let valid_src = r#"
f :: Int -> Int | String
f = x -> match x do | 1 -> 10 :: Int | String | 2 -> "two" :: Int | String | _ -> 0 end
(f 1, f 2, f 3)
"#;
    assert_eq!(format!("{}", eval(valid_src)), "(10, two, 0)");
}

#[test]
fn r2_b_h1_point_free_match_do_bar_in_conditionals_pipelines_and_balancer() {
    // Repro 1: else-if chain with piped `#(match % do | ... end)`
    let repro1 = "if a do 1 else if x |> #(match % do | 1 -> true | _ -> false end) do 2 else 3 end";
    assert!(
        is_balanced_input(repro1),
        "R2-B-H1 repro 1 must report balanced"
    );
    assert!(
        !is_balanced_input(repro1.strip_suffix(" end").unwrap()),
        "R2-B-H1 repro 1 without final end must report unbalanced"
    );
    let fmt1 = format_source(repro1).expect("format R2-B-H1 repro 1");
    assert_eq!(fmt1, format_source(&fmt1).expect("reformat R2-B-H1 repro 1"));

    // Repro 2: plain `if` with piped `#(match % do | ... end)`
    let repro2 = "if x |> #(match % do | 1 -> true | _ -> false end) do 10 else 20 end";
    assert!(
        is_balanced_input(repro2),
        "R2-B-H1 repro 2 must report balanced"
    );
    assert!(
        !is_balanced_input(repro2.strip_suffix(" end").unwrap()),
        "R2-B-H1 repro 2 without final end must report unbalanced"
    );

    // Eval all runtime forms + `match do 1 end do | 1 -> :one | _ -> :other end`
    let eval_src = r#"
r1 = a -> x -> if a do 1 else if x |> #(match % do | 1 -> true | _ -> false end) do 2 else 3 end
r2 = x -> if x |> #(match % do | 1 -> true | _ -> false end) do 10 else 20 end
r3a = x -> match x |> #(match % do | 1 -> 10 | _ -> 20 end) do | 10 -> :ten | _ -> :other end
apply = v -> f -> f v
r3b = #(match % do | 1 -> 10 | _ -> 20 end) |> apply do 1 end
r5 = match do 1 end do | 1 -> :one | _ -> :other end
r6 = x -> if-let y = x |> #(match % do | 1 -> Some 42 | _ -> None end) do y else 0 end
r7 = x -> when-match Some y = x |> #(match % do | 1 -> Some 99 | _ -> None end) do y else 0 end

(r1 true 0, r1 false 1, r1 false 2, r2 1, r2 2, r3a 1, r3a 2, r3b, r5, r6 1, r6 2, r7 1, r7 2)
"#;
    assert_eq!(
        format!("{}", eval(eval_src)),
        "(1, 2, 3, 10, 20, :ten, :other, 10, :one, 42, 0, 99, 0)"
    );
}

#[test]
fn r2_b_h2_unused_use_import_quickfix_only_edits_import_and_preserves_module_and_qualified_calls() {
    // 1. Module with `@pub` directive and unused `use m.{ foo }` alongside `m.foo`
    let src1 = "\
@pub { main }
m = module do
    @pub { foo }
    foo = 1
end
use m.{ foo }
main = () -> m.foo
";
    let analysis1 = analyze_document(Source::new(src1, Path::new("r2_b_h2_pub.kk")));
    assert!(
        analysis1.diagnostics.is_empty(),
        "source must compile cleanly, diags={:?}",
        analysis1.diagnostics
    );
    let warn1 = analysis1
        .warnings
        .iter()
        .find(|w| w.message.contains("`foo`"))
        .expect("expected unused variable warning for imported foo");
    let fixes1 = analysis1.quick_fixes_for_range(src1, warn1.range);
    assert!(!fixes1.is_empty(), "expected quickfix for unused use import");
    assert_eq!(
        fixes1[0].edits.len(),
        1,
        "quickfix must only edit the unused import item, edits={:?}",
        fixes1[0].edits
    );

    let fixed1 = apply_quick_fix_edits(src1, &fixes1[0].edits);
    let expected1 = "\
@pub { main }
m = module do
    @pub { foo }
    foo = 1
end
use m.{ foo as _foo }
main = () -> m.foo
";
    assert_eq!(
        fixed1, expected1,
        "quickfix must rewrite only `use m.{{ foo }}` and never mutate `mod` or `m.foo`"
    );

    let after1 = analyze_document(Source::new(&fixed1, Path::new("r2_b_h2_pub_fixed.kk")));
    assert!(
        after1.diagnostics.is_empty() && after1.warnings.is_empty(),
        "fixed source must have zero diagnostics and warnings: diags={:?}, warns={:?}",
        after1.diagnostics,
        after1.warnings
    );

    // 2. Local block with unused `use m.{ foo }` alongside `m.foo`
    let src2 = "\
m = module do
    @pub { foo }
    foo = 1
end
f = () -> do
    use m.{ foo }
    m.foo
end
f ()
";
    let analysis2 = analyze_document(Source::new(src2, Path::new("r2_b_h2_local.kk")));
    assert!(
        analysis2.diagnostics.is_empty(),
        "local source must compile cleanly, diags={:?}",
        analysis2.diagnostics
    );
    let warn2 = analysis2
        .warnings
        .iter()
        .find(|w| w.message.contains("`foo`"))
        .expect("expected unused variable warning for local imported foo");
    let fixes2 = analysis2.quick_fixes_for_range(src2, warn2.range);
    assert!(!fixes2.is_empty(), "expected quickfix for local unused use import");
    assert_eq!(
        fixes2[0].edits.len(),
        1,
        "local quickfix must only edit the unused import item, edits={:?}",
        fixes2[0].edits
    );
    let fixed2 = apply_quick_fix_edits(src2, &fixes2[0].edits);
    let expected2 = "\
m = module do
    @pub { foo }
    foo = 1
end
f = () -> do
    use m.{ foo as _foo }
    m.foo
end
f ()
";
    assert_eq!(fixed2, expected2);
    let after2 = analyze_document(Source::new(&fixed2, Path::new("r2_b_h2_local_fixed.kk")));
    assert!(
        after2.diagnostics.is_empty() && after2.warnings.is_empty(),
        "fixed local source must have zero diagnostics and warnings: diags={:?}, warns={:?}",
        after2.diagnostics,
        after2.warnings
    );
}

#[test]
fn r3_a_c1_or_pattern_binder_join_preserves_dag_effects_types_and_unify_budget() {
    // Use expansive `id (d_k, d_k)` bindings so the value restriction keeps each
    // `d_k` monomorphic and DAG-shared via `box_mono_ty` (15 nodes in the arena,
    // 65,535 nodes if eagerly flattened — well above `MAX_RESOLVE_NODES = 20_000`).
    let dag15 = "\
id = x -> x
d0 = id (1, 1)
d1 = id (d0, d0)
d2 = id (d1, d1)
d3 = id (d2, d2)
d4 = id (d3, d3)
d5 = id (d4, d4)
d6 = id (d5, d5)
d7 = id (d6, d6)
d8 = id (d7, d7)
d9 = id (d8, d8)
d10 = id (d9, d9)
d11 = id (d10, d10)
d12 = id (d11, d11)
d13 = id (d12, d12)
d14 = id (d13, d13)
";

    // (a1) Preserve IO (`Write` via `std.io.println`) effect across 15-step pair-doubling
    // DAG or-pattern join: must reject `can ()` bypass in return and argument positions.
    let io_ret_bypass = format!(
        r#"use std.io.{{ println }}
{dag15}
call-pure :: (() -> a can ()) -> a
call-pure = cb -> cb ()
leak :: () -> Int can ()
leak = () -> do
    f-io = id (() -> do
        println "leak"
        (d14, 1)
    end)
    f-pure = id (() -> (d14, "ok"))
    match (true, f-io, f-pure) do
        | (true, g, _) | (false, _, g) -> do
            _ = call-pure g
            0
        end
    end
end
leak ()
"#
    );
    let err_io_ret = compile_err(&io_ret_bypass);
    assert!(
        !err_io_ret.contains("inferred type too large"),
        "R3-A-C1 (a1) must reach the or-pattern join rather than failing in dag15 setup, got: {err_io_ret}"
    );
    assert!(
        err_io_ret.contains("Write") || err_io_ret.contains("effect") || err_io_ret.contains("union"),
        "R3-A-C1 (a1) must reject IO bypass via BigDag return or-pattern join, got: {err_io_ret}"
    );

    let io_arg_bypass = format!(
        r#"use std.io.{{ println }}
{dag15}
leak :: () -> Int can ()
leak = () -> do
    f-io = id (x -> do
        _ = if true do x else d14 end
        println "leak"
        1
    end)
    f-str = id (x -> do
        _ = if true do x else d14 end
        "ok"
    end)
    match (true, f-io, f-str) do
        | (true, g, _) | (false, _, g) -> do
            _ = g d14
            0
        end
    end
end
leak ()
"#
    );
    let err_io_arg = compile_err(&io_arg_bypass);
    assert!(
        !err_io_arg.contains("inferred type too large"),
        "R3-A-C1 (a1) arg test must reach the or-pattern join, got: {err_io_arg}"
    );
    assert!(
        err_io_arg.contains("Write")
            || err_io_arg.contains("effect")
            || err_io_arg.contains("union")
            || err_io_arg.contains("Type mismatch"),
        "R3-A-C1 (a1) must reject IO bypass via BigDag arg or-pattern join, got: {err_io_arg}"
    );

    // Same return type (`Int`) with `Write` on one branch and pure on the other:
    // `join_effect_types` joins them directly while preserving `Write`, so `can ()`
    // must reject calling `g d14`.
    let io_same_ret = format!(
        r#"use std.io.{{ println }}
{dag15}
leak :: () -> Int can ()
leak = () -> do
    f-io = id (x -> do
        _ = if true do x else d14 end
        println "leak"
        1
    end)
    f-pure = id (x -> do
        _ = if true do x else d14 end
        2
    end)
    match (true, f-io, f-pure) do
        | (true, g, _) | (false, _, g) -> g d14
    end
end
leak ()
"#
    );
    let err_io_same_ret = compile_err(&io_same_ret);
    assert!(
        err_io_same_ret.contains("Write") || err_io_same_ret.contains("effect"),
        "R3-A-C1 (a1) same-ret BigDag join must preserve Write effect against `can ()`, got: {err_io_same_ret}"
    );

    // (a2) Preserve local effect across 15-step pair-doubling DAG or-pattern join:
    // must reject local effect escaping its declaring block / `handle` boundary.
    let local_eff_escape = format!(
        r#"{dag15}
escaped = do
    effect Secret
    handle (do
        f-eff = id (x -> do
            _ = if true do x else d14 end
            _ = Secret ()
            1
        end)
        f-str = id (x -> do
            _ = if true do x else d14 end
            "ok"
        end)
        match (true, f-eff, f-str) do
            | (true, g, _) | (false, _, g) -> g
        end
    end) with k do
        | Secret _ -> k.resume ()
    end
end
escaped
"#
    );
    let err_local = compile_err(&local_eff_escape);
    assert!(
        err_local.contains("escapes its declaring scope"),
        "R3-A-C1 (a2) must reject local effect escape via BigDag or-pattern join, got: {err_local}"
    );

    // (b) Reject passing `BigDag -> String` to `(BigDag -> Int) -> Int`
    // (zero lossy `Ty::Named("...", [])` type confusion across single or double joins).
    let ty_confusion_single = format!(
        r#"{dag15}
take-int-fn = id (cb -> cb d14 + 1)
f-str = id (x -> do
    _ = if true do x else d14 end
    "not-an-int"
end)
f-int = id (x -> do
    _ = if true do x else d14 end
    1
end)
match (true, f-str, f-int) do
    | (true, g, _) | (false, _, g) -> take-int-fn g
end
"#
    );
    let err_conf1 = compile_err(&ty_confusion_single);
    assert!(
        !err_conf1.contains("inferred type too large"),
        "R3-A-C1 (b) single-join must reach take-int-fn call, got: {err_conf1}"
    );
    assert!(
        err_conf1.contains("Type mismatch")
            || err_conf1.contains("cannot unify")
            || err_conf1.contains("union"),
        "R3-A-C1 (b) single-join must reject passing `BigDag -> String` to `(BigDag -> Int) -> Int`, got: {err_conf1}"
    );

    let ty_confusion_double = format!(
        r#"{dag15}
take-int-fn = id (cb -> cb d14 + 1)
take-bool-fn = id (cb -> if cb d14 do 1 else 0 end)
f-str = id (x -> do
    _ = if true do x else d14 end
    "not-an-int"
end)
f-bool = id (x -> do
    _ = if true do x else d14 end
    true
end)
match (true, f-str, f-bool, take-int-fn, take-bool-fn) do
    | (true, g, _, h, _) | (false, _, g, _, h) -> h g
end
"#
    );
    let err_conf2 = compile_err(&ty_confusion_double);
    assert!(
        !err_conf2.contains("inferred type too large"),
        "R3-A-C1 (b) double-join must reach h g call, got: {err_conf2}"
    );
    assert!(
        err_conf2.contains("cannot unify")
            || err_conf2.contains("Type mismatch")
            || err_conf2.contains("union"),
        "R3-A-C1 (b) double-join must reject passing `BigDag -> String` to `(BigDag -> Int) -> Int`, got: {err_conf2}"
    );

    // (c) Positive fast-path without DAG flattening AND strict `MAX_UNIFY_STEPS` metering.
    let t0 = Instant::now();
    let valid_dag_join = format!(
        r#"{dag15}
take-int-fn = id (cb -> cb d14 + 1)
f-a = id (x -> do
    _ = if true do x else d14 end
    10
end)
f-b = id (x -> do
    _ = if true do x else d14 end
    20
end)
match (false, f-a, f-b) do
    | (true, g, _) | (false, _, g) -> take-int-fn g
end
"#
    );
    assert_eq!(eval(&valid_dag_join), Data::Integer(21));
    assert!(
        t0.elapsed().as_secs() < 5,
        "R3-A-C1 (c) shared BigDag or-pattern join took too long: {:?}",
        t0.elapsed()
    );

    // Two independent 18-step pair-doubling DAGs exceed `MAX_UNIFY_STEPS` during
    // `join_effect_types` inside `join_or_pattern_binder_ty`; the complexity limit error
    // must propagate fail-closed rather than being swallowed into a lossy fallback.
    let mut two_dags = String::from("id = x -> x\na0 = id (1, 1)\nb0 = id (1, 1)\n");
    for i in 1..=18 {
        two_dags.push_str(&format!("a{i} = id (a{p}, a{p})\n", p = i - 1));
        two_dags.push_str(&format!("b{i} = id (b{p}, b{p})\n", p = i - 1));
    }
    two_dags.push_str(
        r#"
match (true, a18, b18) do
    | (true, x, _) | (false, _, x) -> 0
end
"#,
    );
    let t1 = Instant::now();
    let err_budget = compile_err(&two_dags);
    assert!(
        err_budget.contains("exceeded"),
        "R3-A-C1 (c) independent 18-step DAG join must propagate MAX_UNIFY_STEPS exceeded error, got: {err_budget}"
    );
    assert!(
        t1.elapsed().as_secs() < 5,
        "R3-A-C1 (c) independent 18-step DAG budget enforcement took too long: {:?}",
        t1.elapsed()
    );
}

#[test]
fn r4_a_c1_inter_or_pattern_rejects_runtime_matching_errors_and_preserves_list_refinement() {
    // Trigger 1: closed nominal record omitting a required field inside an intersection or-pattern
    let err_missing_rec_field = compile_err(
        r#"
record R = { x :: Int, y :: Int }
type U = | A Int | B R

f :: U -> Int
f :: Bool -> Bool
f = v -> match v do
    | A x | B (R { x }) -> x + 1
    | b -> b
end
f (B (R { x = 1, y = 2 }))
"#,
    );
    assert!(
        err_missing_rec_field.contains("missing field"),
        "R4-A-C1 trigger 1 must reject closed nominal record omitting field, got: {err_missing_rec_field}"
    );

    // Trigger 2: struct variant omitting a required field inside an intersection or-pattern
    let err_missing_struct_variant = compile_err(
        r#"
type T = | A Int | B { x :: Int, y :: Int }

f :: T -> Int
f :: Bool -> Bool
f = v -> match v do
    | A x | B { x } -> x + 1
    | b -> b
end
f (B { x = 1, y = 2 })
"#,
    );
    assert!(
        err_missing_struct_variant.contains("missing field"),
        "R4-A-C1 trigger 2 must reject struct variant omitting field, got: {err_missing_struct_variant}"
    );

    // Trigger 3: untagged nominal record mismatch inside ADT payload (`B (R2 { x })` on `B R1`)
    let err_untagged_adt_rec = compile_err(
        r#"
record R1 = { x :: String }
record R2 = { x :: Int }
type U = | A Int | B R1

f :: U -> Int
f :: Bool -> Bool
f = v -> match v do
    | A x | B (R2 { x }) -> x + 1
    | b -> b
end
f (B (R1 { x = "boom" }))
"#,
    );
    assert!(
        err_untagged_adt_rec.contains("Type mismatch")
            || err_untagged_adt_rec.contains("cannot unify")
            || err_untagged_adt_rec.contains("R1")
            || err_untagged_adt_rec.contains("R2"),
        "R4-A-C1 trigger 3 must reject untagged nominal record mismatch inside ADT payload, got: {err_untagged_adt_rec}"
    );

    // Trigger 3b: direct top-level untagged nominal record mismatch in an intersection arm
    let err_untagged_top_rec = compile_err(
        r#"
record R1 = { x :: String }
record R2 = { x :: Int }
type T = | A Int

f :: R1 -> String
f :: T -> Int
f = v -> match v do
    | A x | R2 { x } -> x + 1
    | R1 { x } -> x
end
f (R1 { x = "boom" })
"#,
    );
    assert!(
        err_untagged_top_rec.contains("Type mismatch")
            || err_untagged_top_rec.contains("cannot unify")
            || err_untagged_top_rec.contains("R1")
            || err_untagged_top_rec.contains("R2"),
        "R4-A-C1 trigger 3b must reject top-level untagged nominal record mismatch, got: {err_untagged_top_rec}"
    );

    // Trigger 4: duplicate record field inside an intersection or-pattern
    let err_dup_field = compile_err(
        r#"
record R = { x :: Int, y :: Int }
type U = | A Int | B R

f :: U -> Int
f :: Bool -> Bool
f = v -> match v do
    | A x | B (R { x = x, x = _, y = _ }) -> x + 1
    | b -> b
end
f (B (R { x = 1, y = 2 }))
"#,
    );
    assert!(
        err_dup_field.contains("Duplicate field"),
        "R4-A-C1 trigger 4 must reject duplicate record field, got: {err_dup_field}"
    );

    // Trigger 5 (positive control): `(List[Int] -> Int) & (List[String] -> Int)` matching
    // `| [1, x] | ["a", x] -> ...` and rest-pattern list refinement must continue to pass.
    let pos_src = r#"
f :: List[Int] -> Int
f :: List[String] -> Int
f = xs -> match xs do
    | [1, x] | ["a", x] -> if is-int x do x + 1 else 99 end
    | [x, ..[2]] | [x, ..["b"]] -> if is-int x do x + 100 else 200 end
    | _ -> 0
end

(f [1, 41], f ["a", "ok"], f [5, 2], f ["z", "b"], f [])
"#;
    assert_eq!(format!("{}", eval(pos_src)), "(42, 99, 105, 200, 0)");
}

#[test]
fn r4_a_h1_union_or_pattern_narrowing_is_linear_and_metered_on_large_tuple_unions() {
    let union_members = (1..=1_500)
        .map(|i| format!("(1, {i})"))
        .collect::<Vec<_>>()
        .join(" | ");
    let wild_alts = vec!["(_, _)"; 1_500].join(" | ");

    // 1. Plain union match over 1,500 distinct tuples with 1,500 `(_, _)` alternatives
    //    (annotated directly on `f` so it reaches `hybrid::narrow` with all 1,500 members)
    let src_union = format!(
        "f :: ({union_members}) -> Int\n\
         f = x -> match x do\n\
             | {wild_alts} -> 0\n\
         end\n\
         f (1, 1)\n"
    );
    let t0 = Instant::now();
    let res_union = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(&src_union, Path::new("r4_a_h1_union.kk")));
    let dt_union = t0.elapsed();
    assert!(
        dt_union.as_secs() < 5,
        "R4-A-H1 union match over 1,500 tuples with 1,500 alts took too long: {dt_union:?}"
    );
    if let Err(err) = res_union {
        let msg = format!("{err}");
        assert!(
            msg.contains("exceeded") && msg.contains("complexity limit"),
            "R4-A-H1 union match must either succeed or fail closed on unification/exhaustiveness complexity limit, got: {msg}"
        );
    }

    // 2. Set-mode union match (with singleton atom `0`) exercising Case 5 budget skip and Case 6
    let src_set = format!(
        "g :: (0 | {union_members}) -> Int\n\
         g = x -> match x do\n\
             | {wild_alts} -> 1\n\
             | 0 -> 0\n\
         end\n\
         g 0\n"
    );
    let t1 = Instant::now();
    let res_set = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(&src_set, Path::new("r4_a_h1_set.kk")));
    let dt_set = t1.elapsed();
    assert!(
        dt_set.as_secs() < 5,
        "R4-A-H1 set match over 1,500 tuples with 1,500 alts took too long: {dt_set:?}"
    );
    if let Err(err) = res_set {
        let msg = format!("{err}");
        assert!(
            msg.contains("exceeded") && msg.contains("complexity limit"),
            "R4-A-H1 set match must either succeed or fail closed on unification/exhaustiveness complexity limit, got: {msg}"
        );
    }

    // 3. Adversarial non-matching 1,500-alt bomb where index mask cannot short-circuit early:
    //    must hit `MAX_UNIFY_STEPS` fail-closed rapidly instead of spinning, including under
    //    `in_inter` (never silently treated as a non-matching branch).
    let miss_alts = (1..=1_500)
        .map(|i| format!("(2, {i})"))
        .collect::<Vec<_>>()
        .join(" | ");
    let src_miss = format!(
        "h :: ({union_members}) -> Int\n\
         h = x -> match x do\n\
             | {miss_alts} | (_, _) -> 0\n\
         end\n\
         h (1, 1)\n"
    );
    let t2 = Instant::now();
    let err_miss = compile_err(&src_miss);
    let dt_miss = t2.elapsed();
    assert!(
        dt_miss.as_secs() < 5,
        "R4-A-H1 non-matching 1,500x1,500 bomb took too long: {dt_miss:?}"
    );
    assert!(
        err_miss.contains("exceeded") && err_miss.contains("filtering union pattern"),
        "R4-A-H1 non-matching 1,500x1,500 bomb must trip MAX_UNIFY_STEPS inside filter_union_for_pattern, got: {err_miss}"
    );

    let src_miss_inter = format!(
        "k :: ({union_members}) -> Int\n\
k :: Bool -> Int\n\
         k = x -> match x do\n\
             | {miss_alts} | (_, _) -> 0\n\
             | _ -> 1\n\
         end\n\
         k true\n"
    );
    let t3 = Instant::now();
    let err_miss_inter = compile_err(&src_miss_inter);
    let dt_miss_inter = t3.elapsed();
    assert!(
        dt_miss_inter.as_secs() < 5,
        "R4-A-H1 intersection non-matching 1,500x1,500 bomb took too long: {dt_miss_inter:?}"
    );
    assert!(
        err_miss_inter.contains("exceeded") && err_miss_inter.contains("filtering union pattern"),
        "R4-A-H1/R4-A-C1 intersection bomb must fail closed on MAX_UNIFY_STEPS instead of swallowing limit error, got: {err_miss_inter}"
    );
}

#[test]
fn r4_a_m1_parse_match_chained_barless_point_free_linear_and_with_unwinding() {
    // 1. 1,200 chained explicit `match % do 1 -> 1 end` lambdas must parse
    //    and format linearly and rapidly (no O(N^2) lookahead rescanning).
    let chain = vec!["(x -> match x do 1 -> 1 end)"; 1_200].join(" |> ");
    let src_chain = format!("f = () -> {chain}\n0\n");

    let t0 = Instant::now();
    let analysis = analyze_document(Source::new(&src_chain, Path::new("r4_a_m1_chain.kk")));
    let dt_parse = t0.elapsed();
    assert!(
        dt_parse.as_secs() < 5,
        "R4-A-M1 parsing 1,200 chained barless match expressions took too long: {dt_parse:?}"
    );
    let parse_errs: Vec<_> = analysis
        .diagnostics
        .iter()
        .filter(|d| d.message.contains("Expected") || d.message.contains("Unexpected"))
        .collect();
    assert!(
        parse_errs.is_empty(),
        "R4-A-M1 1,200 chained barless matches must parse without syntax errors, got: {parse_errs:?}"
    );

    // Also confirm `format_source` handles the same 1,200-element chain rapidly.
    let t1 = Instant::now();
    let formatted = format_source(&chain).expect("format 1,200 chained barless matches");
    let dt_fmt = t1.elapsed();
    assert!(
        dt_fmt.as_secs() < 5,
        "R4-A-M1 formatting 1,200 chained barless match expressions took too long: {dt_fmt:?}"
    );
    assert!(!formatted.is_empty());

    // 2. `"with"` unwinding inside `Parser::parse_match` and `find_if_body_block`:
    //    intermediate `match` owners inside `handle ... with do ... end` must unwind
    //    back to `HandleBeforeWith` so the outer `match` / `if` finds its own `do ... end`.
    let unwind_src = r#"
a = match do 1 end |> handle (v -> match v do 1 -> 10, _ -> 20 end) with do | raise _ -> (_ -> 0) end do | 10 -> 42 | _ -> 0 end
b = if 1 |> handle (v -> match v do 1 -> true, _ -> false end) with do | raise _ -> (_ -> false) end do 300 else 400 end
(a, b)
"#;
    assert_eq!(format!("{}", eval(unwind_src)), "(42, 300)");
    let fmt_u1 = format_source(unwind_src).expect("format with-unwinding source");
    let fmt_u2 = format_source(&fmt_u1).expect("reformat with-unwinding source");
    assert_eq!(fmt_u1, fmt_u2, "with-unwinding source must format idempotently");
}

#[test]
fn r5_a_c1_pattern_list_conservative_overlap_includes_varkind_seq() {
    // Positive control: joining `Int`, `?seq` (from `s ++ s`), and `List[String]`
    // via an or-pattern binder produces `Int | ?seq | List[String]` without
    // unifying `?seq` with `List[String]`, and compiles cleanly when not unsafely
    // narrowing `[x, .._]` to `String`.
    let setup_ok = r#"
f = s -> do
    q = s ++ s
    match (1, 0, q, ["a"]) do
        | (0, v, _, _) | (1, _, v, _) | (2, _, _, v) -> match v do
            | _ -> 1
        end
        | _ -> 0
    end
end
f [42]
"#;
    assert_eq!(eval(setup_ok), Data::Integer(1));

    // Matching the exact same `Int | ?seq | List[String]` union against
    // `| [x, .._] -> str-len x | _ -> 0` must NOT drop `?seq` and unsafely
    // narrow `x` to `String`.
    let unsound = r#"
f = s -> do
    q = s ++ s
    match (1, 0, q, ["a"]) do
        | (0, v, _, _) | (1, _, v, _) | (2, _, _, v) -> match v do
            | [x, .._] -> str-len x
            | _ -> 0
        end
        | _ -> 0
    end
end
f [42]
"#;
    let err = compile_err(unsound);
    assert!(
        err.contains("List")
            || err.contains("Type mismatch")
            || err.contains("cannot unify")
            || err.contains("Cannot unify")
            || err.contains("union"),
        "R5-A-C1 must reject narrowing `Int | ?seq | List[String]` to `String` via `[x, .._]`, got: {err}"
    );
}

#[test]
fn r5_b_c1_false_record_coverage_and_swallowed_unknown_field_errors() {
    // Positive control: once the uncovered `(Int, { x :: Int }, String)` case is
    // handled before `| b -> b`, the closed structural record intersection compiles and runs.
    let closed_struct_ok = r#"
r1 = module do
    @pub { x }
    x = 1
end
r2 = module do
    @pub { x, y }
    x = 5
    y = "ok"
end

f :: (Int, { x :: Int }, String) -> Int
f :: (Int, { x :: Int, y :: String }, String) -> Int
f :: Bool -> Bool
f = v -> match v do
    | (1, do x end, y) | (_, do x, y end, _) -> x + 1
    | (_, do x end, _) -> x + 10
    | b -> b
end
(f (1, r1, "a"), f (2, r1, "hi"), f (2, r2, "b"), f true)
"#;
    assert_eq!(format!("{}", eval(closed_struct_ok)), "(2, 11, 6, true)");

    // Reproducer 1a: zero-typo closed structural record or-pattern must NOT falsely cover
    // `(Int, { x :: Int }, String)` and bypass type checking on `| b -> b`.
    let closed_struct_rec_soundness = r#"
r1 = module do
    @pub { x }
    x = 1
end

f :: (Int, { x :: Int }, String) -> Int
f :: (Int, { x :: Int, y :: String }, String) -> Int
f :: Bool -> Bool
f = v -> match v do
    | (1, do x end, y) | (_, do x, y end, _) -> x + 1
    | b -> b
end
(f (2, r1, "hi")) + 1
"#;
    let err_closed_struct = compile_err(closed_struct_rec_soundness);
    assert!(
        !err_closed_struct.contains("outside intersection"),
        "R5-B-C1 reproducer 1a must fail inside `f` on `| b -> b`, got: {err_closed_struct}"
    );
    assert!(
        err_closed_struct.contains("Type mismatch")
            || err_closed_struct.contains("cannot unify")
            || err_closed_struct.contains("Cannot unify")
            || err_closed_struct.contains("Int"),
        "R5-B-C1 reproducer 1a (closed structural record) must be rejected statically on `| b -> b`, got: {err_closed_struct}"
    );

    // Reproducer 1b: nominal record variant `(Int, R1)` vs `(Int, R2)` with zero typos.
    let closed_nom_rec_soundness = r#"
record R1 = { x :: Int }
record R2 = { x :: Int, y :: String }

f :: (Int, R1) -> Int
f :: (Int, R2) -> Int
f :: Bool -> Bool
f = v -> match v do
    | (1, R1 { x }) | (_, R2 { x = x, y = _ }) -> x + 1
    | b -> b
end
(f (2, R1 { x = 1 })) + 1
"#;
    let err_closed_nom = compile_err(closed_nom_rec_soundness);
    assert!(
        !err_closed_nom.contains("outside intersection"),
        "R5-B-C1 reproducer 1b must fail inside `f` on `| b -> b`, got: {err_closed_nom}"
    );
    assert!(
        err_closed_nom.contains("Type mismatch")
            || err_closed_nom.contains("cannot unify")
            || err_closed_nom.contains("Cannot unify")
            || err_closed_nom.contains("Int"),
        "R5-B-C1 reproducer 1b (nominal record) must be rejected statically on `| b -> b`, got: {err_closed_nom}"
    );

    // Reproducer 1c: open-row structural record `{ x :: Int, .. }` must NOT be falsely
    // covered by `do x, y end` (extra required key `y` is refutable on an open row).
    let open_rec_soundness = r#"
record R1 = { x :: Int }

f :: (Int, { x :: Int, .. }, String) -> Int
f :: Bool -> Bool
f = v -> match v do
    | (1, do x end, y) | (_, do x, y end, _) -> x + 1
    | b -> b
end
r1 :: { x :: Int, .. } = R1 { x = 1 }
(f (2, r1, "hi")) + 1
"#;
    let err_open = compile_err(open_rec_soundness);
    assert!(
        !err_open.contains("outside intersection"),
        "R5-B-C1 reproducer 1c must fail inside `f` on `| b -> b`, got: {err_open}"
    );
    assert!(
        err_open.contains("Type mismatch")
            || err_open.contains("cannot unify")
            || err_open.contains("Cannot unify")
            || err_open.contains("Int"),
        "R5-B-C1 reproducer 1c (open structural record) must be rejected statically on `| b -> b`, got: {err_open}"
    );

    // Reproducer 2a: unknown field in struct variant inside intersection or-pattern
    // must propagate immediately instead of being swallowed.
    let unknown_struct_variant_field = r#"
type T = | A Int | B { x :: Int, y :: Int }

f :: T -> Int
f :: Bool -> Bool
f = v -> match v do
    | A x | B { x = x, bogus = _ } -> x + 1
    | b -> b
end
f (B { x = 1, y = 2 })
"#;
    let err_sv = compile_err(unknown_struct_variant_field);
    assert!(
        err_sv.contains("Unknown field"),
        "R5-B-C1 reproducer 2a must propagate Unknown field error, got: {err_sv}"
    );

    // Reproducer 2b: unknown field in nominal record inside intersection or-pattern
    // must propagate immediately instead of being swallowed.
    let unknown_nominal_rec_field = r#"
record R = { x :: Int, y :: Int }
type U = | A Int | B R

f :: U -> Int
f :: Bool -> Bool
f = v -> match v do
    | A x | B (R { x = x, bogus = _ }) -> x + 1
    | b -> b
end
f (B (R { x = 1, y = 2 }))
"#;
    let err_nr = compile_err(unknown_nominal_rec_field);
    assert!(
        err_nr.contains("Unknown field"),
        "R5-B-C1 reproducer 2b must propagate Unknown field error, got: {err_nr}"
    );

    // Unknown constructor and nullary payload misuse inside intersection or-patterns
    // must also propagate immediately.
    let unknown_ctor = r#"
type T = | A Int
f :: T -> Int
f :: Bool -> Bool
f = v -> match v do
    | A x | Bogus x -> x + 1
    | b -> b
end
f (A 1)
"#;
    let err_uc = compile_err(unknown_ctor);
    assert!(
        err_uc.contains("Unknown constructor"),
        "R5-B-C1 unknown constructor in intersection or-pattern must propagate, got: {err_uc}"
    );

    let nullary_misuse = r#"
type T = | A Int | Empty
f :: T -> Int
f :: Bool -> Bool
f = v -> match v do
    | A x | Empty x -> x + 1
    | b -> b
end
f (A 1)
"#;
    let err_nm = compile_err(nullary_misuse);
    assert!(
        err_nm.contains("Nullary constructor"),
        "R5-B-C1 nullary constructor misuse in intersection or-pattern must propagate, got: {err_nm}"
    );
}

#[test]
fn r5_a_h1_and_r5_b_l1_compact_unmatched_unpruned_and_rep_walk_tick_metering() {
    // 1. Trigger 1 (R5-A-H1): 15,000-member `List[1] | ... | List[15000] | Bool`
    //    matched by `[] | 0 | 0 | ...` (2,000 zeros) must compact matched indices out
    //    of `unmatched` so trailing alternatives visit only the 1 remaining member.
    let list_members = (1..=15_000)
        .map(|i| format!("List[{i}]"))
        .collect::<Vec<_>>()
        .join(" | ");
    let zeros_2000 = vec!["0"; 2_000].join(" | ");
    let src_t1 = format!(
        "f :: ({list_members} | Bool) -> Int\n\
         f = x -> match x do\n\
             | [] | {zeros_2000} -> 1\n\
             | _ -> 0\n\
         end\n\
         f true\n"
    );
    let t0 = Instant::now();
    let res_t1 = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(&src_t1, Path::new("r5_a_h1_t1.kk")));
    let dt_t1 = t0.elapsed();
    assert!(
        dt_t1.as_secs() < 5,
        "R5-A-H1 trigger 1 (15,000-member union + 2,000 trailing zeros) took too long: {dt_t1:?}"
    );
    if let Err(err) = res_t1 {
        let msg = format!("{err}");
        assert!(
            msg.contains("exceeded") && msg.contains("complexity limit"),
            "R5-A-H1 trigger 1 must either succeed or fail closed on complexity limit, got: {msg}"
        );
    }

    // 2. Trigger 2 (R5-A-H1): tuple scrutinee `(1 | ... | 2000 | a, Int)` matched
    //    by `((0 | 0 | ...), 1)` exercises `prune_ty_for_pattern` with 2,000 concrete
    //    members plus 1 unbound `Ty::Var` across 2,000 or-alternatives.
    let ints_2000 = (1..=2_000)
        .map(|i| i.to_string())
        .collect::<Vec<_>>()
        .join(" | ");
    let src_t2 = format!(
        "f = (y :: {ints_2000} | a) -> do\n\
             s :: ({ints_2000} | a, Int) | 0 = (y, 1)\n\
             match s do\n\
                 | (({zeros_2000}), 1) -> 1\n\
                 | _ -> 0\n\
             end\n\
         end\n\
         f 1\n"
    );
    let t1 = Instant::now();
    let res_t2 = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(&src_t2, Path::new("r5_a_h1_t2.kk")));
    let dt_t2 = t1.elapsed();
    assert!(
        dt_t2.as_secs() < 5,
        "R5-A-H1 trigger 2 (prune_ty_for_pattern 2,000 concrete + 1 var) took too long: {dt_t2:?}"
    );
    if let Err(err) = res_t2 {
        let msg = format!("{err}");
        assert!(
            msg.contains("exceeded") && msg.contains("complexity limit"),
            "R5-A-H1 trigger 2 must either succeed or fail closed on complexity limit, got: {msg}"
        );
    }

    // 3. Trigger 3 (R5-B-L1): nested `Pattern::Tuple([Pattern::Or(...), _])` over a
    //    union of tuples must charge inner `RepWalkCtx` ticks against `MAX_UNIFY_STEPS`
    //    and fail closed rapidly instead of multiplying uncharged 512-tick walks.
    let tup_members = (1..=800)
        .map(|i| format!("({i}, 1)"))
        .collect::<Vec<_>>()
        .join(" | ");
    let zeros_600 = vec!["0"; 600].join(" | ");
    let src_t3 = format!(
        "g :: ({tup_members}) -> Int\n\
         g = x -> match x do\n\
             | (({zeros_600}), _) -> 1\n\
             | _ -> 0\n\
         end\n\
         g (1, 1)\n"
    );
    let t2 = Instant::now();
    let err_t3 = compile_err(&src_t3);
    let dt_t3 = t2.elapsed();
    assert!(
        dt_t3.as_secs() < 5,
        "R5-B-L1 nested Tuple(Or, _) tick metering took too long: {dt_t3:?}"
    );
    assert!(
        err_t3.contains("exceeded") && err_t3.contains("filtering union pattern"),
        "R5-B-L1 nested Tuple(Or, _) must fail closed via MAX_UNIFY_STEPS tick metering, got: {err_t3}"
    );
}

#[test]
fn r5_b_h1_discriminated_structural_and_nominal_record_dispatch_in_intersections() {
    // Positive control 1a: discriminated record dispatch with overlapping field names
    // `{ tag, val }` distinguished by field sub-pattern types (`1` vs `"a"`).
    let pos1 = r#"
record R-Int = { tag :: Int, val :: Int }
record R-Str = { tag :: String, val :: String }

f :: R-Int -> Int
f :: R-Str -> Int
f = r -> match r do
    | R-Int { tag = 1, val = x } | R-Str { tag = "a", val = x } -> if is-int x do x + 1 else str-len x end
    | _ -> 0
end
(f (R-Int { tag = 1, val = 41 }), f (R-Str { tag = "a", val = "hello" }), f (R-Int { tag = 2, val = 99 }))
"#;
    assert_eq!(format!("{}", eval(pos1)), "(42, 5, 0)");

    // Positive control 1b: disjoint structural record dispatch in an intersection.
    let pos1b = r#"
rx = module do
    @pub { x }
    x = 41
end
ry = module do
    @pub { y }
    y = "hello"
end

g :: { x :: Int } -> Int
g :: { y :: String } -> Int
g = r -> match r do
    | do x end -> x + 1
    | do y end -> str-len y
end
(g rx, g ry)
"#;
    assert_eq!(format!("{}", eval(pos1b)), "(42, 5)");

    // Positive control 1c: nominal record pattern discriminated against a structural
    // `Ty::Record` with identical field names (`{ tag, val }`) via field subpattern
    // (`tag = 1` vs `tag :: String`) in an intersection or-pattern.
    let pos1c = r#"
record R-Int = { tag :: Int, val :: Int }
s-str = module do
    @pub { tag, val }
    tag = "a"
    val = "hello"
end

h :: R-Int -> Int
h :: { tag :: String, val :: String } -> Int
h = r -> match r do
    | R-Int { tag = 1, val = x } -> x + 1
    | do val end -> if is-int val do val else str-len val end
end
(h (R-Int { tag = 1, val = 41 }), h (R-Int { tag = 2, val = 7 }), h s-str)
"#;
    assert_eq!(format!("{}", eval(pos1c)), "(42, 7, 5)");

    // Positive control 2: discriminated nominal record dispatch via singleton tag field.
    let pos2 = r#"
record R1 = { tag :: :r1, val :: Int }
record R2 = { tag :: :r2, val :: String }

f :: R1 -> Int
f :: R2 -> Int
f = r -> match r do
    | R1 { tag = :r1, val = x } -> x + 1
    | R2 { tag = :r2, val = _ } -> 0
    | _ -> 0
end
(f (R1 { tag = :r1, val = 41 }), f (R2 { tag = :r2, val = "ok" }))
"#;
    assert_eq!(format!("{}", eval(pos2)), "(42, 0)");

    // Negative control: undiscriminated nominal records `R1 { x }` vs `R2 { x }`
    // have no runtime tag and MUST remain rejected statically.
    let neg = r#"
record R1 = { x :: Int }
record R2 = { x :: String }

f :: R1 -> Int
f :: R2 -> Int
f = r -> match r do
    | R1 { x } -> x + 1
    | R2 { x } -> str-len x
end
f (R2 { x = "boom" })
"#;
    let err_neg = compile_err(neg);
    assert!(
        err_neg.contains("Type mismatch")
            || err_neg.contains("cannot unify")
            || err_neg.contains("Cannot unify")
            || err_neg.contains("R1")
            || err_neg.contains("R2"),
        "R5-B-H1 negative control must still reject undiscriminated nominal records, got: {err_neg}"
    );
}

#[test]
fn r5_a_m1_b_m1_with_unwinding_lockstep_else_if_and_if_let() {
    let repro_else_if =
        "if false do 0 else if 1 |> handle (v -> match v do 1 -> true, _ -> false end) with do | raise _ -> (_ -> false) end do 300 else 400 end";
    assert!(
        is_balanced_input(repro_else_if),
        "else-if with-unwinding reproducer must balance cleanly"
    );
    assert_eq!(eval(repro_else_if), Data::Integer(300));
    let f1 = format_source(repro_else_if).expect("format else-if with-unwinding");
    let f2 = format_source(&f1).expect("reformat else-if with-unwinding");
    assert_eq!(f1, f2, "else-if with-unwinding formatting must be idempotent");
    assert_eq!(eval(&f1), Data::Integer(300));

    // `if-let` wraps the binder in `Some`, while `when-match` matches the full pattern.
    let repro_if_let =
        "if-let x = 1 |> handle (v -> match v do 1 -> Some 42, _ -> None end) with do | raise _ -> (_ -> None) end do x else 0 end";
    assert!(
        is_balanced_input(repro_if_let),
        "if-let with-unwinding reproducer must balance cleanly"
    );
    assert_eq!(eval(repro_if_let), Data::Integer(42));
    let g1 = format_source(repro_if_let).expect("format if-let with-unwinding");
    let g2 = format_source(&g1).expect("reformat if-let with-unwinding");
    assert_eq!(g1, g2, "if-let with-unwinding formatting must be idempotent");
    assert_eq!(eval(&g1), Data::Integer(42));

    let repro_when_match =
        "when-match Some x = 1 |> handle (v -> match v do 1 -> Some 42, _ -> None end) with do | raise _ -> (_ -> None) end do x else 0 end";
    assert!(
        is_balanced_input(repro_when_match),
        "when-match with-unwinding reproducer must balance cleanly"
    );
    assert_eq!(eval(repro_when_match), Data::Integer(42));
    let w1 = format_source(repro_when_match).expect("format when-match with-unwinding");
    let w2 = format_source(&w1).expect("reformat when-match with-unwinding");
    assert_eq!(w1, w2, "when-match with-unwinding formatting must be idempotent");
    assert_eq!(eval(&w1), Data::Integer(42));

    // Also verify chained `else if-let` with the same embedded `handle ... with ...`.
    let repro_else_if_let =
        "if false do 0 else if-let x = 1 |> handle (v -> match v do 1 -> Some 77, _ -> None end) with do | raise _ -> (_ -> None) end do x else 0 end";
    assert!(is_balanced_input(repro_else_if_let));
    assert_eq!(eval(repro_else_if_let), Data::Integer(77));
    let h1 = format_source(repro_else_if_let).expect("format else if-let with-unwinding");
    let h2 = format_source(&h1).expect("reformat else if-let with-unwinding");
    assert_eq!(h1, h2);
    assert_eq!(eval(&h1), Data::Integer(77));
}

#[test]
fn r5_a_l2_bind_or_pattern_linear_binder_join() {
    // 60 alternatives each binding the same 40 variables in reversed/shifted order
    // verifies O(K * B) binder joining and exact runtime binding values.
    let b = 40usize;
    let k = 60usize;
    let vars: Vec<String> = (0..b).map(|i| format!("v{i}")).collect();
    let tup_val: Vec<String> = (0..b).map(|i| i.to_string()).collect();
    let mut alts = Vec::with_capacity(k);
    for a in 0..k {
        let mut pat_elems = vec![a.to_string()];
        for i in 0..b {
            pat_elems.push(vars[(i + a) % b].clone());
        }
        alts.push(format!("({})", pat_elems.join(", ")));
    }
    let src = format!(
        "match (0, {val}) do\n    | {alts} -> v0 + v39\n    | _ -> -1\nend\n",
        val = tup_val.join(", "),
        alts = alts.join(" | "),
    );
    let t0 = Instant::now();
    assert_eq!(eval(&src), Data::Integer(39));
    assert!(
        t0.elapsed().as_secs() < 5,
        "R5-A-L2 60x40 binder join took too long: {:?}",
        t0.elapsed()
    );
}

#[test]
fn r6_b_c1_named_and_struct_variant_record_not_irrefutable_for_structural_record() {
    // Panel B R6 reproducer 1: closed structural record in tuple `(Int, { x :: Int })`
    // must NOT treat struct-variant pattern `A { x = x }` as irrefutable for `{ x :: Int }`.
    let repro_closed = r#"
type T = | A { x :: Int }
r = module do
    @pub { x }
    x = 1
end

f :: (Int, { x :: Int }) -> Int
f :: (Int, T) -> Int
f :: Bool -> Bool
f = v -> match v do
    | (_, A { x = x }) | (1, do x end) -> x + 1
    | b -> b
end
(f (2, r)) + 1
"#;
    let err_closed = compile_err(repro_closed);
    assert!(
        !err_closed.contains("outside intersection"),
        "R6-B-C1 closed structural record reproducer must fail inside `f` on `| b -> b`, got: {err_closed}"
    );
    assert!(
        err_closed.contains("Type mismatch")
            || err_closed.contains("cannot unify")
            || err_closed.contains("Cannot unify")
            || err_closed.contains("Int"),
        "R6-B-C1 closed structural record reproducer must be rejected statically, got: {err_closed}"
    );

    // Panel B R6 reproducer 2: open structural record `{ x :: Int, .. }`
    // must NOT treat `A { x = x } as y` as irrefutable for `{ x :: Int, .. }`.
    let repro_open = r#"
type T = | A { x :: Int }
record R1 = { x :: Int }

f :: { x :: Int, .. } -> Int
f :: T -> Int
f :: Bool -> Bool
f = v -> match v do
    | A { x = x } as y | do x, y end -> x + 1
    | b -> b
end
r1 :: { x :: Int, .. } = R1 { x = 1 }
(f r1) + 1
"#;
    let err_open = compile_err(repro_open);
    assert!(
        !err_open.contains("outside intersection"),
        "R6-B-C1 open structural record reproducer must fail inside `f` on `| b -> b`, got: {err_open}"
    );
    assert!(
        err_open.contains("Type mismatch")
            || err_open.contains("cannot unify")
            || err_open.contains("Cannot unify")
            || err_open.contains("Int"),
        "R6-B-C1 open structural record reproducer must be rejected statically, got: {err_open}"
    );

    // Nominal `record` pattern must also not be treated as irrefutable for a structural `Ty::Record`.
    let repro_nom = r#"
record A = { x :: Int }
r = module do
    @pub { x }
    x = 1
end

f :: (Int, { x :: Int }) -> Int
f :: (Int, A) -> Int
f :: Bool -> Bool
f = v -> match v do
    | (_, A { x = x }) | (1, do x end) -> x + 1
    | b -> b
end
(f (2, r)) + 1
"#;
    let err_nom = compile_err(repro_nom);
    assert!(
        !err_nom.contains("outside intersection"),
        "R6-B-C1 nominal record reproducer must fail inside `f` on `| b -> b`, got: {err_nom}"
    );
    assert!(
        err_nom.contains("Type mismatch")
            || err_nom.contains("cannot unify")
            || err_nom.contains("Cannot unify")
            || err_nom.contains("Int"),
        "R6-B-C1 nominal record reproducer must be rejected statically, got: {err_nom}"
    );

    // Positive control: when the uncovered `(Int, { x :: Int })` fallback is handled,
    // compilation and runtime dispatch succeed cleanly.
    let pos = r#"
type T = | A { x :: Int }
r = module do
    @pub { x }
    x = 5
end

f :: (Int, { x :: Int }) -> Int
f :: (Int, T) -> Int
f :: Bool -> Bool
f = v -> match v do
    | (_, A { x = x }) | (1, do x end) -> x + 1
    | (_, do x end) -> x + 10
    | b -> b
end
(f (1, r), f (2, r), f (2, A { x = 7 }), f true)
"#;
    assert_eq!(format!("{}", eval(pos)), "(6, 15, 8, true)");
}

#[test]
fn r6_a_h1_exhaust_metered_non_or_matrix_specialization_and_default_oom_bomb() {
    // 1. 52-element tuple OOM bomb: 200-way `true | ...` in cols 0 and 1 followed by
    //    50 non-Or `true` columns; arm 2 `(true, true, ..., true)` triggers redundancy
    //    specialization across all 52 columns and must fail closed rapidly under
    //    MAX_EXHAUST_STEPS with bounded memory.
    let true200 = vec!["true"; 200].join(" | ");
    let mut pat_elems = vec![format!("({true200})"), format!("({true200})")];
    pat_elems.extend(vec!["true".to_string(); 50]);
    let val_elems = vec!["true"; 52].join(", ");
    let tuple_bomb = format!(
        "match ({val_elems}) do\n    | ({pat}) -> 1\n    | ({val_elems}) -> 2\n    | _ -> 0\nend\n",
        pat = pat_elems.join(", "),
    );
    let t0 = Instant::now();
    let err_tup = compile_err(&tuple_bomb);
    let dt_tup = t0.elapsed();
    assert!(
        dt_tup.as_secs() < 5,
        "R6-A-H1 52-tuple OOM bomb took too long: {dt_tup:?}"
    );
    assert!(
        err_tup.contains("exceeded") && err_tup.contains("complexity limit"),
        "R6-A-H1 52-tuple OOM bomb must fail closed on exhaustiveness complexity limit, got: {err_tup}"
    );

    // 2. 52-field nominal record OOM bomb exercising `expand_record_args_metered`.
    let rec_decl_fields = (0..52)
        .map(|i| format!("f{i} :: Bool"))
        .collect::<Vec<_>>()
        .join(", ");
    let rec_val_fields = (0..52)
        .map(|i| format!("f{i} = true"))
        .collect::<Vec<_>>()
        .join(", ");
    let mut rec_pat_fields = vec![format!("f0 = ({true200})"), format!("f1 = ({true200})")];
    for i in 2..52 {
        rec_pat_fields.push(format!("f{i} = true"));
    }
    let record_bomb = format!(
        "record R52 = {{ {rec_decl_fields} }}\n\
         match R52 {{ {rec_val_fields} }} do\n\
             | R52 {{ {pat} }} -> 1\n\
             | R52 {{ {rec_val_fields} }} -> 2\n\
             | _ -> 0\n\
         end\n",
        pat = rec_pat_fields.join(", "),
    );
    let t1 = Instant::now();
    let err_rec = compile_err(&record_bomb);
    let dt_rec = t1.elapsed();
    assert!(
        dt_rec.as_secs() < 5,
        "R6-A-H1 52-field record OOM bomb took too long: {dt_rec:?}"
    );
    assert!(
        err_rec.contains("exceeded") && err_rec.contains("complexity limit"),
        "R6-A-H1 52-field record OOM bomb must fail closed on exhaustiveness complexity limit, got: {err_rec}"
    );

    // 3. `default_matrix` variant: 52-element Int tuple with `1 | _ | _ | ...` in cols 0 and 1
    //    followed by 50 `_` columns exercises `default_matrix` cloning across all 52 columns.
    let mut wild_or_parts = vec!["1"];
    wild_or_parts.extend(vec!["_"; 200]);
    let int_wild200 = wild_or_parts.join(" | ");
    let mut def_pat_elems = vec![format!("({int_wild200})"), format!("({int_wild200})")];
    def_pat_elems.extend(vec!["_".to_string(); 50]);
    let int_val_elems = vec!["0"; 52].join(", ");
    let default_bomb = format!(
        "match ({int_val_elems}) do\n    | ({pat}) -> 1\n    | _ -> 0\nend\n",
        pat = def_pat_elems.join(", "),
    );
    let t2 = Instant::now();
    let err_def = compile_err(&default_bomb);
    let dt_def = t2.elapsed();
    assert!(
        dt_def.as_secs() < 5,
        "R6-A-H1 default_matrix OOM bomb took too long: {dt_def:?}"
    );
    assert!(
        err_def.contains("exceeded") && err_def.contains("complexity limit"),
        "R6-A-H1 default_matrix OOM bomb must fail closed on exhaustiveness complexity limit, got: {err_def}"
    );
}

#[test]
fn r6_a_m1_linear_with_unwinding_without_handle_before_with() {
    let matches_2000 = vec!["match"; 2_000].join(" ");
    let withs_2000 = vec!["with"; 2_000].join(" ");

    // 1. Lexer / Reader / REPL balancer (`DoEndElseTracker`) via `else if <2000 match> <2000 with>`
    let src_else_if = format!("if false do 0 else if {matches_2000} {withs_2000} do 1 end end");
    let t0 = Instant::now();
    assert!(
        is_balanced_input(&src_else_if),
        "balanced else-if with 2,000 match + 2,000 with must balance cleanly"
    );
    let dt_bal = t0.elapsed();
    assert!(
        dt_bal.as_secs() < 3,
        "R6-A-M1 DoEndElseTracker (balancer) took too long: {dt_bal:?}"
    );

    // 2. Parser `find_if_body_block`
    let src_parse_if = format!("if {matches_2000} {withs_2000} do 1 end");
    let t1 = Instant::now();
    let _ = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(&src_parse_if, Path::new("r6_m1_if.kk")));
    let dt_if = t1.elapsed();
    assert!(
        dt_if.as_secs() < 3,
        "R6-A-M1 Parser::find_if_body_block took too long: {dt_if:?}"
    );

    // 3. Parser `find_match_arms_block`
    let src_parse_match = format!("match {matches_2000} {withs_2000} do 1 -> 1 end");
    let t2 = Instant::now();
    let _ = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(&src_parse_match, Path::new("r6_m1_match.kk")));
    let dt_match = t2.elapsed();
    assert!(
        dt_match.as_secs() < 3,
        "R6-A-M1 Parser::find_match_arms_block took too long: {dt_match:?}"
    );

    // 4. Macro expander `find_block_terminated_end` via `if-let`
    let src_if_let = format!("if-let x = {matches_2000} {withs_2000} do 1 end");
    let t3 = Instant::now();
    let _ = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(&src_if_let, Path::new("r6_m1_if_let.kk")));
    let dt_expand = t3.elapsed();
    assert!(
        dt_expand.as_secs() < 3,
        "R6-A-M1 Expander::find_block_terminated_end took too long: {dt_expand:?}"
    );

    // 5. Formatter `update_do_owners_for_token` AND `do_block_has_following_match_do`
    let src_fmt = format!("match do 1 end {matches_2000} {withs_2000}");
    let t4 = Instant::now();
    let formatted = format_source(&src_fmt).expect("format balanced match + 2000 match + 2000 with");
    let dt_fmt = t4.elapsed();
    assert!(
        dt_fmt.as_secs() < 3,
        "R6-A-M1 formatter with-unwinding took too long: {dt_fmt:?}"
    );
    assert!(!formatted.is_empty());

    let t5 = Instant::now();
    let formatted_else =
        format_source(&src_else_if).expect("format balanced else-if + 2000 match + 2000 with");
    let dt_fmt_else = t5.elapsed();
    assert!(
        dt_fmt_else.as_secs() < 3,
        "R6-A-M1 formatter DoEndElseTracker took too long: {dt_fmt_else:?}"
    );
    assert!(!formatted_else.is_empty());
}

#[test]
fn r6_a_m2_b_m1_intrinsic_type_effect_and_shape_errors_not_swallowed_in_inter_or() {
    // 1. Unknown type in root typed or-pattern alternative under intersection
    let err_unknown_ty = compile_err(
        r#"
f :: Int -> Int
f :: String -> String
f = v -> match v do
    | (a :: NonExistentType) | a -> a
end
f 1
"#,
    );
    assert!(
        err_unknown_ty.contains("Unknown type") && err_unknown_ty.contains("NonExistentType"),
        "R6-A-M2 unknown type in intersection or-pattern must be rejected, got: {err_unknown_ty}"
    );

    // 2. Wrong type argument arity in root typed or-pattern alternative under intersection
    let err_arity = compile_err(
        r#"
f :: Int -> Int
f :: String -> String
f = v -> match v do
    | (a :: List[Int, String]) | a -> a
end
f 1
"#,
    );
    assert!(
        err_arity.contains("expects") && err_arity.contains("type argument(s)"),
        "R6-A-M2 wrong type arity in intersection or-pattern must be rejected, got: {err_arity}"
    );

    // 3. Unknown field in struct-variant pattern masked by earlier expected-type mismatch
    let err_bogus_field = compile_err(
        r#"
type T = | B { x :: Int }
f :: Int -> Int
f :: Bool -> Bool
f = v -> match v do
    | (x :: Int) | B { x = x, bogus = _ } -> x
    | b -> b
end
f 1
"#,
    );
    assert!(
        err_bogus_field.contains("Unknown field") && err_bogus_field.contains("bogus"),
        "R6-B-M1 unknown field in struct-variant intersection or-pattern must be rejected, got: {err_bogus_field}"
    );

    // 4. Additional intrinsic errors: unknown effect, missing required field, nullary misuse,
    //    and nested unknown type/field under a mismatched outer constructor/tuple.
    let err_unknown_eff = compile_err(
        r#"
f :: Int -> Int
f :: String -> String
f = v -> match v do
    | (a :: (Int -> Int can NoSuchEffect)) | a -> a
end
f 1
"#,
    );
    assert!(
        err_unknown_eff.contains("Unknown effect") && err_unknown_eff.contains("NoSuchEffect"),
        "R6-A-M2 unknown effect in intersection or-pattern must be rejected, got: {err_unknown_eff}"
    );

    let err_missing_field = compile_err(
        r#"
type T = | B { x :: Int, y :: Int }
f :: Int -> Int
f :: Bool -> Bool
f = v -> match v do
    | (x :: Int) | B { x = x } -> x
    | b -> b
end
f 1
"#,
    );
    assert!(
        err_missing_field.contains("is missing field(s)"),
        "R6-B-M1 missing field in struct-variant intersection or-pattern must be rejected, got: {err_missing_field}"
    );

    let err_nullary = compile_err(
        r#"
type T = | Empty
f :: Int -> Int
f :: Bool -> Bool
f = v -> match v do
    | (x :: Int) | Empty x -> x
    | b -> b
end
f 1
"#,
    );
    assert!(
        err_nullary.contains("Nullary constructor"),
        "R6-B-M1 nullary constructor misuse in intersection or-pattern must be rejected, got: {err_nullary}"
    );

    let err_nested_bogus = compile_err(
        r#"
type T = | B { x :: Int }
f :: Int -> Int
f :: Bool -> Bool
f = v -> match v do
    | (x :: Int) | Some (B { x = x, bogus = _ }) -> x
    | b -> b
end
f 1
"#,
    );
    assert!(
        err_nested_bogus.contains("Unknown field") && err_nested_bogus.contains("bogus"),
        "R6-B-M1 nested unknown field under mismatched ctor in intersection or-pattern must be rejected, got: {err_nested_bogus}"
    );

    let err_nested_ty = compile_err(
        r#"
f :: Int -> Int
f :: Bool -> Bool
f = v -> match v do
    | (x :: Int) | (1, x :: NonExistentType) -> x
    | b -> b
end
f 1
"#,
    );
    assert!(
        err_nested_ty.contains("Unknown type") && err_nested_ty.contains("NonExistentType"),
        "R6-A-M2 nested unknown type under mismatched tuple in intersection or-pattern must be rejected, got: {err_nested_ty}"
    );

    // 5. Positive control: valid disjoint typed or-pattern in an intersection function
    //    must continue to compile and evaluate cleanly.
    let pos = r#"
f :: Int -> Int
f :: String -> String
f = v -> match v do
    | (x :: String) | (x :: Int) -> x
end
(f 42, f "ok")
"#;
    assert_eq!(format!("{}", eval(pos)), "(42, ok)");
}

#[test]
fn r6_a_l1_b_l1_record_filter_shared_rep_walk_ctx_and_wildcard_short_circuit() {
    // 1. Wildcard short-circuit in `filter_union_for_pattern`: an or-pattern containing
    //    an unconditional wildcard short-circuits before allocating masks or scanning all
    //    2,000 union members across earlier alternatives.
    let list_2k = (1..=2_000)
        .map(|i| format!("List[{i}]"))
        .collect::<Vec<_>>()
        .join(" | ");
    let src_wild = format!(
        "f :: ({list_2k} | Bool) -> Int\n\
         f = x -> match x do\n\
             | [] | _ -> 1\n\
         end\n\
         f true\n"
    );
    let t0 = Instant::now();
    assert_eq!(eval(&src_wild), Data::Integer(1));
    let dt_wild = t0.elapsed();
    assert!(
        dt_wild.as_secs() < 5,
        "R6-B-L1 wildcard short-circuit in filter_union_for_pattern took too long: {dt_wild:?}"
    );

    // 2. Empty (`R0 { .. }`) and non-empty (`do x, y end`, `do x end`) record pattern
    //    filtering over closed and open `Ty::Record` union members preserves exact semantics
    //    through shared `RepWalkCtx`.
    let src_rec_edges = r#"
record R0 = { a :: Int }
r1 = module do
    @pub { x }
    x = 10
end
r2 = module do
    @pub { x, y }
    x = 20
    y = "hi"
end

match-empty :: (R0 | Int) -> Int
match-empty = v -> match v do
    | R0 { .. } -> 1
    | n -> n
end

match-closed :: ({ x :: Int } | { x :: Int, y :: String } | Int) -> Int
match-closed = v -> match v do
    | do x, y end -> x + 1
    | do x end -> x + 2
    | n -> n
end

match-open :: ({ x :: Int, .. } | Int) -> Int
match-open = v -> match v do
    | do x end -> x + 3
    | n -> n
end

o1 :: { x :: Int, .. } = r2
(match-empty (R0 { a = 1 }), match-empty 7, match-closed r2, match-closed r1, match-closed 9, match-open o1, match-open 4)
"#;
    assert_eq!(format!("{}", eval(src_rec_edges)), "(1, 7, 21, 12, 9, 23, 4)");

    // 3. Shared `RepWalkCtx` metering on 60-field closed `Ty::Record` and open-row
    //    `Ty::Record` missing keys across a union stays bounded and preserves exact typing.
    let missing_fields = (0..60)
        .map(|i| format!("m{i}"))
        .collect::<Vec<_>>()
        .join(", ");
    let rec60_ty = (0..60)
        .map(|i| format!("m{i} :: Int"))
        .collect::<Vec<_>>()
        .join(", ");
    let rec60_defs = (0..60)
        .map(|i| format!("    m{i} = {i}"))
        .collect::<Vec<_>>()
        .join("\n");
    let src_closed60 = format!(
        "r60 = module do\n\
             @pub {{ {missing_fields} }}\n\
         {rec60_defs}\n\
         end\n\
         g :: ({{ {rec60_ty} }} | Int) -> Int\n\
         g = r -> match r do\n\
             | do {missing_fields} end -> m0 + m59\n\
             | n -> n\n\
         end\n\
         (g r60, g 7)\n"
    );
    let t1 = Instant::now();
    assert_eq!(format!("{}", eval(&src_closed60)), "(59, 7)");
    assert!(
        t1.elapsed().as_secs() < 5,
        "R6-A-L1 60-field closed Ty::Record shared RepWalkCtx took too long: {:?}",
        t1.elapsed()
    );

    let src_open_missing = format!(
        "g :: ({{ x :: Int, .. }} | Int) -> Int\n\
         g = r -> match r do\n\
             | do {missing_fields} end -> 1\n\
             | _ -> 0\n\
         end\n\
         g 1\n"
    );
    let err_open_missing = compile_err(&src_open_missing);
    assert!(
        err_open_missing.contains("requires record field"),
        "R6-A-L1 open-row missing-key path must filter through shared RepWalkCtx and reject undeclared field, got: {err_open_missing}"
    );
}

#[test]
fn r7_a_h1_exhaust_arc_amplified_list_any_seen_ctors_and_complete_ctors_stay_bounded() {
    // 1. Arc-amplified `ListAny` normalization: 12,000 `true` alts in col 0 paired
    //    with a shared 20,000-alt `[] | ...` Arc in col 1, followed by `(true, [.._])`.
    //    Must terminate rapidly with bounded memory instead of reallocating 12k x 20k.
    let true_12k = vec!["true"; 12_000].join(" | ");
    let nil_20k = vec!["[]"; 20_000].join(" | ");
    let src_list_any = format!(
        "f :: (Bool, List[Int]) -> Int\n\
         f = p -> match p do\n\
             | ({true_12k}, {nil_20k}) -> 0\n\
             | (true, [.._]) -> 1\n\
             | (false, _) -> 2\n\
         end\n\
         f (true, [1])\n"
    );
    let t0 = Instant::now();
    let res_list_any = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(&src_list_any, Path::new("r7_a_h1_list_any.kk")));
    let dt_list_any = t0.elapsed();
    assert!(
        dt_list_any.as_secs() < 5,
        "R7-A-H1 Arc-amplified ListAny normalization took too long: {dt_list_any:?}"
    );
    if let Err(err) = res_list_any {
        let msg = format!("{err}");
        assert!(
            msg.contains("Match exhaustiveness/redundancy check exceeded complexity limit"),
            "R7-A-H1 ListAny case must either succeed or fail closed in exhaustiveness checker, got: {msg}"
        );
    }

    // 1b. Arc-amplified `ListAny` normalization when the shared `Pat::Or` DOES
    //     contain `Ctor::ListAny`: 12,000 `true` alts paired with a shared
    //     20,000-alt `[.._] | [] | ...` Arc in col 1. Must charge `alts.len()`
    //     before rebuilding and memoize across rows without OOM.
    let list_any_and_nil_20k = format!("[.._] | {}", vec!["[]"; 19_999].join(" | "));
    let src_list_any_rebuild = format!(
        "f :: (Bool, List[Int]) -> Int\n\
         f = p -> match p do\n\
             | ({true_12k}, {list_any_and_nil_20k}) -> 0\n\
             | (true, []) -> 1\n\
             | (false, _) -> 2\n\
         end\n\
         f (false, [])\n"
    );
    let t0b = Instant::now();
    let res_list_any_rebuild = Host::sandbox(2_000_000).compile_bytecode(Source::new(
        &src_list_any_rebuild,
        Path::new("r7_a_h1_list_any_rebuild.kk"),
    ));
    let dt_list_any_rebuild = t0b.elapsed();
    assert!(
        dt_list_any_rebuild.as_secs() < 5,
        "R7-A-H1 Arc-amplified ListAny rebuild took too long: {dt_list_any_rebuild:?}"
    );
    if let Err(err) = res_list_any_rebuild {
        let msg = format!("{err}");
        assert!(
            msg.contains("Match exhaustiveness/redundancy check exceeded complexity limit")
                || msg.contains("Unreachable match arm"),
            "R7-A-H1 ListAny rebuild case must fail closed in exhaustiveness checker, got: {msg}"
        );
    }

    // 2. Arc-amplified `seen_ctors` scan: 5,000 `true` alts in col 0 paired with
    //    5,000 distinct string literals in col 1. Deduplicating shared `Pat::Or`
    //    pointers keeps the `seen_ctors` scan linear and metered.
    let true_5k = vec!["true"; 5_000].join(" | ");
    let strs_5k = (0..5_000)
        .map(|i| format!("\"s{i}\""))
        .collect::<Vec<_>>()
        .join(" | ");
    let src_seen_ctors = format!(
        "f :: (Bool, String) -> Int\n\
         f = p -> match p do\n\
             | ({true_5k}, {strs_5k}) -> 0\n\
             | (false, _) -> 1\n\
             | (_, _) -> 2\n\
         end\n\
         f (true, \"other\")\n"
    );
    let t1 = Instant::now();
    let res_seen_ctors = Host::sandbox(2_000_000).compile_bytecode(Source::new(
        &src_seen_ctors,
        Path::new("r7_a_h1_seen_ctors.kk"),
    ));
    let dt_seen_ctors = t1.elapsed();
    assert!(
        dt_seen_ctors.as_secs() < 5,
        "R7-A-H1 Arc-amplified seen_ctors scan took too long: {dt_seen_ctors:?}"
    );
    if let Err(err) = res_seen_ctors {
        let msg = format!("{err}");
        assert!(
            msg.contains("Match exhaustiveness/redundancy check exceeded complexity limit"),
            "R7-A-H1 seen_ctors case must either succeed or fail closed in exhaustiveness checker, got: {msg}"
        );
    }

    // 3a. Arc-amplified `complete_ctors` scan on structural records `{ a :: Int }`:
    //     5,000 `true` alts in col 0 paired with 5,000 structural record pattern
    //     alts `do a end` in col 1 (deduplicated via `seen_or_ptrs` in `Ty::Record`).
    let struct_rec_5k = vec!["do a end"; 5_000].join(" | ");
    let src_complete_struct = format!(
        "f :: (Bool, {{ a :: Int }}) -> Int\n\
         f = p -> match p do\n\
             | ({true_5k}, {struct_rec_5k}) -> a\n\
             | (false, _) -> 1\n\
             | (_, _) -> 2\n\
         end\n\
         0\n"
    );
    let t2 = Instant::now();
    let res_complete_struct = Host::sandbox(2_000_000).compile_bytecode(Source::new(
        &src_complete_struct,
        Path::new("r7_a_h1_complete_ctors_struct.kk"),
    ));
    let dt_complete_struct = t2.elapsed();
    assert!(
        dt_complete_struct.as_secs() < 5,
        "R7-A-H1 Arc-amplified structural complete_ctors scan took too long: {dt_complete_struct:?}"
    );
    if let Err(err) = res_complete_struct {
        let msg = format!("{err}");
        assert!(
            msg.contains("Match exhaustiveness/redundancy check exceeded complexity limit")
                || msg.contains("Unreachable match arm"),
            "R7-A-H1 structural complete_ctors case must fail closed in exhaustiveness checker, got: {msg}"
        );
    }

    // 3b. Arc-amplified `complete_ctors` scan on nominal records `record R = { a :: Int }`:
    //     5,000 `true` alts in col 0 paired with 5,000 `R { a = 1 }` alts in col 1.
    let nom_rec_5k = vec!["R { a = 1 }"; 5_000].join(" | ");
    let src_complete_nom = format!(
        "record R = {{ a :: Int }}\n\
         f :: (Bool, R) -> Int\n\
         f = p -> match p do\n\
             | ({true_5k}, {nom_rec_5k}) -> 0\n\
             | (false, _) -> 1\n\
             | (_, _) -> 2\n\
         end\n\
         f (true, R {{ a = 2 }})\n"
    );
    let t3 = Instant::now();
    let res_complete_nom = Host::sandbox(2_000_000).compile_bytecode(Source::new(
        &src_complete_nom,
        Path::new("r7_a_h1_complete_ctors_nom.kk"),
    ));
    let dt_complete_nom = t3.elapsed();
    assert!(
        dt_complete_nom.as_secs() < 5,
        "R7-A-H1 Arc-amplified nominal complete_ctors scan took too long: {dt_complete_nom:?}"
    );
    if let Err(err) = res_complete_nom {
        let msg = format!("{err}");
        assert!(
            msg.contains("Match exhaustiveness/redundancy check exceeded complexity limit"),
            "R7-A-H1 nominal complete_ctors case must either succeed or fail closed in exhaustiveness checker, got: {msg}"
        );
    }

    // 4. Positive semantic controls verifying exact behavior for `ListAny` inside
    //    `Pat::Or` (both unchanged zero-reallocation and rewritten paths).
    let pos_list_any = r#"
f :: (Bool, List[Int]) -> Int
f = p -> match p do
    | (true | true, [] | []) -> 0
    | (true, [.._]) -> 1
    | (false, _) -> 2
end

g :: List[Int] -> Int
g = xs -> match xs do
    | [] | [.._] -> 10
end

(f (true, []), f (true, [1, 2]), f (false, []), g [3])
"#;
    assert_eq!(format!("{}", eval(pos_list_any)), "(0, 1, 2, 10)");

    let err_redundant_after_or_list_any = compile_err(
        r#"
g :: List[Int] -> Int
g = xs -> match xs do
    | [] | [.._] -> 10
    | [1] -> 20
end
g [1]
"#,
    );
    assert!(
        err_redundant_after_or_list_any.contains("Unreachable")
            || err_redundant_after_or_list_any.contains("Redundant"),
        "expected unreachable arm after `[] | [.._]`, got: {err_redundant_after_or_list_any}"
    );
}

#[test]
fn r7_a_h2_exhaust_pat_iterative_drop_and_depth_cap_on_2mib_stack() {
    let handle = std::thread::Builder::new()
        .name("r7-a-h2-exhaust-2mib".into())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            // 1. Single 4,500-element flat list pattern exercises iterative `Drop for Pat`
            //    on a 4,500-deep `Pat::Ctor(ListCons, ...)` chain under a 2 MiB debug stack.
            let zeros_4500 = vec!["0"; 4_500].join(", ");
            let src_flat_4500 = format!(
                "f :: List[Int] -> Int\n\
                 f = xs -> match xs do\n\
                     | [{zeros_4500}] -> 1\n\
                     | _ -> 2\n\
                 end\n\
                 f []\n"
            );
            let t0 = Instant::now();
            let res_flat = Host::sandbox(2_000_000).compile_bytecode(Source::new(
                &src_flat_4500,
                Path::new("r7_a_h2_flat_4500.kk"),
            ));
            let dt_flat = t0.elapsed();
            assert!(
                dt_flat.as_secs() < 5,
                "R7-A-H2 4,500-element flat list pattern took too long: {dt_flat:?}"
            );
            match res_flat {
                Ok(bc) => {
                    let out = Host::sandbox(5_000_000)
                        .run_bytecode(bc)
                        .expect("evaluate 4,500-element flat list match");
                    assert_eq!(out, Data::Integer(2));
                }
                Err(err) => {
                    let msg = format!("{err}");
                    assert!(
                        msg.contains("exceeded") && msg.contains("complexity limit"),
                        "R7-A-H2 4,500-element flat list pattern must succeed or fail closed on complexity limit, got: {msg}"
                    );
                }
            }

            // 2. Two-arm 2,000-element shared-prefix list pattern exercises `MAX_EXHAUST_DEPTH`
            //    fail-closed guard inside `find_witness` AND iterative `Drop for Pat` on unwind.
            let zeros_2000 = vec!["0"; 2_000].join(", ");
            let mut prefix_1999_one = vec!["0"; 1_999];
            prefix_1999_one.push("1");
            let shared_2000 = prefix_1999_one.join(", ");
            let src_shared_2000 = format!(
                "f :: List[Int] -> Int\n\
                 f = xs -> match xs do\n\
                     | [{zeros_2000}] -> 1\n\
                     | [{shared_2000}] -> 2\n\
                     | _ -> 3\n\
                 end\n\
                 f []\n"
            );
            let t1 = Instant::now();
            let err_shared = Host::sandbox(2_000_000)
                .compile_bytecode(Source::new(
                    &src_shared_2000,
                    Path::new("r7_a_h2_shared_2000.kk"),
                ))
                .expect_err("R7-A-H2 2,000-element shared-prefix list pattern must fail closed at MAX_EXHAUST_DEPTH");
            let dt_shared = t1.elapsed();
            assert!(
                dt_shared.as_secs() < 5,
                "R7-A-H2 2,000-element shared-prefix list pattern took too long: {dt_shared:?}"
            );
            let msg_shared = format!("{err_shared}");
            assert!(
                msg_shared.contains("Match exhaustiveness/redundancy check exceeded complexity limit"),
                "R7-A-H2 2,000-element shared-prefix list pattern must hit exhaustiveness complexity limit, got: {msg_shared}"
            );
        })
        .expect("spawn 2 MiB stack thread for R7-A-H2");
    handle
        .join()
        .expect("R7-A-H2 2 MiB stack thread must complete without stack overflow");
}

#[test]
fn r8_a_h1_exhaust_zero_clone_field_row_and_metered_ctor_arg_types() {
    let t9_aliases = "\
type T0 = (Int, Int)
type T1 = (T0, T0)
type T2 = (T1, T1)
type T3 = (T2, T2)
type T4 = (T3, T3)
type T5 = (T4, T4)
type T6 = (T5, T5)
type T7 = (T6, T6)
type T8 = (T7, T7)
type T9 = (T8, T8)
type R = { a :: Int, b :: T9, c :: T9, d :: T9, e :: T9 }
";

    // 1. Alias-chain large record `R` in `g :: (Bool, R | Int) -> Int` with
    //    6,000-way `true | ...` and `do a end` must complete rapidly without
    //    cloning `b..e` (`T9`) across rows in `filter_matrix_for_member` or
    //    `complete_ctors`.
    let true_6k = vec!["true"; 6_000].join(" | ");
    let src_union_2col = format!(
        "{t9_aliases}\
         g :: (Bool, R | Int) -> Int\n\
         g = p -> match p do\n\
             | ({true_6k}, do a end) -> a\n\
             | (true, _) -> 0\n\
             | (false, _) -> 1\n\
         end\n\
         g (true, 7)\n"
    );
    let t0 = Instant::now();
    let res_union_2col = Host::sandbox(2_000_000).compile_bytecode(Source::new(
        &src_union_2col,
        Path::new("r8_a_h1_union_2col.kk"),
    ));
    let dt_union_2col = t0.elapsed();
    assert!(
        dt_union_2col.as_secs() < 5,
        "R8-A-H1 2-col (Bool, R | Int) with 6,000 true alts took too long: {dt_union_2col:?}"
    );
    match res_union_2col {
        Ok(bc) => {
            let out = Host::sandbox(5_000_000)
                .run_bytecode(bc)
                .expect("evaluate R8-A-H1 2-col match");
            assert_eq!(out, Data::Integer(0));
        }
        Err(err) => {
            let msg = format!("{err}");
            assert!(
                msg.contains("Match exhaustiveness/redundancy check exceeded complexity limit"),
                "R8-A-H1 2-col case must succeed or fail closed in exhaustiveness checker, got: {msg}"
            );
        }
    }

    // 2a. 1-column `R | Int` with 20,000 `do a end | ...` alts must complete
    //     rapidly via precomputed `MemberFilterInfo` without per-alt `row.flatten()`.
    let rec_a_20k = vec!["do a end"; 20_000].join(" | ");
    let src_union_1col = format!(
        "{t9_aliases}\
         h :: (R | Int) -> Int\n\
         h = v -> match v do\n\
             | {rec_a_20k} -> a\n\
             | n -> n\n\
         end\n\
         h 42\n"
    );
    let t1 = Instant::now();
    let res_union_1col = Host::sandbox(2_000_000).compile_bytecode(Source::new(
        &src_union_1col,
        Path::new("r8_a_h1_union_1col.kk"),
    ));
    let dt_union_1col = t1.elapsed();
    assert!(
        dt_union_1col.as_secs() < 5,
        "R8-A-H1 1-col (R | Int) with 20,000 record alts took too long: {dt_union_1col:?}"
    );
    match res_union_1col {
        Ok(bc) => {
            let out = Host::sandbox(5_000_000)
                .run_bytecode(bc)
                .expect("evaluate R8-A-H1 1-col union match");
            assert_eq!(out, Data::Integer(42));
        }
        Err(err) => {
            let msg = format!("{err}");
            assert!(
                msg.contains("Match exhaustiveness/redundancy check exceeded complexity limit")
                    || msg.contains("Type inference exceeded unification complexity limit")
                    || msg.contains("Match overlap check exceeded complexity limit"),
                "R8-A-H1 1-col union case must succeed or fail closed on complexity limit, got: {msg}"
            );
        }
    }

    // 2b. Non-union `R` with 4,000 redundant `do a end` alts must complete
    //     rapidly with zero clones of unused `b..e` (`T9`) fields.
    let rec_a_4k = vec!["do a end"; 4_000].join(" | ");
    let src_non_union = format!(
        "{t9_aliases}\
         k :: R -> Int\n\
         k = r -> match r do\n\
             | {rec_a_4k} -> a\n\
         end\n\
         0\n"
    );
    let t2 = Instant::now();
    let res_non_union = Host::sandbox(2_000_000).compile_bytecode(Source::new(
        &src_non_union,
        Path::new("r8_a_h1_non_union.kk"),
    ));
    let dt_non_union = t2.elapsed();
    assert!(
        dt_non_union.as_secs() < 5,
        "R8-A-H1 non-union R with 4,000 record alts took too long: {dt_non_union:?}"
    );
    match res_non_union {
        Ok(bc) => {
            let out = Host::sandbox(5_000_000)
                .run_bytecode(bc)
                .expect("evaluate R8-A-H1 non-union match");
            assert_eq!(out, Data::Integer(0));
        }
        Err(err) => {
            let msg = format!("{err}");
            assert!(
                msg.contains("Match exhaustiveness/redundancy check exceeded complexity limit")
                    || msg.contains("Type inference exceeded unification complexity limit"),
                "R8-A-H1 non-union case must succeed or fail closed on complexity limit, got: {msg}"
            );
        }
    }

    // 3. Open `Ty::Variant` column with large `T9` payload: `complete_ctors`
    //    must return `Ok(None)` immediately on `has_tail == true` without cloning
    //    the large payload `Ty`.
    struct OpenHugeVariant;
    impl kikkoscript::common::Inject for OpenHugeVariant {
        fn serialize(_: Self) -> Data {
            Data::label("SmallTag", Data::Integer(9))
        }
        fn deserialize(_: Data) -> Option<Self> {
            Some(OpenHugeVariant)
        }
        fn ty() -> kikkoscript::common::Ty {
            use kikkoscript::common::{FieldRow, RowVarId, Ty};
            let mut huge = Ty::Tuple(vec![Ty::Int, Ty::Int]);
            for _ in 0..9 {
                huge = Ty::Tuple(vec![huge.clone(), huge]);
            }
            let mut fields = std::collections::BTreeMap::new();
            fields.insert("BigTag".to_string(), huge);
            fields.insert("SmallTag".to_string(), Ty::Int);
            Ty::Variant(FieldRow::from_fields(fields, Some(RowVarId(0))))
        }
    }

    let true_2k = vec!["true"; 2_000].join(" | ");
    let src_open_variant = format!(
        "match (true, open-var) do\n\
             | ({true_2k}, _) -> 1\n\
             | (false, _) -> 2\n\
         end\n"
    );
    let t3 = Instant::now();
    let mut host_ov = Host::sandbox(2_000_000).with_value("open-var", OpenHugeVariant);
    let bc_ov = host_ov
        .compile_bytecode(Source::new(
            &src_open_variant,
            Path::new("r8_a_h1_open_variant.kk"),
        ))
        .expect("R8-A-H1 open Ty::Variant with large payload must compile cleanly");
    let dt_open_variant = t3.elapsed();
    assert!(
        dt_open_variant.as_secs() < 5,
        "R8-A-H1 open Ty::Variant with large payload took too long: {dt_open_variant:?}"
    );
    let out_ov = host_ov
        .run_bytecode(bc_ov)
        .expect("evaluate R8-A-H1 open variant match");
    assert_eq!(out_ov, Data::Integer(1));
}

#[test]
fn r8_a_h2_b_m1_exhaust_plan_wildcard_and_specialize_dedup_large_string_ctors() {
    let big_256k_a = format!("{}a", "x".repeat(262_143));
    let big_256k_b = format!("{}b", "x".repeat(262_143));

    // 1. `f :: (Bool, String) -> Int` with 5,000 `true | ...` and a 256 KB
    //    string literal: `plan_wildcard_col` must short-circuit on open `String`
    //    before scanning `col_pats`, avoiding 5,000 x 256 KB string clones.
    let true_5k = vec!["true"; 5_000].join(" | ");
    let src_plan_wildcard = format!(
        "f :: (Bool, String) -> Int\n\
         f = p -> match p do\n\
             | ({true_5k}, \"{big_256k_a}\") -> 0\n\
             | (true, _) -> 1\n\
             | (false, _) -> 2\n\
         end\n\
         (f (true, \"other\"), f (false, \"other\"))\n"
    );
    let t0 = Instant::now();
    let res_pw = Host::sandbox(2_000_000).compile_bytecode(Source::new(
        &src_plan_wildcard,
        Path::new("r8_a_h2_plan_wildcard.kk"),
    ));
    let dt_pw = t0.elapsed();
    assert!(
        dt_pw.as_secs() < 5,
        "R8-A-H2 plan_wildcard_col with 256 KB string took too long: {dt_pw:?}"
    );
    match res_pw {
        Ok(bc) => {
            let out = Host::sandbox(5_000_000)
                .run_bytecode(bc)
                .expect("evaluate R8-A-H2 plan_wildcard_col match");
            assert_eq!(format!("{out}"), "(1, 2)");
        }
        Err(err) => {
            let msg = format!("{err}");
            assert!(
                msg.contains("Match exhaustiveness/redundancy check exceeded complexity limit"),
                "R8-A-H2 plan_wildcard_col case must succeed or fail closed in exhaustiveness checker, got: {msg}"
            );
        }
    }

    // 1b. Positive control within MAX_EXHAUST_STEPS: 2,000 `true | ...` with a
    //     256 KB string literal compiles and evaluates cleanly with zero multi-hundred-MB
    //     string cloning in `plan_wildcard_col`.
    let true_2k = vec!["true"; 2_000].join(" | ");
    let src_pw_pos = format!(
        "f :: (Bool, String) -> Int\n\
         f = p -> match p do\n\
             | ({true_2k}, \"{big_256k_a}\") -> 0\n\
             | (true, \"{big_256k_b}\") -> 1\n\
             | (true, _) -> 2\n\
             | (false, _) -> 3\n\
         end\n\
         (f (true, \"other\"), f (false, \"other\"))\n"
    );
    let t0b = Instant::now();
    let bc_pw_pos = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_pw_pos,
            Path::new("r8_a_h2_plan_wildcard_pos.kk"),
        ))
        .expect("R8-A-H2 2,000-way Bool with two 256 KB strings must compile cleanly");
    assert!(
        t0b.elapsed().as_secs() < 5,
        "R8-A-H2 positive control took too long: {:?}",
        t0b.elapsed()
    );
    let out_pw_pos = Host::sandbox(5_000_000)
        .run_bytecode(bc_pw_pos)
        .expect("evaluate R8-A-H2 positive control");
    assert_eq!(format!("{out_pw_pos}"), "(2, 3)");

    // 2. Twin `specialize_matrix` vector: 10,000 `true | ...` with two 256 KB
    //    string literals differing only at the last byte must evaluate the
    //    256 KB comparison ONCE via `ctor_eq_memo` rather than 10,000 times.
    let true_10k = vec!["true"; 10_000].join(" | ");
    let src_spec_dedup = format!(
        "f :: (Bool, String) -> Int\n\
         f = p -> match p do\n\
             | ({true_10k}, \"{big_256k_a}\") -> 0\n\
             | (true, \"{big_256k_b}\") -> 1\n\
             | (true, _) -> 2\n\
             | (false, _) -> 3\n\
         end\n\
         (f (true, \"other\"), f (false, \"other\"))\n"
    );
    let t1 = Instant::now();
    let res_spec = Host::sandbox(2_000_000).compile_bytecode(Source::new(
        &src_spec_dedup,
        Path::new("r8_a_h2_specialize_dedup.kk"),
    ));
    let dt_spec = t1.elapsed();
    assert!(
        dt_spec.as_secs() < 5,
        "R8-A-H2/B-M1 specialize_matrix with 10,000 shared 256 KB strings took too long: {dt_spec:?}"
    );
    match res_spec {
        Ok(bc) => {
            let out = Host::sandbox(5_000_000)
                .run_bytecode(bc)
                .expect("evaluate R8-A-H2/B-M1 specialize_matrix match");
            assert_eq!(format!("{out}"), "(2, 3)");
        }
        Err(err) => {
            let msg = format!("{err}");
            assert!(
                msg.contains("Match exhaustiveness/redundancy check exceeded complexity limit"),
                "R8-A-H2/B-M1 specialize_matrix case must succeed or fail closed in exhaustiveness checker, got: {msg}"
            );
        }
    }
}

#[test]
fn r9_h1_h2_exhaust_cow_col_tys_record_align_memo_and_string_weighted_metering() {
    let t9_chain = "\
type T0 = (Int, Int)
type T1 = (T0, T0)
type T2 = (T1, T1)
type T3 = (T2, T2)
type T4 = (T3, T3)
type T5 = (T4, T4)
type T6 = (T5, T5)
type T7 = (T6, T6)
type T8 = (T7, T7)
type T9 = (T8, T8)
";

    // 1. `(Int, List[Big])` with covering arm 1 `| (0, _) -> 0` before 3,500-way
    //    `| (0 | ... | 0, _) -> 1` (Panel A/B R9 reproducer): zero deep `Ty` clones
    //    through `Cow::Borrowed` `col_tys`, `complete_ctors`, and `ctor_arg_types`.
    let zero_3500 = vec!["0"; 3_500].join(" | ");
    let src_list_big = format!(
        "{t9_chain}\
         type Big = (T9, T9)\n\
         f :: (Int, List[Big]) -> Int\n\
         f = p -> match p do\n\
             | (0, _) -> 0\n\
             | ({zero_3500}, _) -> 1\n\
             | _ -> 2\n\
         end\n\
         f (1, [])\n"
    );
    let t0 = Instant::now();
    let err_list_big = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_list_big,
            Path::new("r9_h1_list_big_3500.kk"),
        ))
        .expect_err("R9-H1 (Int, List[Big]) 3,500-way redundant arm must be rejected");
    let dt_list_big = t0.elapsed();
    assert!(
        dt_list_big.as_secs() < 5,
        "R9-H1 (Int, List[Big]) 3,500-way or-pattern took too long: {dt_list_big:?}"
    );
    let msg_list_big = format!("{err_list_big}");
    assert!(
        msg_list_big.contains("Unreachable match arm")
            || msg_list_big.contains("Match exhaustiveness/redundancy check exceeded complexity limit"),
        "R9-H1 (Int, List[Big]) must reject as unreachable or complexity limit, got: {msg_list_big}"
    );

    // 2a. `(R | Int)` with nominal `record R` and covering arm 1 `| R { a = 0, .. } -> 0`
    //     before 2,000-way `| R { a = 0, .. } | ... | _ -> 1`: `find_witness_union_col`
    //     borrows `R` via `Cow::Borrowed` with zero deep `Ty` clones.
    let nom_rec_2k = vec!["R { a = 0, .. }"; 2_000].join(" | ");
    let src_union_nom = format!(
        "{t9_chain}\
         record R = {{ a :: Int, b :: T9, c :: T9, d :: T9, e :: T9 }}\n\
         g :: (R | Int) -> Int\n\
         g = v -> match v do\n\
             | R {{ a = 0, .. }} -> 0\n\
             | {nom_rec_2k} | _ -> 1\n\
         end\n\
         g 42\n"
    );
    let t1a = Instant::now();
    let res_union_nom = Host::sandbox(2_000_000).compile_bytecode(Source::new(
        &src_union_nom,
        Path::new("r9_h1_union_nom_r_2000.kk"),
    ));
    let dt_union_nom = t1a.elapsed();
    assert!(
        dt_union_nom.as_secs() < 5,
        "R9-H1 (R | Int) nominal 2,000-way or-pattern took too long: {dt_union_nom:?}"
    );
    match res_union_nom {
        Ok(bc) => {
            let out = Host::sandbox(5_000_000)
                .run_bytecode(bc)
                .expect("evaluate R9-H1 nominal (R | Int) match");
            assert_eq!(out, Data::Integer(1));
        }
        Err(err) => {
            let msg = format!("{err}");
            assert!(
                msg.contains("Match exhaustiveness/redundancy check exceeded complexity limit")
                    || msg.contains("complexity limit during pattern exhaustiveness checking"),
                "R9-H1 nominal (R | Int) must succeed or fail closed in exhaustiveness checker, got: {msg}"
            );
        }
    }

    // 2b. `(Int, S | Int)` with 8,200-node structural `type S` and covering arm 1
    //     `| (0, do a end) -> a` before 2,000-way `| (0 | ... | 0, do a end) -> a`:
    //     passes typecheck with one `do a end` unification, then enters `find_witness_or`
    //     and `find_witness_union_col` 2,000 times, borrowing `S | Int` and `S` via
    //     `Cow::Borrowed` with zero deep `Ty` clones of `b..e :: T9`.
    let zero_2k = vec!["0"; 2_000].join(" | ");
    let src_union_struct_2k = format!(
        "{t9_chain}\
         type S = {{ a :: Int, b :: T9, c :: T9, d :: T9, e :: T9 }}\n\
         g2 :: (Int, S | Int) -> Int\n\
         g2 = p -> match p do\n\
             | (0, do a end) -> a\n\
             | ({zero_2k}, do a end) -> a\n\
             | _ -> 0\n\
         end\n\
         g2 (0, 42)\n"
    );
    let t1b = Instant::now();
    let err_union_struct = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_union_struct_2k,
            Path::new("r9_h1_union_struct_s_2000.kk"),
        ))
        .expect_err("R9-H1 structural (Int, S | Int) 2,000-way redundant arm must be rejected");
    let dt_union_struct = t1b.elapsed();
    assert!(
        dt_union_struct.as_secs() < 5,
        "R9-H1 (Int, S | Int) structural 2,000-way or-pattern took too long: {dt_union_struct:?}"
    );
    let msg_union_struct = format!("{err_union_struct}");
    assert!(
        msg_union_struct.contains("Unreachable match arm")
            || msg_union_struct.contains("Match exhaustiveness/redundancy check exceeded complexity limit"),
        "R9-H1 structural (Int, S | Int) must reject in exhaustiveness checker, got: {msg_union_struct}"
    );

    // 2c. Positive evaluation control on `(Int, S | Int)` with covering arm 1 before
    //     `do a end | ... | a` reaching `find_witness_union_col` and evaluating cleanly.
    let rec_a_100 = vec!["do a end"; 100].join(" | ");
    let src_union_struct_pos = format!(
        "type T0 = (Int, Int)\n\
         type T1 = (T0, T0)\n\
         type T2 = (T1, T1)\n\
         type T3 = (T2, T2)\n\
         type T4 = (T3, T3)\n\
         type S = {{ a :: Int, b :: T4, c :: T4 }}\n\
         g3 :: (Int, S | Int) -> Int\n\
         g3 = p -> match p do\n\
             | (0, do a end) -> a\n\
             | (0, {rec_a_100} | a) -> do\n\
                 _ = a\n\
                 42\n\
             end\n\
             | _ -> 0\n\
         end\n\
         g3 (0, 42)\n"
    );
    let bc_union_pos = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_union_struct_pos,
            Path::new("r9_h1_union_struct_pos.kk"),
        ))
        .expect("R9-H1 structural (Int, S | Int) positive control must compile cleanly");
    let out_union_pos = Host::sandbox(5_000_000)
        .run_bytecode(bc_union_pos)
        .expect("evaluate R9-H1 structural (Int, S | Int) positive control");
    assert_eq!(out_union_pos, Data::Integer(42));

    // 3. `(Bool, { <64KiB_field> :: Int })` with 8,000-way `true | ...` and
    //    `do <64KiB_field> end` (Panel A R9 `R9-A-H2` reproducer): `specialize_matrix`
    //    memoizes `Ctor::Record` alignment per shared `Arc<CtorPat>` and meters
    //    long field names with `str_exhaust_cost`.
    let field_64k = format!("f{}", "a".repeat(65_535));
    let true_8k = vec!["true"; 8_000].join(" | ");
    let src_rec_64k = format!(
        "h :: (Bool, {{ {field_64k} :: Int }}) -> Int\n\
         h = p -> match p do\n\
             | ({true_8k}, do {field_64k} end) -> {field_64k}\n\
             | (true, _) -> 0\n\
             | (false, _) -> 1\n\
         end\n\
         0\n"
    );
    let t2 = Instant::now();
    let res_rec_64k = Host::sandbox(2_000_000).compile_bytecode(Source::new(
        &src_rec_64k,
        Path::new("r9_h2_rec_64k_8000.kk"),
    ));
    let dt_rec_64k = t2.elapsed();
    assert!(
        dt_rec_64k.as_secs() < 5,
        "R9-A-H2 8,000-way Bool x 64 KiB record field took too long: {dt_rec_64k:?}"
    );
    match res_rec_64k {
        Ok(bc) => {
            let out = Host::sandbox(5_000_000)
                .run_bytecode(bc)
                .expect("evaluate R9-A-H2 64 KiB record match");
            assert_eq!(out, Data::Integer(0));
        }
        Err(err) => {
            let msg = format!("{err}");
            assert!(
                msg.contains("Match exhaustiveness/redundancy check exceeded complexity limit")
                    || msg.contains("Unreachable match arm"),
                "R9-A-H2 64 KiB record case must succeed or fail closed in exhaustiveness checker, got: {msg}"
            );
        }
    }

    // 4. `(Int, { <64KiB_a> :: Int, <64KiB_b> :: Int })` with covering arm 1 before
    //    3,000-way `0 | ...` (Panel A R9 unweighted `FieldRow` reproducer):
    //    `flatten_field_row_refs_metered` charges `str_exhaust_cost(label)` before
    //    every map insertion so the loop fails closed in milliseconds.
    let field_64k_a = format!("f{}a", "x".repeat(65_534));
    let field_64k_b = format!("f{}b", "x".repeat(65_534));
    let zero_3k = vec!["0"; 3_000].join(" | ");
    let src_field_row_64k = format!(
        "k :: (Int, {{ {field_64k_a} :: Int, {field_64k_b} :: Int }}) -> Int\n\
         k = p -> match p do\n\
             | (0, _) -> 0\n\
             | ({zero_3k}, _) -> 1\n\
             | _ -> 2\n\
         end\n\
         0\n"
    );
    let t3 = Instant::now();
    let err_field_row = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_field_row_64k,
            Path::new("r9_h2_field_row_64k.kk"),
        ))
        .expect_err("R9-A-H2 3,000-way unweighted FieldRow case must be rejected");
    let dt_field_row = t3.elapsed();
    assert!(
        dt_field_row.as_secs() < 5,
        "R9-A-H2 3,000-way 64 KiB FieldRow case took too long: {dt_field_row:?}"
    );
    let msg_field_row = format!("{err_field_row}");
    assert!(
        msg_field_row.contains("Match exhaustiveness/redundancy check exceeded complexity limit")
            || msg_field_row.contains("Unreachable match arm"),
        "R9-A-H2 64 KiB FieldRow case must fail closed in exhaustiveness checker, got: {msg_field_row}"
    );

    // 5. `R9-A-L1`: nullary-scalar fast path in `check_match_with_guards` meters
    //    60 distinct 64 KiB string arms with `str_exhaust_cost` before `BTreeSet::contains`.
    let prefix_64k = "s".repeat(65_530);
    let mut scalar_arms = String::from("m :: String -> Int\nm = s -> match s do\n");
    for i in 0..60usize {
        scalar_arms.push_str(&format!("    | \"{prefix_64k}{i}\" -> {i}\n"));
    }
    scalar_arms.push_str("    | _ -> -1\nend\nm \"other\"\n");
    let t4 = Instant::now();
    let err_scalar = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &scalar_arms,
            Path::new("r9_l1_fast_scalar_64k.kk"),
        ))
        .expect_err("R9-A-L1 60 distinct 64 KiB string arms must hit complexity limit");
    let dt_scalar = t4.elapsed();
    assert!(
        dt_scalar.as_secs() < 5,
        "R9-A-L1 60 distinct 64 KiB string arms took too long: {dt_scalar:?}"
    );
    let msg_scalar = format!("{err_scalar}");
    assert!(
        msg_scalar.contains("Match exhaustiveness/redundancy check exceeded complexity limit"),
        "R9-A-L1 64 KiB string fast-path case must hit exhaustiveness complexity limit, got: {msg_scalar}"
    );
}

#[test]
fn r10_a_h1_bind_or_pattern_avoids_live_heap_oom_and_deep_clones_on_large_ty() {
    // 9,215-node `Big` type (`(T8, T8)` over 16-tuple `T0`, >8,191 nodes) for
    // single-expansion union/plain tests (~92M live nodes / multi-GiB OOM under
    // unmetered O(N * |Ty|) cloning), plus 4,607-node `WrapBig` (`(T7, T7)`)
    // that also fits multi-pass ADT ctor + exhaustiveness resolution for `Wrap`.
    let big_chain_9k = "\
type T0 = (Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int)
type T1 = (T0, T0)
type T2 = (T1, T1)
type T3 = (T2, T2)
type T4 = (T3, T3)
type T5 = (T4, T4)
type T6 = (T5, T5)
type T7 = (T6, T6)
type T8 = (T7, T7)
type Big = (T8, T8)
";
    let big_chain_wrap = "\
type T0 = (Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int)
type T1 = (T0, T0)
type T2 = (T1, T1)
type T3 = (T2, T2)
type T4 = (T3, T3)
type T5 = (T4, T4)
type T6 = (T5, T5)
type T7 = (T6, T6)
type Big = (T7, T7)
";
    let wild_10k = vec!["_"; 10_000].join(" | ");
    let sym_10k = vec!["x"; 10_000].join(" | ");

    // 1. `f :: (Big | Int) -> Int` with 10,000 wildcard alternatives must not
    //    clone `Big | Int` into `matched_typed_domains` or `prune_ty` per alt.
    let src_union_wild = format!(
        "{big_chain_9k}\
         f :: (Big | Int) -> Int\n\
         f = v -> match v do\n\
             | {wild_10k} -> 0\n\
         end\n\
         f 42\n"
    );
    let t0 = Instant::now();
    let bc_union_wild = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_union_wild,
            Path::new("r10_a_h1_union_wild_10k.kk"),
        ))
        .expect("R10-A-H1 (Big | Int) 10,000-way wildcard or-pattern must compile cleanly");
    assert!(
        t0.elapsed().as_secs() < 5,
        "R10-A-H1 (Big | Int) 10,000-way wildcard took too long: {:?}",
        t0.elapsed()
    );
    assert_eq!(
        Host::sandbox(5_000_000)
            .run_bytecode(bc_union_wild)
            .expect("evaluate R10-A-H1 union wildcard match"),
        Data::Integer(0)
    );

    // 2. `type Wrap = | W Big` with `| W (_ | ... 10,000x ... | _) -> 0` must
    //    complete rapidly with minimal heap and zero per-alt clones of `Big`.
    let src_wrap_wild = format!(
        "{big_chain_wrap}\
         type Wrap = | W Big\n\
         g :: Wrap -> Int\n\
         g = w -> match w do\n\
             | W ({wild_10k}) -> 0\n\
         end\n\
         0\n"
    );
    let t1 = Instant::now();
    let bc_wrap_wild = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_wrap_wild,
            Path::new("r10_a_h1_wrap_wild_10k.kk"),
        ))
        .expect("R10-A-H1 Wrap Big 10,000-way wildcard or-pattern must compile cleanly");
    assert!(
        t1.elapsed().as_secs() < 5,
        "R10-A-H1 Wrap Big 10,000-way wildcard took too long: {:?}",
        t1.elapsed()
    );
    assert_eq!(
        Host::sandbox(5_000_000)
            .run_bytecode(bc_wrap_wild)
            .expect("evaluate R10-A-H1 Wrap Big wildcard match"),
        Data::Integer(0)
    );

    // 2b. `type Wrap = | W Big` with 10,000 shared symbol binders `x | ... | x`
    //     must box `Big` once and share the `Ty::Var` handle across all alts.
    let src_wrap_sym = format!(
        "{big_chain_wrap}\
         type Wrap = | W Big\n\
         g2 :: Wrap -> Int\n\
         g2 = w -> match w do\n\
             | W ({sym_10k}) -> do\n\
                 _ = x\n\
                 0\n\
             end\n\
         end\n\
         0\n"
    );
    let t1b = Instant::now();
    let bc_wrap_sym = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_wrap_sym,
            Path::new("r10_a_h1_wrap_sym_10k.kk"),
        ))
        .expect("R10-A-H1 Wrap Big 10,000-way symbol or-pattern must compile cleanly");
    assert!(
        t1b.elapsed().as_secs() < 5,
        "R10-A-H1 Wrap Big 10,000-way symbol took too long: {:?}",
        t1b.elapsed()
    );
    assert_eq!(
        Host::sandbox(5_000_000)
            .run_bytecode(bc_wrap_sym)
            .expect("evaluate R10-A-H1 Wrap Big symbol match"),
        Data::Integer(0)
    );

    // 3. `f :: Big -> Int` with 10,000 wildcard alternatives uses `prune_ty_ref`
    //    fast path and avoids cloning `Big` per alternative.
    let src_plain_big = format!(
        "{big_chain_9k}\
         h :: Big -> Int\n\
         h = x -> match x do\n\
             | {wild_10k} -> 0\n\
         end\n\
         0\n"
    );
    let t2 = Instant::now();
    let bc_plain_big = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_plain_big,
            Path::new("r10_a_h1_plain_big_10k.kk"),
        ))
        .expect("R10-A-H1 plain Big 10,000-way wildcard or-pattern must compile cleanly");
    assert!(
        t2.elapsed().as_secs() < 5,
        "R10-A-H1 plain Big 10,000-way wildcard took too long: {:?}",
        t2.elapsed()
    );
    assert_eq!(
        Host::sandbox(5_000_000)
            .run_bytecode(bc_plain_big)
            .expect("evaluate R10-A-H1 plain Big match"),
        Data::Integer(0)
    );

    // 3b. Structural/mixed `Pattern::Typed` alternatives over `Big | Int` meter
    //     union-member cost against `MAX_UNIFY_STEPS` before per-alt overlap and
    //     union-filter calls, failing closed rapidly on adversarial repetition.
    let typed_lit_100 = vec!["(1 :: Int)"; 100].join(" | ");
    let src_typed_mixed = format!(
        "{big_chain_9k}\
         m :: (Big | Int) -> Int\n\
         m = v -> match v do\n\
             | {typed_lit_100} | _ -> 0\n\
         end\n\
         m 1\n"
    );
    let t3 = Instant::now();
    let err_typed_mixed = compile_err(&src_typed_mixed);
    assert!(
        t3.elapsed().as_secs() < 5,
        "R10-A-H1 structural/mixed Pattern::Typed metering took too long: {:?}",
        t3.elapsed()
    );
    assert!(
        err_typed_mixed.contains("exceeded")
            && err_typed_mixed.contains("checking typed or-pattern"),
        "R10-A-H1 structural/mixed Pattern::Typed over Big | Int must fail closed via unify_steps metering, got: {err_typed_mixed}"
    );

    // 4. Positive control: `| (x :: Int) | x -> ...` on `Int | String` verifies
    //    `has_untyped_whole_binder` keeps mixed typed + untyped root binders working.
    let src_pos = r#"
keep-zero :: Int | String -> Int
keep-zero = v -> match v do
    | (x :: Int) | x -> do
        _ = x
        0
    end
end

keep-val :: Int | String -> Int | String
keep-val = v -> match v do
    | (x :: Int) | x -> x
end

(keep-zero 7, keep-zero "ok", keep-val 9, keep-val "hi")
"#;
    assert_eq!(format!("{}", eval(src_pos)), "(0, 0, 9, hi)");
}

#[test]
fn r10_a_m1_untagged_record_overlap_skips_non_record_alts_and_fails_closed_on_budget() {
    // 1. Panel A R10 reproducer: overlapping records `R1` and `R2` in
    //    `(Int, R1) | (Int, R2)` with a 260-alt sibling `1 | ... | 1` before
    //    `do a end` under `:: (Int, { a :: Int, .. })` must still reject
    //    instead of silently bypassing overlap checking via `REP_WALK_BUDGET`.
    let ones_260 = vec!["1"; 260].join(" | ");
    let src_repro = format!(
        "record R1 = {{ a :: Int, b :: Int }}\n\
         record R2 = {{ a :: Int, c :: String }}\n\
         bad :: (Int, R1) | (Int, R2) -> Int\n\
         bad = v -> match v do\n\
             | (({ones_260}, do a end) :: (Int, {{ a :: Int, .. }})) -> a\n\
             | _ -> 0\n\
         end\n\
         bad (1, R1 {{ a = 1, b = 2 }})\n"
    );
    let err_repro = compile_err(&src_repro);
    assert!(
        err_repro.contains("no runtime type tag") && err_repro.contains("Cannot distinguish"),
        "R10-A-M1 260-alt sibling before overlapping record pattern must reject as untagged overlap (without burning REP_WALK_BUDGET), got: {err_repro}"
    );

    // 1b. Same reproducer nested inside a mixed `Pattern::Or` arm with `::`.
    let src_repro_or = format!(
        "record R1 = {{ a :: Int, b :: Int }}\n\
         record R2 = {{ a :: Int, c :: String }}\n\
         bad2 :: (Int, R1) | (Int, R2) -> Int\n\
         bad2 = v -> match v do\n\
             | (({ones_260}, do a end) :: (Int, {{ a :: Int, .. }})) | (2, R1 {{ a, b = _ }}) -> a\n\
             | _ -> 0\n\
         end\n\
         bad2 (1, R1 {{ a = 1, b = 2 }})\n"
    );
    let err_repro_or = compile_err(&src_repro_or);
    assert!(
        err_repro_or.contains("no runtime type tag") && err_repro_or.contains("Cannot distinguish"),
        "R10-A-M1 mixed or-pattern with 260-alt sibling before overlapping record must reject as untagged overlap, got: {err_repro_or}"
    );

    // 1c. Deliberate `REP_WALK_BUDGET` exhaustion via 300 record-bearing
    //     alternatives preceding an overlapping record must fail closed with
    //     `"Match overlap check exceeded complexity limit"`.
    let rec_300 = vec!["R1 { a, b = _ }"; 300].join(" | ");
    let src_budget_fail_closed = format!(
        "record R1 = {{ a :: Int, b :: Int }}\n\
         record R2 = {{ a :: Int, c :: String }}\n\
         bad3 :: R1 | R2 -> Int\n\
         bad3 = v -> match v do\n\
             | {rec_300} | do a end -> a\n\
             | _ -> 0\n\
         end\n\
         bad3 (R1 {{ a = 1, b = 2 }})\n"
    );
    let err_budget = compile_err(&src_budget_fail_closed);
    assert!(
        err_budget.contains("Match overlap check exceeded complexity limit"),
        "R10-A-M1 budget exhaustion on 300 record-bearing or-alternatives must fail closed with overlap complexity limit, got: {err_budget}"
    );

    // 2. Positive control: 300-alt literal `1 | ... | 1` sibling alongside a
    //    non-overlapping record pattern passes cleanly without exhausting
    //    `REP_WALK_BUDGET` (both as tuple sibling and as `Pattern::Or` sibling).
    let ones_300 = vec!["1"; 300].join(" | ");
    let src_pos = format!(
        "record R1 = {{ a :: Int, b :: Int }}\n\
         record R2 = {{ a :: Int, c :: String }}\n\
         ok-tup :: (Int, R1) | (Int, R2) -> Int\n\
         ok-tup = v -> match v do\n\
             | ({ones_300}, do b end) -> b\n\
             | _ -> 0\n\
         end\n\
         ok-or :: Int | R1 | R2 -> Int\n\
         ok-or = v -> match v do\n\
             | {ones_300} | R1 {{ a = _, b = 7 }} -> 10\n\
             | _ -> 0\n\
         end\n\
         (ok-tup (1, R1 {{ a = 1, b = 42 }}), ok-tup (1, R2 {{ a = 1, c = \"x\" }}), ok-or 1, ok-or (R1 {{ a = 1, b = 7 }}), ok-or (R2 {{ a = 1, c = \"x\" }}))\n"
    );
    assert_eq!(format!("{}", eval(&src_pos)), "(42, 0, 10, 10, 0)");
}

#[test]
fn r11_a_h1_h2_m1_bind_or_pattern_typed_loop_and_borrow_only_narrowing() {
    let big_chain_9k = "\
type T0 = (Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int)
type T1 = (T0, T0)
type T2 = (T1, T1)
type T3 = (T2, T2)
type T4 = (T3, T3)
type T5 = (T4, T4)
type T6 = (T5, T5)
type T7 = (T6, T6)
type T8 = (T7, T7)
type Big = (T8, T8)
";

    // 1. Panel A R11 `R11-A-H1` vector 1: `Big | Keyword` (9,215-node `Big` tuple)
    //    matched by `| (_ :: Keyword) | ... (15,000x) ... | _ -> 0` must meter
    //    `check_subtype_speculative` against `MAX_UNIFY_STEPS` and fail closed
    //    rapidly without GiB error-string allocation.
    let typed_kw_15k = vec!["(_ :: Keyword)"; 15_000].join(" | ");
    let src_h1_v1 = format!(
        "{big_chain_9k}\
         f :: (Big | Keyword) -> Int\n\
         f = v -> match v do\n\
             | {typed_kw_15k} | _ -> 0\n\
         end\n\
         f :ok\n"
    );
    let t0 = Instant::now();
    let err_h1_v1 = compile_err(&src_h1_v1);
    assert!(
        t0.elapsed().as_secs() < 5,
        "R11-A-H1 vector 1 took too long: {:?}",
        t0.elapsed()
    );
    assert!(
        err_h1_v1.contains("exceeded")
            && err_h1_v1.contains("unification complexity limit"),
        "R11-A-H1 vector 1 must fail closed on MAX_UNIFY_STEPS, got: {err_h1_v1}"
    );

    // 2. Panel A R11 `R11-A-H1` vector 2: `Tag | BigFn` (zero-arg nominal `Tag`
    //    plus large `Ty::Function`) matched by `| (_ :: Tag) | ... (10,000x) ... -> 0`
    //    keeps zero-arg `Tag` unboxed so `Ty::union(matched_typed_domains)`
    //    deduplicates it to 1 member, meters `check_subtype`, and fails cleanly
    //    and rapidly with a coverage diagnostic.
    let typed_tag_10k = vec!["(_ :: Tag)"; 10_000].join(" | ");
    let src_h1_v2 = format!(
        "{big_chain_9k}\
         type Tag = | Tag\n\
         type BigFn = Big -> Int\n\
         g :: (Tag | BigFn) -> Int\n\
         g = v -> match v do\n\
             | {typed_tag_10k} -> 0\n\
         end\n\
         g Tag\n"
    );
    let t1 = Instant::now();
    let err_h1_v2 = compile_err(&src_h1_v2);
    assert!(
        t1.elapsed().as_secs() < 5,
        "R11-A-H1 vector 2 took too long: {:?}",
        t1.elapsed()
    );
    assert!(
        err_h1_v2.contains("do not cover union")
            || err_h1_v2.contains("exceeded"),
        "R11-A-H1 vector 2 must cleanly reject uncovered Tag | BigFn, got: {err_h1_v2}"
    );

    // 2b. Compound boxed variant `List[Int] | BigFn` matched by 10,000x `(_ :: List[Int])`
    //     also deduplicates small boxed domains and meters `check_subtype` rapidly.
    let typed_list_10k = vec!["(_ :: List[Int])"; 10_000].join(" | ");
    let src_h1_v2b = format!(
        "{big_chain_9k}\
         type BigFn = Big -> Int\n\
         g2 :: (List[Int] | BigFn) -> Int\n\
         g2 = v -> match v do\n\
             | {typed_list_10k} -> 0\n\
         end\n\
         g2 [1]\n"
    );
    let t1b = Instant::now();
    let err_h1_v2b = compile_err(&src_h1_v2b);
    assert!(
        t1b.elapsed().as_secs() < 5,
        "R11-A-H1 vector 2b took too long: {:?}",
        t1b.elapsed()
    );
    assert!(
        err_h1_v2b.contains("do not cover union")
            || err_h1_v2b.contains("exceeded"),
        "R11-A-H1 vector 2b must cleanly reject uncovered List[Int] | BigFn, got: {err_h1_v2b}"
    );

    // 3. Panel A R11 `R11-A-H2` vectors: `Big | ...` matched by 15,000 flat
    //    literal (`1`), list (`[]`), label (`Some 1`), and record (`{ a = 1 }`)
    //    alternatives complete rapidly via borrow-only `prune_ty_ref` with zero
    //    `Big` cloning.
    let lit_15k = vec!["1"; 15_000].join(" | ");
    let src_h2_lit = format!(
        "{big_chain_9k}\
         h-lit :: (Big | Int) -> Int\n\
         h-lit = v -> match v do\n\
             | {lit_15k} -> 0\n\
             | _ -> 1\n\
         end\n\
         (h-lit 1, h-lit 2)\n"
    );
    let t2 = Instant::now();
    let res_h2_lit = Host::sandbox(2_000_000).compile_bytecode(Source::new(
        &src_h2_lit,
        Path::new("r11_a_h2_lit_15k.kk"),
    ));
    assert!(
        t2.elapsed().as_secs() < 5,
        "R11-A-H2 15,000 literal or-alts took too long: {:?}",
        t2.elapsed()
    );
    match res_h2_lit {
        Ok(bc) => {
            let out = Host::sandbox(5_000_000)
                .run_bytecode(bc)
                .expect("evaluate R11-A-H2 literal match");
            assert_eq!(format!("{out}"), "(0, 1)");
        }
        Err(err) => {
            let msg = format!("{err}");
            assert!(
                msg.contains("exceeded"),
                "R11-A-H2 literal case must succeed or fail closed on budget, got: {msg}"
            );
        }
    }

    let list_15k = vec!["[]"; 15_000].join(" | ");
    let src_h2_list = format!(
        "{big_chain_9k}\
         h-list :: (Big | List[Int]) -> Int\n\
         h-list = v -> match v do\n\
             | {list_15k} -> 0\n\
             | _ -> 1\n\
         end\n\
         (h-list [], h-list [1])\n"
    );
    let t3 = Instant::now();
    let res_h2_list = Host::sandbox(2_000_000).compile_bytecode(Source::new(
        &src_h2_list,
        Path::new("r11_a_h2_list_15k.kk"),
    ));
    assert!(
        t3.elapsed().as_secs() < 5,
        "R11-A-H2 15,000 list or-alts took too long: {:?}",
        t3.elapsed()
    );
    match res_h2_list {
        Ok(bc) => {
            let out = Host::sandbox(5_000_000)
                .run_bytecode(bc)
                .expect("evaluate R11-A-H2 list match");
            assert_eq!(format!("{out}"), "(0, 1)");
        }
        Err(err) => {
            let msg = format!("{err}");
            assert!(
                msg.contains("exceeded"),
                "R11-A-H2 list case must succeed or fail closed on budget, got: {msg}"
            );
        }
    }

    let some_15k = vec!["Some 1"; 15_000].join(" | ");
    let src_h2_some = format!(
        "{big_chain_9k}\
         h-some :: (Big | Option[Int]) -> Int\n\
         h-some = v -> match v do\n\
             | {some_15k} -> 0\n\
             | _ -> 1\n\
         end\n\
         (h-some (Some 1), h-some None)\n"
    );
    let t4 = Instant::now();
    let res_h2_some = Host::sandbox(2_000_000).compile_bytecode(Source::new(
        &src_h2_some,
        Path::new("r11_a_h2_some_15k.kk"),
    ));
    assert!(
        t4.elapsed().as_secs() < 5,
        "R11-A-H2 15,000 Some or-alts took too long: {:?}",
        t4.elapsed()
    );
    match res_h2_some {
        Ok(bc) => {
            let out = Host::sandbox(5_000_000)
                .run_bytecode(bc)
                .expect("evaluate R11-A-H2 Some match");
            assert_eq!(format!("{out}"), "(0, 1)");
        }
        Err(err) => {
            let msg = format!("{err}");
            assert!(
                msg.contains("exceeded"),
                "R11-A-H2 Some case must succeed or fail closed on budget, got: {msg}"
            );
        }
    }

    // Record pattern variants: 100x nominal (`Rec { a = 1 }`) and 60x unqualified
    // (`do a end`) stay under `REP_WALK_BUDGET` and exercise
    // `filter_union_for_pattern_mask`'s `Pattern::Record` arm directly on `Big`,
    // while 15,000x fails closed cleanly on overlap budget with zero `Big` cloning.
    let rec_100 = vec!["Rec { a = 1 }"; 100].join(" | ");
    let src_h2_rec_100 = format!(
        "{big_chain_9k}\
         record Rec = {{ a :: Int }}\n\
         h-rec :: (Big | Rec) -> Int\n\
         h-rec = v -> match v do\n\
             | {rec_100} -> 0\n\
             | _ -> 1\n\
         end\n\
         (h-rec (Rec {{ a = 1 }}), h-rec (Rec {{ a = 2 }}))\n"
    );
    let t5a = Instant::now();
    let bc_h2_rec_100 = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_h2_rec_100,
            Path::new("r11_a_h2_rec_100.kk"),
        ))
        .expect("R11-A-H2 100 nominal record or-alts must compile cleanly");
    assert!(
        t5a.elapsed().as_secs() < 5,
        "R11-A-H2 100 nominal record or-alts took too long: {:?}",
        t5a.elapsed()
    );
    assert_eq!(
        format!(
            "{}",
            Host::sandbox(5_000_000)
                .run_bytecode(bc_h2_rec_100)
                .expect("evaluate R11-A-H2 nominal record match")
        ),
        "(0, 1)"
    );

    let unqual_rec_60 = vec!["do a end"; 60].join(" | ");
    let src_h2_unqual_60 = format!(
        "{big_chain_9k}\
         record Rec = {{ a :: Int }}\n\
         h-unqual :: (Big | Rec) -> Int\n\
         h-unqual = v -> match v do\n\
             | {unqual_rec_60} -> a\n\
             | _ -> 0\n\
         end\n\
         h-unqual (Rec {{ a = 7 }})\n"
    );
    let t5u = Instant::now();
    let bc_h2_unqual_60 = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_h2_unqual_60,
            Path::new("r11_a_h2_unqual_rec_60.kk"),
        ))
        .expect("R11-A-H2 60 unqualified record or-alts must compile cleanly");
    assert!(
        t5u.elapsed().as_secs() < 5,
        "R11-A-H2 60 unqualified record or-alts took too long: {:?}",
        t5u.elapsed()
    );
    assert_eq!(
        Host::sandbox(5_000_000)
            .run_bytecode(bc_h2_unqual_60)
            .expect("evaluate R11-A-H2 unqualified record match"),
        Data::Integer(7)
    );

    let rec_15k = vec!["Rec { a = 1 }"; 15_000].join(" | ");
    let src_h2_rec_15k = format!(
        "{big_chain_9k}\
         record Rec = {{ a :: Int }}\n\
         h-rec-15k :: (Big | Rec) -> Int\n\
         h-rec-15k = v -> match v do\n\
             | {rec_15k} -> 0\n\
             | _ -> 1\n\
         end\n\
         h-rec-15k (Rec {{ a = 1 }})\n"
    );
    let t5b = Instant::now();
    let err_h2_rec_15k = compile_err(&src_h2_rec_15k);
    assert!(
        t5b.elapsed().as_secs() < 5,
        "R11-A-H2 15,000 record or-alts took too long: {:?}",
        t5b.elapsed()
    );
    assert!(
        err_h2_rec_15k.contains("exceeded"),
        "R11-A-H2 15,000 record or-alts must fail closed on complexity limit, got: {err_h2_rec_15k}"
    );

    // 4. Panel A R11 `R11-A-M1` vector: `Big | 1` with 20 guarded arms of 500
    //    literal or-alternatives each (plus a 15-arm positive control that fits
    //    inside `MAX_UNIFY_STEPS` and evaluates end-to-end) completes rapidly
    //    via borrow-only `prune_ty_ref` in `pattern_domain_against_inner` and
    //    `prune_ty_for_pattern`.
    let lit_500 = vec!["1"; 500].join(" | ");
    let mut src_m1_20 = format!(
        "{big_chain_9k}\
         m1 :: (Big | 1) -> Int -> Int\n\
         m1 = v flag -> match v do\n"
    );
    for i in 0..20usize {
        src_m1_20.push_str(&format!("    | {lit_500} if flag == {i} -> {i}\n"));
    }
    src_m1_20.push_str("    | _ -> -1\nend\n(m1 1 7, m1 1 99)\n");
    let t6 = Instant::now();
    let res_m1_20 = Host::sandbox(2_000_000).compile_bytecode(Source::new(
        &src_m1_20,
        Path::new("r11_a_m1_20x500.kk"),
    ));
    assert!(
        t6.elapsed().as_secs() < 5,
        "R11-A-M1 20x500 guarded arms took too long: {:?}",
        t6.elapsed()
    );
    match res_m1_20 {
        Ok(bc) => {
            assert_eq!(
                format!(
                    "{}",
                    Host::sandbox(5_000_000)
                        .run_bytecode(bc)
                        .expect("evaluate R11-A-M1 20x500 guarded match")
                ),
                "(7, -1)"
            );
        }
        Err(err) => {
            let msg = format!("{err}");
            assert!(
                msg.contains("exceeded"),
                "R11-A-M1 20x500 guarded arms must succeed or fail closed on budget, got: {msg}"
            );
        }
    }

    let mut src_m1_15 = format!(
        "{big_chain_9k}\
         m1b :: (Big | 1) -> Int -> Int\n\
         m1b = v flag -> match v do\n"
    );
    for i in 0..15usize {
        src_m1_15.push_str(&format!("    | {lit_500} if flag == {i} -> {i}\n"));
    }
    src_m1_15.push_str("    | _ -> -1\nend\n(m1b 1 7, m1b 1 99)\n");
    let t6b = Instant::now();
    let bc_m1_15 = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(&src_m1_15, Path::new("r11_a_m1_15x500.kk")))
        .expect("R11-A-M1 Big | 1 with 15x500 guarded literal or-alts must compile cleanly");
    assert!(
        t6b.elapsed().as_secs() < 5,
        "R11-A-M1 15x500 guarded arms took too long: {:?}",
        t6b.elapsed()
    );
    assert_eq!(
        format!(
            "{}",
            Host::sandbox(5_000_000)
                .run_bytecode(bc_m1_15)
                .expect("evaluate R11-A-M1 15x500 guarded match")
        ),
        "(7, -1)"
    );
}

#[test]
fn r12_h1_h2_h3_h4_dag_bind_or_pattern_cow_prune_domain_budget_and_tuple_idx() {
    let big_chain_9k = "\
type T0 = (Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int)
type T1 = (T0, T0, T0, T0)
type T2 = (T1, T1, T1, T1)
type T3 = (T2, T2, T2, T2)
type T4 = (T3, T3, T3, T3)
type Big = (T4, T4)
";
    let ints_48 = vec!["Int"; 48].join(", ");
    let big_chain_18k = format!(
        "type T0 = ({ints_48})\n\
         type T1 = (T0, T0, T0, T0)\n\
         type T2 = (T1, T1, T1, T1)\n\
         type T3 = (T2, T2, T2, T2)\n\
         type Big18k = (T3, T3, T3, T3)\n"
    );

    // 1. R12-A-H1 vector 1: large union `0 | 1 | ... | 2000` matched by
    //    `| (_ :: (0 | Big18k)) | (_ :: (Int & not 0)) -> 0` meters symmetric
    //    `expected_len * covered_cost` rapidly against `MAX_UNIFY_STEPS`.
    let union_2001 = (0..=2000usize)
        .map(|i| i.to_string())
        .collect::<Vec<_>>()
        .join(" | ");
    let src_h1_v1 = format!(
        "{big_chain_18k}\
         f1 :: ({union_2001}) -> Int\n\
         f1 = v -> match v do\n\
             | (_ :: (0 | Big18k)) | (_ :: (Int & not 0)) -> 0\n\
         end\n\
         f1 0\n"
    );
    let t0 = Instant::now();
    let err_h1_v1 = compile_err(&src_h1_v1);
    assert!(
        t0.elapsed().as_secs() < 5,
        "R12-A-H1 vector 1 took too long: {:?}",
        t0.elapsed()
    );
    assert!(
        err_h1_v1.contains("unification complexity limit"),
        "R12-A-H1 vector 1 must fail closed on MAX_UNIFY_STEPS in bind_or_pattern, got: {err_h1_v1}"
    );

    // 2. R12-A-H1 / R12-B-H1 vector 2: 15-level monomorphic pair-doubling DAG
    //    joined with `:ok` via or-pattern and matched by 15,000 `(_ :: Keyword)`
    //    alternatives completes rapidly via `ty_tree_cost_capped` +
    //    `silent_mismatch_depth` with zero diagnostic formatting churn.
    let typed_kw_15k = vec!["(_ :: Keyword)"; 15_000].join(" | ");
    let mut dag_bindings = String::from("id = x -> x\na0 = id (1, 1)\n");
    for lvl in 1..=14usize {
        dag_bindings.push_str(&format!("a{lvl} = id (a{}, a{})\n", lvl - 1, lvl - 1));
    }
    let src_h1_v2 = format!(
        "{dag_bindings}\
         r = if true do Ok a14 else Err :ok end\n\
         match r do\n\
             | Ok v | Err v -> match v do\n\
                 | {typed_kw_15k} | _ -> 0\n\
             end\n\
         end\n"
    );
    let t1 = Instant::now();
    let err_h1_v2 = compile_err(&src_h1_v2);
    assert!(
        t1.elapsed().as_secs() < 5,
        "R12-A-H1/R12-B-H1 DAG vector took too long: {:?}",
        t1.elapsed()
    );
    assert!(
        err_h1_v2.contains("unification complexity limit"),
        "R12-A-H1/R12-B-H1 DAG vector must fail closed on MAX_UNIFY_STEPS, got: {err_h1_v2}"
    );

    // 3a. R12-A-H2 / R12-B-H2 vector 1: `((Big, Int) | 0)` with 15,000 nested
    //     `((1, 2) | ... , 1)` completes rapidly via COW `prune_ty_for_pattern_cow`
    //     and nested `should_attempt_exact_pattern_domain`.
    let pair_15k = vec!["(1, 2)"; 15_000].join(" | ");
    let src_h2_a = format!(
        "{big_chain_9k}\
         h2a :: ((Big, Int) | 0) -> Int\n\
         h2a = v -> match v do\n\
             | ({pair_15k}, 1) -> 0\n\
             | _ -> 1\n\
         end\n\
         h2a 0\n"
    );
    let t2a = Instant::now();
    let _res_h2_a = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(&src_h2_a, Path::new("r12_h2_nested_15k.kk")));
    assert!(
        t2a.elapsed().as_secs() < 5,
        "R12-A-H2 nested 15k tuple or-pattern took too long: {:?}",
        t2a.elapsed()
    );

    // 3b. R12-A-H2 / R12-B-H2 vector 2: `Big | (1, 1)` with 16 guarded arms of
    //     500x `(1, 1)` completes rapidly via COW pruning + nested budget guard.
    let pair_500 = vec!["(1, 1)"; 500].join(" | ");
    let mut src_h2_b = format!(
        "{big_chain_9k}\
         h2b :: (Big | (1, 1)) -> Int -> Int\n\
h2b :: 0 -> Int -> Int\n\
         h2b = v flag -> match v do\n"
    );
    for i in 0..16usize {
        src_h2_b.push_str(&format!("    | {pair_500} if flag == {i} -> {i}\n"));
    }
    src_h2_b.push_str("    | _ -> -1\nend\n(h2b (1, 1) 7, h2b 0 7)\n");
    let t2b = Instant::now();
    let res_h2_b = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(&src_h2_b, Path::new("r12_h2_16x500.kk")));
    assert!(
        t2b.elapsed().as_secs() < 5,
        "R12-A-H2 16x500 guarded tuple arms took too long: {:?}",
        t2b.elapsed()
    );
    match res_h2_b {
        Ok(bc) => {
            assert_eq!(
                format!(
                    "{}",
                    Host::sandbox(5_000_000)
                        .run_bytecode(bc)
                        .expect("evaluate R12-A-H2 16x500 guarded match")
                ),
                "(7, -1)"
            );
        }
        Err(err) => {
            let msg = format!("{err}");
            assert!(
                msg.contains("unification complexity limit"),
                "R12-A-H2 16x500 guarded arms must succeed or fail closed on unify budget, got: {msg}"
            );
        }
    }

    // 3c. R12-A-H2 / R12-B-H2 vector 3: single-arm nested
    //     `(((1, 1) | ... 500x) as a) | ...` completes rapidly via nested
    //     `should_attempt_exact_pattern_domain` and COW pruning.
    let nested_as_4 = vec![format!("(({pair_500}) as a)"); 4].join(" | ");
    let src_h2_c = format!(
        "{big_chain_9k}\
         h2c :: (Big | (1, 1) | 0) -> Int\n\
         h2c = v -> match v do\n\
             | {nested_as_4} -> a.0\n\
             | _ -> 0\n\
         end\n\
         (h2c (1, 1), h2c 0)\n"
    );
    let t2c = Instant::now();
    let res_h2_c = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(&src_h2_c, Path::new("r12_h2_nested_as.kk")));
    assert!(
        t2c.elapsed().as_secs() < 5,
        "R12-A-H2 nested-as single arm took too long: {:?}",
        t2c.elapsed()
    );
    match res_h2_c {
        Ok(bc) => {
            assert_eq!(
                format!(
                    "{}",
                    Host::sandbox(5_000_000)
                        .run_bytecode(bc)
                        .expect("evaluate R12-A-H2 nested-as match")
                ),
                "(1, 0)"
            );
        }
        Err(err) => {
            let msg = format!("{err}");
            assert!(
                msg.contains("unification complexity limit"),
                "R12-A-H2 nested-as arm must succeed or fail closed on unify budget, got: {msg}"
            );
        }
    }

    // 4. R12-A-H3 + R12-B-L2: `(Big, 1)` with 20 guarded arms of 1,000x `_`
    //    and 20 guarded arms of 300x `(_, 1)` completes rapidly via wildcard
    //    short-circuit and `ty_node_count_capped` budget debit, plus 10-arm
    //    positive controls that compile and evaluate end-to-end.
    let wild_1000 = vec!["_"; 1_000].join(" | ");
    let mut src_h3_wild = format!(
        "{big_chain_9k}\
         h3w :: (Big, 1) -> Int -> Int\n\
h3w :: 0 -> Int -> Int\n\
         h3w = v flag -> match v do\n"
    );
    for i in 0..20usize {
        src_h3_wild.push_str(&format!("    | {wild_1000} if flag == {i} -> {i}\n"));
    }
    src_h3_wild.push_str("    | _ -> -1\nend\n(h3w 0 5, h3w 0 99)\n");
    let t3a = Instant::now();
    let res_h3_wild = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(&src_h3_wild, Path::new("r12_h3_wild_1000.kk")));
    assert!(
        t3a.elapsed().as_secs() < 5,
        "R12-A-H3 20x1000 wildcard arms took too long: {:?}",
        t3a.elapsed()
    );
    match res_h3_wild {
        Ok(bc) => {
            assert_eq!(
                format!(
                    "{}",
                    Host::sandbox(5_000_000)
                        .run_bytecode(bc)
                        .expect("evaluate R12-A-H3 20x1000 wildcard match")
                ),
                "(5, -1)"
            );
        }
        Err(err) => {
            let msg = format!("{err}");
            assert!(
                msg.contains("unification complexity limit"),
                "R12-A-H3 20x1000 wildcard arms must succeed or fail closed on unify budget, got: {msg}"
            );
        }
    }

    let mut src_h3_wild_pos = format!(
        "{big_chain_9k}\
         h3wp :: (Big, 1) -> Int -> Int\n\
h3wp :: 0 -> Int -> Int\n\
         h3wp = v flag -> match v do\n"
    );
    for i in 0..10usize {
        src_h3_wild_pos.push_str(&format!("    | {wild_1000} if flag == {i} -> {i}\n"));
    }
    src_h3_wild_pos.push_str("    | _ -> -1\nend\n(h3wp 0 5, h3wp 0 99)\n");
    let t3ap = Instant::now();
    let bc_h3_wild_pos = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_h3_wild_pos,
            Path::new("r12_h3_wild_10x1000.kk"),
        ))
        .expect("R12-A-H3 10x1000 guarded wildcard arms must compile cleanly");
    assert!(
        t3ap.elapsed().as_secs() < 5,
        "R12-A-H3 10x1000 wildcard arms took too long: {:?}",
        t3ap.elapsed()
    );
    assert_eq!(
        format!(
            "{}",
            Host::sandbox(5_000_000)
                .run_bytecode(bc_h3_wild_pos)
                .expect("evaluate R12-A-H3 10x1000 wildcard match")
        ),
        "(5, -1)"
    );

    let tup_wild_300 = vec!["(_, 1)"; 300].join(" | ");
    let mut src_h3_tup = format!(
        "{big_chain_9k}\
         h3t :: (Big, 1) -> Int -> Int\n\
h3t :: 0 -> Int -> Int\n\
         h3t = v flag -> match v do\n"
    );
    for i in 0..20usize {
        src_h3_tup.push_str(&format!("    | {tup_wild_300} if flag == {i} -> {i}\n"));
    }
    src_h3_tup.push_str("    | _ -> -1\nend\n(h3t 0 5, h3t 0 99)\n");
    let t3b = Instant::now();
    let res_h3_tup = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(&src_h3_tup, Path::new("r12_h3_tup_300.kk")));
    assert!(
        t3b.elapsed().as_secs() < 5,
        "R12-A-H3 20x300 (_, 1) arms took too long: {:?}",
        t3b.elapsed()
    );
    match res_h3_tup {
        Ok(bc) => {
            assert_eq!(
                format!(
                    "{}",
                    Host::sandbox(5_000_000)
                        .run_bytecode(bc)
                        .expect("evaluate R12-A-H3 20x300 (_, 1) match")
                ),
                "(-1, -1)"
            );
        }
        Err(err) => {
            let msg = format!("{err}");
            assert!(
                msg.contains("unification complexity limit"),
                "R12-A-H3 20x300 (_, 1) arms must succeed or fail closed on unify budget, got: {msg}"
            );
        }
    }

    let mut src_h3_tup_pos = format!(
        "{big_chain_9k}\
         t0 = (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)\n\
         t1 = (t0, t0, t0, t0)\n\
         t2 = (t1, t1, t1, t1)\n\
         t3 = (t2, t2, t2, t2)\n\
         t4 = (t3, t3, t3, t3)\n\
         big = (t4, t4)\n\
         h3tp :: (Big, 1) -> Int -> Int\n\
h3tp :: 0 -> Int -> Int\n\
         h3tp = v flag -> match v do\n"
    );
    for i in 0..10usize {
        src_h3_tup_pos.push_str(&format!("    | {tup_wild_300} if flag == {i} -> {i}\n"));
    }
    src_h3_tup_pos.push_str("    | _ -> -1\nend\n(h3tp (big, 1) 5, h3tp 0 5)\n");
    let t3bp = Instant::now();
    let bc_h3_tup_pos = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_h3_tup_pos,
            Path::new("r12_h3_tup_10x300.kk"),
        ))
        .expect("R12-A-H3 10x300 guarded (_, 1) arms must compile cleanly");
    assert!(
        t3bp.elapsed().as_secs() < 5,
        "R12-A-H3 10x300 (_, 1) arms took too long: {:?}",
        t3bp.elapsed()
    );
    assert_eq!(
        format!(
            "{}",
            Host::sandbox(5_000_000)
                .run_bytecode(bc_h3_tup_pos)
                .expect("evaluate R12-A-H3 10x300 (_, 1) match")
        ),
        "(5, -1)"
    );

    // 5. R12-A-H4: 10 sequential applications of
    //    `(p -> p.1 + p.1 + ... (1,000x)) (big18k, 1)` complete rapidly via
    //    borrow-only `prune_ty_ref` in `try_solve_single_tuple_index`.
    fn balanced_add(term: &str, count: usize) -> String {
        if count == 1 {
            term.to_string()
        } else {
            let left = count / 2;
            let right = count - left;
            format!(
                "({} + {})",
                balanced_add(term, left),
                balanced_add(term, right)
            )
        }
    }
    let p1_sum_1000 = balanced_add("p.1", 1_000);
    let zeros_48 = vec!["0"; 48].join(", ");
    let mut src_h4 = format!(
        "{big_chain_18k}\
         t0 = ({zeros_48})\n\
         t1 = (t0, t0, t0, t0)\n\
         t2 = (t1, t1, t1, t1)\n\
         t3 = (t2, t2, t2, t2)\n\
         big18k = (t3, t3, t3, t3)\n\
         run-proj :: Big18k -> Int\n\
         run-proj = b -> do\n"
    );
    for i in 0..10usize {
        src_h4.push_str(&format!("    s{i} = (p -> {p1_sum_1000}) (b, 1)\n"));
    }
    src_h4.push_str("    s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9\nend\nrun-proj big18k\n");
    let t4 = Instant::now();
    let res_h4 = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(&src_h4, Path::new("r12_h4_tuple_idx.kk")));
    assert!(
        t4.elapsed().as_secs() < 5,
        "R12-A-H4 10x1000 Big18k deferred tuple projections took too long: {:?}",
        t4.elapsed()
    );
    match res_h4 {
        Ok(bc) => {
            assert_eq!(
                Host::sandbox(5_000_000)
                    .run_bytecode(bc)
                    .expect("evaluate R12-A-H4 Big18k deferred tuple projections"),
                Data::Integer(10_000)
            );
        }
        Err(err) => {
            let msg = format!("{err}");
            assert!(
                msg.contains("unification complexity limit"),
                "R12-A-H4 10x1000 Big18k projections must succeed or fail closed on unify budget, got: {msg}"
            );
        }
    }

    let mut src_h4_pos = format!(
        "{big_chain_9k}\
         t0 = (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)\n\
         t1 = (t0, t0, t0, t0)\n\
         t2 = (t1, t1, t1, t1)\n\
         t3 = (t2, t2, t2, t2)\n\
         t4 = (t3, t3, t3, t3)\n\
         big = (t4, t4)\n\
         run-proj :: Big -> Int\n\
         run-proj = b -> do\n"
    );
    for i in 0..10usize {
        src_h4_pos.push_str(&format!("    s{i} = (p -> {p1_sum_1000}) (b, 1)\n"));
    }
    src_h4_pos.push_str("    s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9\nend\nrun-proj big\n");
    let t4p = Instant::now();
    let bc_h4_pos = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_h4_pos,
            Path::new("r12_h4_tuple_idx_pos.kk"),
        ))
        .expect("R12-A-H4 10x1000 Big deferred tuple projections must compile cleanly");
    assert!(
        t4p.elapsed().as_secs() < 5,
        "R12-A-H4 10x1000 Big deferred tuple projections took too long: {:?}",
        t4p.elapsed()
    );
    assert_eq!(
        Host::sandbox(5_000_000)
            .run_bytecode(bc_h4_pos)
            .expect("evaluate R12-A-H4 Big deferred tuple projections"),
        Data::Integer(10_000)
    );

    // 6. R12-A-L1 / R12-B-L1: `check_untagged_record_union_overlap_flat`
    //    skips non-record tuple slots (so `(T4, R1) | (T4, R2)` where `T4` is
    //    4,437 nodes >> `REP_WALK_BUDGET` with `(_, do b end)` compiles and
    //    runs cleanly) while charging generic `Ty::Named` args via
    //    `rep_args_from_tys` (failing closed cleanly on `Wrap[Big18k]` record
    //    overlap descent).
    let src_l1_pos = format!(
        "{big_chain_9k}\
         record R1 = {{ a :: Int, b :: Int }}\n\
         record R2 = {{ a :: Int, c :: String }}\n\
         t0 = (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)\n\
         t1 = (t0, t0, t0, t0)\n\
         t2 = (t1, t1, t1, t1)\n\
         t3 = (t2, t2, t2, t2)\n\
         t4 = (t3, t3, t3, t3)\n\
         pick-b :: (T4, R1) | (T4, R2) -> Int\n\
         pick-b = v -> match v do\n\
             | (_, do b end) -> b\n\
             | _ -> 0\n\
         end\n\
         (pick-b (t4, R1 {{ a = 1, b = 42 }}), pick-b (t4, R2 {{ a = 1, c = \"ok\" }}))\n"
    );
    let t5a = Instant::now();
    let bc_l1_pos = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(&src_l1_pos, Path::new("r12_l1_pos.kk")))
        .expect("R12-A-L1 non-record tuple slot skip must compile cleanly");
    assert!(
        t5a.elapsed().as_secs() < 5,
        "R12-A-L1 positive control took too long: {:?}",
        t5a.elapsed()
    );
    assert_eq!(
        format!(
            "{}",
            Host::sandbox(5_000_000)
                .run_bytecode(bc_l1_pos)
                .expect("evaluate R12-A-L1 positive control")
        ),
        "(42, 0)"
    );

    let src_l1_fail = format!(
        "{big_chain_18k}\
         record R1 = {{ a :: Int }}\n\
         type Wrap[a] = | Wrap a\n\
         check-wrap :: Wrap[Big18k] | Wrap[R1] -> Int\n\
         check-wrap = v -> match v do\n\
             | Wrap (do a end) -> a\n\
             | _ -> 0\n\
         end\n\
         check-wrap (Wrap (R1 {{ a = 1 }}))\n"
    );
    let t5b = Instant::now();
    let err_l1_fail = compile_err(&src_l1_fail);
    assert!(
        t5b.elapsed().as_secs() < 5,
        "R12-A-L1 fail-closed overlap check took too long: {:?}",
        t5b.elapsed()
    );
    assert!(
        err_l1_fail.contains("Match overlap check exceeded complexity limit"),
        "R12-A-L1 huge generic ADT argument must fail closed via rep_args_from_tys, got: {err_l1_fail}"
    );
}

#[test]
fn r13_h1_h2_h3_h4_m1_silent_mismatch_metered_resolve_lit_case5_and_nested_union_tuple_idx() {
    let ints_48 = vec!["Int"; 48].join(", ");
    let big_chain_18k = format!(
        "type T0 = ({ints_48})\n\
         type T1 = (T0, T0, T0, T0)\n\
         type T2 = (T1, T1, T1, T1)\n\
         type T3 = (T2, T2, T2, T2)\n\
         type Big18k = (T3, T3, T3, T3)\n"
    );

    // 1a. R13-A-H1: `{ a :: Big18k } | :ok` against `{ b0 :: Int } | ... | { b500 :: Int }`
    //     exercises symmetric `m_cost * ann_len` metering in `bind_or_pattern`, and
    //     direct `{ a :: Big18k } <: ({ b0 :: Int } | ... | { b500 :: Int } | { a :: Big18k })`
    //     exercises silenced record mismatch formatting in `check_subtype_record_record`.
    let rec_union_500 = (0..=500usize)
        .map(|i| format!("{{ b{i} :: Int }}"))
        .collect::<Vec<_>>()
        .join(" | ");
    let src_r13_h1a = format!(
        "{big_chain_18k}\
         f1a :: ({{ a :: Big18k }} | :ok) -> Int\n\
         f1a = v -> match v do\n\
             | (_ :: ({rec_union_500})) | _ -> 0\n\
         end\n\
         f1a :ok\n"
    );
    let t1a = Instant::now();
    let err_h1a = compile_err(&src_r13_h1a);
    assert!(
        t1a.elapsed().as_secs() < 5,
        "R13-A-H1 record-union vector took too long: {:?}",
        t1a.elapsed()
    );
    assert!(
        err_h1a.contains("unification complexity limit"),
        "R13-A-H1 record-union vector must fail closed on MAX_UNIFY_STEPS, got: {err_h1a}"
    );

    let src_r13_h1a_rec_silent = format!(
        "{big_chain_18k}\
         accept-rec :: {{ a :: T3 }} -> ({rec_union_500} | {{ a :: T3 }})\n\
         accept-rec = r -> r\n\
         42\n"
    );
    let t1as = Instant::now();
    let bc_h1as = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_r13_h1a_rec_silent,
            Path::new("r13_h1a_rec_silent.kk"),
        ))
        .expect("R13-A-H1 silenced record-record union check must compile cleanly");
    assert!(
        t1as.elapsed().as_secs() < 5,
        "R13-A-H1 silenced record-record union check took too long: {:?}",
        t1as.elapsed()
    );
    assert_eq!(
        Host::sandbox(5_000_000)
            .run_bytecode(bc_h1as)
            .expect("evaluate R13-A-H1 silenced record-record union"),
        Data::Integer(42)
    );

    // 1b. R13-A-H1: `(a14, 0)` against `not (not 0, Int) | not (not 1, Int) | ...`
    //     meters `resolve_ty_bounded` inside `check_subtype_right_neg` against `MAX_UNIFY_STEPS`.
    let mut dag14 = String::from("id = x -> x\na0 = id (1, 1)\n");
    for lvl in 1..=14usize {
        dag14.push_str(&format!("a{lvl} = id (a{}, a{})\n", lvl - 1, lvl - 1));
    }
    let neg_union_200 = (0..200usize)
        .map(|i| format!("not (not {i}, Int)"))
        .collect::<Vec<_>>()
        .join(" | ");
    let src_r13_h1b = format!(
        "{dag14}\
         check-neg :: ({neg_union_200}) -> Int\n\
         check-neg = _ -> 0\n\
         check-neg (a14, 0)\n"
    );
    let t1b = Instant::now();
    let err_h1b = compile_err(&src_r13_h1b);
    assert!(
        t1b.elapsed().as_secs() < 5,
        "R13-A-H1 right-neg resolve_ty metering vector took too long: {:?}",
        t1b.elapsed()
    );
    assert!(
        err_h1b.contains("unification complexity limit"),
        "R13-A-H1 right-neg vector must fail closed on MAX_UNIFY_STEPS, got: {err_h1b}"
    );

    // 1c. R13-B-H1: `a16 | :ok` against `| :ok | ((_, _) :: (not Bool, not Bool)) | ...`
    //     meters structural/mixed typed or-pattern `members_cost` + symmetric
    //     `narrowed_cost * ann_len` via `ty_tree_cost_capped`.
    let mut dag16 = dag14.clone();
    dag16.push_str("a15 = id (a14, a14)\na16 = id (a15, a15)\n");
    let typed_pair_alts = vec!["((_, _) :: (not Bool, not Bool))"; 16].join(" | ");
    let src_r13_h1c = format!(
        "{dag16}\
         r16 = if true do Ok a16 else Err :ok end\n\
         match r16 do\n\
             | Ok v | Err v -> match v do\n\
                 | :ok | {typed_pair_alts} -> 0\n\
             end\n\
         end\n"
    );
    let t1c = Instant::now();
    let err_h1c = compile_err(&src_r13_h1c);
    assert!(
        t1c.elapsed().as_secs() < 5,
        "R13-B-H1 structural/mixed typed or-pattern vector took too long: {:?}",
        t1c.elapsed()
    );
    assert!(
        err_h1c.contains("unification complexity limit"),
        "R13-B-H1 structural/mixed vector must fail closed on MAX_UNIFY_STEPS, got: {err_h1c}"
    );

    // 2. R13-A-H2 / R13-B-H2: 15-level DAG `a15` in
    //    `match (0, a15, 1) do | (0, x, _) | (1, _, x) | ... (3,000x) -> 0 | _ -> 1 end`
    //    completes rapidly via silenced `join_or_pattern_binder_ty` / `join_effect_types`
    //    and union-membership fast path.
    let mut dag15 = dag14;
    dag15.push_str("a15 = id (a14, a14)\n");
    let join_alts_3000 = (0..3_000usize)
        .map(|i| {
            if i % 2 == 0 {
                "(0, x, _)"
            } else {
                "(1, _, x)"
            }
        })
        .collect::<Vec<_>>()
        .join(" | ");
    let src_r13_h2 = format!(
        "{dag15}\
         match (0, a15, 1) do\n\
             | {join_alts_3000} -> 0\n\
             | _ -> 1\n\
         end\n"
    );
    let t2 = Instant::now();
    let res_h2 = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(&src_r13_h2, Path::new("r13_h2_join_dag.kk")));
    assert!(
        t2.elapsed().as_secs() < 5,
        "R13-A-H2/R13-B-H2 3000-alt DAG join took too long: {:?}",
        t2.elapsed()
    );
    match res_h2 {
        Ok(bc) => {
            assert_eq!(
                Host::sandbox(5_000_000)
                    .run_bytecode(bc)
                    .expect("evaluate R13-A-H2 DAG join"),
                Data::Integer(0)
            );
        }
        Err(err) => {
            let msg = format!("{err}");
            assert!(
                msg.contains("unification complexity limit") || msg.contains("complexity limit"),
                "R13-A-H2/R13-B-H2 must succeed or fail closed on budget, got: {msg}"
            );
        }
    }

    // 3. R13-A-H3: `f :: (not Big18k) -> Int` with 10,000 flat `| 1 | 1 | ... -> 0 | _ -> 1`
    //    avoids eager `resolve_ty(expected)` in `bind_pattern` `Pattern::Lit`, and a
    //    `not Big9k` positive control compiles and evaluates end-to-end.
    let ones_10k = vec!["1"; 10_000].join(" | ");
    let src_r13_h3a = format!(
        "{big_chain_18k}\
         f3 :: (not Big18k) -> Int\n\
         f3 = v -> match v do\n\
             | {ones_10k} -> 0\n\
             | _ -> 1\n\
         end\n\
         (f3 1, f3 2)\n"
    );
    let t3a = Instant::now();
    let res_h3a = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(&src_r13_h3a, Path::new("r13_h3a_lit_neg.kk")));
    assert!(
        t3a.elapsed().as_secs() < 5,
        "R13-A-H3 10k flat literal vs not Big18k took too long: {:?}",
        t3a.elapsed()
    );
    match res_h3a {
        Ok(bc) => {
            assert_eq!(
                format!(
                    "{}",
                    Host::sandbox(5_000_000)
                        .run_bytecode(bc)
                        .expect("evaluate R13-A-H3")
                ),
                "(0, 1)"
            );
        }
        Err(err) => {
            let msg = format!("{err}");
            assert!(
                msg.contains("complexity limit"),
                "R13-A-H3 must succeed or fail closed on complexity limit, got: {msg}"
            );
        }
    }

    let big_chain_9k = "\
type T0 = (Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int)
type T1 = (T0, T0, T0, T0)
type T2 = (T1, T1, T1, T1)
type T3 = (T2, T2, T2, T2)
type T4 = (T3, T3, T3, T3)
type Big9k = (T4, T4)
";
    let src_r13_h3a_pos = format!(
        "{big_chain_9k}\
         f3p :: (not Big9k) -> Int\n\
         f3p = v -> match v do\n\
             | {ones_10k} -> 0\n\
             | _ -> 1\n\
         end\n\
         (f3p 1, f3p 2)\n"
    );
    let t3ap = Instant::now();
    let bc_h3ap = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_r13_h3a_pos,
            Path::new("r13_h3a_lit_neg_pos.kk"),
        ))
        .expect("R13-A-H3 10k flat literal vs not Big9k must compile cleanly");
    assert!(
        t3ap.elapsed().as_secs() < 5,
        "R13-A-H3 10k flat literal vs not Big9k took too long: {:?}",
        t3ap.elapsed()
    );
    assert_eq!(
        format!(
            "{}",
            Host::sandbox(5_000_000)
                .run_bytecode(bc_h3ap)
                .expect("evaluate R13-A-H3 positive control")
        ),
        "(0, 1)"
    );

    // 4. R13-B-H3: `f :: (Big18k -> Int) & (Int -> Int)` with 10,000 `| _ | 0 | 0 | ... -> 0`
    //    and `| _ | (_ :: Int) | (_ :: Int) | ... -> 0` completes rapidly via silenced
    //    `in_inter` + borrow-only `unify_inner` fast head mismatch, with `Big9k` positive
    //    controls compiling and evaluating end-to-end.
    let zeros_10k = vec!["0"; 10_000].join(" | ");
    let src_r13_h3b = format!(
        "{big_chain_18k}\
         f4 :: Big18k -> Int\n\
f4 :: Int -> Int\n\
         f4 = v -> match v do\n\
             | _ | {zeros_10k} -> 0\n\
         end\n\
         f4 0\n"
    );
    let t3b = Instant::now();
    let res_h3b = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(&src_r13_h3b, Path::new("r13_h3b_inter_lit.kk")));
    assert!(
        t3b.elapsed().as_secs() < 5,
        "R13-B-H3 10k in_inter literal or-pattern took too long: {:?}",
        t3b.elapsed()
    );
    match res_h3b {
        Ok(bc) => {
            assert_eq!(
                Host::sandbox(5_000_000)
                    .run_bytecode(bc)
                    .expect("evaluate R13-B-H3 literal"),
                Data::Integer(0)
            );
        }
        Err(err) => {
            let msg = format!("{err}");
            assert!(
                msg.contains("complexity limit"),
                "R13-B-H3 Big18k literal must succeed or fail closed on complexity limit, got: {msg}"
            );
        }
    }

    let src_r13_h3b_pos = format!(
        "{big_chain_9k}\
         f4p :: Big9k -> Int\n\
f4p :: Int -> Int\n\
         f4p = v -> match v do\n\
             | _ | {zeros_10k} -> 0\n\
         end\n\
         f4p 0\n"
    );
    let t3bp = Instant::now();
    let bc_h3bp = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_r13_h3b_pos,
            Path::new("r13_h3b_inter_lit_pos.kk"),
        ))
        .expect("R13-B-H3 10k in_inter Big9k literal or-pattern must compile cleanly");
    assert!(
        t3bp.elapsed().as_secs() < 5,
        "R13-B-H3 10k in_inter Big9k literal or-pattern took too long: {:?}",
        t3bp.elapsed()
    );
    assert_eq!(
        Host::sandbox(5_000_000)
            .run_bytecode(bc_h3bp)
            .expect("evaluate R13-B-H3 Big9k literal"),
        Data::Integer(0)
    );

    let typed_int_3k = vec!["(_ :: Int)"; 3_000].join(" | ");
    let src_r13_h3b_typed = format!(
        "{big_chain_9k}\
         f4b :: Big9k -> Int\n\
f4b :: Int -> Int\n\
         f4b = v -> match v do\n\
             | _ | {typed_int_3k} -> 0\n\
         end\n\
         f4b 0\n"
    );
    let t3bt = Instant::now();
    let bc_h3bt = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_r13_h3b_typed,
            Path::new("r13_h3b_inter_typed.kk"),
        ))
        .expect("R13-B-H3 3k in_inter whole-binder typed or-pattern must compile cleanly");
    assert!(
        t3bt.elapsed().as_secs() < 5,
        "R13-B-H3 3k in_inter typed or-pattern took too long: {:?}",
        t3bt.elapsed()
    );
    assert_eq!(
        Host::sandbox(5_000_000)
            .run_bytecode(bc_h3bt)
            .expect("evaluate R13-B-H3 typed"),
        Data::Integer(0)
    );

    // 5a. R13-A-H4: `f :: (Big18k -> Int -> Int) & (0 -> Int -> Int)` with 1,000 guarded
    //     `| 0 | 1 if flag == i -> i` short-circuits `pat_dom == Ty::Never` in Case 5.
    let mut src_r13_h4a = format!(
        "{big_chain_18k}\
         f5a :: Big18k -> Int -> Int\n\
f5a :: 0 -> Int -> Int\n\
         f5a = v flag -> match v do\n"
    );
    for i in 0..1_000usize {
        src_r13_h4a.push_str(&format!("    | 0 | 1 if flag == {i} -> {i}\n"));
    }
    src_r13_h4a.push_str("    | _ -> -1\nend\n(f5a 0 42, f5a 0 9999)\n");
    let t4a = Instant::now();
    let res_h4a = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(&src_r13_h4a, Path::new("r13_h4a_never_case5.kk")));
    assert!(
        t4a.elapsed().as_secs() < 5,
        "R13-A-H4 1000 guarded Case 5 Ty::Never arms took too long: {:?}",
        t4a.elapsed()
    );
    match res_h4a {
        Ok(bc) => {
            assert_eq!(
                format!(
                    "{}",
                    Host::sandbox(5_000_000)
                        .run_bytecode(bc)
                        .expect("evaluate R13-A-H4 Case 5 Never")
                ),
                "(42, -1)"
            );
        }
        Err(err) => {
            let msg = format!("{err}");
            assert!(
                msg.contains("unification complexity limit"),
                "R13-A-H4 1000 guarded arms must succeed or fail closed on MAX_UNIFY_STEPS, got: {msg}"
            );
        }
    }

    // 5b. R13-A-H4: `Big18k | Int` with 500 `| 2i | 2i+1 -> i` arms meters
    //     `rem_for_pat.into_owned()` against `MAX_UNIFY_STEPS`.
    let mut src_r13_h4b = format!(
        "{big_chain_18k}\
         f5b :: (Big18k | Int) -> Int\n\
         f5b = v -> match v do\n"
    );
    for i in 0..500usize {
        let a = i * 2;
        let b = a + 1;
        src_r13_h4b.push_str(&format!("    | {a} | {b} -> {i}\n"));
    }
    src_r13_h4b.push_str("    | _ -> -1\nend\nf5b 10\n");
    let t4b = Instant::now();
    let res_h4b = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(&src_r13_h4b, Path::new("r13_h4b_case5_meter.kk")));
    assert!(
        t4b.elapsed().as_secs() < 5,
        "R13-A-H4 500 Big18k | Int Case 5 arms took too long: {:?}",
        t4b.elapsed()
    );
    match res_h4b {
        Ok(bc) => {
            assert_eq!(
                Host::sandbox(5_000_000)
                    .run_bytecode(bc)
                    .expect("evaluate R13-A-H4 Big18k | Int"),
                Data::Integer(5)
            );
        }
        Err(err) => {
            let msg = format!("{err}");
            assert!(
                msg.contains("unification complexity limit"),
                "R13-A-H4 500 Big18k | Int arms must succeed or fail closed on MAX_UNIFY_STEPS, got: {msg}"
            );
        }
    }

    // 6. R13-B-M1: nested union revealed through a polymorphic `Ty::Var` link
    //    supports both direct and deferred `.0` tuple indexing.
    let src_r13_m1 = r#"
wrap :: a -> (Int, String) | a
wrap = x -> x

u :: (Int, Bool) | (Int, Float)
u = (42, true)

direct = (wrap u).0
deferred = (y -> (wrap y).0) u
(direct, deferred)
"#;
    assert_eq!(
        format!("{}", eval_with_kkb_roundtrip(src_r13_m1)),
        "(42, 42)"
    );
}

#[test]
fn r14_h1_h2_m1_borrow_only_neg_inter_lit_disjoint_before_bidir_and_nested_union_arity() {
    let mut b11_chain = String::from("type B0 = Int\n");
    for i in 1..=11usize {
        b11_chain.push_str(&format!("type B{i} = (B{}, B{})\n", i - 1, i - 1));
    }
    let big_chain_9k = "\
type T0 = (Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int)
type T1 = (T0, T0, T0, T0)
type T2 = (T1, T1, T1, T1)
type T3 = (T2, T2, T2, T2)
type T4 = (T3, T3, T3, T3)
type Big9k = (T4, T4)
";

    // 1. R14-B-H1: `B11` with `f :: (not B11) -> Int`, `f :: (not B11 & not String) -> Int`,
    //    and `f :: (Int & not B11 & not String) -> Int` matched by 25,000 flat `1` literals
    //    completes rapidly with zero cloning of `B11` via the borrow-only leaf fast path.
    let ones_25k = vec!["1"; 25_000].join(" | ");
    let src_r14_h1_neg = format!(
        "{b11_chain}\
         f-neg :: (not B11) -> Int\n\
         f-neg = v -> match v do\n\
             | {ones_25k} -> 0\n\
             | _ -> 1\n\
         end\n\
         (f-neg 1, f-neg 2)\n"
    );
    let t1a = Instant::now();
    let bc_h1_neg = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(&src_r14_h1_neg, Path::new("r14_h1_neg_b11.kk")))
        .expect("R14-B-H1 25k flat literal vs not B11 must compile cleanly");
    assert!(
        t1a.elapsed().as_secs() < 5,
        "R14-B-H1 25k flat literal vs not B11 took too long: {:?}",
        t1a.elapsed()
    );
    assert_eq!(
        format!(
            "{}",
            Host::sandbox(5_000_000)
                .run_bytecode(bc_h1_neg)
                .expect("evaluate R14-B-H1 not B11")
        ),
        "(0, 1)"
    );

    let src_r14_h1_inter = format!(
        "{b11_chain}\
         f-inter :: (not B11 & not String) -> Int\n\
         f-inter = v -> match v do\n\
             | {ones_25k} -> 0\n\
             | _ -> 1\n\
         end\n\
         (f-inter 1, f-inter 2)\n"
    );
    let t1b = Instant::now();
    let bc_h1_inter = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_r14_h1_inter,
            Path::new("r14_h1_inter_b11.kk"),
        ))
        .expect("R14-B-H1 25k flat literal vs (not B11 & not String) must compile cleanly");
    assert!(
        t1b.elapsed().as_secs() < 5,
        "R14-B-H1 25k flat literal vs (not B11 & not String) took too long: {:?}",
        t1b.elapsed()
    );
    assert_eq!(
        format!(
            "{}",
            Host::sandbox(5_000_000)
                .run_bytecode(bc_h1_inter)
                .expect("evaluate R14-B-H1 not B11 & not String")
        ),
        "(0, 1)"
    );

    let ones_10k = vec!["1"; 10_000].join(" | ");
    let src_r14_h1_int_inter = format!(
        "f-int-inter :: (Int & not 0 & not 2) -> Int\n\
         f-int-inter = v -> match v do\n\
             | {ones_10k} -> 0\n\
             | _ -> 1\n\
         end\n\
         (f-int-inter 1, f-int-inter 3)\n"
    );
    let t1c = Instant::now();
    let bc_h1_int_inter = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_r14_h1_int_inter,
            Path::new("r14_h1_int_inter_non_collapsed.kk"),
        ))
        .expect("R14-B-H1 / R15-B-L1 10k flat literal vs (Int & not 0 & not 2) must compile cleanly");
    assert!(
        t1c.elapsed().as_secs() < 5,
        "R14-B-H1 / R15-B-L1 10k flat literal vs (Int & not 0 & not 2) took too long: {:?}",
        t1c.elapsed()
    );
    assert_eq!(
        format!(
            "{}",
            Host::sandbox(5_000_000)
                .run_bytecode(bc_h1_int_inter)
                .expect("evaluate R14-B-H1 / R15-B-L1 Int & not 0 & not 2")
        ),
        "(0, 1)"
    );

    let mut b11_val = String::from("b0 = 0\n");
    for i in 1..=11usize {
        b11_val.push_str(&format!("b{i} = (b{}, b{})\n", i - 1, i - 1));
    }
    let src_r14_h1_poly_inter = format!(
        "{b11_chain}\
         {b11_val}\
         f-poly-inter :: a -> (Int & not 0 & not a) -> Int\n\
         f-poly-inter = _ x -> x\n\
         check-poly-inter :: a -> ((Int & not 0 & not a) -> Int) -> Int\n\
         check-poly-inter = _ _ -> 7\n\
         b11-typed :: B11 = b11\n\
         r-direct = (f-poly-inter b11-typed 1, f-poly-inter b11-typed 2)\n\
         r-match = check-poly-inter b11-typed (v -> match v do\n\
             | {ones_10k} -> 0\n\
             | _ -> 1\n\
         end)\n\
         (r-direct, r-match)\n"
    );
    let t1d = Instant::now();
    let bc_h1_poly_inter = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_r14_h1_poly_inter,
            Path::new("r15_b_l1_poly_inter_b11.kk"),
        ))
        .expect("R15-B-L1 polymorphic Int & not 0 & not a instantiated at B11 must compile cleanly");
    assert!(
        t1d.elapsed().as_secs() < 5,
        "R15-B-L1 polymorphic Int & not 0 & not a instantiated at B11 took too long: {:?}",
        t1d.elapsed()
    );
    assert_eq!(
        format!(
            "{}",
            Host::sandbox(5_000_000)
                .run_bytecode(bc_h1_poly_inter)
                .expect("evaluate R15-B-L1 polymorphic Int & not 0 & not a at B11")
        ),
        "((1, 2), 7)"
    );

    // 2a. R14-A-H1 / R14-B-H2: disjoint `Big9k` vs `(_ :: Int)` across 16,000 alternatives
    //     completes rapidly in O(1) per alt via hoisted `concrete_heads_provably_disjoint`,
    //     plus a 4,000-alt positive control that compiles and evaluates end-to-end.
    let typed_int_16k = vec!["(_ :: Int)"; 16_000].join(" | ");
    let src_r14_h2_disjoint = format!(
        "{big_chain_9k}\
         f-disj :: Big9k -> Int\n\
f-disj :: Int -> Int\n\
         f-disj = v -> match v do\n\
             | _ | {typed_int_16k} -> 0\n\
         end\n\
         f-disj 0\n"
    );
    let t2a = Instant::now();
    let res_h2_disj = Host::sandbox(2_000_000).compile_bytecode(Source::new(
        &src_r14_h2_disjoint,
        Path::new("r14_h2_disjoint_16k.kk"),
    ));
    assert!(
        t2a.elapsed().as_secs() < 5,
        "R14-A-H1 16k disjoint Big9k vs (_ :: Int) took too long: {:?}",
        t2a.elapsed()
    );
    match res_h2_disj {
        Ok(bc) => {
            assert_eq!(
                Host::sandbox(5_000_000)
                    .run_bytecode(bc)
                    .expect("evaluate R14-A-H1 16k disjoint"),
                Data::Integer(0)
            );
        }
        Err(err) => {
            let msg = format!("{err}");
            assert!(
                msg.contains("complexity limit"),
                "R14-A-H1 16k disjoint must succeed or fail closed on complexity limit, got: {msg}"
            );
        }
    }

    let typed_int_4k = vec!["(_ :: Int)"; 4_000].join(" | ");
    let src_r14_h2_disjoint_pos = format!(
        "{big_chain_9k}\
         f-disj-pos :: Big9k -> Int\n\
f-disj-pos :: Int -> Int\n\
         f-disj-pos = v -> match v do\n\
             | _ | {typed_int_4k} -> 0\n\
         end\n\
         f-disj-pos 0\n"
    );
    let t2ap = Instant::now();
    let bc_h2_disj_pos = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_r14_h2_disjoint_pos,
            Path::new("r14_h2_disjoint_4k_pos.kk"),
        ))
        .expect("R14-A-H1 4k disjoint Big9k vs (_ :: Int) must compile cleanly");
    assert!(
        t2ap.elapsed().as_secs() < 5,
        "R14-A-H1 4k disjoint Big9k vs (_ :: Int) took too long: {:?}",
        t2ap.elapsed()
    );
    assert_eq!(
        Host::sandbox(5_000_000)
            .run_bytecode(bc_h2_disj_pos)
            .expect("evaluate R14-A-H1 4k disjoint positive control"),
        Data::Integer(0)
    );

    // 2b. R14-B-H2: same-head `List[Big9k]` vs `(_ :: List[String])` (12,000 alts),
    //     `(B11, Int)` vs `(_ :: (Int, String))` (5,000 alts), and
    //     `{ a :: B11 }` vs `(_ :: { b :: Int })` (5,000 alts) fail closed on MAX_UNIFY_STEPS.
    let typed_list_12k = vec!["(_ :: List[String])"; 12_000].join(" | ");
    let src_r14_h2_list = format!(
        "{big_chain_9k}\
         f-list :: List[Big9k] -> Int\n\
f-list :: List[String] -> Int\n\
         f-list = v -> match v do\n\
             | _ | {typed_list_12k} -> 0\n\
         end\n\
         f-list [\"a\"]\n"
    );
    let t2b = Instant::now();
    let err_h2_list = compile_err(&src_r14_h2_list);
    assert!(
        t2b.elapsed().as_secs() < 5,
        "R14-B-H2 same-head List[Big9k] vs List[String] took too long: {:?}",
        t2b.elapsed()
    );
    assert!(
        err_h2_list.contains("unification complexity limit"),
        "R14-B-H2 same-head List[Big9k] must fail closed on MAX_UNIFY_STEPS, got: {err_h2_list}"
    );

    let typed_pair_5k = vec!["(_ :: (Int, String))"; 5_000].join(" | ");
    let src_r14_h2_tup = format!(
        "{b11_chain}\
         f-tup :: (B11, Int) -> Int\n\
f-tup :: (Int, String) -> Int\n\
         f-tup = v -> match v do\n\
             | _ | {typed_pair_5k} -> 0\n\
         end\n\
         f-tup (1, \"ok\")\n"
    );
    let t2c = Instant::now();
    let err_h2_tup = compile_err(&src_r14_h2_tup);
    assert!(
        t2c.elapsed().as_secs() < 5,
        "R14-B-H2 same-head (B11, Int) vs (Int, String) took too long: {:?}",
        t2c.elapsed()
    );
    assert!(
        err_h2_tup.contains("unification complexity limit"),
        "R14-B-H2 same-head (B11, Int) must fail closed on MAX_UNIFY_STEPS, got: {err_h2_tup}"
    );

    let typed_rec_5k = vec!["(_ :: { b :: Int })"; 5_000].join(" | ");
    let src_r14_h2_rec = format!(
        "{b11_chain}\
         record Rb = {{ b :: Int }}\n\
         f-rec :: {{ a :: B11 }} -> Int\n\
f-rec :: {{ b :: Int }} -> Int\n\
         f-rec = v -> match v do\n\
             | _ | {typed_rec_5k} -> 0\n\
         end\n\
         f-rec (Rb {{ b = 1 }})\n"
    );
    let t2d = Instant::now();
    let err_h2_rec = compile_err(&src_r14_h2_rec);
    assert!(
        t2d.elapsed().as_secs() < 5,
        "R14-B-H2 same-head record vs record took too long: {:?}",
        t2d.elapsed()
    );
    assert!(
        err_h2_rec.contains("unification complexity limit"),
        "R14-B-H2 same-head record must fail closed on MAX_UNIFY_STEPS, got: {err_h2_rec}"
    );

    // 3. R14-A-M1: nested linked union via `wrap :: a -> :ok | a` applied to a
    //    400-member union of 2-tuples matched against `(_ :: ((String, Big9k) | (Int, Int))) | _ -> 0`
    //    meters `m_len * ann_cost` via `union_leaf_arity_capped` and fails closed rapidly.
    let pairs_400 = (0..400usize)
        .map(|i| format!("({i}, Int)"))
        .collect::<Vec<_>>()
        .join(" | ");
    let src_r14_m1 = format!(
        "{big_chain_9k}\
         wrap :: a -> :ok | a\n\
         wrap = x -> x\n\
         f-nested :: ({pairs_400}) -> Int\n\
         f-nested = u -> match wrap u do\n\
             | (_ :: ((String, Big9k) | (Int, Int))) | _ -> 0\n\
         end\n\
         f-nested (0, 1)\n"
    );
    let t3 = Instant::now();
    let err_m1 = compile_err(&src_r14_m1);
    assert!(
        t3.elapsed().as_secs() < 5,
        "R14-A-M1 nested linked union took too long: {:?}",
        t3.elapsed()
    );
    assert!(
        err_m1.contains("unification complexity limit"),
        "R14-A-M1 nested linked union must fail closed on MAX_UNIFY_STEPS, got: {err_m1}"
    );
}

#[test]
fn r15_h1_h2_h3_l1_b_l1_l2_record_cost_join_dag_union_subtype_and_singleton_disjoint() {
    let t4_chain = "\
type T0 = (Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int)
type T1 = (T0, T0, T0, T0)
type T2 = (T1, T1, T1, T1)
type T3 = (T2, T2, T2, T2)
type T4 = (T3, T3, T3, T3)
";
    let big_chain_9k = format!("{t4_chain}type Big9k = (T4, T4)\n");
    let big36k_expr = "(T4, T4, T4, T4, T4, T4, T4, T4)";
    let big9k_val = "\
v0 = (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
v1 = (v0, v0, v0, v0)
v2 = (v1, v1, v1, v1)
v3 = (v2, v2, v2, v2)
v4 = (v3, v3, v3, v3)
big9k = (v4, v4)
";

    // 1. R15-A-H1: unbound open record `{ a :: Big9k, .. }` in `Pattern::Or` with repeated
    //    `(_ :: Int)` probes, literal `0` probes, and speculative union probing against
    //    nominal records `List[Rb[i]]` must all complete swiftly (clean LimitExceeded or O(1)
    //    rejection), and non-silent mode must preserve exact record-constraint diagnostics.
    let typed_int_5k = vec!["(_ :: Int)"; 5_000].join(" | ");
    let src_r15_h1_typed = format!(
        "{big_chain_9k}\
         f-open-typed :: {{ a :: Big9k, .. }} -> Int\n\
f-open-typed :: Int -> Int\n\
         f-open-typed = v -> match v do\n\
             | _ | {typed_int_5k} -> 0\n\
         end\n\
         f-open-typed 0\n"
    );
    let t1a = Instant::now();
    let res_h1_typed = Host::sandbox(2_000_000).compile_bytecode(Source::new(
        &src_r15_h1_typed,
        Path::new("r15_h1_open_rec_typed.kk"),
    ));
    assert!(
        t1a.elapsed().as_secs() < 5,
        "R15-A-H1 open record vs 5k (_ :: Int) took too long: {:?}",
        t1a.elapsed()
    );
    match res_h1_typed {
        Ok(bc) => {
            assert_eq!(
                Host::sandbox(5_000_000)
                    .run_bytecode(bc)
                    .expect("evaluate R15-A-H1 open record typed"),
                Data::Integer(0)
            );
        }
        Err(err) => {
            let msg = format!("{err}");
            assert!(
                msg.contains("unification complexity limit"),
                "R15-A-H1 open record typed must succeed or fail closed on MAX_UNIFY_STEPS, got: {msg}"
            );
        }
    }

    let zeros_5k = vec!["0"; 5_000].join(" | ");
    let src_r15_h1_lit = format!(
        "{big_chain_9k}\
         f-open-lit :: {{ a :: Big9k, .. }} -> Int\n\
f-open-lit :: Int -> Int\n\
         f-open-lit = v -> match v do\n\
             | _ | {zeros_5k} -> 0\n\
         end\n\
         f-open-lit 0\n"
    );
    let t1b = Instant::now();
    let bc_h1_lit = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_r15_h1_lit,
            Path::new("r15_h1_open_rec_lit.kk"),
        ))
        .expect("R15-A-H1 open record vs 5k literal 0 must reject concrete non-record in O(1)");
    assert!(
        t1b.elapsed().as_secs() < 5,
        "R15-A-H1 open record vs 5k literal 0 took too long: {:?}",
        t1b.elapsed()
    );
    assert_eq!(
        Host::sandbox(5_000_000)
            .run_bytecode(bc_h1_lit)
            .expect("evaluate R15-A-H1 open record lit"),
        Data::Integer(0)
    );

    let list_rbs_40 = (0..40usize)
        .map(|i| format!("List[Rb[{i}]]"))
        .collect::<Vec<_>>()
        .join(" | ");
    let src_r15_h1_rec_union = format!(
        "{big_chain_9k}\
         record Rb[t] = {{ b :: t }}\n\
         take-rbs :: ({list_rbs_40}) -> Int\n\
         take-rbs = _ -> 0\n\
         f-open-rec-union :: List[{{ a :: Big9k, .. }}] -> Int\n\
         f-open-rec-union = xs -> take-rbs xs\n\
         0\n"
    );
    let t1c = Instant::now();
    let err_h1_rec_union = compile_err(&src_r15_h1_rec_union);
    assert!(
        t1c.elapsed().as_secs() < 5,
        "R15-A-H1 open record list vs 40 List[Rb[i]] union took too long: {:?}",
        t1c.elapsed()
    );
    assert!(
        err_h1_rec_union.contains("unification complexity limit"),
        "R15-A-H1 open record list vs 40 List[Rb[i]] must fail closed on MAX_UNIFY_STEPS, got: {err_h1_rec_union}"
    );

    let err_open_rec_diag = compile_err(
        "f-need-rec :: { a :: Int, .. } -> Int\n\
         f-need-rec = r -> r.a\n\
         f-need-rec 1\n",
    );
    assert!(
        err_open_rec_diag.contains("is not a record")
            && err_open_rec_diag.contains("expected field(s): a"),
        "non-silent open record mismatch must keep rich diagnostic, got: {err_open_rec_diag}"
    );

    // 2. R15-A-H2: boxed `Big36k` tuple paired with differing effectful functions (`E1` vs `E2`)
    //    across repeated `Pattern::Or` alternatives trips `MAX_UNIFY_STEPS` swiftly in both
    //    constructor-bound (`join_or_pattern_binder_ty`) and tuple-bound (`Pattern::Tuple`) forms.
    let ok_err_20 = vec!["Ok x | Err x"; 20].join(" | ");
    let src_r15_h2_ctor = format!(
        "{t4_chain}\
         effect E1\n\
         effect E2\n\
         f-join-ctor :: {big36k_expr} -> Int\n\
         f-join-ctor = big -> do\n\
             e1 :: () -> Int can E1\n\
             e1 = () -> do\n\
                 _ = E1 ()\n\
                 1\n\
             end\n\
             e2 :: () -> Int can E2\n\
             e2 = () -> do\n\
                 _ = E2 ()\n\
                 2\n\
             end\n\
             match (if true do Ok (big, e1) else Err (big, e2) end) do\n\
                 | {ok_err_20} -> 0\n\
             end\n\
         end\n\
         0\n"
    );
    let t2a = Instant::now();
    let err_h2_ctor = compile_err(&src_r15_h2_ctor);
    assert!(
        t2a.elapsed().as_secs() < 5,
        "R15-A-H2 boxed Big36k + E1/E2 Ok/Err join took too long: {:?}",
        t2a.elapsed()
    );
    assert!(
        err_h2_ctor.contains("unification complexity limit"),
        "R15-A-H2 boxed Big36k + E1/E2 Ok/Err join must fail closed on MAX_UNIFY_STEPS, got: {err_h2_ctor}"
    );

    let tup_join_20 = vec!["(0, x, _) | (1, _, x)"; 20].join(" | ");
    let src_r15_h2_tup = format!(
        "{t4_chain}\
         effect E1\n\
         effect E2\n\
         f-join-tup :: {big36k_expr} -> Int\n\
         f-join-tup = big -> do\n\
             e1 :: () -> Int can E1\n\
             e1 = () -> do\n\
                 _ = E1 ()\n\
                 1\n\
             end\n\
             e2 :: () -> Int can E2\n\
             e2 = () -> do\n\
                 _ = E2 ()\n\
                 2\n\
             end\n\
             match (0, (big, e1), (big, e2)) do\n\
                 | {tup_join_20} -> 0\n\
                 | _ -> 1\n\
             end\n\
         end\n\
         0\n"
    );
    let t2b = Instant::now();
    let err_h2_tup = compile_err(&src_r15_h2_tup);
    assert!(
        t2b.elapsed().as_secs() < 5,
        "R15-A-H2 boxed Big36k + E1/E2 tuple join took too long: {:?}",
        t2b.elapsed()
    );
    assert!(
        err_h2_tup.contains("unification complexity limit"),
        "R15-A-H2 boxed Big36k + E1/E2 tuple join must fail closed on MAX_UNIFY_STEPS, got: {err_h2_tup}"
    );

    // 3. R15-A-H3: `List[...]` wrapping a wide union against `List[(String, Big9k) | (Int, Int)]`
    //    AND symmetric right-union `List[Big9k]` against `List[(Int, 0) | ... | (Int, 399)]`
    //    both fail closed swiftly on `MAX_UNIFY_STEPS`.
    let left_pairs_400 = (0..400usize)
        .map(|i| format!("({i}, Int)"))
        .collect::<Vec<_>>()
        .join(" | ");
    let src_r15_h3_left = format!(
        "{big_chain_9k}\
         check-list-left :: List[(String, Big9k) | (Int, Int)] -> Int\n\
         check-list-left = _ -> 0\n\
         f-list-left :: List[{left_pairs_400}] -> Int\n\
         f-list-left = xs -> check-list-left xs\n\
         f-list-left [(0, 1)]\n"
    );
    let t3a = Instant::now();
    let err_h3_left = compile_err(&src_r15_h3_left);
    assert!(
        t3a.elapsed().as_secs() < 5,
        "R15-A-H3 left-union List[wide] vs List[(String, Big9k) | (Int, Int)] took too long: {:?}",
        t3a.elapsed()
    );
    assert!(
        err_h3_left.contains("unification complexity limit"),
        "R15-A-H3 left-union must fail closed on MAX_UNIFY_STEPS, got: {err_h3_left}"
    );

    let right_pairs_400 = (0..400usize)
        .map(|i| format!("(Int, {i})"))
        .collect::<Vec<_>>()
        .join(" | ");
    let src_r15_h3_right = format!(
        "{big_chain_9k}\
         check-list-right :: List[{right_pairs_400}] -> Int\n\
         check-list-right = _ -> 0\n\
         f-list-right :: List[Big9k] -> Int\n\
         f-list-right = xs -> check-list-right xs\n\
         0\n"
    );
    let t3b = Instant::now();
    let err_h3_right = compile_err(&src_r15_h3_right);
    assert!(
        t3b.elapsed().as_secs() < 5,
        "R15-A-H3 symmetric right-union List[Big9k] vs List[(Int, 0) | ...] took too long: {:?}",
        t3b.elapsed()
    );
    assert!(
        err_h3_right.contains("unification complexity limit"),
        "R15-A-H3 symmetric right-union must fail closed on MAX_UNIFY_STEPS, got: {err_h3_right}"
    );

    // 4. R15-A-L1 & R15-B-L2: `Big9k` against a wide singleton union `0 | 1 | ... | 999 | Big9k`
    //    and against a mixed disjoint scalar + singleton union + `Big9k` both reject disjoint
    //    candidates in O(1) via hoisted `concrete_heads_provably_disjoint` under
    //    `with_silent_mismatch` and succeed cleanly under budget.
    let ints_1000 = (0..1_000usize)
        .map(|i| i.to_string())
        .collect::<Vec<_>>()
        .join(" | ");
    let src_r15_l1_singleton_union = format!(
        "{big_chain_9k}\
         {big9k_val}\
         take-wide-sing :: ({ints_1000} | Big9k) -> Int\n\
         take-wide-sing = _ -> 42\n\
         pass-big-sing :: Big9k -> Int\n\
         pass-big-sing = b -> take-wide-sing b\n\
         pass-big-sing big9k\n"
    );
    let t4a = Instant::now();
    let bc_l1_sing = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_r15_l1_singleton_union,
            Path::new("r15_l1_big9k_singleton_union.kk"),
        ))
        .expect("R15-A-L1 Big9k vs 0 | 1 | ... | 999 | Big9k must compile cleanly under budget");
    assert!(
        t4a.elapsed().as_secs() < 5,
        "R15-A-L1 Big9k vs 1000-singleton union took too long: {:?}",
        t4a.elapsed()
    );
    assert_eq!(
        Host::sandbox(5_000_000)
            .run_bytecode(bc_l1_sing)
            .expect("evaluate R15-A-L1 Big9k singleton union"),
        Data::Integer(42)
    );

    let mixed_disjoint_400 = (0..200usize)
        .map(|i| format!("{i} | \"s{i}\" | :k{i}"))
        .collect::<Vec<_>>()
        .join(" | ");
    let src_r15_b_l2_mixed = format!(
        "{big_chain_9k}\
         {big9k_val}\
         take-mixed :: (Float | Rat | Bytes | Regex | () | Bool | List[Int] | Set[Int] | Map[Int, Int] | (Int, Int, Int) | {mixed_disjoint_400} | Big9k) -> Int\n\
         take-mixed = _ -> 77\n\
         pass-mixed :: Big9k -> Int\n\
         pass-mixed = b -> take-mixed b\n\
         pass-mixed big9k\n"
    );
    let t4b = Instant::now();
    let bc_b_l2_mixed = Host::sandbox(2_000_000)
        .compile_bytecode(Source::new(
            &src_r15_b_l2_mixed,
            Path::new("r15_b_l2_hoisted_disjoint_mixed.kk"),
        ))
        .expect("R15-B-L2 Big9k vs wide disjoint scalar and singleton union must compile cleanly");
    assert!(
        t4b.elapsed().as_secs() < 5,
        "R15-B-L2 Big9k vs wide mixed disjoint union took too long: {:?}",
        t4b.elapsed()
    );
    assert_eq!(
        Host::sandbox(5_000_000)
            .run_bytecode(bc_b_l2_mixed)
            .expect("evaluate R15-B-L2 mixed disjoint union"),
        Data::Integer(77)
    );

    // 5. R15-A-L1 / R16-B-L1 fallback metering: failing leaf `0` against a wide union of
    //    polymorphic `Int & not 0 & not i & not a` instantiated at `Big9k` followed by a
    //    succeeding `| (Int & not 999)` arm (sorted after all `not 0` intersections and not
    //    absorbed by `Ty::union` like bare `Int`) must meter the linked `Big9k` inside
    //    `check_leaf_subtype_neg_or_inter_ref` and trip `MAX_UNIFY_STEPS` swiftly instead of
    //    matching `(Int & not 999)` or relying on `resolve_ty_metered_subtype`.
    let neg_inter_arms = (1..=60usize)
        .map(|i| format!("(Int & not 0 & not {i} & not a)"))
        .collect::<Vec<_>>()
        .join(" | ");
    let src_r15_l1_fallback_ok = format!(
        "f-leaf-fb :: a -> ({neg_inter_arms} | (Int & not 999)) -> Int\n\
         f-leaf-fb = _ _ -> 0\n\
         f-leaf-fb 1 0\n"
    );
    assert_eq!(eval(&src_r15_l1_fallback_ok), Data::Integer(0));
    let src_r15_l1_fallback = format!(
        "{big9k_val}\
         f-leaf-fb :: a -> ({neg_inter_arms} | (Int & not 999)) -> Int\n\
         f-leaf-fb = _ _ -> 0\n\
         f-leaf-fb big9k 0\n"
    );
    let t5 = Instant::now();
    let err_l1_fb = compile_err(&src_r15_l1_fallback);
    assert!(
        t5.elapsed().as_secs() < 5,
        "R15-A-L1 linked leaf neg/inter fallback metering took too long: {:?}",
        t5.elapsed()
    );
    assert!(
        err_l1_fb.contains("unification complexity limit"),
        "R15-A-L1 linked leaf neg/inter fallback must fail closed on MAX_UNIFY_STEPS, got: {err_l1_fb}"
    );

    // 6. R15-B-L2 negative controls at `silent_mismatch_depth == 0`:
    //    assert rich mismatch diagnostics when a leaf literal violates `not 1` and `Int & not 1`.
    let err_not_1 = compile_err(
        "f-not-one :: (not 1) -> Int\n\
         f-not-one = _ -> 0\n\
         f-not-one 1\n",
    );
    assert!(
        err_not_1.contains("violates") && err_not_1.contains("not 1"),
        "R15-B-L2 silent_mismatch_depth == 0 leaf vs `not 1` must emit rich diagnostic, got: {err_not_1}"
    );

    let err_int_not_1 = compile_err(
        "f-int-not-one :: (Int & not 1) -> Int\n\
         f-int-not-one = _ -> 0\n\
         f-int-not-one 1\n",
    );
    assert!(
        err_int_not_1.contains("violates") && err_int_not_1.contains("not 1"),
        "R15-B-L2 silent_mismatch_depth == 0 leaf vs `Int & not 1` must emit rich diagnostic, got: {err_int_not_1}"
    );
}

#[test]
fn r16_m1_l1_large_string_neg_metering_and_shared_dag_record_constraint() {
    // 1. R16-A-M1: large (>32 KB) string singletons differing only at the last byte.
    //    (a) A single valid `S0 <: not S1` check must succeed cleanly without falsely tripping
    //        `REP_WALK_BUDGET` (str_cost > 512 does not debit `RepWalkCtx.budget`).
    //    (b) Repeated `S0 <: not S1` checks across a `box_mono_ty`-shared tuple DAG must
    //        charge `str_steps` into `MAX_UNIFY_STEPS` and fail closed swiftly under 2 seconds.
    let prefix = "a".repeat(40_000);
    let s0 = format!("{prefix}x");
    let s1 = format!("{prefix}y");

    let src_single_ok = format!(
        "type S0 = \"{s0}\"\n\
         type S1 = \"{s1}\"\n\
         v-s0 :: S0\n\
         v-s0 = \"{s0}\"\n\
         f-single :: (not S1) -> Int\n\
         f-single = _ -> 11\n\
         f-single v-s0\n"
    );
    let t_single = Instant::now();
    let res_single = Host::sandbox(2_000_000).compile_bytecode(Source::new(
        &src_single_ok,
        Path::new("r16_m1_single_large_str.kk"),
    ));
    let Ok(bc_single) = res_single else {
        let err_msg = match res_single {
            Ok(_) => String::new(),
            Err(err) => format!("{err}"),
        };
        panic!("R16-A-M1 single valid >32 KB string S0 <: not S1 must compile cleanly, got: {err_msg}");
    };
    assert!(
        t_single.elapsed().as_secs() < 2,
        "R16-A-M1 single valid >32 KB string check took too long: {:?}",
        t_single.elapsed()
    );
    let run_single = Host::sandbox(5_000_000).run_bytecode(bc_single);
    let Ok(val_single) = run_single else {
        let err_msg = match run_single {
            Ok(_) => String::new(),
            Err(err) => format!("{err}"),
        };
        panic!("R16-A-M1 single valid >32 KB string check failed at runtime: {err_msg}");
    };
    assert_eq!(val_single, Data::Integer(11));

    let src_single_eq_err = format!(
        "type S1 = \"{s1}\"\n\
         v-s1 :: S1\n\
         v-s1 = \"{s1}\"\n\
         f-single :: (not S1) -> Int\n\
         f-single = _ -> 11\n\
         f-single v-s1\n"
    );
    let err_eq = compile_err(&src_single_eq_err);
    assert!(
        err_eq.contains("violates"),
        "R16-A-M1 equal >32 KB string S1 <: not S1 must still be rejected, got: {err_eq}"
    );

    let mut dag_a = String::from("a0 = id (mk-s0 (), mk-s0 ())\n");
    let mut dag_b = String::from("b0 = id (mk-not-s1 (), mk-not-s1 ())\n");
    for level in 1..=12usize {
        let prev = level - 1;
        dag_a.push_str(&format!("a{level} = id (a{prev}, a{prev})\n"));
        dag_b.push_str(&format!("b{level} = id (b{prev}, b{prev})\n"));
    }
    let src_dag_short_ctrl = format!(
        "id = x -> x\n\
         mk-s0 :: () -> \"x\"\n\
         mk-s0 = () -> \"x\"\n\
         mk-not-s1 :: () -> (not \"y\")\n\
         mk-not-s1 = () -> 0\n\
         {dag_a}\
         {dag_b}\
         expect-like :: a -> a -> Int\n\
         expect-like = _ _ -> 0\n\
         expect-like b12 a12\n"
    );
    assert_eq!(eval(&src_dag_short_ctrl), Data::Integer(0));

    let src_dag_str_neg = format!(
        "id = x -> x\n\
         mk-s0 :: () -> \"{s0}\"\n\
         mk-s0 = () -> \"{s0}\"\n\
         mk-not-s1 :: () -> (not \"{s1}\")\n\
         mk-not-s1 = () -> 0\n\
         {dag_a}\
         {dag_b}\
         expect-like :: a -> a -> Int\n\
         expect-like = _ _ -> 0\n\
         expect-like b12 a12\n"
    );
    let t_dag = Instant::now();
    let err_dag = compile_err(&src_dag_str_neg);
    assert!(
        t_dag.elapsed().as_secs() < 2,
        "R16-A-M1 repeated large string neg check across shared DAG took too long: {:?}",
        t_dag.elapsed()
    );
    assert!(
        err_dag.contains("unification complexity limit"),
        "R16-A-M1 repeated large string neg check must fail closed on MAX_UNIFY_STEPS, got: {err_dag}"
    );

    // 2. R16-A-L1: valid 18-level `box_mono_ty`-shared monomorphic tuple DAG stored in a record
    //    field and checked against open record constraints in bidirectional and trailed contexts
    //    must compile and evaluate cleanly without falsely tripping `record constraint too large`.
    let mut dag18 = String::from("id = x -> x\nd0 = id (0, 0)\n");
    for level in 1..=18usize {
        let prev = level - 1;
        dag18.push_str(&format!("d{level} = id (d{prev}, d{prev})\n"));
    }
    let src_r16_l1 = format!(
        "{dag18}\
         u-val :: Int | String\n\
         u-val = 1\n\
         m-bidir = module do\n\
             @pub {{ a, b }}\n\
             a = id d18\n\
             b = u-val\n\
         end\n\
         m-plain = module do\n\
             @pub {{ a, b }}\n\
             a = id d18\n\
             b = 10\n\
         end\n\
         use-rec-bidir = id (r -> do\n\
             _ = if true do r.a else d18 end\n\
             _ = r.b\n\
             1\n\
         end)\n\
         use-rec-plain = id (r -> do\n\
             _ = if true do r.a else d18 end\n\
             r.b\n\
         end)\n\
         call-union :: (a -> Int) -> (String | a) -> Int\n\
         call-union = _ _ -> 2\n\
         f-merge-1 = id (r -> do\n\
             _ = if true do r.a else d18 end\n\
             r.b\n\
         end)\n\
         f-merge-2 = id (r -> do\n\
             _ = if true do r.a else d18 end\n\
             r.c\n\
         end)\n\
         merge-union :: a -> (String | a) -> Int\n\
         merge-union = _ _ -> 3\n\
         r1 = use-rec-bidir m-bidir\n\
         r2 = call-union use-rec-plain m-plain\n\
         r3 = merge-union f-merge-1 f-merge-2\n\
         r1 + r2 + r3\n"
    );
    let t_l1 = Instant::now();
    let res_l1 = Host::sandbox(2_000_000).compile_bytecode(Source::new(
        &src_r16_l1,
        Path::new("r16_l1_shared_dag_record_constraint.kk"),
    ));
    let Ok(bc_l1) = res_l1 else {
        let err_msg = match res_l1 {
            Ok(_) => String::new(),
            Err(err) => format!("{err}"),
        };
        panic!("R16-A-L1 18-level shared DAG in record constraint must compile cleanly, got: {err_msg}");
    };
    assert!(
        t_l1.elapsed().as_secs() < 5,
        "R16-A-L1 18-level shared DAG record constraint took too long: {:?}",
        t_l1.elapsed()
    );
    let run_l1 = Host::sandbox(5_000_000).run_bytecode(bc_l1);
    let Ok(val_l1) = run_l1 else {
        let err_msg = match run_l1 {
            Ok(_) => String::new(),
            Err(err) => format!("{err}"),
        };
        panic!("R16-A-L1 18-level shared DAG record constraint failed at runtime: {err_msg}");
    };
    assert_eq!(val_l1, Data::Integer(6));
}

#[test]
fn r17_h1_m1_l1_rc_single_dag_bidir_str_eq_nested_neg_and_narrow_metering() {
    let t4_chain = "\
type T0 = (Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int)
type T1 = (T0, T0, T0, T0)
type T2 = (T1, T1, T1, T1)
type T3 = (T2, T2, T2, T2)
type T4 = (T3, T3, T3, T3)
";
    let big36k_expr = "(T4, T4, T4, T4, T4, T4, T4, T4)";
    let big31k_expr = "(T4, T4, T4, T4, T4, T4, T4)";
    let big36k_val = "\
id = x -> x
v0 = id (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
v1 = id (v0, v0, v0, v0)
v2 = id (v1, v1, v1, v1)
v3 = id (v2, v2, v2, v2)
v4 = id (v3, v3, v3, v3)
big36k = id (v4, v4, v4, v4, v4, v4, v4, v4)
";
    let big31k_val = "\
id = x -> x
v0 = id (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
v1 = id (v0, v0, v0, v0)
v2 = id (v1, v1, v1, v1)
v3 = id (v2, v2, v2, v2)
v4 = id (v3, v3, v3, v3)
big31k = id (v4, v4, v4, v4, v4, v4, v4)
";

    // 1. R17-A-H1: RecordConstraint with hundreds/thousands of fields sharing one linked
    //    large tuple variable checked via `check_subtype_record_constraint_var` runs a single
    //    DAG-memoized `ty_needs_bidirectional(&Ty::Var(v))` walk instead of 2 * F
    //    independent walks and preserves exact typing for both plain and union fields.
    let field_count = 500usize;
    let same_lines = (1..field_count)
        .map(|i| format!("        _ = same r.f{i} s"))
        .collect::<Vec<_>>()
        .join("\n");
    let rec_decl_fields = (0..field_count)
        .map(|i| format!("f{i} :: t"))
        .collect::<Vec<_>>()
        .join(", ");
    let rec_init_fields = (0..field_count)
        .map(|i| format!("f{i} = b"))
        .collect::<Vec<_>>()
        .join(", ");

    let src_r17_h1_plain = format!(
        "{t4_chain}\
         {big31k_val}\
         record BigRec[t] = {{ {rec_decl_fields} }}\n\
         same = x y -> if true do x else y end\n\
         call-union :: (a -> Int) -> (String | a) -> Int\n\
         call-union = _ _ -> 11\n\
         (b -> call-union (r -> do\n\
                 s = r.f0\n\
         {same_lines}\n\
                 _ = same s b\n\
                 1\n\
             end) (BigRec {{ {rec_init_fields} }})) (id (big31k :: {big31k_expr}))\n"
    );
    let t_h1_plain = Instant::now();
    let res_h1_plain = Host::sandbox(2_000_000).compile_bytecode(Source::new(
        &src_r17_h1_plain,
        Path::new("r17_h1_rc_500_plain.kk"),
    ));
    let Ok(bc_h1_plain) = res_h1_plain else {
        let err_msg = match res_h1_plain {
            Ok(_) => String::new(),
            Err(err) => format!("{err}"),
        };
        panic!("R17-A-H1 500-field shared Big31k record constraint plain check must compile cleanly, got: {err_msg}");
    };
    assert!(
        t_h1_plain.elapsed().as_secs() < 5,
        "R17-A-H1 500-field shared Big31k plain record constraint took too long: {:?}",
        t_h1_plain.elapsed()
    );
    let run_h1_plain = Host::sandbox(5_000_000).run_bytecode(bc_h1_plain);
    let Ok(val_h1_plain) = run_h1_plain else {
        let err_msg = match run_h1_plain {
            Ok(_) => String::new(),
            Err(err) => format!("{err}"),
        };
        panic!("R17-A-H1 500-field plain check failed at runtime: {err_msg}");
    };
    assert_eq!(val_h1_plain, Data::Integer(11));

    let src_r17_h1_bidir = format!(
        "{t4_chain}\
         {big31k_val}\
         record BigRecU[t, u] = {{ {rec_decl_fields}, u :: u }}\n\
         same = x y -> if true do x else y end\n\
         take-union :: Int | String -> Int\n\
         take-union = _ -> 22\n\
         (b -> (r -> do\n\
                 s = r.f0\n\
         {same_lines}\n\
                 _ = same s b\n\
                 take-union r.u\n\
             end) (BigRecU {{ {rec_init_fields}, u = 1 }})) (id (big31k :: {big31k_expr}))\n"
    );
    let t_h1_bidir = Instant::now();
    let res_h1_bidir = Host::sandbox(2_000_000).compile_bytecode(Source::new(
        &src_r17_h1_bidir,
        Path::new("r17_h1_rc_500_bidir.kk"),
    ));
    let Ok(bc_h1_bidir) = res_h1_bidir else {
        let err_msg = match res_h1_bidir {
            Ok(_) => String::new(),
            Err(err) => format!("{err}"),
        };
        panic!("R17-A-H1 500-field shared Big31k bidirectional record constraint must compile cleanly, got: {err_msg}");
    };
    assert!(
        t_h1_bidir.elapsed().as_secs() < 5,
        "R17-A-H1 500-field shared Big31k bidirectional check took too long: {:?}",
        t_h1_bidir.elapsed()
    );
    let run_h1_bidir = Host::sandbox(5_000_000).run_bytecode(bc_h1_bidir);
    let Ok(val_h1_bidir) = run_h1_bidir else {
        let err_msg = match run_h1_bidir {
            Ok(_) => String::new(),
            Err(err) => format!("{err}"),
        };
        panic!("R17-A-H1 500-field bidirectional check failed at runtime: {err_msg}");
    };
    assert_eq!(val_h1_bidir, Data::Integer(22));

    let src_r17_h1_bidir_err = format!(
        "{t4_chain}\
         {big31k_val}\
         record BigRecU[t, u] = {{ {rec_decl_fields}, u :: u }}\n\
         same = x y -> if true do x else y end\n\
         take-union :: Int | String -> Int\n\
         take-union = _ -> 22\n\
         (b -> (r -> do\n\
                 s = r.f0\n\
         {same_lines}\n\
                 _ = same s b\n\
                 take-union r.u\n\
             end) (BigRecU {{ {rec_init_fields}, u = true }})) (id (big31k :: {big31k_expr}))\n"
    );
    let err_h1_bidir = compile_err(&src_r17_h1_bidir_err);
    assert!(
        err_h1_bidir.contains("not a member of union") || err_h1_bidir.contains("Type mismatch"),
        "R17-A-H1 bidirectional record constraint must still reject Bool for Int | String field, got: {err_h1_bidir}"
    );

    let same_lines_1k = (1..1_000usize)
        .map(|i| format!("        _ = same r.f{i} s"))
        .collect::<Vec<_>>()
        .join("\n");
    let src_r17_h1_1k_big36k = format!(
        "{t4_chain}\
         {big36k_val}\
         same = x y -> if true do x else y end\n\
         call-union :: (a -> Int) -> (String | a) -> Int\n\
         call-union = _ _ -> 11\n\
         (b -> call-union (r -> do\n\
                 s = r.f0\n\
         {same_lines_1k}\n\
                 _ = same s b\n\
                 1\n\
             end) (module do\n\
                 @pub {{ x }}\n\
                 x = 1\n\
             end)) (id (big36k :: {big36k_expr}))\n"
    );
    let t_h1_1k = Instant::now();
    let err_h1_1k = compile_err(&src_r17_h1_1k_big36k);
    assert!(
        t_h1_1k.elapsed().as_secs() < 5,
        "R17-A-H1 1000-field shared Big36k record constraint check took too long: {:?}",
        t_h1_1k.elapsed()
    );
    assert!(
        err_h1_1k.contains("missing required field") || err_h1_1k.contains("not a member of union"),
        "R17-A-H1 1000-field Big36k check against mismatched record must fail cleanly on field mismatch, got: {err_h1_1k}"
    );

    // 2. R17-A-M1 / R17-B-L1:
    //    (a) Nested negation `S0 <: not (String & not S0_copy)` with 40 KB strings
    //        succeeds cleanly on a single check and fails closed swiftly on
    //        `MAX_UNIFY_STEPS` across a 12-level shared tuple DAG.
    //    (b) Pointer-identical shared `Arc<str>` `(s, Int) <: not (s, String)` across
    //        a 12-level shared tuple DAG succeeds instantaneously via `core::ptr::eq`
    //        short-circuit in `ctx.str_eq`, while distinct allocations of identical
    //        40 KB content trip `MAX_UNIFY_STEPS`.
    let prefix = "a".repeat(40_000);
    let s0 = format!("{prefix}x");
    let s1 = format!("{prefix}y");

    let src_nested_single_ok = format!(
        "v-s0 :: \"{s0}\"\n\
         v-s0 = \"{s0}\"\n\
         f-nested :: (not (String & not \"{s0}\")) -> Int\n\
         f-nested = _ -> 13\n\
         f-nested v-s0\n"
    );
    let t_nested_single = Instant::now();
    let res_nested_single = Host::sandbox(2_000_000).compile_bytecode(Source::new(
        &src_nested_single_ok,
        Path::new("r17_m1_nested_neg_single.kk"),
    ));
    let Ok(bc_nested_single) = res_nested_single else {
        let err_msg = match res_nested_single {
            Ok(_) => String::new(),
            Err(err) => format!("{err}"),
        };
        panic!("R17-A-M1 single valid nested negation check must compile cleanly, got: {err_msg}");
    };
    assert!(
        t_nested_single.elapsed().as_secs() < 2,
        "R17-A-M1 single nested negation took too long: {:?}",
        t_nested_single.elapsed()
    );
    let run_nested_single = Host::sandbox(5_000_000).run_bytecode(bc_nested_single);
    let Ok(val_nested_single) = run_nested_single else {
        let err_msg = match run_nested_single {
            Ok(_) => String::new(),
            Err(err) => format!("{err}"),
        };
        panic!("R17-A-M1 single nested negation failed at runtime: {err_msg}");
    };
    assert_eq!(val_nested_single, Data::Integer(13));

    let src_nested_single_err = format!(
        "v-s1 :: \"{s1}\"\n\
         v-s1 = \"{s1}\"\n\
         f-nested :: (not (String & not \"{s0}\")) -> Int\n\
         f-nested = _ -> 13\n\
         f-nested v-s1\n"
    );
    let err_nested_single = compile_err(&src_nested_single_err);
    assert!(
        err_nested_single.contains("violates"),
        "R17-A-M1 distinct string violating nested negation must be rejected, got: {err_nested_single}"
    );

    let mut dag_ab = String::from("a0 = id (mk-a (), mk-a ())\nb0 = id (mk-b (), mk-b ())\n");
    for level in 1..=12usize {
        let prev = level - 1;
        dag_ab.push_str(&format!(
            "a{level} = id (a{prev}, a{prev})\nb{level} = id (b{prev}, b{prev})\n"
        ));
    }

    let src_nested_ctrl = format!(
        "id = x -> x\n\
         mk-a :: () -> \"x\"\n\
         mk-a = () -> \"x\"\n\
         mk-b :: () -> (not (String & not \"x\"))\n\
         mk-b = () -> 0\n\
         {dag_ab}\
         expect-like :: a -> a -> Int\n\
         expect-like = _ _ -> 0\n\
         expect-like b12 a12\n"
    );
    assert_eq!(eval(&src_nested_ctrl), Data::Integer(0));

    let src_nested_dag_40k = format!(
        "id = x -> x\n\
         mk-a :: () -> \"{s0}\"\n\
         mk-a = () -> \"{s0}\"\n\
         mk-b :: () -> (not (String & not \"{s0}\"))\n\
         mk-b = () -> 0\n\
         {dag_ab}\
         expect-like :: a -> a -> Int\n\
         expect-like = _ _ -> 0\n\
         expect-like b12 a12\n"
    );
    let t_nested_dag = Instant::now();
    let err_nested_dag = compile_err(&src_nested_dag_40k);
    assert!(
        t_nested_dag.elapsed().as_secs() < 2,
        "R17-A-M1 nested negation across 12-level 40 KB DAG took too long: {:?}",
        t_nested_dag.elapsed()
    );
    assert!(
        err_nested_dag.contains("unification complexity limit"),
        "R17-A-M1 nested negation across 12-level 40 KB DAG must fail closed on MAX_UNIFY_STEPS, got: {err_nested_dag}"
    );

    let mut dag_shared = String::from("a0 = id (mk-a s0, mk-a s0)\nb0 = id (mk-b s0, mk-b s0)\n");
    let mut dag_distinct =
        String::from("a0 = id (mk-a s0, mk-a s0)\nb0 = id (mk-b s0-copy, mk-b s0-copy)\n");
    for level in 1..=12usize {
        let prev = level - 1;
        let step = format!("a{level} = id (a{prev}, a{prev})\nb{level} = id (b{prev}, b{prev})\n");
        dag_shared.push_str(&step);
        dag_distinct.push_str(&step);
    }

    let src_ptr_eq_shared = format!(
        "id = x -> x\n\
         s0 :: \"{s0}\"\n\
         s0 = \"{s0}\"\n\
         mk-a :: a -> (a, Int)\n\
         mk-a = x -> (x, 0)\n\
         mk-b :: a -> (not (a, String))\n\
         mk-b = x -> (x, 0)\n\
         {dag_shared}\
         expect-like :: a -> a -> Int\n\
         expect-like = _ _ -> 17\n\
         expect-like b12 a12\n"
    );
    let t_ptr_eq = Instant::now();
    let res_ptr_eq = Host::sandbox(2_000_000).compile_bytecode(Source::new(
        &src_ptr_eq_shared,
        Path::new("r17_m1_ptr_eq_shared_arc.kk"),
    ));
    let Ok(bc_ptr_eq) = res_ptr_eq else {
        let err_msg = match res_ptr_eq {
            Ok(_) => String::new(),
            Err(err) => format!("{err}"),
        };
        panic!("R17-A-M1 pointer-identical shared Arc<str> tuple neg DAG must compile cleanly, got: {err_msg}");
    };
    assert!(
        t_ptr_eq.elapsed().as_secs() < 2,
        "R17-A-M1 pointer-identical shared Arc<str> tuple neg DAG took too long: {:?}",
        t_ptr_eq.elapsed()
    );
    let run_ptr_eq = Host::sandbox(5_000_000).run_bytecode(bc_ptr_eq);
    let Ok(val_ptr_eq) = run_ptr_eq else {
        let err_msg = match run_ptr_eq {
            Ok(_) => String::new(),
            Err(err) => format!("{err}"),
        };
        panic!("R17-A-M1 pointer-identical shared Arc<str> DAG failed at runtime: {err_msg}");
    };
    assert_eq!(val_ptr_eq, Data::Integer(17));

    let src_distinct_arc = format!(
        "id = x -> x\n\
         s0 :: \"{s0}\"\n\
         s0 = \"{s0}\"\n\
         s0-copy :: \"{s0}\"\n\
         s0-copy = \"{s0}\"\n\
         mk-a :: a -> (a, Int)\n\
         mk-a = x -> (x, 0)\n\
         mk-b :: a -> (not (a, String))\n\
         mk-b = x -> (x, 0)\n\
         {dag_distinct}\
         expect-like :: a -> a -> Int\n\
         expect-like = _ _ -> 17\n\
         expect-like b12 a12\n"
    );
    let t_distinct = Instant::now();
    let err_distinct = compile_err(&src_distinct_arc);
    assert!(
        t_distinct.elapsed().as_secs() < 2,
        "R17-A-M1 distinct 40 KB Arc<str> tuple neg DAG took too long: {:?}",
        t_distinct.elapsed()
    );
    assert!(
        err_distinct.contains("unification complexity limit"),
        "R17-A-M1 distinct 40 KB Arc<str> tuple neg DAG must fail closed on MAX_UNIFY_STEPS, got: {err_distinct}"
    );

    // 3. R17-A-L1: Pattern::Or tuple and bare-literal alternatives against unions
    //    instantiated at a 40 KB string singleton meter `str_steps` through
    //    `pat_can_match_ty_conservative_metered` and `ty_exact_lit_outcome_metered`
    //    and trip `MAX_UNIFY_STEPS` swiftly.
    let tup_union_60 = (0..60usize)
        .map(|i| format!("({i}, a)"))
        .collect::<Vec<_>>()
        .join(" | ");
    let tup_alts_short = ["(_, \"y\")"; 7].join(" | ");
    let src_l1_tup_ctrl = format!(
        "v-s0 :: \"x\"\n\
         v-s0 = \"x\"\n\
         v-s1 :: \"y\"\n\
         v-s1 = \"y\"\n\
         mk-u :: a -> b -> ({tup_union_60} | (60, b))\n\
         mk-u = x _ -> (0, x)\n\
         u = mk-u v-s0 v-s1\n\
         match u do\n\
             | {tup_alts_short} | (_, \"x\") -> 1\n\
         end\n"
    );
    assert_eq!(eval(&src_l1_tup_ctrl), Data::Integer(1));

    let tup_alt_40k = format!("(_, \"{s1}\")");
    let tup_alts_40k = [tup_alt_40k.as_str(); 7].join(" | ");
    let src_l1_tup_40k = format!(
        "v-s0 :: \"{s0}\"\n\
         v-s0 = \"{s0}\"\n\
         v-s1 :: \"{s1}\"\n\
         v-s1 = \"{s1}\"\n\
         mk-u :: a -> b -> ({tup_union_60} | (60, b))\n\
         mk-u = x _ -> (0, x)\n\
         u = mk-u v-s0 v-s1\n\
         match u do\n\
             | {tup_alts_40k} | (_, \"{s0}\") -> 1\n\
         end\n"
    );
    let t_l1_tup = Instant::now();
    let err_l1_tup = compile_err(&src_l1_tup_40k);
    assert!(
        t_l1_tup.elapsed().as_secs() < 2,
        "R17-A-L1 tuple Pattern::Or narrow metering took too long: {:?}",
        t_l1_tup.elapsed()
    );
    assert!(
        err_l1_tup.contains("unification complexity limit"),
        "R17-A-L1 tuple Pattern::Or narrow metering must fail closed on MAX_UNIFY_STEPS, got: {err_l1_tup}"
    );

    let lit_union_60 = (0..60usize)
        .map(|i| format!("(a & not {i})"))
        .collect::<Vec<_>>()
        .join(" | ");
    let lit_alts_short = ["\"y\""; 7].join(" | ");
    let src_l1_lit_ctrl = format!(
        "v-s0 :: \"x\"\n\
         v-s0 = \"x\"\n\
         v-s1 :: \"y\"\n\
         v-s1 = \"y\"\n\
         mk-lit-u :: a -> b -> ({lit_union_60} | b)\n\
         mk-lit-u = _ y -> y\n\
         u = mk-lit-u v-s0 v-s1\n\
         match u do\n\
             | {lit_alts_short} -> 2\n\
             | _ -> 3\n\
         end\n"
    );
    assert_eq!(eval(&src_l1_lit_ctrl), Data::Integer(2));

    let lit_alt_40k = format!("\"{s1}\"");
    let lit_alts_40k = [lit_alt_40k.as_str(); 7].join(" | ");
    let src_l1_lit_40k = format!(
        "v-s0 :: \"{s0}\"\n\
         v-s0 = \"{s0}\"\n\
         v-s1 :: \"{s1}\"\n\
         v-s1 = \"{s1}\"\n\
         mk-lit-u :: a -> b -> ({lit_union_60} | b)\n\
         mk-lit-u = _ y -> y\n\
         u = mk-lit-u v-s0 v-s1\n\
         match u do\n\
             | {lit_alts_40k} -> 2\n\
             | _ -> 3\n\
         end\n"
    );
    let t_l1_lit = Instant::now();
    let err_l1_lit = compile_err(&src_l1_lit_40k);
    assert!(
        t_l1_lit.elapsed().as_secs() < 2,
        "R17-A-L1 literal Pattern::Or narrow metering took too long: {:?}",
        t_l1_lit.elapsed()
    );
    assert!(
        err_l1_lit.contains("unification complexity limit"),
        "R17-A-L1 literal Pattern::Or narrow metering must fail closed on MAX_UNIFY_STEPS, got: {err_l1_lit}"
    );
}
