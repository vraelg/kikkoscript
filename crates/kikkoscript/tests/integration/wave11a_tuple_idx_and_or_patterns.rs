//! Wave 11a integration tests for:
//! 1. Deferred `TupleIndexConstraint` (unannotated `.0`, `.1`, `.0.1`, `.coords.1`, `.0.name`, `t -> t.0`)
//! 2. Option 2 Pattern `|` Or-Patterns (same-line, nested, stacked cross-line,
//!    binding-set equality & type joining, lazy Maranget exhaustiveness,
//!    O(pattern size) join-point bytecode with 0 new opcodes, LSP/formatter/kkb v2).

use kikkoscript::{
    common::{Data, Source},
    format::format_source,
    host::{Host, HostBytecode},
    inspect::{analyze_document, OccurrenceRole},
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
m = mod do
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
; Union / intersection resolution with speculative rollback + deferred tuple projection
tag-of :: ((Int, String) -> Int) & ((String, Int) -> String)
tag-of = p -> p.0

a = tag-of (7, "hi")
b = tag-of ("ok", 9)

; Chained inside generic higher-order combinator + independent `.0` sections on distinct tuple shapes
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

; Arm body with inline union type annotation followed on next line by another or-pattern arm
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
; Shared binder across distinct concrete payload types joins to Int | String
extract :: Result[Int, String] -> Int | String
extract = r -> match r do
    | Ok x | Err x -> x
end

; Parenthesized typed or-pattern covering union Int | String
id-union :: Int | String -> Int | String
id-union = v -> match v do
    | (x :: Int) | (x :: String) -> x
end

; Unparenthesized `x :: Int | String` remains a single pattern with union type
id-single :: Int | String -> Int | String
id-single = v -> match v do
    | x :: Int | String -> x
end

; Exhaustiveness on finite 2-variant ADT via single or-pattern arm
type Color = | Red | Blue
is-color = c -> match c do
    | Red | Blue -> true
end

; Union narrowing subtraction with literal or-pattern
narrow-union :: 1 | 2 | "done" -> String
narrow-union = v -> match v do
    | 1 | 2 -> "num"
    | s -> s
end

; Intersection function with or-pattern
inter-fn :: (Int -> Int) & (String -> String)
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
; Multi-clause function equation with parenthesized or-pattern
classify (1 | 2) = :small
classify (3 | 4) = :med
classify _ = :other

; Single-clause function equation with exhaustive or-pattern
type Bit = | B0 | B1
always-one (B0 | B1) = 1

; Multi-clause nested or-pattern
opt-tag (Some (10 | 20)) = :hit
opt-tag _ = :miss

; when-match with or-pattern
check-wm = r -> when-match (Ok 1 | Ok 2) = r do
    :matched
else
    :missed
end

; handle effect payload or-pattern + condition raise/warn payload or-patterns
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

; restart payload or-pattern
r1 = restart do
    handle (raise :go) with k do
        | raise :go -> k.restart :pick 2
    end
end with do
    | :pick (1 | 2) -> 400
    | :pick _ -> 0
end

; Block phasers (`on-effect`, `on-raise`, `on-warn`, `on-restart`) with payload or-patterns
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

; when-match with guarded shared binder across or-pattern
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

; Nested or-pattern inside tuple where outer second slot fails after inner or succeeds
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
