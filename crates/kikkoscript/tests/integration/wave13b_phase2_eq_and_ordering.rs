use kikkoscript::{
    common::{
        lambda::Lambda,
        opcode::Opcode,
        Data, Source,
    },
    compile_with_prelude_checked, typecheck_with_prelude, Host, HostBytecode, Module, ModuleCache,
    SecretBytes, Session,
};

fn eval_ok(src: &str) -> Data {
    Host::new()
        .eval_str(src)
        .unwrap_or_else(|e| panic!("expected script to succeed:\n{}\ngot error: {}", src, e))
}

fn check_err_msg(src: &str) -> String {
    typecheck_with_prelude(Source::source(src))
        .expect_err(&format!("expected static type error for:\n{}", src))
        .to_string()
}

/// Counts occurrences of an opcode across a `Lambda` and all nested `Lambda`
/// constants reachable from it (excluding prelude modules if we inspect a
/// specific nested user function).
fn collect_nested_lambdas<'a>(lam: &'a Lambda, out: &mut Vec<&'a Lambda>) {
    out.push(lam);
    for c in &lam.constants {
        if let Data::Lambda(child) = c {
            collect_nested_lambdas(child, out);
        }
    }
}

#[test]
fn ordering_adt_ord_trait_and_std_ord_end_to_end() {
    let script = r#"
use std.ord.{
    compare-num, compare-int, compare-float, compare-rat, compare-bool,
    compare-str, compare-str-nfc, compare-keyword, compare-by, reverse,
    then-compare, sort-with, sort-by, make-ops, int-ops, str-ops, nfc-ops,
    keyword-ops,
}

;; 1. Ordering ADT constructors, exhaustive match, Eq, Ord, To-String.
ord-tag = o -> match o do
    | LT -> -1
    | EQ -> 0
    | GT -> 1
end

ord-basics =
    (ord-tag LT, ord-tag EQ, ord-tag GT) == (-1, 0, 1)
    and LT == LT and EQ == EQ and GT == GT
    and LT != EQ and EQ != GT and LT != GT
    and compare LT EQ == LT
    and compare EQ GT == LT
    and compare GT LT == GT
    and compare EQ EQ == EQ
    and to-string LT == "LT"
    and to-string EQ == "EQ"
    and to-string GT == "GT"
    and list-sort [GT, LT, EQ, LT, GT] == [LT, LT, EQ, GT, GT]

;; 2. Built-in Ord impls: (), Bool, Int, Float (NaN/-0.0), Rat, String, Keyword,
;;    Ordering, Bytes, Option[a], List[a], (a, b).
b1 = bytes-from-str "ab"
b2 = bytes-from-str "abc"
b3 = bytes-from-str "b"

builtin-ord =
    compare () () == EQ
    and compare false true == LT
    and compare true false == GT
    and compare 1 2 == LT
    and compare (-0.0e0) 0.0e0 == EQ
    and compare ninf-val 0.0e0 == LT
    and compare 0.0e0 inf-val == LT
    and compare inf-val nan-val == LT
    and compare nan-val nan-val == EQ
    and compare (rat 1 3) (rat 1 2) == LT
    and compare "alpha" "beta" == LT
    and compare :alpha :beta == LT
    and compare b1 b2 == LT
    and compare b2 b3 == LT
    and compare b1 b1 == EQ
    and list-sort [b3, b2, b1] == [b1, b2, b3]
    and compare (None :: Option[Int]) (Some 0) == LT
    and compare (Some 1) (Some 2) == LT
    and compare ([] :: List[Int]) [1] == LT
    and compare [1, 2] [1, 2, 0] == LT
    and compare [1, 3] [1, 2, 9] == GT
    and list-sort [[2], [], [1, 2], [1], [1, 1]] == [[], [1], [1, 1], [1, 2], [2]]
    and compare (1, "a") (1, "b") == LT

;; 3. Custom impl Ord + merge-sort stability.
record Item = { key :: Int, tag :: String }
impl Ord for Item do
    compare = a b -> compare a.key b.key
end

sorted-items = list-sort [
    Item { key = 2, tag = "first-2" },
    Item { key = 1, tag = "first-1" },
    Item { key = 2, tag = "second-2" },
    Item { key = 1, tag = "second-1" },
]
stable-ord =
    map .tag sorted-items == ["first-1", "second-1", "first-2", "second-2"]

;; 4. std.ord comparators, combinators, and make-ops functor.
record Task = { prio :: Int, name :: String }
task-cmp = compare-by .prio compare-int |> then-compare (compare-by .name compare-str)
task-ops = make-ops (Ord-Spec { compare = task-cmp })

;; Prelude `compare` plugs directly into `make-ops` via `Ord-Spec { compare = compare }`.
byte-ops = make-ops (Ord-Spec { compare = compare })

tasks = [
    Task { prio = 2, name = "b" },
    Task { prio = 1, name = "z" },
    Task { prio = 1, name = "a" },
]
sorted-tasks = sort-with task-cmp tasks
by-name = sort-by .name compare-str tasks

std-ord-ok =
    compare-num 1 2 == LT
    and compare-int 5 5 == EQ
    and compare-float (-0.0e0) 0.0e0 == EQ
    and compare-float inf-val nan-val == LT
    and compare-rat (rat 2 3) (rat 1 2) == GT
    and compare-bool false true == LT
    and compare-str "a" "b" == LT
    and compare-str-nfc "e\u{0301}" "\u{00E9}" == EQ
    and compare-keyword :a :b == LT
    and reverse compare-int 1 2 == GT
    and map .name sorted-tasks == ["a", "z", "b"]
    and map .name by-name == ["a", "b", "z"]
    and task-ops.lt (Task { prio = 1, name = "a" }) (Task { prio = 1, name = "z" })
    and task-ops.eq (Task { prio = 1, name = "a" }) (Task { prio = 1, name = "a" })
    and task-ops.is-sorted sorted-tasks
    and not (task-ops.is-sorted tasks)
    and int-ops.clamp 0 10 42 == 10
    and int-ops.min-in [3, 1, 2] == Some 1
    and int-ops.max-in [3, 1, 2] == Some 3
    and str-ops.sort ["c", "a", "b"] == ["a", "b", "c"]
    and nfc-ops.eq "e\u{0301}" "\u{00E9}"
    and keyword-ops.sort [:z, :a, :m] == [:a, :m, :z]
    and byte-ops.sort [b3, b1, b2] == [b1, b2, b3]

(ord-basics, builtin-ord, stable-ord, std-ord-ok)
"#;
    let res = Host::new()
        .with_value("nan-val", f64::NAN)
        .with_value("inf-val", f64::INFINITY)
        .with_value("ninf-val", f64::NEG_INFINITY)
        .eval_str(script)
        .unwrap_or_else(|e| panic!("ordering script failed: {}", e));
    assert_eq!(res, Data::tuple(vec![Data::Boolean(true); 4]));

    // Exhaustiveness check on `Ordering`: omitting `GT` must fail statically.
    let inexhaustive = r#"
f = o -> match o do
    | LT -> 1
    | EQ -> 0
end
f LT
"#;
    let err = check_err_msg(inexhaustive);
    assert!(
        err.contains("GT") || err.contains("exhaustive") || err.contains("Exhaustive"),
        "expected inexhaustive match diagnostic mentioning GT, got: {}",
        err
    );
}

#[test]
fn eq_static_rejections_cover_all_forbidden_types() {
    // 1. Secret-Bytes direct and nested (including recursive Tree[Tree[Secret-Bytes]]).
    for (label, src, expect_secret_hint) in [
        (
            "Secret-Bytes ==",
            "s1 = secret-from-str \"a\"\ns2 = secret-from-str \"a\"\ns1 == s2",
            true,
        ),
        (
            "Secret-Bytes !=",
            "s1 = secret-from-str \"a\"\ns2 = secret-from-str \"b\"\ns1 != s2",
            true,
        ),
        (
            "Option[Secret-Bytes]",
            "s = secret-from-str \"a\"\nSome s == Some s",
            false,
        ),
        (
            "List[Secret-Bytes]",
            "s = secret-from-str \"a\"\n[s] == [s]",
            false,
        ),
        (
            "Map[Int, Secret-Bytes]",
            "s = secret-from-str \"a\"\n{ 1 s } == { 1 s }",
            false,
        ),
        (
            "Set[Secret-Bytes]",
            "s = secret-from-str \"a\"\n#{s} == #{s}",
            false,
        ),
        (
            "Tuple with Secret-Bytes",
            "s = secret-from-str \"a\"\n(1, s) == (1, s)",
            false,
        ),
        (
            "Record containing Secret-Bytes",
            "record Holder = { s :: Secret-Bytes }\nh = Holder { s = secret-from-str \"a\" }\nh == h",
            false,
        ),
        (
            "ADT containing Secret-Bytes",
            "type Box = | Box Secret-Bytes\nBox (secret-from-str \"a\") == Box (secret-from-str \"a\")",
            false,
        ),
        (
            "Recursive Tree[Tree[Secret-Bytes]]",
            "type Tree[a] = | Leaf a | Node (Tree[a], Tree[a])\nt = Leaf (Leaf (secret-from-str \"k\"))\nt == t",
            false,
        ),
    ] {
        let msg = check_err_msg(src);
        assert!(
            msg.contains("Eq"),
            "{}: expected Eq error, got: {}",
            label,
            msg
        );
        if expect_secret_hint {
            assert!(
                msg.contains("secret-ct-eq"),
                "{}: expected secret-ct-eq hint, got: {}",
                label,
                msg
            );
        }
    }

    // 2. Closures / functions, UserData / Dir-Cap / Proc-Cwd, EffectHandle,
    //    Regex, F64Array, Top, open rows, sealed opaques, and unconstrained empty literals.
    for (label, src, extra_needle) in [
        (
            "closure ==",
            "(x -> x + 1) == (y -> y + 1)",
            Some("function"),
        ),
        (
            "closure !=",
            "f = (x :: Int) -> x\ng = (x :: Int) -> x\nf != g",
            Some("function"),
        ),
        (
            "list of closures",
            "[(x :: Int) -> x] == [(y :: Int) -> y]",
            None,
        ),
        (
            "record with closure field",
            "record Fn-Box = { f :: Int -> Int }\na = Fn-Box { f = x -> x }\na == a",
            None,
        ),
        (
            "UserData",
            "f :: UserData -> UserData -> Bool\nf = a b -> a == b\nf",
            None,
        ),
        (
            "std.os.Proc-Cwd (contains Dir-Cap = UserData)",
            "req = std.os.default-proc\nreq.cwd == None",
            None,
        ),
        (
            "EffectHandle",
            "effect Ping\nPing == Ping",
            None,
        ),
        (
            "Regex",
            "/abc/ == /abc/",
            None,
        ),
        (
            "F64Array",
            "f64-zeros 2 == f64-zeros 2",
            None,
        ),
        (
            "Top (condition payload) without narrowing",
            "do\n    on-raise err do\n        | :t p -> p == 0\n    end\n    raise :t 0\nend",
            None,
        ),
        (
            "open row record annotation",
            "f :: { x :: Int, .. } -> { x :: Int, .. } -> Bool\nf = a b -> a == b\nf",
            None,
        ),
        (
            "HasFields without Eq bound",
            "f :: r has { x :: Int } => r -> r -> Bool\nf = a b -> a == b\nf",
            None,
        ),
        (
            "sealed opaque record without impl Eq",
            "m = module do\n    @pub { V, mk }\n    opaque record V = { n :: Int }\n    mk = n -> V { n }\nend\nm.mk 1 == m.mk 1",
            Some("opaque"),
        ),
        (
            "sealed opaque ADT without impl Eq",
            "m = module do\n    @pub { T, mk }\n    opaque type T = | T Int\n    mk = n -> T n\nend\nm.mk 1 == m.mk 1",
            Some("opaque"),
        ),
        (
            "unconstrained empty list",
            "[] == []",
            Some("Ambiguous"),
        ),
        (
            "unconstrained None",
            "None == None",
            Some("Ambiguous"),
        ),
    ] {
        let msg = check_err_msg(src);
        assert!(
            msg.contains("Eq"),
            "{}: expected Eq diagnostic, got: {}",
            label,
            msg
        );
        if let Some(needle) = extra_needle {
            assert!(
                msg.to_lowercase().contains(&needle.to_lowercase()),
                "{}: expected `{}` in diagnostic, got: {}",
                label,
                needle,
                msg
            );
        }
    }

    // 3. Flow-sensitive narrowing from `Top` (condition payload) to `Int` allows `==` cleanly,
    //    and `(Eq[r], r has { x :: Int }) =>` allows `==` cleanly.
    let narrowed_ok = r#"
check-top = v -> do
    on-raise err do
        | :t p -> if is-int p do p == 42 else false end
    end
    raise :t v
end

same-x :: (Eq[r], r has { x :: Int }) => r -> r -> Bool
same-x = a b -> a == b

record Pt = { x :: Int, y :: Int }

(
    check-top 42,
    not (check-top "42"),
    same-x (Pt { x = 1, y = 2 }) (Pt { x = 1, y = 2 }),
    not (same-x (Pt { x = 1, y = 2 }) (Pt { x = 1, y = 3 })),
)
"#;
    assert_eq!(
        eval_ok(narrowed_ok),
        Data::tuple(vec![Data::Boolean(true); 4])
    );

    // 4. `SecretBytes` injected from Rust host also respects static `Eq` rejection.
    let mut host = Host::new().with_value("tok", SecretBytes::from_slice(b"abc"));
    let host_err = host
        .eval_str("tok == tok")
        .expect_err("injected SecretBytes must fail static Eq check");
    assert!(
        host_err.to_string().contains("Eq") && host_err.to_string().contains("secret-ct-eq"),
        "expected Eq + secret-ct-eq error, got: {}",
        host_err
    );
}

#[test]
fn eq_custom_impl_honored_everywhere_with_single_eval_and_zero_bypass() {
    let script = r#"
use std.stream.{ collect, to-list, deduping }
use std.pred.{ eq-to, not-eq, one-of }

record Ci-Str = { raw :: String }
ci = s -> Ci-Str { raw = s }

impl Eq for Ci-Str do
    eq = a b -> str-lower a.raw == str-lower b.raw
end

record Wrapper = { tag :: String, val :: Ci-Str }

;; 1. Direct ==, !=, eq, and standard containers (Option, Result, List, Set, Map).
direct-ok =
    ci "Hello" == ci "hello"
    and not (ci "Hello" != ci "HELLO")
    and ci "Hello" != ci "world"
    and eq (ci "AbC") (ci "aBc")
    and Some (ci "Hi") == Some (ci "hi")
    and Some (ci "Hi") != (None :: Option[Ci-Str])
    and (Ok (ci "Ok") :: Result[Ci-Str, Int]) == Ok (ci "OK")
    and [ci "a", ci "B"] == [ci "A", ci "b"]
    and [[ci "x"], [ci "Y"]] == [[ci "X"], [ci "y"]]
    and #{ci "a"} == #{ci "A"}
    and { :k (ci "Val") } == { :k (ci "val") }
    and { :k (ci "Val") } != { :k (ci "other") }

;; 2. Tuples and records containing a custom-Eq field dispatch custom Eq AND
;;    evaluate each side-effectful operand strictly once.
mut tup-evals = 0
mk-tup = s n -> do
    tup-evals := tup-evals + 1
    (ci s, n)
end
tup-eq-res = mk-tup "Alpha" 1 == mk-tup "ALPHA" 1
tup-neq-res = mk-tup "Alpha" 1 != mk-tup "ALPHA" 2
tup-ok = tup-eq-res and tup-neq-res and tup-evals == 4

mut rec-evals = 0
mk-wrap = tag s -> do
    rec-evals := rec-evals + 1
    Wrapper { tag, val = ci s }
end
rec-eq-res = mk-wrap "t" "Beta" == mk-wrap "t" "BETA"
rec-neq-res = mk-wrap "t" "Beta" != mk-wrap "t" "Gamma"
rec-ok = rec-eq-res and rec-neq-res and rec-evals == 4

;; 3. Polymorphic Eq[a] => callers, dedupe, assert-eq, std.stream.deduping, std.pred.
generic-same :: Eq[a] => a -> a -> Bool
generic-same = x y -> x == y

generic-wrap-same = [Wrapper { tag = "a", val = ci "Hi" }] == [Wrapper { tag = "a", val = ci "HI" }]
generic-tup-same = [(ci "Hi", 1)] == [(ci "HI", 1)]

deduped = dedupe [ci "a", ci "A", ci "b", ci "B", ci "a"]
stream-deduped = collect to-list deduping [ci "x", ci "X", ci "y"]
assert-eq (ci "Pass") (ci "PASS")
assert-eq (Wrapper { tag = "w", val = ci "Pass" }) (Wrapper { tag = "w", val = ci "PASS" })

poly-ok =
    generic-same (ci "Foo") (ci "FOO")
    and generic-wrap-same
    and generic-tup-same
    and count deduped == 3
    and count stream-deduped == 2
    and eq-to (ci "Yes") (ci "YES")
    and not-eq (ci "No") (ci "YES")
    and one-of [ci "Red", ci "Blue"] (ci "BLUE")

;; 4. Castagna singleton / non-overlap folding must NEVER fold away a custom Eq impl.
record Always-Eq = { tag :: Int }
impl Eq for Always-Eq do
    eq = _ _ -> true
end
no-fold-ok =
    Always-Eq { tag = 1 } == Always-Eq { tag = 2 }
    and not (Always-Eq { tag = 1 } != Always-Eq { tag = 2 })

(direct-ok, tup-ok, rec-ok, poly-ok, no-fold-ok)
"#;
    assert_eq!(
        eval_ok(script),
        Data::tuple(vec![Data::Boolean(true); 5])
    );

    // 5. Structural ADT holding a custom-Eq payload MUST NOT silently fall back
    //    to raw `Opcode::Equal`; it must fail statically with an explicit `impl Eq` hint.
    let adt_custom_payload = r#"
record Ci-Str = { raw :: String }
impl Eq for Ci-Str do
    eq = a b -> str-lower a.raw == str-lower b.raw
end
type Wrap-Adt = | W Ci-Str
W (Ci-Str { raw = "a" }) == W (Ci-Str { raw = "A" })
"#;
    let adt_err = check_err_msg(adt_custom_payload);
    assert!(
        adt_err.contains("Eq") && adt_err.contains("Wrap-Adt"),
        "expected static Eq error for ADT with custom-Eq payload, got: {}",
        adt_err
    );

    // 6. Recursive ADT / record holding a custom-Eq payload also refuses silent bypass.
    let rec_adt_custom = r#"
record Ci-Str = { raw :: String }
impl Eq for Ci-Str do
    eq = a b -> str-lower a.raw == str-lower b.raw
end
type Ci-Tree = | Leaf Ci-Str | Branch (Ci-Tree, Ci-Tree)
Leaf (Ci-Str { raw = "a" }) == Leaf (Ci-Str { raw = "A" })
"#;
    let rec_err = check_err_msg(rec_adt_custom);
    assert!(
        rec_err.contains("Eq") && rec_err.contains("Ci-Tree"),
        "expected static Eq error for recursive ADT with custom-Eq payload, got: {}",
        rec_err
    );
}

#[test]
fn eq_structural_fallback_unions_decimals_and_module_internal_opaque() {
    let script = r#"
;; 1. Non-opaque nominal records, ADTs, struct variants, recursive ADTs (Tree, Json, II).
record Pt = { x :: Int, y :: Int }
type Shape =
    | Circle { radius :: Int }
    | Rect (Int, Int)
type Tree[a] =
    | Leaf a
    | Node (Tree[a], Tree[a])

t1 = Node (Leaf 1, Node (Leaf 2, Leaf 3))
t2 = Node (Leaf 1, Node (Leaf 2, Leaf 3))
t3 = Node (Leaf 1, Leaf 2)

j1 = unwrap (std.json.parse "{\"a\":1,\"b\":[true,null]}")
j2 = unwrap (std.json.parse "{\"b\":[true,null],\"a\":1}")
ii1 = unwrap (std.ii.parse "{ :a 1, :b [true, None] }")
ii2 = unwrap (std.ii.parse "{ :b [true, None], :a 1 }")

structural-ok =
    Pt { x = 1, y = 2 } == Pt { x = 1, y = 2 }
    and Pt { x = 1, y = 2 } != Pt { x = 1, y = 3 }
    and Circle { radius = 5 } == Circle { radius = 5 }
    and Circle { radius = 5 } != Rect (5, 5)
    and t1 == t2 and t1 != t3
    and j1 == j2
    and ii1 == ii2

;; 2. Closed structural records and arbitrary-arity tuples (11-tuple).
r-eq :: { a :: Int, b :: String } -> { a :: Int, b :: String } -> Bool
r-eq = x y -> x == y

rec-a = module do
    @pub { a, b }
    a = 1
    b = "x"
end
rec-b = module do
    @pub { a, b }
    a = 1
    b = "x"
end
rec-c = module do
    @pub { a, b }
    a = 2
    b = "x"
end
big1 = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11)
big2 = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11)
big3 = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 99)

closed-and-tuple-ok =
    r-eq rec-a rec-b
    and not (r-eq rec-a rec-c)
    and big1 == big2
    and big1 != big3

;; 3. Unions of canonical Eq types + occurrence narrowing on singleton keywords.
u1 :: Int | String = 42
u2 :: Int | String = "42"
u3 :: Int | String = 42

classify-env :: :dev | :prod -> Int
classify-env = env ->
    if env == :prod do 443 else 8080 end

unions-ok =
    u1 == u3
    and u1 != u2
    and classify-env :prod == 443
    and classify-env :dev == 8080

;; 4. Decimal literal coercion under `==` / `!=`.
decimals-ok =
    0.1 + 0.2 == 0.3
    and 0.1 == 0.1e0
    and 0.1e0 == 0.1
    and 0.5 != 0.25

;; 5. Opaque record CAN compare via structural `==` inside its defining module
;;    (where its fields are transparent), while remaining sealed outside.
internal-opaque = module do
    @pub { same-secret }
    opaque record Hidden = { pin :: Int }
    same-secret = a b -> Hidden { pin = a } == Hidden { pin = b }
end

opaque-internal-ok =
    internal-opaque.same-secret 7 7
    and not (internal-opaque.same-secret 7 8)

(structural-ok, closed-and-tuple-ok, unions-ok, decimals-ok, opaque-internal-ok)
"#;
    assert_eq!(
        eval_ok(script),
        Data::tuple(vec![Data::Boolean(true); 5])
    );
}

#[test]
fn eq_lexically_scoped_non_orphan_coherence_and_shadowing() {
    // 1. Foreign record `m.Tag` gets a caller-local `impl Eq` (no orphan ban),
    //    and two sibling lexical scopes can give it distinct local `impl Eq`s.
    let non_orphan_script = r#"
m = module do
    @pub { Tag, mk }
    record Tag = { id :: Int, label :: String }
    mk = id label -> Tag { id, label }
end
use m.{ Tag, mk }

by-id = module do
    @pub { same, poly-same }
    impl Eq for Tag do
        eq = a b -> a.id == b.id
    end
    same = (a :: Tag) (b :: Tag) -> a == b
    ;; Unannotated polymorphic function delegates Eq dictionary to its call site.
    poly-same = a b -> a == b
end

by-label = module do
    @pub { same }
    impl Eq for Tag do
        eq = a b -> a.label == b.label
    end
    same = (a :: Tag) (b :: Tag) -> a == b
end

t1 = mk 1 "alpha"
t2 = mk 1 "beta"
t3 = mk 2 "alpha"

(
    by-id.same t1 t2,
    not (by-id.same t1 t3),
    by-label.same t1 t3,
    not (by-label.same t1 t2),
    not (by-id.poly-same t1 t2),
    t1 != t2,
)
"#;
    assert_eq!(
        eval_ok(non_orphan_script),
        Data::tuple(vec![Data::Boolean(true); 6])
    );

    // 2. Two conflicting `impl Eq` for the same foreign type in the same scope fail coherence.
    let conflict_script = r#"
m = module do
    @pub { Tag }
    record Tag = { id :: Int }
end
use m.{ Tag }
impl Eq for Tag do
    eq = a b -> a.id == b.id
end
impl Eq for Tag do
    eq = _ _ -> true
end
Tag { id = 1 } == Tag { id = 2 }
"#;
    let conflict_err = check_err_msg(conflict_script);
    assert!(
        conflict_err.contains("Duplicate") || conflict_err.contains("overlapping"),
        "expected duplicate/overlapping impl error, got: {}",
        conflict_err
    );

    // 3. Local `impl Eq` inside an `if` branch or lambda cannot escape its lexical scope.
    let escaping_impl = r#"
record Boxed = { n :: Int }
_ = if false do
    impl Eq for Boxed do
        eq = _ _ -> true
    end
    ()
else
    ()
end
inner-fn = () -> do
    impl Eq for Boxed do
        eq = _ _ -> true
    end
    Boxed { n = 1 } == Boxed { n = 2 }
end
;; Inside `inner-fn`, local `impl Eq` returns true; outside, structural equality applies.
(inner-fn (), Boxed { n = 1 } == Boxed { n = 2 })
"#;
    assert_eq!(
        eval_ok(escaping_impl),
        Data::tuple(vec![Data::Boolean(true), Data::Boolean(false)])
    );

    // 4. Non-canonical user-shadowed `trait Eq` must not crash or corrupt `1 == 2`,
    //    and polymorphic `Eq[a] => a -> a -> Bool` using the shadowed trait cannot
    //    use `==` as if it were the canonical prelude `Eq`.
    let shadowed_builtins_ok = r#"
trait Eq[a] = do
    eq-val :: a -> a -> Bool
end
1 == 1 and 1 != 2 and "a" == "a"
"#;
    assert_eq!(eval_ok(shadowed_builtins_ok), Data::Boolean(true));

    let shadowed_poly_bad = r#"
trait Eq[a] = do
    eq-val :: a -> a -> Bool
end
f :: Eq[a] => a -> a -> Bool
f = x y -> x == y
f
"#;
    let shadow_err = check_err_msg(shadowed_poly_bad);
    assert!(
        shadow_err.contains("Eq"),
        "expected Eq rejection for non-canonical shadowed trait, got: {}",
        shadow_err
    );
}

#[test]
fn eq_castagna_intersection_arm_dispatch_consistency() {
    // 1. Consistent canonical arms succeed cleanly.
    let consistent = r#"
same :: Int -> Int -> Bool
same :: String -> String -> Bool
same = a b -> a == b

(same 1 1, not (same 1 2), same "a" "a", not (same "a" "b"))
"#;
    assert_eq!(
        eval_ok(consistent),
        Data::tuple(vec![Data::Boolean(true); 4])
    );

    // 2. Conflicting dispatch across intersection arms (canonical `Int` vs custom
    //    `impl Eq` `Ci-Str`) MUST be rejected statically.
    let conflicting = r#"
record Ci-Str = { raw :: String }
impl Eq for Ci-Str do
    eq = a b -> str-lower a.raw == str-lower b.raw
end

same :: Int -> Int -> Bool
same :: Ci-Str -> Ci-Str -> Bool
same = a b -> a == b

same (Ci-Str { raw = "a" }) (Ci-Str { raw = "A" })
"#;
    let err = check_err_msg(conflicting);
    assert!(
        err.contains("dispatch") || err.contains("intersection") || err.contains("Eq"),
        "expected intersection dispatch consistency error, got: {}",
        err
    );
}

#[test]
fn eq_canonical_bytecode_fast_path_prim_eq_guard_and_kkb_v2() {
    // 1. Canonical `==` / `!=` sites lower directly to `Opcode::Equal` with ZERO
    //    dictionary `Opcode::Field` overhead in the compiled user function.
    for (label, src) in [
        ("Int ==", "f = (a :: Int) (b :: Int) -> a == b\nf"),
        ("List[Int] ==", "f = (a :: List[Int]) (b :: List[Int]) -> a == b\nf"),
        ("Option[Int] ==", "f = (a :: Option[Int]) (b :: Option[Int]) -> a == b\nf"),
        (
            "Nominal Record ==",
            "record Point = { x :: Int, y :: Int }\nf = (a :: Point) (b :: Point) -> a == b\nf",
        ),
        (
            "Tuple (Int, String) ==",
            "f = (a :: (Int, String)) (b :: (Int, String)) -> a == b\nf",
        ),
    ] {
        let (closure, _) = compile_with_prelude_checked(Source::source(src))
            .unwrap_or_else(|e| panic!("{}: failed to compile: {}", label, e));
        let mut all_lams = Vec::new();
        collect_nested_lambdas(&closure.lambda, &mut all_lams);
        // Find the inner user function `f` (the last nested lambda compiled from user source).
        let user_lams: Vec<&Lambda> = all_lams
            .into_iter()
            .filter(|l| l.count_opcode(Opcode::Equal) > 0)
            .collect();
        assert!(
            !user_lams.is_empty(),
            "{}: expected compiled user lambda to contain direct Opcode::Equal",
            label
        );
        // At least one lambda containing Opcode::Equal must have zero Opcode::Field
        // (i.e. zero trait dictionary field projection for `==`).
        let has_zero_field_eq = user_lams
            .iter()
            .any(|l| l.count_opcode(Opcode::Field) == 0 && l.count_opcode(Opcode::FieldAt) == 0);
        assert!(
            has_zero_field_eq,
            "{}: canonical == must emit direct Opcode::Equal without trait dictionary Field access",
            label
        );
    }

    // 2. `__prim-eq` is `CompilerInternal` and must be rejected in user code.
    let prim_eq_err = check_err_msg("__prim-eq 1 2");
    assert!(
        !prim_eq_err.is_empty(),
        "__prim-eq must be rejected in user source code"
    );

    // 3. `.kkb` v2 wire format round-trip with Ordering, custom impl Eq, and list-sort.
    let kkb_src = r#"
record Ci = { s :: String }
impl Eq for Ci do
    eq = a b -> str-lower a.s == str-lower b.s
end
(
    compare 1 2 == LT,
    Ci { s = "Ab" } == Ci { s = "aB" },
    list-sort [GT, LT, EQ] == [LT, EQ, GT],
)
"#;
    let host = Host::new();
    let bc = host
        .compile_bytecode(Source::source(kkb_src))
        .expect("compile_bytecode must succeed");
    let bytes = bc.to_bytes().expect("encode .kkb v2 bytes must succeed");
    let decoded = HostBytecode::from_bytes(&bytes).expect("decode .kkb v2 bytes must succeed");
    let res = Host::new()
        .run_bytecode(decoded)
        .expect("run decoded .kkb v2 bytecode must succeed");
    assert_eq!(res, Data::tuple(vec![Data::Boolean(true); 3]));
}

#[test]
fn eq_and_ordering_separate_compilation_and_session_repl() {
    // 1. Separate multi-module compilation with `ModuleCache`:
    //    - `vault.kk` exports an `opaque record` WITH `impl Eq` and `impl Ord`.
    //    - `plain.kk` exports a plain `record` without `impl Eq`.
    //    - `main.kk` imports `vault`'s `impl Eq`/`impl Ord` and defines a caller-local
    //      (non-orphan) `impl Eq` for `plain.Tag`.
    let vault_src = r#"
@pub { Vault-Key, mk-key }
opaque record Vault-Key = { rank :: Int }
mk-key = rank -> Vault-Key { rank }
impl Eq for Vault-Key do
    eq = a b -> a.rank == b.rank
end
impl Ord for Vault-Key do
    compare = a b -> compare a.rank b.rank
end
"#;
    let plain_src = r#"
@pub { Tag, mk-tag }
record Tag = { raw :: String }
mk-tag = raw -> Tag { raw }
"#;
    let main_src = r#"
use vault.{ Vault-Key, mk-key }
use plain.{ Tag, mk-tag }

impl Eq for Tag do
    eq = a b -> str-lower a.raw == str-lower b.raw
end

k1 = mk-key 1
k2 = mk-key 2
k1b = mk-key 1
(
    k1 == k1b,
    k1 != k2,
    compare k1 k2 == LT,
    list-sort [k2, k1] == [k1, k2],
    mk-tag "Prod" == mk-tag "PROD",
    mk-tag "Prod" != mk-tag "dev",
)
"#;
    let root = Module::from_parts(
        Source::named(main_src, "main.kk"),
        vec![
            Module::from_parts(Source::named(vault_src, "vault.kk"), Vec::new()).with_name("vault"),
            Module::from_parts(Source::named(plain_src, "plain.kk"), Vec::new()).with_name("plain"),
        ],
    );
    let mut cache = ModuleCache::new();
    let mut host = Host::new();
    let bc = host
        .compile_module_bytecode_with_cache(&root, &mut cache)
        .expect("separate compilation with Eq and Ordering must succeed");
    assert_eq!(
        host.run_bytecode(bc)
            .expect("separately compiled module must evaluate"),
        Data::tuple(vec![Data::Boolean(true); 6])
    );

    // 2. Incremental `Session` REPL turns with `Eq` and `Ordering`.
    let mut session = Session::with_prelude().expect("prelude session");
    session
        .eval_str("record Ci = { raw :: String }")
        .expect("turn 1 record decl");
    session
        .eval_str(
            "impl Eq for Ci do eq = a b -> str-lower a.raw == str-lower b.raw end\n\
             impl Ord for Ci do compare = a b -> compare (str-lower a.raw) (str-lower b.raw) end",
        )
        .expect("turn 2 Eq and Ord impls");
    let turn3 = session
        .eval_str(
            "(Ci { raw = \"Hi\" } == Ci { raw = \"HI\" }, \
              compare (Ci { raw = \"a\" }) (Ci { raw = \"B\" }) == LT, \
              list-sort [Ci { raw = \"b\" }, Ci { raw = \"A\" }] == [Ci { raw = \"a\" }, Ci { raw = \"B\" }])",
        )
        .expect("turn 3 eval using persisted Eq and Ord impls");
    assert_eq!(turn3, Data::tuple(vec![Data::Boolean(true); 3]));
}

#[test]
fn remediation_eq_sink_smartmatch_unchecked_cycles_and_collections() {
    // MUST-FIX #2: Eager `check_eq_binop` propagates `SolveSinkKind` so custom `impl Eq`
    // with an escape sink rejects escaping local effect handles, while pure recursive
    // `impl Eq` is not spuriously poisoned as an escape sink.
    let sink_escape_err = check_err_msg(
        r#"
record Sink-Box[a] = { val :: a }
impl Eq for Sink-Box[a] do
    eq = x y -> do
        raise :leak x.val
        false
    end
end
handle (do
    effect Local-Eff :: Int -> Int
    handle (do
        b1 = Sink-Box { val = Local-Eff }
        b2 = Sink-Box { val = Local-Eff }
        b1 == b2
    end) with k do
        | Local-Eff n -> k.resume n
    end
end) with k do
    | raise :leak _ -> k.resume ()
end
"#,
    );
    assert!(
        sink_escape_err.contains("escape") || sink_escape_err.contains("Local-Eff"),
        "custom `impl Eq` with escape sink must reject escaping local effect handle, got: {}",
        sink_escape_err
    );

    let pure_rec_ok = eval_ok(
        r#"
type Tree =
    | Leaf Int
    | Node (Tree, Tree)
impl Eq for Tree do
    eq = a b -> match (a, b) do
        | (Leaf x, Leaf y) -> x == y
        | (Node (l1, r1), Node (l2, r2)) -> l1 == l2 and r1 == r2
        | _ -> false
    end
end
t1 = Node (Leaf 1, Leaf 2)
t2 = Node (Leaf 1, Leaf 2)
t3 = Node (Leaf 1, Leaf 3)
(t1 == t2, t1 != t3)
"#,
    );
    assert_eq!(
        pure_rec_ok,
        Data::tuple(vec![Data::Boolean(true), Data::Boolean(true)])
    );

    // MUST-FIX #3: `~~` smartmatch value-equality fallback routes through `trait Eq`
    // (custom `impl Eq` for `std.queue.Queue` and user types, and rejecting non-`Eq` types).
    let sm_eq_ok = eval_ok(
        r#"
use std.queue.{ empty, push, pop }

record Ci = { raw :: String }
impl Eq for Ci do
    eq = a b -> str-lower a.raw == str-lower b.raw
end

q1 = push 3 (push 2 (empty ()))
q2-raw = push 3 (push 2 (push 1 (empty ())))
q2 = match pop q2-raw do
    | Some (_, rest) -> rest
    | None -> empty ()
end
(
    q1 ~~ q2,
    Ci { raw = "Ab" } ~~ Ci { raw = "aB" },
    Ci { raw = "Ab" } ~~ Ci { raw = "cd" },
)
"#,
    );
    assert_eq!(
        sm_eq_ok,
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(false),
        ])
    );

    for (label, bad_sm) in [
        (
            "closure tuple smartmatch",
            "f = (x :: Int) -> x\ng = (x :: Int) -> x\n(f, 1) ~~ (g, 1)\n",
        ),
        (
            "secret-bytes smartmatch",
            "s = secret-from-bytes (bytes-from-str \"k\")\ns ~~ s\n",
        ),
        (
            "sealed opaque smartmatch",
            "m = module do\n    @pub { Tok, mk }\n    opaque type Tok = | Mk Int\n    mk = n -> Mk n\nend\nm.mk 1 ~~ m.mk 1\n",
        ),
        (
            "top type smartmatch",
            "cmp :: (not Never) -> (not Never) -> Bool\ncmp = a b -> a ~~ b\n",
        ),
        (
            "open row record smartmatch",
            "cmp :: { x :: Int, .. } -> { x :: Int, .. } -> Bool\ncmp = a b -> a ~~ b\ncmp\n",
        ),
        (
            "HasFields without Eq bound smartmatch",
            "cmp :: r has { x :: Int } => r -> r -> Bool\ncmp = a b -> a ~~ b\ncmp\n",
        ),
        (
            "generalized record smartmatch rejects closure field",
            "record With-Fn = { x :: Int, f :: Int -> Int }\ncmp = a b -> do\n    _ = a.x\n    _ = b.x\n    a ~~ b\nend\nw = With-Fn { x = 1, f = z -> z }\ncmp w w\n",
        ),
    ] {
        let err = check_err_msg(bad_sm);
        assert!(
            err.contains("Eq") || err.contains("equality") || err.contains("Accepts"),
            "{}: expected static Eq/Accepts rejection on `~~`, got: {}",
            label,
            err
        );
    }

    // MUST-FIX #4: Unchecked compilation still elaborates custom `impl Eq` from
    // `std.queue` and sibling modules, and `analyze_sst_mut_profile` detects
    // module-init `==` invoking a mutating custom `impl Eq`.
    let unchecked_queue = Host::new()
        .with_typecheck(false)
        .eval_str(
            r#"
use std.queue.{ empty, push, pop }
q1 = push 2 (empty ())
q2 = match pop (push 2 (push 1 (empty ()))) do
    | Some (_, rest) -> rest
    | None -> empty ()
end
(q1 == q2, q1 != q2)
"#,
        )
        .expect("unchecked eval with std.queue custom Eq must succeed");
    assert_eq!(
        unchecked_queue,
        Data::tuple(vec![Data::Boolean(true), Data::Boolean(false)])
    );

    let custom_mod_src = r#"
@pub { Ci, mk }
record Ci = { raw :: String }
mk = raw -> Ci { raw }
impl Eq for Ci do
    eq = a b -> str-lower a.raw == str-lower b.raw
end
"#;
    let unchecked_main_src = r#"
use custom.{ mk }
mk "Hello" == mk "HELLO"
"#;
    let unchecked_root = Module::from_parts(
        Source::named(unchecked_main_src, "main.kk"),
        vec![Module::from_parts(Source::named(custom_mod_src, "custom.kk"), Vec::new())
            .with_name("custom")],
    );
    let unchecked_res = Host::new()
        .with_typecheck(false)
        .eval_module(&unchecked_root)
        .expect("unchecked multi-module eval with sibling custom Eq must succeed");
    assert_eq!(unchecked_res, Data::Boolean(true));

    // Module init `==` calling a custom `impl Eq` that touches `mut` must be detected as impure.
    let impure_eq_mod = Module::from_parts(
        Source::named(
            r#"
@pub { res }
mut hits = 0
record Probe = { v :: Int }
impl Eq for Probe do
    eq = a b -> do
        hits := hits + 1
        a.v == b.v
    end
end
res = Probe { v = 1 } == Probe { v = 1 }
"#,
            "main.kk",
        ),
        Vec::new(),
    );
    let eff_rep = kikkoscript::analyze_package_effects(
        &impure_eq_mod,
        kikkoscript::Edition::E2026,
        true,
    )
    .expect("analyze impure custom Eq module");
    assert!(
        eff_rep
            .effect_names
            .contains(kikkoscript::MODULE_MUT_CAPABILITY),
        "module-init `==` calling mutating `impl Eq` must record Module-Mut: {:?}",
        eff_rep
    );

    // MUST-FIX #8: Sibling canonical recursive field alongside custom `Eq` field succeeds,
    // while oversized generated structural `Eq` dictionary trees (> 1024 nodes) fail closed.
    let sibling_rec_ok = eval_ok(
        r#"
record Inner = { next :: Option[Inner] }
record Custom = { s :: String }
impl Eq for Custom do
    eq = a b -> str-lower a.s == str-lower b.s
end
record Outer = { i :: Inner, c :: Custom }

o1 = Outer { i = Inner { next = Some (Inner { next = None }) }, c = Custom { s = "Ab" } }
o2 = Outer { i = Inner { next = Some (Inner { next = None }) }, c = Custom { s = "aB" } }
o3 = Outer { i = Inner { next = None }, c = Custom { s = "aB" } }
(o1 == o2, o1 != o3)
"#,
    );
    assert_eq!(
        sibling_rec_ok,
        Data::tuple(vec![Data::Boolean(true), Data::Boolean(true)])
    );

    let mut deep_rec_eq = String::from(
        "record Custom = { s :: String }\n\
         impl Eq for Custom do eq = a b -> str-lower a.s == str-lower b.s end\n\
         record R0 = { a :: Custom, b :: Custom }\n",
    );
    for i in 1..=10 {
        deep_rec_eq.push_str(&format!(
            "record R{} = {{ a :: R{}, b :: R{} }}\n",
            i,
            i - 1,
            i - 1
        ));
    }
    deep_rec_eq.push_str("cmp :: R10 -> R10 -> Bool\ncmp = a b -> a == b\n");
    let big_dict_err = check_err_msg(&deep_rec_eq);
    assert!(
        big_dict_err.contains("1024") || big_dict_err.contains("impl Eq"),
        "oversized generated structural Eq dictionary must fail closed with hint, got: {}",
        big_dict_err
    );

    // MUST-FIX #9: `prelude.kk` `impl Eq for Set[a]` and `impl Eq for Map[k, v]` honor custom
    // `Eq` without invalid structural `set-has` / `map-get` short-circuits.
    let coll_eq_ok = eval_ok(
        r#"
record Ci = { raw :: String }
impl Eq for Ci do
    eq = a b -> str-lower a.raw == str-lower b.raw
end

m1 = { (Ci { raw = "A" }) 1, (Ci { raw = "a" }) 2 }
m2 = { (Ci { raw = "A" }) 2, (Ci { raw = "a" }) 1 }
m3 = { (Ci { raw = "A" }) 1, (Ci { raw = "b" }) 2 }

record Never-Eq = { x :: Int }
impl Eq for Never-Eq do
    eq = _ _ -> false
end
s-nr-1 = #{ Never-Eq { x = 1 } }
s-nr-2 = #{ Never-Eq { x = 1 } }
m-nr-1 = { (Never-Eq { x = 1 }) 1 }
m-nr-2 = { (Never-Eq { x = 1 }) 1 }

(
    m1 == m2,
    m1 != m3,
    s-nr-1 == s-nr-2,
    m-nr-1 == m-nr-2,
)
"#,
    );
    assert_eq!(
        coll_eq_ok,
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(false),
        ])
    );
}

#[test]
fn audit_r1_nested_impl_calling_enclosing_active_impl_rejects_local_effect_escape() {
    // [B-HIGH-1] A nested `impl Inner` inside an active enclosing `impl Outer` calling
    // `Outer.sink-val` (whose body raises `:leaked w.x`) must classify the enclosing
    // active impl as `SolveSinkKind::Full`, rejecting an escaping local generative `Secret`.
    let err = check_err_msg(
        r#"
record Wrap[a] = { x :: a }

trait Outer[a] = do
    entry :: a -> Int
    sink-val :: a -> Int
end

trait Inner[a] = do
    run-inner :: a -> Int
end

impl Outer for Wrap[a] do
    entry = w -> do
        impl Inner for Wrap[a] do
            run-inner = u -> sink-val u
        end
        effect Secret
        run-inner (Wrap { x = (() -> Secret ()) })
    end
    sink-val = w -> raise :leaked w.x
end
0
"#,
    );
    assert!(
        err.contains("escapes its declaring scope") || err.contains("Secret"),
        "B-HIGH-1 nested impl calling enclosing active impl with escape sink must reject local effect escape, got:\n{}",
        err
    );
}

#[test]
fn audit_r2_active_self_impl_escape_sink_and_recursive_alias_eq() {
    // 1. [R2-B-CRIT-2] Step 1 (`active_self_impls`) must classify strictly enclosing active
    //    `impl`s as `SolveSinkKind::Full` (not `LocalOnly`), rejecting local effect escapes
    //    when a nested `impl Inner for Int` calls a sibling method of enclosing `impl Outer for Int`.
    let err = check_err_msg(
        r#"
trait Outer[a] = do
    m1 :: a -> Int
    m2 :: a -> b -> Int
end

trait Inner[a] = do
    go :: a -> b -> Int
end

impl Outer for Int do
    m1 = _ -> do
        impl Inner for Int do
            go = _ y -> m2 0 y
        end
        effect Secret
        go 0 (() -> Secret ())
    end
    m2 = _ y -> raise :leak y
end
0
"#,
    );
    assert!(
        err.contains("escapes its declaring scope") || err.contains("Secret"),
        "R2-B-CRIT-2 nested impl calling enclosing active self-impl method must reject local effect escape, got:\n{}",
        err
    );

    // Pure nested impl with self-recursion inside an enclosing impl still works cleanly.
    let pure_nested = eval_ok(
        r#"
trait Outer-Pure[a] = do
    entry :: a -> Int
    helper :: a -> Int
end

trait Inner-Pure[a] = do
    step :: a -> Int -> Int
end

impl Outer-Pure for Int do
    entry = x -> do
        impl Inner-Pure for Int do
            step = n acc -> if n <= 0 do acc else step (n - 1) (acc + helper x) end
        end
        step x 0
    end
    helper = x -> x + 1
end
entry 3
"#,
    );
    assert_eq!(pure_nested, Data::Integer(12));

    // 2. [R2-B-LOW-1] Recursive type alias over a generic record (`Alias[a] = Node[a]`):
    //    - Concrete canonical instantiation (`Alias[Int]`) succeeds cleanly at runtime.
    //    - Generic instantiation (`Alias[a]`) and custom-`Eq` instantiation (`Alias[Custom]`)
    //      fail cleanly with the recursive type alias hint.
    let canon_ok = eval_ok(
        r#"
record Node[a] = { v :: a, next :: Option[Alias[a]] }
type Alias[a] = Node[a]

n1 :: Alias[Int] = Node { v = 1, next = Some (Node { v = 2, next = None }) }
n2 :: Alias[Int] = Node { v = 1, next = Some (Node { v = 2, next = None }) }
n3 :: Alias[Int] = Node { v = 1, next = Some (Node { v = 3, next = None }) }
(n1 == n2, n1 != n3)
"#,
    );
    assert_eq!(
        canon_ok,
        Data::tuple(vec![Data::Boolean(true), Data::Boolean(true)])
    );

    let generic_err = check_err_msg(
        r#"
record Node[a] = { v :: a, next :: Option[Alias[a]] }
type Alias[a] = Node[a]

cmp = (x :: Alias[a]) (y :: Alias[a]) -> x == y
"#,
    );
    assert!(
        generic_err.contains("Eq") || generic_err.contains("recursive type alias"),
        "R2-B-LOW-1 generic recursive alias Eq must fail cleanly without leaking abstracted bounds, got:\n{}",
        generic_err
    );

    let custom_err = check_err_msg(
        r#"
record Ci = { raw :: String }
impl Eq for Ci do
    eq = a b -> str-lower a.raw == str-lower b.raw
end
record Node[a] = { v :: a, next :: Option[Alias[a]] }
type Alias[a] = Node[a]

n1 :: Alias[Ci] = Node { v = Ci { raw = "a" }, next = None }
n2 :: Alias[Ci] = Node { v = Ci { raw = "A" }, next = None }
n1 == n2
"#,
    );
    assert!(
        custom_err.contains("Eq") || custom_err.contains("recursive type alias"),
        "R2-B-LOW-1 custom-Eq recursive alias must fail cleanly with hint, got:\n{}",
        custom_err
    );
}

#[test]
fn audit_r4_fixed_point_ti_sm_contract_eq_and_structural_eq_precharge() {
    use std::time::Instant;

    // 1. [R4-A-CRIT-1 / R4-B-CRIT-1] 66-step `ti <-> sm` chain with
    //    `impl Accepts for [Target, Target] can IO`:
    //    - Pure-annotated (`can Condition`, no `IO`) MUST be rejected at compile time
    //      (proving `can IO` is preserved and not erased via silent `0..64` fallback to `Eq`).
    //    - Effectful (`can IO`) compiles AND executes `impl Accepts`, returning `false`
    //      (instead of structural `Eq` which would return `true`).
    //    Tests both top-level `finalize_top_level_deferred` and `module do ... end`
    //    (`infer_module_detailed`).
    {
        let mut decls = String::from(
            "use std.pred.{ Accepts }\n\
             effect IO\n\
             record Target = { tag :: Int }\n\
             impl Accepts for [Target, Target] can IO do\n\
                 accepts = _ _ -> do\n\
                     _ = IO \"accepts-66-ran\"\n\
                     false\n\
                 end\n\
             end\n\
             get-opt = o -> match o do | Some v -> v | None -> raise \"empty\" end\n",
        );
        for i in 0..=65 {
            decls.push_str(&format!("record S{} = {{ tag :: Int }}\n", i));
        }
        for i in 0..65 {
            decls.push_str(&format!(
                "impl Accepts for [S{}, (S{}, Int)] do accepts = _ _ -> true end\n",
                i,
                i + 1
            ));
        }
        decls.push_str(
            "impl Accepts for [S65, (Target, Int)] do accepts = _ _ -> true end\n",
        );

        // 1a. Top-level 66-step chain (only `c0` is known, `c1..c66` are unconstrained vars).
        let mut top_pure = decls.clone();
        for i in 0..=66 {
            top_pure.push_str(&format!("mut c{} = None\n", i));
        }
        top_pure.push_str("run :: () -> Bool can Condition\nrun = () -> do\n    r0 = get-opt c0\n");
        for i in 1..=66 {
            top_pure.push_str(&format!(
                "    u{i} = get-opt c{i}\n    _ = u{i} ~~ r{prev}\n    r{i} = u{i}.0\n",
                i = i,
                prev = i - 1
            ));
        }
        top_pure.push_str("    Target { tag = 0 } ~~ r66\nend\nc0 := Some (S0 { tag = 0 })\n0\n");
        let top_err = check_err_msg(&top_pure);
        assert!(
            top_err.contains("IO") || top_err.contains("Effect mismatch"),
            "R4-A-CRIT-1 66-step top-level ti<->sm chain must preserve `can IO`, got:\n{}",
            top_err
        );

        // 1b. Module-scoped 66-step chain: `c1..c66` are unconstrained when `module` exits
        //     (forcing `infer_module_detailed` to drain all 66 hops), then populated outside
        //     the module to verify `impl Accepts` executes at runtime and returns `false`.
        let mut mod_src = decls.clone();
        mod_src.push_str("m = module do\n    @pub { run");
        for i in 1..=66 {
            mod_src.push_str(&format!(", set-c{}", i));
        }
        mod_src.push_str(" }\n");
        for i in 0..=66 {
            mod_src.push_str(&format!("    mut c{} = None\n", i));
        }
        for i in 1..=66 {
            mod_src.push_str(&format!("    set-c{i} = v -> c{i} := Some v\n", i = i));
        }
        mod_src.push_str(
            "    run :: () -> Bool can (IO, Condition)\n    run = () -> do\n        r0 = get-opt c0\n",
        );
        for i in 1..=66 {
            mod_src.push_str(&format!(
                "        u{i} = get-opt c{i}\n        _ = u{i} ~~ r{prev}\n        r{i} = u{i}.0\n",
                i = i,
                prev = i - 1
            ));
        }
        mod_src.push_str(
            "        Target { tag = 0 } ~~ r66\n    end\n    c0 := Some (S0 { tag = 0 })\nend\n",
        );
        for i in 1..=65 {
            mod_src.push_str(&format!("m.set-c{i} (S{i} {{ tag = 0 }}, 0)\n", i = i));
        }
        mod_src.push_str(
            "m.set-c66 (Target { tag = 0 }, 0)\n\
             handle (m.run ()) with k do\n\
                 | IO _ -> k.resume ()\n\
             end\n",
        );
        let out = eval_ok(&mod_src);
        assert_eq!(
            out,
            Data::Boolean(false),
            "R4-A-CRIT-1 66-step chain must execute `impl Accepts` returning false, not Eq returning true"
        );
    }

    // 2. [R4-A-CRIT-1] 2-hop `ti <-> sm` chain inside both `module do ... end` and `impl`
    //    verifying `impl Accepts` is not bypassed via premature fallback to `Eq`.
    {
        let out = eval_ok(
            r#"
use std.pred.{ Accepts }

record Target = { tag :: Int }
record Hop0 = { tag :: Int }
record Hop1 = { tag :: Int }

impl Accepts for [Hop0, (Hop1, Int)] do accepts = _ _ -> true end
impl Accepts for [Hop1, (Target, Int)] do accepts = _ _ -> true end
impl Accepts for [Target, Target] do accepts = _ _ -> false end

get-opt = o -> match o do | Some v -> v | None -> raise "empty" end

m = module do
    @pub { run, set-u1, set-u2 }
    mut c0 = None
    mut c1 = None
    mut c2 = None
    set-u1 = v -> c1 := Some v
    set-u2 = v -> c2 := Some v
    run = () -> do
        r0 = get-opt c0
        u1 = get-opt c1
        _ = u1 ~~ r0
        r1 = u1.0
        u2 = get-opt c2
        _ = u2 ~~ r1
        r2 = u2.0
        Target { tag = 0 } ~~ r2
    end
    c0 := Some (Hop0 { tag = 0 })
end

trait Runner[a] = do
    go :: a -> Bool can Condition
end
record Run-Tok = { tag :: Int }
impl Runner for Run-Tok do
    go = _ -> do
        mut c0 = None
        mut c1 = None
        mut c2 = None
        f = () -> do
            r0 = get-opt c0
            u1 = get-opt c1
            _ = u1 ~~ r0
            r1 = u1.0
            u2 = get-opt c2
            _ = u2 ~~ r1
            r2 = u2.0
            Target { tag = 0 } ~~ r2
        end
        c0 := Some (Hop0 { tag = 0 })
        c1 := Some (Hop1 { tag = 0 }, 0)
        c2 := Some (Target { tag = 0 }, 0)
        f ()
    end
end

m.set-u1 (Hop1 { tag = 0 }, 0)
m.set-u2 (Target { tag = 0 }, 0)
(m.run (), go (Run-Tok { tag = 0 }))
"#,
        );
        assert_eq!(
            out,
            Data::tuple(vec![Data::Boolean(false), Data::Boolean(false)]),
            "R4-A-CRIT-1 2-hop ti<->sm chain inside module and impl must invoke Accepts (false)"
        );
    }

    // 3. [R4-A-CRIT-1 / R4-B-CRIT-1] 65-step local `effect Secret` escape chain
    //    (both via `u65.0` -> `elem-out` and via sinking `impl Accepts for [Sink, a]`,
    //    at top level and inside `multi`) must be rejected as an escaping local effect.
    {
        let mut chain_decls = String::from(
            "use std.pred.{ Accepts }\n\
             record Sink = { tag :: Int }\n\
             impl Accepts for [Sink, a] can raise :leak do\n\
                 accepts = _ x -> do\n\
                     _ = raise :leak x\n\
                     true\n\
                 end\n\
             end\n\
             get-opt = o -> match o do | Some v -> v | None -> raise \"empty\" end\n",
        );
        for i in 0..=64 {
            chain_decls.push_str(&format!("record S{} = {{ tag :: Int }}\n", i));
        }
        for i in 0..64 {
            chain_decls.push_str(&format!(
                "impl Accepts for [S{}, (S{}, Int)] do accepts = _ _ -> true end\n",
                i,
                i + 1
            ));
        }
        chain_decls.push_str(
            "impl Accepts for [S64, (Sink, Int)] do accepts = _ _ -> true end\n",
        );

        // 3a. 65-step chain escaping via sinking `Accepts` at top level (`trail_depth == 0`)
        //     and via outer `elem-out` unification (`u65.0 == elem-out` pattern).
        let mut escape_body = String::from("    effect Secret\n    boom = () -> Secret ()\n");
        for i in 0..=65 {
            escape_body.push_str(&format!("    mut c{} = None\n", i));
        }
        escape_body.push_str("    leak = () -> do\n        r0 = get-opt c0\n");
        for i in 1..=65 {
            escape_body.push_str(&format!(
                "        u{i} = get-opt c{i}\n        _ = u{i} ~~ r{prev}\n        r{i} = u{i}.0\n",
                i = i,
                prev = i - 1
            ));
        }
        escape_body.push_str(
            "        boom ~~ r65\n    end\n    c0 := Some (S0 { tag = 0 })\n    0\n",
        );

        let top_escape_src = format!("{chain_decls}do\n{escape_body}end\n");
        let err_top = check_err_msg(&top_escape_src);
        assert!(
            err_top.contains("escapes its declaring scope"),
            "R4-B-CRIT-1 65-step local effect escape at top level must be rejected, got:\n{}",
            err_top
        );

        // 3b. 65-step `sm <-> ti` chain escaping via `u65.0` -> outer `elem-out` (no sinking impl).
        let mut elem_out_src = String::from(
            "use std.pred.{ Accepts }\n\
             get-opt = o -> match o do | Some v -> v | None -> raise \"empty\" end\n",
        );
        for i in 0..=64 {
            elem_out_src.push_str(&format!("record E{} = {{ tag :: Int }}\n", i));
        }
        for i in 0..64 {
            elem_out_src.push_str(&format!(
                "impl Accepts for [E{}, (E{}, Int)] do accepts = _ _ -> true end\n",
                i,
                i + 1
            ));
        }
        elem_out_src.push_str(
            "mut elem-out = None\n\
             do\n\
                 effect Secret\n\
                 boom = () -> Secret ()\n\
                 record Local-Gate = { tag :: Int }\n\
                 impl Accepts for [E64, (Local-Gate, Int)] do accepts = _ _ -> true end\n\
                 impl Accepts for [Local-Gate, (() -> () can Secret, Int)] do accepts = _ _ -> true end\n",
        );
        for i in 0..=66 {
            elem_out_src.push_str(&format!("    mut c{} = None\n", i));
        }
        elem_out_src.push_str("    leak = () -> do\n        r0 = get-opt c0\n");
        for i in 1..=66 {
            elem_out_src.push_str(&format!(
                "        u{i} = get-opt c{i}\n        _ = u{i} ~~ r{prev}\n        r{i} = u{i}.0\n",
                i = i,
                prev = i - 1
            ));
        }
        elem_out_src.push_str(
            "        elem-out := Some r66\n\
                     0\n\
                 end\n\
                 c0 := Some (E0 { tag = 0 })\n\
                 0\n\
             end\n",
        );
        let err_elem_out = check_err_msg(&elem_out_src);
        assert!(
            err_elem_out.contains("escapes its declaring scope"),
            "R4-B-CRIT-1 66-step u66.0 -> elem-out local effect escape must be rejected, got:\n{}",
            err_elem_out
        );
    }

    // 4. [R4-A-HIGH-2] `drain_contract_wanted_frame` must gate smartmatch value-equality
    //    fallback on `trait Eq` (both deferred `pair.0 ~~ x.0` and unbound fallback `pair.0 ~~ y`)
    //    and honor custom `impl Eq` inside `where` contracts.
    {
        // 4a. Exact Panel A R4 repro: sealed opaque `m.Secret` via deferred `pair.0 ~~ x.0`
        let err_opaque_ti = check_err_msg(
            r#"
m = module do
    @pub { Secret, mk-secret }
    opaque record Secret = { raw :: Int }
    mk-secret = n -> Secret { raw = n }
end
use m.{ Secret }

type Bad-Contract = (Secret, Int) where pair -> do
    mut xcell = []
    check = () -> match xcell do
        | [x] -> pair.0 ~~ x.0
        | _ -> false
    end
    xcell := [pair]
    check ()
end
0
"#,
        );
        assert!(
            err_opaque_ti.contains("Eq") || err_opaque_ti.contains("No `impl`"),
            "R4-A-HIGH-2 deferred `pair.0 ~~ x.0` on sealed opaque Secret inside `where` contract must fail with missing Eq, got:\n{}",
            err_opaque_ti
        );

        // 4b. Unbound RHS hitting `drain_contract_wanted_frame`'s fallback loop directly
        let err_opaque_fallback = check_err_msg(
            r#"
m = module do
    @pub { Secret, mk-secret }
    opaque record Secret = { raw :: Int }
    mk-secret = n -> Secret { raw = n }
end
use m.{ Secret }

type Bad-Fallback-Contract = (Secret, Int) where pair -> do
    mut ycell = []
    match ycell do
        | [y] -> pair.0 ~~ y
        | _ -> false
    end
end
0
"#,
        );
        assert!(
            err_opaque_fallback.contains("Eq") || err_opaque_fallback.contains("No `impl`"),
            "R4-A-HIGH-2 unbound `pair.0 ~~ y` fallback on sealed opaque Secret inside `where` contract must fail with missing Eq, got:\n{}",
            err_opaque_fallback
        );

        // 4c. Custom `impl Eq` on `~~` inside a `where` contract must invoke the custom `Eq` impl.
        let custom_contract_out = eval_ok(
            r#"
record Ci = { raw :: String }
impl Eq for Ci do
    eq = a b -> str-lower a.raw == str-lower b.raw
end

type Ci-Same = (Ci, Ci) where pair -> do
    mut xcell = []
    check = () -> match xcell do
        | [x] -> pair.0 ~~ x.0
        | _ -> false
    end
    xcell := [(pair.1, 0)]
    check ()
end

check-pair = (p :: Ci-Same) -> true

ok-res = check-pair (Ci { raw = "hello" }, Ci { raw = "HELLO" })
bad-res = handle (check-pair (Ci { raw = "hello" }, Ci { raw = "world" })) with k do
    | raise :std/contract-failed _ -> false
end
(ok-res, bad-res)
"#,
        );
        assert_eq!(
            custom_contract_out,
            Data::tuple(vec![Data::Boolean(true), Data::Boolean(false)]),
            "R4-A-HIGH-2 custom `impl Eq` on deferred `~~` inside `where` contract must execute custom Eq"
        );
    }

    // 5. [R4-A-HIGH-1] Huge sealed `opaque record Bomb` checked under `==` / union
    //    backtracking completes quickly without cloning `RecordDef`, and huge non-opaque
    //    `record Bomb` stays bounded within `unify_steps`.
    {
        let mut fields = String::new();
        for i in 0..150 {
            fields.push_str(&format!("        f{} :: (Int, String, Bool),\n", i));
        }
        let sealed_bomb_src = format!(
            "m = module do\n\
                 @pub {{ Bomb }}\n\
                 opaque record Bomb = {{\n{fields}    }}\n\
             end\n\
             use m.{{ Bomb }}\n\
             cmp :: Bomb -> Bomb -> Bool\n\
             cmp = a b -> a == b\n",
            fields = fields
        );
        let t0 = Instant::now();
        let err = check_err_msg(&sealed_bomb_src);
        assert!(
            t0.elapsed().as_secs() < 5,
            "R4-A-HIGH-1 sealed opaque Bomb Eq rejection took {:?}",
            t0.elapsed()
        );
        assert!(
            err.contains("Eq") || err.contains("No `impl`"),
            "R4-A-HIGH-1 sealed opaque Bomb must fail with missing Eq, got:\n{}",
            err
        );
    }
}

#[test]
fn audit_r8_shadowed_non_canonical_eq_trait_isolation() {
    // 1. Panel B Failure Path A: compound nominal record, map, tuple, list,
    //    transparent alias, and smartmatch under shadowed
    //    `trait Eq[a] = do eq :: a -> a -> String end` must evaluate to `Bool`
    //    via structural `Eq`, never `"FORGED_BOOL"`.
    let path_a_src = r#"
trait Eq[a] = do
    eq :: a -> a -> String
end

record Box = { x :: Int }
record Holder[t] = { a :: t }
type Wrap = Box

impl Eq for Box do
    eq = _ _ -> "FORGED_BOOL"
end

b1 = Box { x = 1 }
b1b = Box { x = 1 }
b2 = Box { x = 2 }
w1 :: Wrap = b1
w1b :: Wrap = b1b
w2 :: Wrap = b2

(
    b1 == b1b,
    b1 != b2,
    Holder { a = b1 } == Holder { a = b1b },
    Holder { a = b1 } != Holder { a = b2 },
    { :a b1 } == { :a b1b },
    { :a b1 } != { :a b2 },
    (1, b1) == (1, b1b),
    (1, b1) != (1, b2),
    [b1] == [b1b],
    w1 == w1b,
    w1 != w2,
    b1 ~~ b1b,
    Holder { a = b1 } ~~ Holder { a = b1b },
)
"#;
    assert_eq!(
        eval_ok(path_a_src),
        Data::tuple(vec![Data::Boolean(true); 13]),
        "R8-B-CRIT-1 Path A: compound/alias/smartmatch `==`/`!=`/`~~` must use structural Eq and ignore non-canonical shadowed impl Eq"
    );

    // 2a. Shadowed impure `trait Eq[a] = do eq :: a -> a -> Bool can Boom end`:
    //     `==` must stay pure and never execute undeclared `Boom`.
    let impure_eq_src = r#"
effect Boom
trait Eq[a] = do
    eq :: a -> a -> Bool can Boom
end
record Box = { x :: Int }
record Holder[t] = { item :: t }
impl Eq for Box do
    eq = _ _ -> do
        Boom ()
        false
    end
end

pure-check :: Box -> Box -> (Bool, Bool, Bool)
pure-check = a b -> (a == b, Holder { item = a } == Holder { item = b }, (1, a) == (1, b))

pure-check (Box { x = 1 }) (Box { x = 1 })
"#;
    assert_eq!(
        eval_ok(impure_eq_src),
        Data::tuple(vec![Data::Boolean(true); 3]),
        "R8-B-CRIT-1 impure shadowed trait Eq must never run Boom during =="
    );

    // 2b. Shadowed `trait Eq[a] = do nope :: a -> Int end` (missing `eq` field):
    //     `==` must never crash looking up field `eq` on the shadowed impl dict.
    let missing_eq_field_src = r#"
trait Eq[a] = do
    nope :: a -> Int
end
record Box = { x :: Int }
record Holder[t] = { a :: t }
impl Eq for Box do
    nope = b -> b.x
end
b1 = Box { x = 1 }
b2 = Box { x = 1 }
(b1 == b2, Holder { a = b1 } == Holder { a = b2 }, (1, b1) == (1, b2), nope b1 == 1)
"#;
    assert_eq!(
        eval_ok(missing_eq_field_src),
        Data::tuple(vec![Data::Boolean(true); 4]),
        "R8-B-CRIT-1 shadowed trait Eq without eq method must not crash on =="
    );

    // 3a. Generic `f :: Eq[a] => a -> Bool` under shadowed non-canonical `trait Eq`
    //     must be rejected statically (never accepting a non-canonical GivenDict).
    let generic_given_bad = r#"
trait Eq[a] = do
    eq :: a -> a -> String
end
record Holder[t] = { a :: t }
f :: Eq[a] => a -> Bool
f = x -> Holder { a = x } == Holder { a = x }
f
"#;
    let given_err = check_err_msg(generic_given_bad);
    assert!(
        given_err.contains("Eq"),
        "R8-B-CRIT-1 generic f :: Eq[a] => a -> Bool under non-canonical Eq must fail statically, got:\n{}",
        given_err
    );

    // 3b. Aliased non-canonical `Eq` imported from a module must not forge `GivenDict`
    //     even when surface `trait Eq` is the canonical prelude trait.
    let aliased_given_bad = r#"
m = module do
    @pub { Eq }
    trait Eq[a] = do
        eq :: a -> a -> String
    end
end
use m.{ Eq as Bad-Eq }
record Holder[t] = { a :: t }
f :: Bad-Eq[a] => a -> Bool
f = x -> Holder { a = x } == Holder { a = x }
f
"#;
    let aliased_err = check_err_msg(aliased_given_bad);
    assert!(
        aliased_err.contains("Eq"),
        "R8-B-CRIT-1 aliased Bad-Eq[a] given must not satisfy canonical ==, got:\n{}",
        aliased_err
    );

    // 3c. ActiveSelfImpl of a non-canonical shadowed `impl Eq` must not hijack `==`
    //     inside its own method body.
    let self_impl_src = r#"
trait Eq[a] = do
    eq :: a -> a -> String
end
record Box = { x :: Int }
impl Eq for Box do
    eq = a b -> if a == b do "SAME" else "DIFF" end
end
(eq (Box { x = 1 }) (Box { x = 1 }), eq (Box { x = 1 }) (Box { x = 2 }))
"#;
    assert_eq!(
        eval_ok(self_impl_src),
        Data::tuple(vec![
            Data::String("SAME".into()),
            Data::String("DIFF".into()),
        ]),
        "R8-B-CRIT-1 non-canonical ActiveSelfImpl must not hijack == inside its own body"
    );

    // 4a. Panel B Failure Path B: deferred `res = x == x` followed by same-scope
    //     non-canonical `trait Eq` + `impl Eq for Box` + `_ :: Box = x`.
    let path_b_fn_src = r#"
record Box = { x :: Int }
f = x -> do
    res = x == x
    trait Eq[a] = do
        eq :: a -> a -> String
    end
    impl Eq for Box do
        eq = _ _ -> "FORGED_BOOL"
    end
    _ :: Box = x
    res
end
f (Box { x = 1 })
"#;
    assert_eq!(
        eval_ok(path_b_fn_src),
        Data::Boolean(true),
        "R8-B-CRIT-1 Path B (function scope): deferred x == x must ignore later non-canonical impl Eq"
    );

    // 4b. Panel B Failure Path B (top-level `mut slot` variant).
    let path_b_top_src = r#"
record Box = { x :: Int }
mut slot = None
check = () -> match slot do
    | Some x -> x == x
    | None -> false
end
trait Eq[a] = do
    eq :: a -> a -> String
end
impl Eq for Box do
    eq = _ _ -> "FORGED_BOOL"
end
slot := Some (Box { x = 1 })
check ()
"#;
    assert_eq!(
        eval_ok(path_b_top_src),
        Data::Boolean(true),
        "R8-B-CRIT-1 Path B (top-level mut slot): deferred x == x must ignore later non-canonical impl Eq"
    );

    // 4c. Outer canonical custom `impl Eq` MUST remain honored even when a nested
    //     scope shadows `trait Eq` non-canonically (and defines a non-canonical
    //     `impl Eq` for another type), for both direct and deferred comparisons.
    let preserve_outer_custom_eq_src = r#"
record Ci = { raw :: String }
record Other = { n :: Int }
record Holder[t] = { v :: t }
impl Eq for Ci do
    eq = a b -> str-lower a.raw == str-lower b.raw
end

direct-and-compound = () -> do
    trait Eq[a] = do
        eq :: a -> a -> String
    end
    impl Eq for Other do
        eq = _ _ -> "FORGED_BOOL"
    end
    c1 = Ci { raw = "Hello" }
    c2 = Ci { raw = "HELLO" }
    c3 = Ci { raw = "world" }
    o1 = Other { n = 7 }
    (
        c1 == c2,
        c1 != c3,
        Holder { v = c1 } == Holder { v = c2 },
        (1, c1) == (1, c2),
        o1 == Other { n = 7 },
        eq o1 o1 == "FORGED_BOOL",
    )
end

deferred-outer = x -> do
    res = x == Ci { raw = "HELLO" }
    trait Eq[a] = do
        eq :: a -> a -> String
    end
    impl Eq for Other do
        eq = _ _ -> "FORGED_BOOL"
    end
    _ :: Ci = x
    res
end

(direct-and-compound (), deferred-outer (Ci { raw = "hello" }))
"#;
    assert_eq!(
        eval_ok(preserve_outer_custom_eq_src),
        Data::tuple(vec![
            Data::tuple(vec![Data::Boolean(true); 6]),
            Data::Boolean(true),
        ]),
        "R8-B-CRIT-1 outer canonical custom impl Eq must be preserved under nested non-canonical trait Eq shadow"
    );

    // 5a. Cross-module (inline module): module `m` shadows `trait Eq` non-canonically,
    //     defines `impl Eq for Box`, exports `Box`; consumer under prelude canonical `Eq`
    //     must never invoke `m`'s non-canonical `String`-returning `impl Eq`.
    let cross_mod_inline_src = r#"
m = module do
    @pub { Box }
    trait Eq[a] = do
        eq :: a -> a -> String
    end
    record Box = { x :: Int }
    impl Eq for Box do
        eq = _ _ -> "FORGED_BOOL"
    end
end
use m.{ Box }
record Holder[t] = { a :: t }
b1 = Box { x = 1 }
b1b = Box { x = 1 }
b2 = Box { x = 2 }
(b1 == b1b, b1 != b2, Holder { a = b1 } == Holder { a = b1b }, [b1] == [b1b])
"#;
    assert_eq!(
        eval_ok(cross_mod_inline_src),
        Data::tuple(vec![Data::Boolean(true); 4]),
        "R8-B-CRIT-1 cross-module inline import must never invoke non-canonical String-returning impl Eq"
    );

    // 5b. Cross-module (separate compilation with `ModuleCache` / `PortableImplDef`):
    //     verifies `PortableImplDef::has_canonical_eq_sig` survives separate compilation.
    let shadow_mod_src = r#"
@pub { Box }
trait Eq[a] = do
    eq :: a -> a -> String
end
record Box = { x :: Int }
impl Eq for Box do
    eq = _ _ -> "FORGED_BOOL"
end
"#;
    let consumer_src = r#"
use shadow.{ Box }
record Holder[t] = { a :: t }
b1 = Box { x = 1 }
b1b = Box { x = 1 }
b2 = Box { x = 2 }
(b1 == b1b, b1 != b2, Holder { a = b1 } == Holder { a = b1b }, (1, b1) == (1, b1b), [b1] == [b1b])
"#;
    let sep_root = Module::from_parts(
        Source::named(consumer_src, "main.kk"),
        vec![Module::from_parts(Source::named(shadow_mod_src, "shadow.kk"), Vec::new())
            .with_name("shadow")],
    );
    let mut cache = ModuleCache::new();
    let mut host = Host::new();
    let bc = host
        .compile_module_bytecode_with_cache(&sep_root, &mut cache)
        .expect("separate compilation with non-canonical Eq module must succeed");
    assert_eq!(
        host.run_bytecode(bc)
            .expect("separately compiled consumer must evaluate cleanly"),
        Data::tuple(vec![Data::Boolean(true); 5]),
        "R8-B-CRIT-1 separate compilation must stamp PortableImplDef::has_canonical_eq_sig = false"
    );

    // 6. Positive control: calling `eq` directly by method name under the shadowed
    //    `trait Eq` still returns `"FORGED_BOOL" :: String` cleanly while `==` returns `Bool`.
    let positive_control_src = r#"
trait Eq[a] = do
    eq :: a -> a -> String
end
record Box = { x :: Int }
impl Eq for Box do
    eq = _ _ -> "FORGED_BOOL"
end
b1 = Box { x = 1 }
b2 = Box { x = 1 }
s :: String = eq b1 b2
ok :: Bool = b1 == b2
(s, ok)
"#;
    assert_eq!(
        eval_ok(positive_control_src),
        Data::tuple(vec![
            Data::String("FORGED_BOOL".into()),
            Data::Boolean(true),
        ]),
        "R8-B-CRIT-1 positive control: direct `eq` method call under shadowed trait Eq must still return FORGED_BOOL"
    );
}

#[test]
fn audit_r9_symmetric_eq_sig_filter_isolation() {
    // 1a. Non-canonical shadowed `trait Eq[a] = do eq :: a -> a -> String end`:
    //     direct `eq 1 2` (and `eq` on a plain record without a non-canonical impl)
    //     MUST be rejected statically — never borrowing prelude's canonical `impl Eq for Int`
    //     or structural `Eq` to forge a `String` from `Bool`.
    for (label, src) in [
        (
            "shadowed eq on Int",
            r#"
trait Eq[a] = do
    eq :: a -> a -> String
end
eq 1 2
"#,
        ),
        (
            "shadowed eq on plain record",
            r#"
trait Eq[a] = do
    eq :: a -> a -> String
end
record Plain = { x :: Int }
eq (Plain { x = 1 }) (Plain { x = 1 })
"#,
        ),
    ] {
        let err = check_err_msg(src);
        assert!(
            err.contains("No `impl` of trait `Eq`"),
            "{}: non-canonical eq must not borrow canonical/structural Eq, got:\n{}",
            label,
            err
        );
    }

    // 1b. Outer canonical custom `impl Eq for Ci` + inner non-canonical shadowed `trait Eq`:
    //     calling `eq` on `Ci` inside the inner scope MUST fail statically (never dispatching
    //     to the outer canonical `impl Eq`), while `==` STILL invokes the outer canonical `impl Eq`.
    let outer_canon_vs_inner_noncanon_err = check_err_msg(
        r#"
record Ci = { raw :: String }
impl Eq for Ci do
    eq = a b -> str-lower a.raw == str-lower b.raw
end
f = () -> do
    trait Eq[a] = do
        eq :: a -> a -> String
    end
    eq (Ci { raw = "a" }) (Ci { raw = "b" })
end
f ()
"#,
    );
    assert!(
        outer_canon_vs_inner_noncanon_err.contains("No `impl` of trait `Eq`"),
        "inner non-canonical eq must reject outer canonical impl Eq for Ci, got:\n{}",
        outer_canon_vs_inner_noncanon_err
    );

    // 1c. Canonical `GivenDict` (`f :: Eq[a] => a -> String`) in a canonical `Eq` scope
    //     MUST NOT satisfy an imported non-canonical `eq`.
    let canon_given_for_noncanon_err = check_err_msg(
        r#"
m = module do
    @pub { Eq, eq }
    trait Eq[a] = do
        eq :: a -> a -> String
    end
end
use m.{ eq }
f :: Eq[a] => a -> String
f = x -> eq x x
f
"#,
    );
    assert!(
        canon_given_for_noncanon_err.contains("Eq"),
        "canonical GivenDict must not satisfy non-canonical m.eq, got:\n{}",
        canon_given_for_noncanon_err
    );

    // 1d. Canonical `ActiveSelfImpl` inside a canonical `impl Eq` body MUST NOT satisfy
    //     an imported non-canonical `m.eq`.
    let canon_self_for_noncanon_err = check_err_msg(
        r#"
m = module do
    @pub { Eq, eq }
    trait Eq[a] = do
        eq :: a -> a -> String
    end
end
record Box = { x :: Int }
impl Eq for Box do
    eq = a b -> do
        _ :: String = m.eq a b
        true
    end
end
Box { x = 1 } == Box { x = 1 }
"#,
    );
    assert!(
        canon_self_for_noncanon_err.contains("No `impl` of trait `Eq`"),
        "canonical ActiveSelfImpl must not satisfy non-canonical m.eq, got:\n{}",
        canon_self_for_noncanon_err
    );

    // 1e. Exported polymorphic function with non-canonical `Eq` bound (`f = x -> eq x x`):
    //     calling `f 1` in a canonical consumer MUST fail statically — both inline and
    //     across separate compilation (`ModuleCache`).
    let inline_poly_noncanon_err = check_err_msg(
        r#"
m = module do
    @pub { f }
    trait Eq[a] = do
        eq :: a -> a -> String
    end
    f = x -> eq x x
end
use m.{ f }
f 1
"#,
    );
    assert!(
        inline_poly_noncanon_err.contains("No `impl` of trait `Eq`"),
        "inline exported non-canonical polymorphic fn must reject Int, got:\n{}",
        inline_poly_noncanon_err
    );

    let sep_noncanon_mod = r#"
@pub { f, Box, Wrap, eq }
trait Eq[a] = do
    eq :: a -> a -> String
end
record Box = { x :: Int }
record Wrap[a] = { v :: a }
impl Eq for Box do
    eq = _ _ -> "SEP_NONCANON"
end
impl Eq[a] => Eq for Wrap[a] do
    eq = a b -> eq a.v b.v
end
f = x -> eq x x
"#;
    let sep_bad_direct = Module::from_parts(
        Source::named("use noncanon.{ f }\nf 1\n", "main.kk"),
        vec![Module::from_parts(Source::named(sep_noncanon_mod, "noncanon.kk"), Vec::new())
            .with_name("noncanon")],
    );
    let mut cache = ModuleCache::new();
    let mut host = Host::new();
    let sep_direct_err = host
        .compile_module_bytecode_with_cache(&sep_bad_direct, &mut cache)
        .expect_err("separately compiled non-canonical poly fn must reject Int")
        .to_string();
    assert!(
        sep_direct_err.contains("No `impl` of trait `Eq`"),
        "separate compilation non-canonical poly fn error mismatch:\n{}",
        sep_direct_err
    );

    // 1j (separate compilation): constrained non-canonical `impl Eq[a] => Eq for Wrap[a]`
    //     must propagate `NonCanonicalOnly` to its sub-constraint `Eq[a]` across modules,
    //     rejecting `Wrap[Int]` while succeeding for `Wrap[Box]`.
    let sep_bad_sub = Module::from_parts(
        Source::named("use noncanon.{ eq, Wrap }\neq (Wrap { v = 1 }) (Wrap { v = 1 })\n", "main.kk"),
        vec![Module::from_parts(Source::named(sep_noncanon_mod, "noncanon.kk"), Vec::new())
            .with_name("noncanon")],
    );
    let sep_sub_err = host
        .compile_module_bytecode_with_cache(&sep_bad_sub, &mut cache)
        .expect_err("separately compiled non-canonical impl Eq[a] => Eq for Wrap[a] must reject Wrap[Int]")
        .to_string();
    assert!(
        sep_sub_err.contains("No `impl` of trait `Eq`"),
        "separate compilation non-canonical sub-constraint error mismatch:\n{}",
        sep_sub_err
    );

    let sep_good_sub = Module::from_parts(
        Source::named(
            "use noncanon.{ f, eq, Box, Wrap }\n(f (Box { x = 1 }), eq (Wrap { v = Box { x = 1 } }) (Wrap { v = Box { x = 2 } }), Wrap { v = Box { x = 1 } } == Wrap { v = Box { x = 1 } })\n",
            "main.kk",
        ),
        vec![Module::from_parts(Source::named(sep_noncanon_mod, "noncanon.kk"), Vec::new())
            .with_name("noncanon")],
    );
    let bc_good_sub = host
        .compile_module_bytecode_with_cache(&sep_good_sub, &mut cache)
        .expect("separately compiled Wrap[Box] positive control must compile");
    assert_eq!(
        host.run_bytecode(bc_good_sub)
            .expect("separately compiled Wrap[Box] positive control must run"),
        Data::tuple(vec![
            Data::String("SEP_NONCANON".into()),
            Data::String("SEP_NONCANON".into()),
            Data::Boolean(true),
        ]),
        "separate compilation must keep non-canonical eq and canonical == cleanly isolated"
    );

    // 1f & 1i. Polymorphic canonical `same = x y -> x == y` called from scopes with:
    //          (i) non-canonical `trait Eq` + `impl Eq for Box`,
    //          (ii) effectful shadowed `trait Eq[a] can e`, and
    //          (iii) multi-param shadowed `trait Eq[a, b]` on 2-tuples.
    let poly_canon_under_shadows = r#"
same = x y -> x == y

test-str-shadow = () -> do
    trait Eq[a] = do
        eq :: a -> a -> String
    end
    record Box = { x :: Int }
    impl Eq for Box do
        eq = _ _ -> "FORGED"
    end
    b = Box { x = 1 }
    (same b b, eq b b == "FORGED")
end

test-eff-shadow = () -> do
    effect Boom
    trait Eq[a] can e = do
        eq :: a -> a -> String can e
    end
    record Box = { x :: Int }
    impl Eq for Box can Boom do
        eq = _ _ -> do
            Boom ()
            "BOOM"
        end
    end
    b = Box { x = 1 }
    (same 1 1, same b b, b == b)
end

test-multiparam-shadow = () -> do
    trait Eq[a, b] = do
        eq :: a -> b -> String
    end
    impl Eq for [Int, String] do
        eq = _ _ -> "PAIR"
    end
    (
        (1, 2) == (1, 2),
        (1, "a") == (1, "a"),
        same (1, "a") (1, "a"),
        eq 1 "a" == "PAIR",
    )
end

(test-str-shadow (), test-eff-shadow (), test-multiparam-shadow ())
"#;
    assert_eq!(
        eval_ok(poly_canon_under_shadows),
        Data::tuple(vec![
            Data::tuple(vec![Data::Boolean(true); 2]),
            Data::tuple(vec![Data::Boolean(true); 3]),
            Data::tuple(vec![Data::Boolean(true); 4]),
        ]),
        "canonical polymorphic == must remain isolated from string, effectful, and multi-param shadowed trait Eq"
    );

    // 1g. Aliased non-canonical `Eq` (`use m.{ Eq as Bad-Eq, eq, Box }`):
    //     positive control works on `Box`, negative control rejects `Int` and rejects `==`.
    let aliased_ok = r#"
m = module do
    @pub { Eq, eq, Box }
    trait Eq[a] = do
        eq :: a -> a -> String
    end
    record Box = { x :: Int }
    impl Eq for Box do
        eq = _ _ -> "ALIASED_OK"
    end
end
use m.{ Eq as Bad-Eq, eq, Box }
g :: Bad-Eq[a] => a -> String
g = x -> eq x x
(g (Box { x = 1 }), Box { x = 1 } == Box { x = 1 })
"#;
    assert_eq!(
        eval_ok(aliased_ok),
        Data::tuple(vec![
            Data::String("ALIASED_OK".into()),
            Data::Boolean(true),
        ])
    );

    let aliased_reject_int = check_err_msg(
        r#"
m = module do
    @pub { Eq, eq }
    trait Eq[a] = do
        eq :: a -> a -> String
    end
end
use m.{ Eq as Bad-Eq, eq }
g :: Bad-Eq[a] => a -> String
g = x -> eq x x
g 1
"#,
    );
    assert!(
        aliased_reject_int.contains("No `impl` of trait `Eq`"),
        "aliased Bad-Eq bound must not accept prelude canonical impl Eq for Int, got:\n{}",
        aliased_reject_int
    );

    // 1h. Cross-module effectful shadowed `trait Eq[a] can e`:
    //     pure-bound `f :: Eq[a] => a -> String` MUST reject impure `impl Eq for Box can Boom`
    //     even when called from a consumer whose surface `trait Eq` is prelude's pure trait,
    //     while effect-polymorphic `g :: Eq[a] can e => a -> String can e` works inside `handle Boom`.
    let cross_mod_eff_pure_reject = check_err_msg(
        r#"
m = module do
    @pub { Eq, eq, f, Box, Boom }
    effect Boom
    trait Eq[a] can e = do
        eq :: a -> a -> String can e
    end
    record Box = { x :: Int }
    impl Eq for Box can Boom do
        eq = _ _ -> do
            Boom ()
            "BOOM"
        end
    end
    f :: Eq[a] => a -> String
    f = x -> eq x x
end
use m.{ f, Box }
f (Box { x = 1 })
"#,
    );
    assert!(
        cross_mod_eff_pure_reject.contains("Boom") || cross_mod_eff_pure_reject.contains("effect"),
        "pure non-canonical Eq bound must reject impure impl Eq can Boom across modules, got:\n{}",
        cross_mod_eff_pure_reject
    );

    let cross_mod_eff_handled_ok = r#"
m = module do
    @pub { Eq, eq, g, Box, Boom }
    effect Boom
    trait Eq[a] can e = do
        eq :: a -> a -> String can e
    end
    record Box = { x :: Int }
    impl Eq for Box can Boom do
        eq = _ _ -> do
            Boom ()
            "BOOM_OK"
        end
    end
    g :: Eq[a] can e => a -> String can e
    g = x -> eq x x
end
use m.{ g, Box, Boom }
handle (g (Box { x = 1 })) with k do
    | Boom () -> k.resume ()
end
"#;
    assert_eq!(
        eval_ok(cross_mod_eff_handled_ok),
        Data::String("BOOM_OK".into()),
        "effect-polymorphic non-canonical Eq bound must propagate Boom and succeed when handled"
    );

    // 1j (canonical -> shadowed): canonical `impl Eq[a] => Eq for Wrap[a]` called inside a
    //     scope shadowing `trait Eq` non-canonically must keep `CanonicalOnly` on its sub-constraint.
    let canon_impl_sub_under_shadow = r#"
record Wrap[a] = { v :: a }
impl Eq[a] => Eq for Wrap[a] do
    eq = a b -> a.v == b.v
end
f = () -> do
    trait Eq[a] = do
        eq :: a -> a -> String
    end
    record Box = { x :: Int }
    impl Eq for Box do
        eq = _ _ -> "FORGED"
    end
    w1 = Wrap { v = Box { x = 1 } }
    w2 = Wrap { v = Box { x = 1 } }
    w3 = Wrap { v = Box { x = 2 } }
    (w1 == w2, w1 != w3)
end
f ()
"#;
    assert_eq!(
        eval_ok(canon_impl_sub_under_shadow),
        Data::tuple(vec![Data::Boolean(true), Data::Boolean(true)]),
        "canonical impl Eq[a] => Eq for Wrap[a] must keep CanonicalOnly on its sub-constraint under shadowed trait Eq"
    );
}

#[test]
fn audit_r9_explicit_canonical_eq_impl_blocks_structural_fallback() {
    // 2a. Explicit constrained canonical `impl Mark[a] => Eq for Box[a]` MUST block
    //     Priority 2 structural `Eq` fallback whenever `Mark[Int]` is missing — for
    //     `==`, `!=`, `~~`, lists, tuples, and records — and surface `Mark` in the diagnostic.
    let base_decls = r#"
trait Mark[a] = do
    mark :: a -> Int
end
record Box[a] = { val :: a }
impl Mark[a] => Eq for Box[a] do
    eq = a b -> mark a.val == mark b.val
end
"#;
    for (label, expr) in [
        ("direct ==", "Box { val = 1 } == Box { val = 2 }"),
        ("direct !=", "Box { val = 1 } != Box { val = 2 }"),
        ("direct ~~", "Box { val = 1 } ~~ Box { val = 2 }"),
        ("list of Box", "[Box { val = 1 }] == [Box { val = 2 }]"),
        ("tuple with Box", "(1, Box { val = 1 }) == (1, Box { val = 2 })"),
        ("record with Box", "{ :b (Box { val = 1 }) } == { :b (Box { val = 2 }) }"),
    ] {
        let err = check_err_msg(&format!("{}\n{}\n", base_decls, expr));
        assert!(
            err.contains("Eq") && err.contains("Mark"),
            "{}: explicit canonical impl Eq head must block structural fallback and mention Mark, got:\n{}",
            label,
            err
        );
    }

    // 2b. Positive control: providing `impl Mark for Int` makes `Box[Int]` dispatch
    //     through the explicit custom `impl Eq` (mod-2 parity: `1` equals `3`), never structural.
    let with_mark_ok = format!(
        r#"{}
impl Mark for Int do
    mark = x -> x mod 2
end
(
    Box {{ val = 1 }} == Box {{ val = 3 }},
    Box {{ val = 1 }} != Box {{ val = 2 }},
    Box {{ val = 1 }} ~~ Box {{ val = 3 }},
    [Box {{ val = 1 }}] == [Box {{ val = 3 }}],
    (9, Box {{ val = 1 }}) == (9, Box {{ val = 3 }}),
)
"#,
        base_decls
    );
    assert_eq!(
        eval_ok(&with_mark_ok),
        Data::tuple(vec![Data::Boolean(true); 5]),
        "providing impl Mark for Int must dispatch through custom impl Eq for Box"
    );

    // 2c. `has_potential_impl_resolved` parity + polymorphic sub-constraint abstraction:
    //     (i) Top-level `Box { val = [] } == Box { val = [] }` with NO `impl Mark` in scope
    //         must report `No impl of trait Eq` (mentioning `Mark`), NOT `Ambiguous type`.
    let no_mark_empty_list_err = check_err_msg(&format!(
        "{}\nBox {{ val = [] }} == Box {{ val = [] }}\n",
        base_decls
    ));
    assert!(
        no_mark_empty_list_err.contains("No `impl` of trait `Eq`")
            && no_mark_empty_list_err.contains("Mark")
            && !no_mark_empty_list_err.contains("Ambiguous"),
        "missing Mark impl must not trigger spurious Ambiguous error via structural fallback, got:\n{}",
        no_mark_empty_list_err
    );

    //     (ii) Polymorphic `f = x y -> Box { val = x } == Box { val = y }` must abstract `Mark[a]`:
    //          fails on `Int` without `impl Mark for Int`, and uses custom parity when present.
    let poly_missing_mark_err = check_err_msg(&format!(
        "{}\nf = x y -> Box {{ val = x }} == Box {{ val = y }}\nf 1 3\n",
        base_decls
    ));
    assert!(
        poly_missing_mark_err.contains("Mark"),
        "polymorphic Box == Box must require Mark[Int], got:\n{}",
        poly_missing_mark_err
    );

    let poly_with_mark_ok = format!(
        r#"{}
f = x y -> Box {{ val = x }} == Box {{ val = y }}
impl Mark for Int do
    mark = x -> x mod 2
end
(f 1 3, not (f 1 2))
"#,
        base_decls
    );
    assert_eq!(
        eval_ok(&poly_with_mark_ok),
        Data::tuple(vec![Data::Boolean(true), Data::Boolean(true)]),
        "polymorphic Box == Box must abstract Mark and dispatch via custom impl Eq"
    );

    // 2d. Non-canonical shadowed `impl Mark[a] => Eq for Box[a]` MUST NOT block canonical
    //     structural `Eq` on `Box[Int]` when `Mark[Int]` is missing.
    let noncanon_does_not_block = r#"
trait Mark[a] = do
    mark :: a -> Int
end
trait Eq[a] = do
    eq :: a -> a -> String
end
record Box[a] = { val :: a }
impl Mark[a] => Eq for Box[a] do
    eq = _ _ -> "FORGED"
end
(Box { val = 1 } == Box { val = 1 }, Box { val = 1 } != Box { val = 2 })
"#;
    assert_eq!(
        eval_ok(noncanon_does_not_block),
        Data::tuple(vec![Data::Boolean(true), Data::Boolean(true)]),
        "non-canonical shadowed impl Mark[a] => Eq for Box[a] must not block canonical structural Eq"
    );

    // 2e. Cross-module separate compilation: exported canonical `impl Mark[a] => Eq for Box[a]`
    //     blocks structural fallback in consumer when `Mark[Int]` is missing, and dispatches
    //     custom `impl Eq` when consumer defines `impl Mark for Int`.
    let provider_src = r#"
@pub { Mark, mark, Box }
trait Mark[a] = do
    mark :: a -> Int
end
record Box[a] = { val :: a }
impl Mark[a] => Eq for Box[a] do
    eq = a b -> mark a.val == mark b.val
end
"#;
    let mut cache = ModuleCache::new();
    let mut host = Host::new();
    let consumer_missing = Module::from_parts(
        Source::named(
            "use prov.{ Box }\nBox { val = 1 } == Box { val = 2 }\n",
            "main.kk",
        ),
        vec![Module::from_parts(Source::named(provider_src, "prov.kk"), Vec::new())
            .with_name("prov")],
    );
    let sep_block_err = host
        .compile_module_bytecode_with_cache(&consumer_missing, &mut cache)
        .expect_err("exported canonical impl Mark[a] => Eq for Box[a] must block structural fallback")
        .to_string();
    assert!(
        sep_block_err.contains("Eq") && sep_block_err.contains("Mark"),
        "cross-module blocked structural fallback must mention Eq and Mark, got:\n{}",
        sep_block_err
    );

    let consumer_with_mark = Module::from_parts(
        Source::named(
            r#"
use prov.{ Mark, Box }
impl Mark for Int do
    mark = x -> x mod 2
end
(Box { val = 1 } == Box { val = 3 }, Box { val = 1 } != Box { val = 2 })
"#,
            "main.kk",
        ),
        vec![Module::from_parts(Source::named(provider_src, "prov.kk"), Vec::new())
            .with_name("prov")],
    );
    let bc_ok = host
        .compile_module_bytecode_with_cache(&consumer_with_mark, &mut cache)
        .expect("consumer with impl Mark for Int must compile");
    assert_eq!(
        host.run_bytecode(bc_ok)
            .expect("consumer with impl Mark for Int must run"),
        Data::tuple(vec![Data::Boolean(true), Data::Boolean(true)]),
        "cross-module custom impl Eq must run once consumer supplies impl Mark for Int"
    );

    // 2f. Type-only `use ci.{ Ci }` (lowering purely to `Base::TypeUse`) must still
    //     import `ci`'s exported `impl Eq for Ci` both inline and across separate compilation.
    let type_only_inline = r#"
ci = module do
    @pub { Ci }
    record Ci = { raw :: String }
    impl Eq for Ci do
        eq = a b -> str-lower a.raw == str-lower b.raw
    end
end
use ci.{ Ci }
(Ci { raw = "Hello" } == Ci { raw = "HELLO" }, Ci { raw = "Hello" } != Ci { raw = "world" })
"#;
    assert_eq!(
        eval_ok(type_only_inline),
        Data::tuple(vec![Data::Boolean(true), Data::Boolean(true)]),
        "inline type-only `use ci.{{ Ci }}` must import and dispatch `ci`'s custom `impl Eq for Ci`"
    );

    let ci_mod_src = r#"
@pub { Ci }
record Ci = { raw :: String }
impl Eq for Ci do
    eq = a b -> str-lower a.raw == str-lower b.raw
end
"#;
    let type_only_sep = Module::from_parts(
        Source::named(
            "use ci.{ Ci }\n(Ci { raw = \"Hello\" } == Ci { raw = \"HELLO\" }, Ci { raw = \"Hello\" } != Ci { raw = \"world\" })\n",
            "main.kk",
        ),
        vec![Module::from_parts(Source::named(ci_mod_src, "ci.kk"), Vec::new()).with_name("ci")],
    );
    let bc_ci = host
        .compile_module_bytecode_with_cache(&type_only_sep, &mut cache)
        .expect("separate type-only `use ci.{ Ci }` must compile");
    assert_eq!(
        host.run_bytecode(bc_ci)
            .expect("separate type-only `use ci.{ Ci }` must run"),
        Data::tuple(vec![Data::Boolean(true), Data::Boolean(true)]),
        "separate compilation type-only `use ci.{{ Ci }}` must import and dispatch `ci`'s custom `impl Eq for Ci`"
    );
}

#[test]
fn audit_r10_intersection_arm_eq_sig_filter_consistency() {
    // 1a. Panel A Exploit A: module exporting non-canonical `trait Eq[a] = do eq :: a -> a -> Int end`,
    //     stacked intersection `f :: Int -> Box -> Bool` / `f :: String -> Box -> Int` with shared local
    //     `helper` abstracting CanonicalOnly in arm 1 vs NonCanonicalOnly in arm 2.
    let panel_a_exploit_a_direct = r#"
record Box = { v :: Int }
m = module do
    @pub { Eq, eq }
    trait Eq[a] = do
        eq :: a -> a -> Int
    end
end
use m.{ Eq, eq }
impl Eq for Box do
    eq = _ _ -> 42
end
bad-eq = eq

f :: Int -> Box -> Bool
f :: String -> Box -> Int
f = tag x -> do
    helper = y -> if is-int tag do y == y else bad-eq y y end
    helper x
end
f "hi" (Box { v = 1 })
"#;
    let err = check_err_msg(panel_a_exploit_a_direct);
    assert!(
        err.contains("Conflicting trait dictionary parameters")
            || err.contains("Conflicting static dispatch"),
        "Panel A Exploit A (direct call) must fail intersection consistency, got:\n{}",
        err
    );

    let panel_a_exploit_a_split = r#"
record Box = { v :: Int }
m = module do
    @pub { Eq, eq }
    trait Eq[a] = do
        eq :: a -> a -> Int
    end
end
use m.{ Eq, eq }
impl Eq for Box do
    eq = _ _ -> 42
end
bad-eq = eq

f :: Int -> Box -> Bool
f :: String -> Box -> Int
f = tag x -> do
    helper = y -> if is-int tag do y == y else bad-eq y y end
    if is-int tag do helper x else helper x end
end
f "hi" (Box { v = 1 })
"#;
    let err_split = check_err_msg(panel_a_exploit_a_split);
    assert!(
        err_split.contains("Conflicting trait dictionary parameters")
            || err_split.contains("Conflicting static dispatch"),
        "Panel A Exploit A (branch-split call) must fail intersection consistency, got:\n{}",
        err_split
    );

    // 1b. Panel A Exploit B: `can Boom` effect-system bypass in `pure-fn :: () -> Bool`.
    for (label, sig_order) in [
        (
            "Int then String can Boom",
            "f :: Int -> Box -> Bool can ()\nf :: String -> Box -> Bool can Boom",
        ),
        (
            "String can Boom then Int",
            "f :: String -> Box -> Bool can Boom\nf :: Int -> Box -> Bool can ()",
        ),
    ] {
        let src = format!(
            r#"
effect Boom
record Box = {{ v :: Int }}
m = module do
    @pub {{ Eq, eq }}
    trait Eq[a] can e = do
        eq :: a -> a -> Bool can e
    end
end
use m.{{ Eq, eq }}
impl Eq for Box can Boom do
    eq = _ _ -> do
        _ = Boom ()
        true
    end
end

{}
f = tag x -> do
    helper = y -> if is-int tag do y == y else eq y y end
    if is-int tag do helper x else helper x end
end

pure-fn :: () -> Bool can ()
pure-fn = () -> f 1 (Box {{ v = 1 }})
pure-fn ()
"#,
            sig_order
        );
        let err_b = check_err_msg(&src);
        assert!(
            err_b.contains("Conflicting trait dictionary parameters")
                || err_b.contains("Conflicting static dispatch"),
            "Panel A Exploit B ({}) must fail statically, got:\n{}",
            label,
            err_b
        );
    }

    // 1c. Panel B Exploit: `f :: Int -> Bool` / `f :: Box -> String`, reversed
    //     `f :: Box -> String` / `f :: Int -> Bool`, parenthesized lambda ascription,
    //     deferred outer variable, and `multi` umbrella variant.
    let panel_b_header = r#"
record Box = { x :: Int }
trait Eq[a] = do
    eq :: a -> a -> String
end
impl Eq for Box do
    eq = _ _ -> "FORGED"
end
"#;

    let panel_b_fwd = format!(
        r#"{}
f :: Int -> Bool
f :: Box -> String
f = tag -> do
    helper = y -> if is-int tag do y == y else eq y y end
    if is-int tag do helper tag else helper tag end
end
(f 1, f (Box {{ x = 1 }}))
"#,
        panel_b_header
    );
    let err_fwd = check_err_msg(&panel_b_fwd);
    assert!(
        err_fwd.contains("Conflicting trait dictionary parameters")
            || err_fwd.contains("Conflicting static dispatch"),
        "Panel B Exploit (Int -> Bool / Box -> String) must fail statically, got:\n{}",
        err_fwd
    );

    let panel_b_rev = format!(
        r#"{}
f :: Box -> String
f :: Int -> Bool
f = tag -> do
    helper = y -> if is-int tag do y == y else eq y y end
    if is-int tag do helper tag else helper tag end
end
(f (Box {{ x = 1 }}), f 1)
"#,
        panel_b_header
    );
    let err_rev = check_err_msg(&panel_b_rev);
    assert!(
        err_rev.contains("Conflicting trait dictionary parameters")
            || err_rev.contains("Conflicting static dispatch"),
        "Panel B Exploit (reversed Box -> String / Int -> Bool) must fail statically, got:\n{}",
        err_rev
    );

    let panel_b_deferred = format!(
        r#"{}
outer = z -> do
    f :: Int -> Bool
    f :: Box -> String
    f = tag -> do
        helper = y -> if is-int tag do y == y else eq y y end
        helper z
    end
    f
end
outer
"#,
        panel_b_header
    );
    let err_def = check_err_msg(&panel_b_deferred);
    assert!(
        err_def.contains("Conflicting trait dictionary parameters")
            || err_def.contains("Conflicting static dispatch"),
        "Panel B deferred outer var variant must fail statically, got:\n{}",
        err_def
    );

    let panel_b_umbrella = format!(
        r#"{}
wrap :: multi
    | (a :: Int) -> do
        f :: Int -> Bool
        f :: Box -> String
        f = tag -> do
            helper = y -> if is-int tag do y == y else eq y y end
            if is-int tag do helper tag else helper tag end
        end
        f a
    end
    | (b :: Box) -> eq b b
wrap 1
"#,
        panel_b_header
    );
    let err_umb = check_err_msg(&panel_b_umbrella);
    assert!(
        err_umb.contains("Conflicting trait dictionary parameters")
            || err_umb.contains("Conflicting static dispatch"),
        "Panel B `multi` umbrella variant must fail statically, got:\n{}",
        err_umb
    );

    // 1d. Arity mismatch (2-param non-canonical `Eq[a, b]` vs 1-param canonical `Eq[a]`)
    //     and parenthesized lambda intersection ascription `(Int -> Bool) & (Box -> String)`.
    let arity_mismatch = r#"
trait Pair-Show[a, b] = do
    pair-show :: a -> b -> String
end
impl Pair-Show for [Int, Int] do
    pair-show = _ _ -> "pair"
end
trait Single-Show[a] = do
    single-show :: a -> String
end
impl Single-Show for String do
    single-show = s -> s
end
f :: Int -> String
f :: String -> String
f = tag -> do
    helper = y -> if is-int tag do pair-show y y else single-show y end
    if is-int tag do helper tag else helper tag end
end
f 1
"#;
    let err_arity = check_err_msg(arity_mismatch);
    assert!(
        err_arity.contains("Conflicting trait dictionary parameters")
            || err_arity.contains("Conflicting static dispatch"),
        "Conflicting trait bounds across intersection arms must fail statically, got:\n{}",
        err_arity
    );

    let eq_arity2_mismatch = r#"
record Box = { x :: Int }
trait Eq[a, b] = do
    eq2 :: a -> b -> String
end
impl Eq for [Box, Box] do
    eq2 = _ _ -> "pair-eq"
end
f :: Int -> Bool
f :: Box -> String
f = tag -> do
    helper = y -> if is-int tag do y == y else eq2 y y end
    if is-int tag do helper tag else helper tag end
end
f 1
"#;
    let err_eq_arity2 = check_err_msg(eq_arity2_mismatch);
    assert!(
        err_eq_arity2.contains("Conflicting trait dictionary parameters")
            || err_eq_arity2.contains("Conflicting static dispatch"),
        "2-param shadowed Eq[a, b] vs canonical 1-param Eq[a] must fail intersection consistency, got:\n{}",
        err_eq_arity2
    );

    let panel_b_ascribe = format!(
        r#"{}
f = (tag -> do
    helper = y -> if is-int tag do y == y else eq y y end
    if is-int tag do helper tag else helper tag end
end) :: (Int -> Bool) & (Box -> String)
f 1
"#,
        panel_b_header
    );
    let err_asc = check_err_msg(&panel_b_ascribe);
    assert!(
        err_asc.contains("Conflicting trait dictionary parameters")
            || err_asc.contains("Conflicting static dispatch"),
        "Lambda intersection ascription `(Int -> Bool) & (Box -> String)` must fail statically, got:\n{}",
        err_asc
    );
}

#[test]
fn audit_r10_overlapping_canonical_eq_impl_blocks_structural_fallback() {
    // 2a. Polymorphic generic record `Box[a]` with specialized `impl Eq for Box[Int]`:
    //     - unapplied `same-box` fails statically (never falls back to structural Eq),
    //     - explicit `Eq[a] => Box[a] -> Box[a] -> Bool` fails statically with overlap hint,
    //     - applying `same-box` to both `Box[Int]` and `Box[String]` fails statically,
    //     - applying `same-box` solely to `Box[Int]` evaluates to `(false, false)` (never `(true, false)`),
    //     - disjoint concrete `Box[String]` still succeeds structurally returning `true`.
    let box_decls = r#"
record Box[a] = { val :: a }
impl Eq for Box[Int] do
    eq = _ _ -> false
end
"#;

    let box_poly_unapplied = format!(
        "{}\nsame-box = (x :: Box[a]) (y :: Box[a]) -> x == y\nsame-box\n",
        box_decls
    );
    let err_box_unapp = check_err_msg(&box_poly_unapplied);
    assert!(
        err_box_unapp.contains("Eq"),
        "polymorphic same-box with overlapping impl Eq for Box[Int] must fail statically, got:\n{}",
        err_box_unapp
    );

    let box_poly_explicit = format!(
        "{}\nsame-box :: Eq[a] => Box[a] -> Box[a] -> Bool\nsame-box = x y -> x == y\nsame-box\n",
        box_decls
    );
    let err_box_exp = check_err_msg(&box_poly_explicit);
    assert!(
        err_box_exp.contains("Eq") && err_box_exp.contains("overlapping"),
        "explicit polymorphic same-box must report overlapping specialized impl Eq, got:\n{}",
        err_box_exp
    );

    let box_poly_both = format!(
        r#"{}
same-box = (x :: Box[a]) (y :: Box[a]) -> x == y
(same-box (Box {{ val = 1 }}) (Box {{ val = 1 }}), same-box (Box {{ val = "hi" }}) (Box {{ val = "hi" }}))
"#,
        box_decls
    );
    let _ = check_err_msg(&box_poly_both);

    let box_mono_int = format!(
        r#"{}
same-box = (x :: Box[a]) (y :: Box[a]) -> x == y
(same-box (Box {{ val = 1 }}) (Box {{ val = 1 }}), Box {{ val = 1 }} == Box {{ val = 1 }})
"#,
        box_decls
    );
    assert_eq!(
        eval_ok(&box_mono_int),
        Data::tuple(vec![Data::Boolean(false), Data::Boolean(false)]),
        "monomorphic Box[Int] call must use custom impl Eq and return (false, false), never (true, false)"
    );

    let box_disjoint_str = format!(
        "{}\nBox {{ val = \"hi\" }} == Box {{ val = \"hi\" }}\n",
        box_decls
    );
    assert_eq!(
        eval_ok(&box_disjoint_str),
        Data::Boolean(true),
        "disjoint Box[String] must still use structural Eq and return true"
    );

    // 2b. Polymorphic tuple `(a, b)` with specialized `impl Eq for (Int, Int)`:
    //     polymorphic helper rejected cleanly; disjoint `(String, String)` succeeds returning `true`.
    let tup_decls = r#"
impl Eq for (Int, Int) do
    eq = _ _ -> false
end
"#;
    let tup_poly_unapplied = format!(
        "{}\nsame-tup = (x :: (a, b)) (y :: (a, b)) -> x == y\nsame-tup\n",
        tup_decls
    );
    let err_tup_unapp = check_err_msg(&tup_poly_unapplied);
    assert!(
        err_tup_unapp.contains("Eq"),
        "polymorphic tuple helper overlapping impl Eq for (Int, Int) must fail statically, got:\n{}",
        err_tup_unapp
    );

    let tup_poly_explicit = format!(
        "{}\nsame-tup :: (Eq[a], Eq[b]) => (a, b) -> (a, b) -> Bool\nsame-tup = x y -> x == y\nsame-tup\n",
        tup_decls
    );
    let err_tup_exp = check_err_msg(&tup_poly_explicit);
    assert!(
        err_tup_exp.contains("Eq") && err_tup_exp.contains("overlapping"),
        "explicit polymorphic tuple helper must report overlapping specialized impl Eq, got:\n{}",
        err_tup_exp
    );

    let tup_disjoint = format!("{}\n(\"a\", \"b\") == (\"a\", \"b\")\n", tup_decls);
    assert_eq!(
        eval_ok(&tup_disjoint),
        Data::Boolean(true),
        "disjoint (String, String) tuple must still use structural Eq and return true"
    );

    // 2c. Rigid skolem inside constrained impl: `impl Eq[a] => Check for Box[a]` with
    //     `impl Eq for Box[Int]` in scope must be rejected cleanly.
    let skolem_overlap = format!(
        r#"{}
trait Check[a] = do
    check :: a -> Bool
end
impl Eq[a] => Check for Box[a] do
    check = b -> b == b
end
check (Box {{ val = 1 }})
"#,
        box_decls
    );
    let err_skolem = check_err_msg(&skolem_overlap);
    assert!(
        err_skolem.contains("Eq") && err_skolem.contains("overlapping"),
        "rigid skolem Box[a] inside impl Check must be blocked by overlapping impl Eq for Box[Int], got:\n{}",
        err_skolem
    );

    // 2d. Monomorphic deferred phantom record `Tag[a]`:
    //     - Monomorphic `t` (via `mk ()` or `mut t`): `r = t == t` BEFORE `_ :: Tag[Int] = t`
    //       must defer and resolve to `impl Eq for Tag[Int]`, producing `(false, false)`, never `(true, false)`.
    //     - Polymorphic `t = Tag { id = 1 }`: `r = t == t` has an unconstrained fresh `Tag[?a]`,
    //       so it is statically rejected as ambiguous rather than falling back structurally.
    let deferred_phantom_call = r#"
record Tag[a] = { id :: Int }
impl Eq for Tag[Int] do
    eq = _ _ -> false
end
mk = () -> Tag { id = 1 }
t = mk ()
r = t == t
_ :: Tag[Int] = t
(r, t == t)
"#;
    assert_eq!(
        eval_ok(deferred_phantom_call),
        Data::tuple(vec![Data::Boolean(false), Data::Boolean(false)]),
        "monomorphic deferred phantom Tag[?a] (via call) must wait for Tag[Int] and dispatch custom impl Eq producing (false, false)"
    );

    let deferred_phantom_mut = r#"
record Tag[a] = { id :: Int }
impl Eq for Tag[Int] do
    eq = _ _ -> false
end
mut t = Tag { id = 1 }
r = t == t
_ :: Tag[Int] = t
(r, t == t)
"#;
    assert_eq!(
        eval_ok(deferred_phantom_mut),
        Data::tuple(vec![Data::Boolean(false), Data::Boolean(false)]),
        "monomorphic deferred phantom Tag[?a] (via mut) must wait for Tag[Int] and dispatch custom impl Eq producing (false, false)"
    );

    let polymorphic_phantom = r#"
record Tag[a] = { id :: Int }
impl Eq for Tag[Int] do
    eq = _ _ -> false
end
t = Tag { id = 1 }
r = t == t
_ :: Tag[Int] = t
(r, t == t)
"#;
    let err_poly_phantom = check_err_msg(polymorphic_phantom);
    assert!(
        err_poly_phantom.contains("Ambiguous") && err_poly_phantom.contains("Eq"),
        "polymorphic unconstrained Tag[?a] must fail statically as Ambiguous, got:\n{}",
        err_poly_phantom
    );

    // 2e. Positive control: `Int | Box[String]` union equality with prelude `impl Eq for Int`
    //     AND user `impl Eq for Box[Int]` in scope must still compile and evaluate cleanly.
    let union_positive = format!(
        r#"{}
u1 :: Int | Box[String] = 7
u2 :: Int | Box[String] = 7
u3 :: Int | Box[String] = Box {{ val = "ok" }}
u4 :: Int | Box[String] = Box {{ val = "ok" }}
(u1 == u2, u3 == u4, u1 != u3)
"#,
        box_decls
    );
    assert_eq!(
        eval_ok(&union_positive),
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
        ]),
        "Int | Box[String] union equality must not be blocked by prelude impl Eq for Int or disjoint impl Eq for Box[Int]"
    );

    // 2f. Non-linear template variable `impl Eq for Pair[a, a]`:
    //     blocks both `Pair[a, b]` and `Pair[Int, String]` (which upcasts to
    //     `Pair[Int | String, Int | String]`), while `Pair[Int, Int]` dispatches to the
    //     custom impl and a genuinely disjoint `impl Eq for Pair[a, Int]` allows `Pair[Int, String]`.
    let nonlinear_decls = r#"
record Pair[a, b] = { fst :: a, snd :: b }
impl Eq for Pair[a, a] do
    eq = _ _ -> false
end
"#;
    let nonlinear_overlap = format!(
        "{}\nsame-pair :: (Eq[a], Eq[b]) => Pair[a, b] -> Pair[a, b] -> Bool\nsame-pair = x y -> x == y\nsame-pair\n",
        nonlinear_decls
    );
    let err_nl = check_err_msg(&nonlinear_overlap);
    assert!(
        err_nl.contains("Eq") && err_nl.contains("overlapping"),
        "Pair[a, b] must be blocked by overlapping non-linear impl Eq for Pair[a, a], got:\n{}",
        err_nl
    );

    let nonlinear_upcast_overlap = format!(
        "{}\nPair {{ fst = 1, snd = \"a\" }} == Pair {{ fst = 1, snd = \"a\" }}\n",
        nonlinear_decls
    );
    let err_nl_upcast = check_err_msg(&nonlinear_upcast_overlap);
    assert!(
        err_nl_upcast.contains("Eq") && err_nl_upcast.contains("overlapping"),
        "R14-B-HIGH-1 Pair[Int, String] must be blocked by overlapping impl Eq for Pair[a, a], got:\n{}",
        err_nl_upcast
    );

    let nonlinear_matching = format!(
        "{}\nPair {{ fst = 1, snd = 1 }} == Pair {{ fst = 1, snd = 1 }}\n",
        nonlinear_decls
    );
    assert_eq!(
        eval_ok(&nonlinear_matching),
        Data::Boolean(false),
        "matching Pair[Int, Int] uses custom impl Eq for Pair[a, a]"
    );

    let genuinely_disjoint = r#"
record Pair[a, b] = { fst :: a, snd :: b }
impl Eq for Pair[a, Int] do
    eq = _ _ -> false
end
(Pair { fst = 1, snd = "a" } == Pair { fst = 1, snd = "a" }, Pair { fst = 1, snd = 1 } == Pair { fst = 1, snd = 1 })
"#;
    assert_eq!(
        eval_ok(genuinely_disjoint),
        Data::tuple(vec![Data::Boolean(true), Data::Boolean(false)]),
        "disjoint Pair[Int, String] uses structural Eq while matching Pair[Int, Int] uses custom impl Eq for Pair[a, Int]"
    );
}

#[test]
fn audit_r10_import_module_impls_dedup_metered_and_session_noncanon_taint() {
    // 3. Repeated `use m.{ Box }` with many exported impls must be metered against `unify_steps`
    //    and fail closed cleanly once complexity budget is exceeded.
    let mut src = String::from("m = module do\n    @pub { Box");
    const IMPL_COUNT: usize = 60;
    for i in 0..IMPL_COUNT {
        src.push_str(&format!(", T{}", i));
    }
    src.push_str(" }\n    record Box = { x :: Int }\n");
    for i in 0..IMPL_COUNT {
        src.push_str(&format!(
            "    record T{} = {{ v :: Int }}\n    impl Eq for T{} do\n        eq = a b -> a.v == b.v\n    end\n",
            i, i
        ));
    }
    src.push_str("end\n");
    for _ in 0..80 {
        src.push_str("use m.{ Box }\n");
    }
    src.push_str("Box { x = 1 }\n");
    let err_budget = check_err_msg(&src);
    assert!(
        err_budget.contains("unification complexity limit"),
        "repeated type-only `use` importing many impls must hit unify_steps complexity cap, got:\n{}",
        err_budget
    );

    // 4. Session tainting for `EqSigFilter::NonCanonicalOnly` must never misread prelude's
    //    canonical `trait Eq` when deciding whether a binding carries an unpersisted session trait.
    let mut session = Session::with_prelude().expect("prelude session");
    session
        .eval_str(
            r#"
f = do
    trait Eq[a] = do
        eq :: a -> a -> String
    end
    g = x y -> eq x y
    g
end
"#,
        )
        .expect("turn 1: binding with local unpersisted non-canonical Eq bound evaluates");
    let err_next = session
        .eval_str("f 1 2")
        .expect_err("turn 2: using tainted binding with unpersisted non-canonical Eq bound must fail cleanly")
        .to_string();
    assert!(
        !err_next.is_empty(),
        "turn 2 must reject using unpersisted non-canonical Eq binding"
    );
}

#[test]
fn audit_r11_nested_intersection_bound_sym_propagation() {
    // 1a. Panel A Exploit A / Panel B: 0-vs-1 dict-param mismatch inside a nested
    //     stacked intersection (`g :: Int -> Bool` / `g :: Bool -> Bool`), tested in
    //     BOTH outer arm orders (`Int` then `String`, and `String` then `Int`).
    for (label, outer_sigs) in [
        (
            "stacked inner g, Int then String",
            "f :: Int -> Bool\nf :: String -> Bool",
        ),
        (
            "stacked inner g, String then Int",
            "f :: String -> Bool\nf :: Int -> Bool",
        ),
    ] {
        let src = format!(
            r#"
{}
f = tag -> do
    g :: Int -> Bool
    g :: Bool -> Bool
    g = x -> do
        helper = y -> if is-int tag do y == y else y == 1 end
        helper x
    end
    g 1
end
(f 1, f "hi")
"#,
            outer_sigs
        );
        let err = check_err_msg(&src);
        assert!(
            err.contains("Conflicting trait dictionary parameters")
                || err.contains("Conflicting static dispatch"),
            "R11-CRIT-1 ({}) must reject 0-vs-1 nested intersection mismatch statically, got:\n{}",
            label,
            err
        );
    }

    // 1b. Nested `multi` intersection (`g :: multi`) with 0-vs-1 dict-param mismatch
    //     in BOTH outer arm orders. Place literal `true` before `(x :: Int)` so the
    //     `multi` clauses are runtime-distinguishable and exercise nested bound tracking.
    for (label, outer_sigs) in [
        (
            "nested multi inner g, Int then String",
            "f :: Int -> Bool\nf :: String -> Bool",
        ),
        (
            "nested multi inner g, String then Int",
            "f :: String -> Bool\nf :: Int -> Bool",
        ),
    ] {
        let src = format!(
            r#"
{}
f = tag -> do
    g :: multi
        | true -> true
        | (x :: Int) -> do
            helper = y -> if is-int tag do y == y else y == 1 end
            helper x
        end
    g 1
end
(f 1, f "hi")
"#,
            outer_sigs
        );
        let err = check_err_msg(&src);
        assert!(
            err.contains("Conflicting trait dictionary parameters")
                || err.contains("Conflicting static dispatch"),
            "R11-CRIT-1 ({}) must reject 0-vs-1 nested `multi` mismatch statically, got:\n{}",
            label,
            err
        );
    }

    // 1c. Panel A Exploit B: nested `g :: multi` and stacked `g` wrapping 1-vs-1
    //     `CanonicalOnly` vs `NonCanonicalOnly` / `can Boom` effect bypass in BOTH arm orders.
    for (label, outer_sigs, inner_g) in [
        (
            "nested multi can Boom, Int then String",
            "f :: Int -> Box -> Bool can ()\nf :: String -> Box -> Bool can Boom",
            r#"
    g :: multi
        | 0 -> true
        | (b :: Box) -> do
            helper = y -> if is-int tag do y == y else eq y y end
            if is-int tag do helper b else helper b end
        end
"#,
        ),
        (
            "nested multi can Boom, String then Int",
            "f :: String -> Box -> Bool can Boom\nf :: Int -> Box -> Bool can ()",
            r#"
    g :: multi
        | 0 -> true
        | (b :: Box) -> do
            helper = y -> if is-int tag do y == y else eq y y end
            if is-int tag do helper b else helper b end
        end
"#,
        ),
        (
            "stacked inner g can Boom, Int then String",
            "f :: Int -> Box -> Bool can ()\nf :: String -> Box -> Bool can Boom",
            r#"
    g :: Box -> Bool can ()
    g :: Box -> Bool can Boom
    g = b -> do
        helper = y -> if is-int tag do y == y else eq y y end
        if is-int tag do helper b else helper b end
    end
"#,
        ),
    ] {
        let src = format!(
            r#"
effect Boom
record Box = {{ v :: Int }}
m = module do
    @pub {{ Eq, eq }}
    trait Eq[a] can e = do
        eq :: a -> a -> Bool can e
    end
end
use m.{{ Eq, eq }}
impl Eq for Box can Boom do
    eq = _ _ -> do
        _ = Boom ()
        true
    end
end

{}
f = tag x -> do
{}
    g x
end

pure-fn :: () -> Bool can ()
pure-fn = () -> f 1 (Box {{ v = 1 }})
pure-fn ()
"#,
            outer_sigs, inner_g
        );
        let err = check_err_msg(&src);
        assert!(
            err.contains("Conflicting trait dictionary parameters")
                || err.contains("Conflicting static dispatch")
                || err.contains("Intersection arm"),
            "R11-CRIT-1 ({}) must reject nested CanonicalOnly vs NonCanonicalOnly can Boom bypass statically, got:\n{}",
            label,
            err
        );
    }

    // 1d. 3-level nested intersections (`f -> g -> h -> helper`) with 0-vs-1 mismatch.
    let deep_nested_src = r#"
f :: Int -> Bool
f :: String -> Bool
f = tag -> do
    g :: Int -> Bool
    g :: Bool -> Bool
    g = x -> do
        h :: multi
            | true -> true
            | (z :: Int) -> do
                helper = y -> if is-int tag do y == y else y == 1 end
                helper z
            end
        h 1
    end
    g 1
end
f 1
"#;
    let err_deep = check_err_msg(deep_nested_src);
    assert!(
        err_deep.contains("Conflicting trait dictionary parameters")
            || err_deep.contains("Conflicting static dispatch"),
        "R11-CRIT-1 3-level nested intersection must propagate inner helper bounds and fail statically, got:\n{}",
        err_deep
    );

    // 1e. Positive controls: nested intersections where inner `helper` has identical
    //     0-param OR identical 1-param canonical `Eq` across all arms of `f` and `g`
    //     still compile and run cleanly.
    let positive_nested_src = r#"
f-mono :: Int -> Bool
f-mono :: String -> Bool
f-mono = tag -> do
    g :: Int -> Bool
    g :: Bool -> Bool
    g = x -> do
        helper = (y :: Int) -> y == 1
        if is-int x do helper x else x end
    end
    if is-int tag do g tag else g true end
end

f-poly :: Int -> Bool
f-poly :: String -> Bool
f-poly = tag -> do
    g :: multi
        | true -> true
        | (x :: Int) -> do
            helper = y -> y == y
            helper x
        end
    if is-int tag do g tag else g true end
end

(f-mono 1, f-mono "hi", f-poly 7, f-poly "ok")
"#;
    assert_eq!(
        eval_ok(positive_nested_src),
        Data::tuple(vec![Data::Boolean(true); 4]),
        "R11-CRIT-1 positive control: consistent 0-param and 1-param helpers inside nested intersections must compile and evaluate cleanly"
    );
}

#[test]
fn audit_r11_step4_overlap_more_recent_specialized_eq_impls() {
    // 2a. Coherence prevents overlapping `impl Eq for List[Int]`, `Option[Int]`, and
    //     `Queue[Int]` against prelude / `std.queue` generic impls at declaration time.
    for (label, src) in [
        (
            "List[Int] vs prelude List[a]",
            "impl Eq for List[Int] do eq = _ _ -> false end\n0",
        ),
        (
            "Option[Int] vs prelude Option[a]",
            "impl Eq for Option[Int] do eq = _ _ -> false end\n0",
        ),
        (
            "Queue[Int] vs std.queue Queue[a]",
            "use std.queue.{ Queue }\nimpl Eq for Queue[Int] do eq = _ _ -> false end\n0",
        ),
    ] {
        let err = check_err_msg(src);
        assert!(
            err.contains("Duplicate or overlapping"),
            "R11-A-HIGH-1 ({}) must reject overlapping impl at declaration time, got:\n{}",
            label,
            err
        );
    }

    // 2b. Nested container equality through Step 4 (`List[Box[a]]`, `Option[Box[a]]`,
    //     `Queue[Box[a]]`) with specialized `impl Eq for Box[Int]` blocks polymorphic
    //     wrappers while preserving disjoint `Box[String]` and specialized `Box[Int]`.
    let container_decls = r#"
use std.queue.{ Queue, from-list }
record Box[a] = { val :: a }
impl Eq for Box[Int] do
    eq = _ _ -> false
end
"#;
    for (label, expect_overlap_hint, body) in [
        (
            "List[Box[a]] explicit",
            true,
            "same :: Eq[a] => List[Box[a]] -> List[Box[a]] -> Bool\nsame = xs ys -> xs == ys\n0",
        ),
        (
            "List[Box[a]] unannotated",
            false,
            "same = (xs :: List[Box[a]]) (ys :: List[Box[a]]) -> xs == ys\n0",
        ),
        (
            "Option[Box[a]] explicit",
            true,
            "same :: Eq[a] => Option[Box[a]] -> Option[Box[a]] -> Bool\nsame = a b -> a == b\n0",
        ),
        (
            "Queue[Box[a]] explicit",
            true,
            "same :: Eq[a] => Queue[Box[a]] -> Queue[Box[a]] -> Bool\nsame = a b -> a == b\n0",
        ),
    ] {
        let src = format!("{}\n{}\n", container_decls, body);
        let err = check_err_msg(&src);
        assert!(
            err.contains("Eq") && (!expect_overlap_hint || err.contains("overlapping")),
            "R11-A-HIGH-1 ({}) must reject polymorphic container wrapping Box[a], got:\n{}",
            label,
            err
        );
    }

    let container_concrete = format!(
        r#"{}
bi = Box {{ val = 1 }}
bs = Box {{ val = "a" }}
qi = from-list [bi]
qs = from-list [bs]
(
    [bs] == [bs],
    [bi] == [bi],
    Some bs == Some bs,
    Some bi == Some bi,
    qs == qs,
    qi == qi,
)
"#,
        container_decls
    );
    assert_eq!(
        eval_ok(&container_concrete),
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
        ]),
        "R11-A-HIGH-1 disjoint List/Option/Queue of Box[String] must return true while Box[Int] uses custom Eq returning false"
    );
}

#[test]
fn audit_r11_never_and_collapsing_occurs_check_eq_overlap() {
    // 3a. Exact Panel B repro (`R11-B-HIGH-1`): `Maybe[Never]` constructed via narrowing
    //     (producing runtime `Empty` that upcasts to `Maybe[Int]`) must overlap
    //     `impl Eq for Maybe[Int]` instead of falling back to structural Eq.
    let maybe_decls = r#"
type Maybe[a] =
    | Empty
    | Just a
impl Eq for Maybe[Int] do
    eq = _ _ -> false
end
"#;
    let maybe_never_param_src = format!(
        "{}\neq-never :: Maybe[Never] -> Bool\neq-never = m -> m == m\n0\n",
        maybe_decls
    );
    let err_maybe_never = check_err_msg(&maybe_never_param_src);
    assert!(
        err_maybe_never.contains("Eq") && err_maybe_never.contains("overlapping"),
        "R11-B-HIGH-1 Maybe[Never] must be blocked by overlapping impl Eq for Maybe[Int], got:\n{}",
        err_maybe_never
    );

    let maybe_never_upcast_src = format!(
        r#"{}
coerce-and-cmp :: Maybe[Never] -> (Bool, Bool)
coerce-and-cmp = m -> do
    m2 :: Maybe[Int] = m
    (m == m, m2 == m2)
end
0
"#,
        maybe_decls
    );
    let err_maybe_upcast = check_err_msg(&maybe_never_upcast_src);
    assert!(
        err_maybe_upcast.contains("Eq") && err_maybe_upcast.contains("overlapping"),
        "R11-B-HIGH-1 Maybe[Never] upcastable to Maybe[Int] must be blocked by overlapping impl Eq for Maybe[Int], got:\n{}",
        err_maybe_upcast
    );

    let maybe_tuple_never_src = format!(
        "{}\neq-tup :: (Maybe[Never], Int) -> Bool\neq-tup = p -> p == p\n0\n",
        maybe_decls
    );
    let err_tup_never = check_err_msg(&maybe_tuple_never_src);
    assert!(
        err_tup_never.contains("Eq") && err_tup_never.contains("overlapping"),
        "R11-B-HIGH-1 (Maybe[Never], Int) must be blocked by overlapping impl Eq for Maybe[Int], got:\n{}",
        err_tup_never
    );

    // 3b. Under R15-B-HIGH-3, `Maybe[String]` shares `Empty` (`Maybe[Never]`) with
    //     `Maybe[Int]` and must be blocked by `impl Eq for Maybe[Int]`, while matching
    //     `Maybe[Int]`, dead-code `Never == Never`, and genuinely uninhabited-at-`Never`
    //     `Wrap[String]` vs `impl Eq for Wrap[Int]` still succeed cleanly.
    let maybe_str_overlap_src = format!(
        "{}\nms :: Maybe[String] = Empty\nms == ms\n",
        maybe_decls
    );
    let err_maybe_str = check_err_msg(&maybe_str_overlap_src);
    assert!(
        err_maybe_str.contains("Eq") && err_maybe_str.contains("overlapping"),
        "R15-B-HIGH-3 Maybe[String] shares Empty with Maybe[Int] and must be blocked, got:\n{}",
        err_maybe_str
    );

    let maybe_pos_src = format!(
        r#"{}
type Wrap[a] = | Wrap a
impl Eq for Wrap[Int] do
    eq = _ _ -> false
end
mi :: Maybe[Int] = Empty
dead-never :: Never -> Bool
dead-never = x -> x == x
(Wrap "a" == Wrap "a", mi == mi, Just 1 == Just 1)
"#,
        maybe_decls
    );
    assert_eq!(
        eval_ok(&maybe_pos_src),
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(false),
        ]),
        "R11-B-HIGH-1 / R15-B-HIGH-3 disjoint Wrap[String], matching Maybe[Int], and dead Never == Never must succeed"
    );

    // 3c. Exact Panel A repro (`R11-A-HIGH-2`): `Pair[a, a & not String]` must
    //     overlap non-linear `impl Eq for Pair[a, a]` because `Intersection` and
    //     `Neg` can collapse at `a = Int`.
    let pair_decls = r#"
record Pair[a, b] = { fst :: a, snd :: b }
impl Eq for Pair[a, a] do
    eq = _ _ -> false
end
"#;
    let pair_inter_src = format!(
        "{}\nsame-pair :: Eq[a] => Pair[a, a & not String] -> Pair[a, a & not String] -> Bool\nsame-pair = p1 p2 -> p1 == p2\n0\n",
        pair_decls
    );
    let err_pair_inter = check_err_msg(&pair_inter_src);
    assert!(
        err_pair_inter.contains("Eq") && err_pair_inter.contains("overlapping"),
        "R11-A-HIGH-2 Pair[a, a & not String] must be blocked by overlapping impl Eq for Pair[a, a], got:\n{}",
        err_pair_inter
    );

    // 3d. Alias collapse and Neg collapse variants against `impl Eq for Pair[a, a]`,
    //     plus positive control for genuinely disjoint `Pair[Int, String]`.
    let pair_alias_src = format!(
        r#"{}
type Narrow[t] = t & not String
same-alias :: Eq[a] => Pair[a, Narrow[a]] -> Pair[a, Narrow[a]] -> Bool
same-alias = p1 p2 -> p1 == p2
0
"#,
        pair_decls
    );
    let err_pair_alias = check_err_msg(&pair_alias_src);
    assert!(
        err_pair_alias.contains("Eq") && err_pair_alias.contains("overlapping"),
        "R11-A-HIGH-2 Pair[a, Narrow[a]] alias collapse must be blocked by overlapping impl Eq for Pair[a, a], got:\n{}",
        err_pair_alias
    );

    let pair_pos_src = format!(
        "{}\nPair {{ fst = 1, snd = \"a\" }} == Pair {{ fst = 1, snd = \"a\" }}\n",
        pair_decls
    );
    let err_pair_upcast = check_err_msg(&pair_pos_src);
    assert!(
        err_pair_upcast.contains("Eq") && err_pair_upcast.contains("overlapping"),
        "R14-B-HIGH-1 Pair[Int, String] under impl Eq for Pair[a, a] must be rejected due to Direction A union upcast, got:\n{}",
        err_pair_upcast
    );

    // Genuinely disjoint positive controls:
    // - `impl Eq for Pair[Int, String]` with `Pair[String, Int] == Pair[String, Int]`,
    // - `impl Eq for Pair[a, Int]` with `Pair[Int, String] == Pair[Int, String]`.
    let disjoint_concrete_src = r#"
record Pair[a, b] = { fst :: a, snd :: b }
impl Eq for Pair[Int, String] do
    eq = _ _ -> false
end
(Pair { fst = "a", snd = 1 } == Pair { fst = "a", snd = 1 }, Pair { fst = 1, snd = "a" } == Pair { fst = 1, snd = "a" })
"#;
    assert_eq!(
        eval_ok(disjoint_concrete_src),
        Data::tuple(vec![Data::Boolean(true), Data::Boolean(false)]),
        "R14-B-HIGH-1 disjoint Pair[String, Int] must use structural Eq while Pair[Int, String] uses custom impl Eq"
    );

    let disjoint_poly_src = r#"
record Pair[a, b] = { fst :: a, snd :: b }
impl Eq for Pair[a, Int] do
    eq = _ _ -> false
end
(Pair { fst = 1, snd = "a" } == Pair { fst = 1, snd = "a" }, Pair { fst = "a", snd = 1 } == Pair { fst = "a", snd = 1 })
"#;
    assert_eq!(
        eval_ok(disjoint_poly_src),
        Data::tuple(vec![Data::Boolean(true), Data::Boolean(false)]),
        "R14-B-HIGH-1 disjoint Pair[Int, String] must use structural Eq while Pair[String, Int] uses custom impl Eq for Pair[a, Int]"
    );
}

#[test]
fn audit_r11_eq_overlap_dos_bounds_and_import_metering() {
    use std::time::Instant;
    // 4a. [R11-A-HIGH-3] Panel A DoS pattern: K = 300 disjoint generic `impl Eq`s +
    //     a wide nested target type completes rapidly with zero `shift_vars` clone amplification.
    {
        let mut src = String::from("record Wrap[a] = { inner :: a }\n");
        for i in 0..300 {
            src.push_str(&format!(
                "record Box{i}[a] = {{ v :: a }}\nimpl Eq for Box{i}[a] do\n    eq = _ _ -> true\nend\n"
            ));
        }
        src.push_str(
            "type Wide[a] = (a, a, a, a, a, a, a, a)\n\
             type Wide2[a] = (Wide[a], Wide[a], Wide[a], Wide[a])\n\
             cmp :: Eq[a] => Wrap[Wide2[a]] -> Wrap[Wide2[a]] -> Bool\n\
             cmp = x y -> x == y\n\
             0\n",
        );
        let t0 = Instant::now();
        let res = typecheck_with_prelude(Source::source(&src));
        assert!(
            t0.elapsed().as_secs() < 5,
            "R11-A-HIGH-3 K=300 disjoint generic impl Eq + wide target took {:?}",
            t0.elapsed()
        );
        assert!(
            res.is_ok(),
            "R11-A-HIGH-3 disjoint Wrap[Wide2[a]] must typecheck cleanly without shift_vars DoS, got: {:?}",
            res.err()
        );
    }

    // 4b. [R11-A-HIGH-3] Wide union with bound variable + many same-head non-matching
    //     impls completes rapidly (or hits `unify_steps` cleanly) without heap amplification.
    {
        let mut src = String::from(
            "record Pair[a, b] = { fst :: a, snd :: b }\n\
             record Tag0 = { n :: Int }\n",
        );
        for i in 1..=20 {
            src.push_str(&format!("record Tag{i} = {{ n :: Int }}\n"));
        }
        for i in 1..=20 {
            src.push_str(&format!(
                "impl Eq for Pair[a, Tag{i}] do\n    eq = _ _ -> false\nend\n"
            ));
        }
        let mut union_ty = String::from("Tag0");
        for i in 1..=20 {
            union_ty.push_str(&format!(" | Tag{i}"));
        }
        src.push_str(&format!(
            "cmp :: Pair[{u}, Tag0] -> Pair[{u}, Tag0] -> Bool\n\
             cmp = p1 p2 -> p1 == p2\n\
             cmp\n",
            u = union_ty
        ));
        let t0 = Instant::now();
        let res = typecheck_with_prelude(Source::source(&src));
        assert!(
            t0.elapsed().as_secs() < 5,
            "R11-A-HIGH-3 wide union Eq overlap check took {:?}",
            t0.elapsed()
        );
        assert!(
            res.is_ok(),
            "R11-A-HIGH-3 disjoint Pair[Tag0 | ... | Tag20, Tag0] must typecheck fast and cleanly, got: {:?}",
            res.err()
        );
    }

    // 4c. [R11-A-HIGH-3] Repeated overlapping-head `impl Eq` checks expanding an alias
    //     propagate `RepWalkCtx` consumed steps into `unify_steps` and fail closed quickly.
    {
        let mut src = String::from(
            "type Big0[a] = (a, a, a, a)\n\
             type Big1[a] = (Big0[a], Big0[a], Big0[a], Big0[a])\n\
             type Big2[a] = (Big1[a], Big1[a], Big1[a], Big1[a])\n\
             type Big3[a] = (Big2[a], Big2[a], Big2[a], Big2[a])\n\
             record Pair[a, b] = { fst :: a, snd :: b }\n",
        );
        for i in 0..120 {
            src.push_str(&format!(
                "record K{i} = {{ x :: Int }}\n\
                 impl Eq for Pair[a, K{i}] do\n    eq = _ _ -> false\nend\n"
            ));
        }
        src.push_str(
            "record Target-K = { x :: Int }\n\
             cmp :: Pair[Big3[Int], Target-K] -> Pair[Big3[Int], Target-K] -> Bool\n\
             cmp = p1 p2 -> p1 == p2\n\
             cmp\n",
        );
        let t0 = Instant::now();
        let res = typecheck_with_prelude(Source::source(&src));
        assert!(
            t0.elapsed().as_secs() < 5,
            "R11-A-HIGH-3 repeated same-head Big3 Eq overlap took {:?}",
            t0.elapsed()
        );
        // Either succeeds rapidly within budget or hits unification complexity limit cleanly.
        if let Err(err) = res {
            let msg = err.to_string();
            assert!(
                msg.contains("complexity limit") || msg.contains("budget") || msg.contains("exceeded"),
                "expected clean complexity limit error when Big3 overlap exceeds budget, got:\n{}",
                msg
            );
        }
    }

    // 4d. [R11-A-LOW-2 / R11-B-LOW-1] `import_module_impls` pre-indexes `field_pats` once
    //     and meters `constraints` + `ModuleId::LOCAL` template comparisons cleanly.
    {
        let mut src = String::from("m = module do\n    @pub { ");
        for i in 0..40 {
            if i > 0 {
                src.push_str(", ");
            }
            src.push_str(&format!("v{i}, R{i}"));
        }
        src.push_str(" }\n");
        for i in 0..40 {
            src.push_str(&format!(
                "    v{i} = {i}\n    record R{i}[a] = {{ f :: a }}\n    impl Eq[a] => Eq for R{i}[a] do\n        eq = x y -> x.f == y.f\n    end\n"
            ));
        }
        src.push_str("end\nuse m.{ ");
        for i in 0..40 {
            if i > 0 {
                src.push_str(", ");
            }
            src.push_str(&format!("v{i}"));
        }
        src.push_str(" }\nv0 + v39\n");
        let t0 = Instant::now();
        assert_eq!(
            eval_ok(&src),
            Data::Integer(39),
            "R11-LOW-2 pre-indexed import_module_impls must preserve exact value and impl bindings"
        );
        assert!(
            t0.elapsed().as_secs() < 5,
            "R11-LOW-2 module import with 40 field_pats and 40 constrained impls took {:?}",
            t0.elapsed()
        );
    }
}

#[test]
fn audit_r12_eq_overlap_field_row_metering_and_occurs_precision() {
    use std::time::Instant;

    // 1. [R12-A-HIGH-1] Alias doubling chain (`R0..R10`, `2^10 = 1024` leaves /
    //    `2047` nodes) in 2-field record `impl Eq for { a_tag :: Int, z_payload :: R10 }`
    //    (closed and open) checked repeatedly against `{ a_tag :: String, z_payload :: Int }`
    //    completes rapidly with zero deep-cloning of `z_payload`.
    {
        let mut decls = String::from("type R0 = Int\n");
        for i in 1..=10 {
            decls.push_str(&format!("type R{i} = (R{prev}, R{prev})\n", prev = i - 1));
        }
        let closed_src = format!(
            "{decls}\
             impl Eq for {{ a_tag :: Int, z_payload :: R10 }} do\n\
                 eq = _ _ -> false\n\
             end\n\
             cmp-closed :: {{ a_tag :: String, z_payload :: Int }} -> {{ a_tag :: String, z_payload :: Int }} -> Bool\n\
             cmp-closed = x y -> x == y\n\
             true\n"
        );
        let open_src = format!(
            "{decls}\
             record Probe = {{ a_tag :: String, z_payload :: Int }}\n\
             impl Eq for {{ a_tag :: Int, z_payload :: R10, .. }} do\n\
                 eq = _ _ -> false\n\
             end\n\
             p = Probe {{ a_tag = \"x\", z_payload = 1 }}\n\
             p == p\n"
        );
        for (label, src) in [("closed", &closed_src), ("open", &open_src)] {
            let t0 = Instant::now();
            let res = Host::new().eval_str(src);
            assert!(
                t0.elapsed().as_secs() < 5,
                "R12-A-HIGH-1 {} 10-step alias doubling record Eq overlap took {:?}",
                label,
                t0.elapsed()
            );
            assert_eq!(
                res.unwrap_or_else(|e| panic!("R12-A-HIGH-1 {} script failed: {}", label, e)),
                Data::Boolean(true),
                "R12-A-HIGH-1 {} disjoint a_tag must bypass custom impl Eq and return structural true",
                label
            );
        }
    }

    // 2. [R12-A-HIGH-2] 1-field and multi-field open structural record `impl Eq`
    //    checked against a large-field nominal `record Big` (200 fields) stays
    //    fast, rejects non-overlapping open records, and dispatches or blocks
    //    matching open records cleanly.
    {
        let mut fields_decl = String::new();
        let mut fields_init = String::new();
        for i in 0..200 {
            if i > 0 {
                fields_decl.push_str(", ");
                fields_init.push_str(", ");
            }
            fields_decl.push_str(&format!("f{i} :: Int"));
            fields_init.push_str(&format!("f{i} = {i}"));
        }
        let one_field_src = format!(
            "record Big = {{ {fields_decl} }}\n\
             impl Eq for {{ missing_one :: Int, .. }} do\n\
                 eq = _ _ -> false\n\
             end\n\
             b = Big {{ {fields_init} }}\n\
             b == b\n"
        );
        let multi_field_src = format!(
            "record Big = {{ {fields_decl} }}\n\
             impl Eq for {{ f0 :: Int, missing_two :: Int, .. }} do\n\
                 eq = _ _ -> false\n\
             end\n\
             b = Big {{ {fields_init} }}\n\
             b == b\n"
        );
        for (label, src) in [("1-field", &one_field_src), ("multi-field", &multi_field_src)] {
            let t0 = Instant::now();
            assert_eq!(
                eval_ok(src),
                Data::Boolean(true),
                "R12-A-HIGH-2 disjoint {} open record impl must allow structural Eq on Big",
                label
            );
            assert!(
                t0.elapsed().as_secs() < 5,
                "R12-A-HIGH-2 {} 200-field Big record Eq overlap check took {:?}",
                label,
                t0.elapsed()
            );
        }
    }

    // 3. [R14-B-HIGH-1] Set-theoretic linear overlap for repeated `Ty::Var`:
    //    - Both `Pair[a, (Int | String, List[a])]` and `Pair[a, a & not String]` overlap
    //      `impl Eq for Pair[a, a]` via union instantiation and must be blocked,
    //    - Genuinely disjoint `impl Eq for Pair[a, Int]` still allows `Pair[a, (Int | String, List[a])]`.
    {
        let union_occurs_src = r#"
record Pair[a, b] = { fst :: a, snd :: b }
impl Eq for Pair[a, a] do
    eq = _ _ -> false
end
same-occurs :: Eq[a] => Pair[a, (Int | String, List[a])] -> Pair[a, (Int | String, List[a])] -> Bool
same-occurs = p1 p2 -> p1 == p2
0
"#;
        let err_occurs = check_err_msg(union_occurs_src);
        assert!(
            err_occurs.contains("Eq") && err_occurs.contains("overlapping"),
            "R14-B-HIGH-1 Pair[a, (Int | String, List[a])] must be blocked by overlapping impl Eq for Pair[a, a], got:\n{}",
            err_occurs
        );

        let disjoint_src = r#"
record Pair[a, b] = { fst :: a, snd :: b }
impl Eq for Pair[a, Int] do
    eq = _ _ -> false
end
same-disjoint :: Eq[a] => Pair[a, (Int | String, List[a])] -> Pair[a, (Int | String, List[a])] -> Bool
same-disjoint = p1 p2 -> p1 == p2
p = Pair { fst = 1, snd = ("ok" :: Int | String, [1]) }
same-disjoint p p
"#;
        assert_eq!(
            eval_ok(disjoint_src),
            Data::Boolean(true),
            "R14-B-HIGH-1 genuinely disjoint Pair[a, (Int | String, List[a])] must not be blocked by impl Eq for Pair[a, Int]"
        );

        let overlap_src = r#"
record Pair[a, b] = { fst :: a, snd :: b }
impl Eq for Pair[a, a] do
    eq = _ _ -> false
end
same-inter :: Eq[a] => Pair[a, a & not String] -> Pair[a, a & not String] -> Bool
same-inter = p1 p2 -> p1 == p2
0
"#;
        let err = check_err_msg(overlap_src);
        assert!(
            err.contains("Eq") && err.contains("overlapping"),
            "R12-B-LOW-1 Pair[a, a & not String] must still be blocked as overlapping, got:\n{}",
            err
        );
    }
}

#[test]
fn audit_r14_eq_set_theoretic_overlap_alias_impl_validation_and_eq_isolation() {
    // 1. [R14-B-HIGH-1] Direction A: `impl Eq for Pair[a, a]` and built-in `(a, a)`
    //    must block monomorphic `Pair[Int, String]` and `(Int, String)` equality because
    //    covariant union upcasting reaches `Pair[Int | String, Int | String]` / `(Int | String, Int | String)`.
    {
        let dir_a_pair = r#"
record Pair[a, b] = { fst :: a, snd :: b }
impl Eq for Pair[a, a] do
    eq = _ _ -> false
end
p = Pair { fst = 1, snd = "a" }
p == p
"#;
        let err = check_err_msg(dir_a_pair);
        assert!(
            err.contains("Eq") && err.contains("overlapping"),
            "R14-B-HIGH-1 Direction A Pair[Int, String] must be blocked by impl Eq for Pair[a, a], got:\n{}",
            err
        );

        let dir_a_tuple = r#"
impl Eq for (a, a) do
    eq = _ _ -> false
end
(1, "a") == (1, "a")
"#;
        let err_tup = check_err_msg(dir_a_tuple);
        assert!(
            err_tup.contains("Eq") && err_tup.contains("overlapping"),
            "R14-B-HIGH-1 Direction A (Int, String) must be blocked by impl Eq for (a, a), got:\n{}",
            err_tup
        );

        let dir_a_tuple_match = r#"
impl Eq for (a, a) do
    eq = _ _ -> false
end
(1, 1) == (1, 1)
"#;
        assert_eq!(
            eval_ok(dir_a_tuple_match),
            Data::Boolean(false),
            "R14-B-HIGH-1 matching (Int, Int) must still dispatch to impl Eq for (a, a)"
        );
    }

    // 2. [R14-B-HIGH-1] Direction B: `impl Eq for Pair[Int, String]` must block
    //    polymorphic `pair-eq :: Eq[a] => Pair[a, a] -> Pair[a, a] -> Bool`.
    {
        let dir_b_pair = r#"
record Pair[a, b] = { fst :: a, snd :: b }
impl Eq for Pair[Int, String] do
    eq = _ _ -> false
end
pair-eq :: Eq[a] => Pair[a, a] -> Pair[a, a] -> Bool
pair-eq = x y -> x == y
0
"#;
        let err = check_err_msg(dir_b_pair);
        assert!(
            err.contains("Eq") && err.contains("overlapping"),
            "R14-B-HIGH-1 Direction B Pair[a, a] must be blocked by impl Eq for Pair[Int, String], got:\n{}",
            err
        );
    }

    // 3. [R14-B-HIGH-1] Two custom canonical `impl Eq`s (`Pair[a, a]` + `Pair[Int, String]`)
    //    must be rejected at registration/import time in same scope, inline `use`, and
    //    separate compilation (`ModuleCache`), while truly disjoint concrete impls coexist.
    {
        let same_scope_ab = r#"
record Pair[a, b] = { fst :: a, snd :: b }
impl Eq for Pair[a, a] do
    eq = _ _ -> false
end
impl Eq for Pair[Int, String] do
    eq = _ _ -> true
end
0
"#;
        let err_ab = check_err_msg(same_scope_ab);
        assert!(
            err_ab.contains("overlapping") || err_ab.contains("Duplicate"),
            "R14-B-HIGH-1 impl Eq for Pair[a, a] + Pair[Int, String] must fail coherence, got:\n{}",
            err_ab
        );

        let same_scope_ba = r#"
record Pair[a, b] = { fst :: a, snd :: b }
impl Eq for Pair[Int, String] do
    eq = _ _ -> true
end
impl Eq for Pair[a, a] do
    eq = _ _ -> false
end
0
"#;
        let err_ba = check_err_msg(same_scope_ba);
        assert!(
            err_ba.contains("overlapping") || err_ba.contains("Duplicate"),
            "R14-B-HIGH-1 impl Eq for Pair[Int, String] + Pair[a, a] must fail coherence, got:\n{}",
            err_ba
        );

        let inline_modules_conflict = r#"
record Pair[a, b] = { fst :: a, snd :: b }
m1 = module do
    @pub { mark1 }
    mark1 = 1
    impl Eq for Pair[a, a] do
        eq = _ _ -> false
    end
end
m2 = module do
    @pub { mark2 }
    mark2 = 2
    impl Eq for Pair[Int, String] do
        eq = _ _ -> true
    end
end
use m1.{ mark1 }
use m2.{ mark2 }
mark1 + mark2
"#;
        let err_mod = check_err_msg(inline_modules_conflict);
        assert!(
            err_mod.contains("Conflicting") && err_mod.contains("Eq"),
            "R14-B-HIGH-1 conflicting inline-module canonical Eq impls must fail import coherence, got:\n{}",
            err_mod
        );

        let mut cache = ModuleCache::new();
        let host = Host::new();
        let pair_mod = Module::from_parts(
            Source::named(
                "@pub { Pair }\nrecord Pair[a, b] = { fst :: a, snd :: b }\n",
                "pair_def.kk",
            ),
            Vec::new(),
        )
        .with_name("pair_def");
        let m1_mod = Module::from_parts(
            Source::named(
                "@pub { k1 }\nuse pair_def.{ Pair }\nk1 = 1\nimpl Eq for Pair[a, a] do\n    eq = _ _ -> false\nend\n",
                "m1_eq.kk",
            ),
            Vec::new(),
        )
        .with_name("m1_eq");
        let m2_mod = Module::from_parts(
            Source::named(
                "@pub { k2 }\nuse pair_def.{ Pair }\nk2 = 2\nimpl Eq for Pair[Int, String] do\n    eq = _ _ -> true\nend\n",
                "m2_eq.kk",
            ),
            Vec::new(),
        )
        .with_name("m2_eq");
        let sep_conflict = Module::from_parts(
            Source::named(
                "use pair_def.{ Pair }\nuse m1_eq.{ k1 }\nuse m2_eq.{ k2 }\nk1 + k2\n",
                "main_sep_conflict.kk",
            ),
            vec![pair_mod, m1_mod, m2_mod],
        );
        let sep_err = host
            .compile_module_bytecode_with_cache(&sep_conflict, &mut cache)
            .expect_err("R14-B-HIGH-1 separately compiled Pair[a, a] and Pair[Int, String] impl Eq must conflict")
            .to_string();
        assert!(
            sep_err.contains("Conflicting") && sep_err.contains("Eq"),
            "R14-B-HIGH-1 separate compilation conflict must report conflicting Eq impl, got:\n{}",
            sep_err
        );

        let disjoint_two_impls = r#"
record Pair[a, b] = { fst :: a, snd :: b }
impl Eq for Pair[Int, String] do
    eq = _ _ -> false
end
impl Eq for Pair[String, Int] do
    eq = _ _ -> true
end
(
    Pair { fst = 1, snd = "a" } == Pair { fst = 1, snd = "a" },
    Pair { fst = "a", snd = 1 } == Pair { fst = "b", snd = 2 },
)
"#;
        assert_eq!(
            eval_ok(disjoint_two_impls),
            Data::tuple(vec![Data::Boolean(false), Data::Boolean(true)]),
            "R14-B-HIGH-1 genuinely disjoint Pair[Int, String] and Pair[String, Int] impl Eq must coexist"
        );
    }

    // 4. [R14-B-HIGH-1] Union-occurs (`Pair[a, a]` vs `Pair[a, List[a]]`), Castagna
    //    function intersection overlap, and callable `Set`/`Keyword` subtyping overlap.
    {
        let union_occurs = r#"
record Pair[a, b] = { fst :: a, snd :: b }
impl Eq for Pair[a, a] do
    eq = _ _ -> false
end
f :: Eq[a] => Pair[a, List[a]] -> Pair[a, List[a]] -> Bool
f = x y -> x == y
0
"#;
        let err = check_err_msg(union_occurs);
        assert!(
            err.contains("Eq") && err.contains("overlapping"),
            "R14-B-HIGH-1 Pair[a, List[a]] must be blocked by overlapping impl Eq for Pair[a, a], got:\n{}",
            err
        );

        let fn_inter_phantom = r#"
record Phantom[a] = { id :: Int }
impl Eq for Phantom[Int -> Int] do
    eq = _ _ -> false
end
p :: Phantom[(Int -> Int) & (String -> String)] = Phantom { id = 1 }
p == p
"#;
        let err_fn = check_err_msg(fn_inter_phantom);
        assert!(
            err_fn.contains("Eq") && err_fn.contains("overlapping"),
            "R14-B-HIGH-1 Phantom[(Int -> Int) & (String -> String)] must be blocked by impl Eq for Phantom[Int -> Int], got:\n{}",
            err_fn
        );

        let set_callable_conflict = r#"
impl Eq for (Int -> Bool) do
    eq = _ _ -> false
end
0
"#;
        let err_set = check_err_msg(set_callable_conflict);
        assert!(
            err_set.contains("Duplicate") || err_set.contains("overlapping"),
            "R14-B-HIGH-1 impl Eq for (Int -> Bool) must overlap prelude Set[a], got:\n{}",
            err_set
        );

        let kw_callable_conflict = r#"
impl Eq for (Map[Keyword, Int] -> Option[Int]) do
    eq = _ _ -> false
end
0
"#;
        let err_kw = check_err_msg(kw_callable_conflict);
        assert!(
            err_kw.contains("Duplicate") || err_kw.contains("overlapping"),
            "R14-B-HIGH-1 impl Eq for (Map[Keyword, Int] -> Option[Int]) must overlap prelude Keyword, got:\n{}",
            err_kw
        );
    }

    // 5. [R14-B-MED-1] Post-expansion validation in `register_impl` rejects transparent
    //    aliases and contract types expanding to forbidden set-theoretic/singleton types
    //    or blanket variables.
    {
        for (label, src, expect_sub) in [
            (
                "alias tuple of singletons",
                "type OneTwo = (1, 2)\nimpl Eq for OneTwo do\n    eq = _ _ -> true\nend\n0\n",
                "singleton",
            ),
            (
                "alias Never",
                "type Empty = Never\nimpl Eq for Empty do\n    eq = _ _ -> true\nend\n0\n",
                "singleton",
            ),
            (
                "alias union",
                "type IntOrStr = Int | String\nimpl Eq for IntOrStr do\n    eq = _ _ -> true\nend\n0\n",
                "union",
            ),
            (
                "alias singleton",
                "type One = 1\nimpl Eq for One do\n    eq = _ _ -> true\nend\n0\n",
                "singleton",
            ),
            (
                "alias intersection/negation",
                "type NonZero = Int & not 0\nimpl Eq for NonZero do\n    eq = _ _ -> true\nend\n0\n",
                "intersection",
            ),
            (
                "alias blanket var",
                "type Id[a] = a\nimpl Eq for Id[a] do\n    eq = _ _ -> true\nend\n0\n",
                "Blanket",
            ),
            (
                "multi-param alias blanket vars",
                "trait Two[a, b] = do\n    combine :: a -> b -> Int\nend\ntype Id[a] = a\nimpl Two for [Id[a], Id[b]] do\n    combine = _ _ -> 0\nend\n0\n",
                "Blanket",
            ),
            (
                "contract over union",
                "type PosOrStr = Int | String where #((is-int %) or (is-string %))\ntrait MyTag[a] = do\n    tag :: a -> String\nend\nimpl MyTag for PosOrStr do\n    tag = _ -> \"U\"\nend\n0\n",
                "union",
            ),
        ] {
            let err = check_err_msg(src);
            assert!(
                err.contains(expect_sub),
                "R14-B-MED-1 {} must be rejected with `{}`, got:\n{}",
                label,
                expect_sub,
                err
            );
        }

        // Positive control: concrete contract `type Pos = Int where #(% > 0)` expands
        // transparently to `Int`, allowing non-overlapping custom trait impl while still
        // conflicting with a duplicate `impl MyTag for Int`.
        let contract_concrete_ok = r#"
type Pos = Int where #(% > 0)
trait MyTag[a] = do
    tag :: a -> String
end
impl MyTag for Pos do
    tag = _ -> "POS"
end
tag 42
"#;
        assert_eq!(
            eval_ok(contract_concrete_ok),
            Data::string("POS"),
            "R14-B-MED-1 concrete contract alias Pos expands to Int for custom trait impl"
        );

        let contract_concrete_dup = r#"
type Pos = Int where #(% > 0)
trait MyTag[a] = do
    tag :: a -> String
end
impl MyTag for Pos do
    tag = _ -> "POS"
end
impl MyTag for Int do
    tag = _ -> "INT"
end
0
"#;
        let err_dup = check_err_msg(contract_concrete_dup);
        assert!(
            err_dup.contains("Duplicate") || err_dup.contains("overlapping"),
            "R14-B-MED-1 impl MyTag for Pos + impl MyTag for Int must fail coherence, got:\n{}",
            err_dup
        );
    }

    // 6. [R14-B-MED-2] Isolate canonical vs. shadowed non-canonical `trait Eq` families
    //    across direct scope, inline `module` + `use`, and separate compilation (`ModuleCache`),
    //    while still rejecting duplicate shadowed non-canonical `impl Eq`s.
    {
        let direct_shadow = r#"
trait Eq[a] = do
    eq :: a -> a -> String
end
impl Eq for Int do
    eq = _ _ -> "INT"
end
(eq 1 2, 1 == 2)
"#;
        assert_eq!(
            eval_ok(direct_shadow),
            Data::tuple(vec![Data::string("INT"), Data::Boolean(false)]),
            "R14-B-MED-2 shadowed non-canonical impl Eq for Int must coexist with prelude canonical Eq"
        );

        let direct_shadow_dup = r#"
trait Eq[a] = do
    eq :: a -> a -> String
end
impl Eq for Int do
    eq = _ _ -> "A"
end
impl Eq for Int do
    eq = _ _ -> "B"
end
0
"#;
        let err_shadow_dup = check_err_msg(direct_shadow_dup);
        assert!(
            err_shadow_dup.contains("Duplicate") || err_shadow_dup.contains("overlapping"),
            "R14-B-MED-2 duplicate shadowed non-canonical impl Eq for Int must still be rejected, got:\n{}",
            err_shadow_dup
        );

        let inline_mod_coexist = r#"
cmod = module do
    @pub { Box }
    record Box = { v :: Int }
    impl Eq for Box do
        eq = _ _ -> false
    end
end
smod = module do
    @pub { Eq, eq }
    use cmod.{ Box }
    trait Eq[a] = do
        eq :: a -> a -> String
    end
    impl Eq for Int do
        eq = _ _ -> "INT"
    end
    impl Eq for Box do
        eq = _ _ -> "BOX"
    end
end
use cmod.{ Box }
use smod.{ Eq, eq }
b = Box { v = 1 }
(eq 1 2, 1 == 2, eq b b, b == b)
"#;
        assert_eq!(
            eval_ok(inline_mod_coexist),
            Data::tuple(vec![
                Data::string("INT"),
                Data::Boolean(false),
                Data::string("BOX"),
                Data::Boolean(false),
            ]),
            "R14-B-MED-2 inline module canonical and shadowed non-canonical impl Eq for Int/Box must coexist"
        );

        let inline_mod_shadow_conflict = r#"
s1 = module do
    @pub { Eq, eq }
    trait Eq[a] = do
        eq :: a -> a -> String
    end
    impl Eq for Int do
        eq = _ _ -> "S1"
    end
end
s2 = module do
    @pub { tag2 }
    tag2 = 2
    trait Eq[a] = do
        eq :: a -> a -> String
    end
    impl Eq for Int do
        eq = _ _ -> "S2"
    end
end
use s1.{ Eq, eq }
use s2.{ tag2 }
(eq 1 2, tag2)
"#;
        let err_inline_shadow = check_err_msg(inline_mod_shadow_conflict);
        assert!(
            err_inline_shadow.contains("Conflicting") && err_inline_shadow.contains("Eq"),
            "R14-B-MED-2 two distinct inline modules with shadowed non-canonical impl Eq for Int must conflict, got:\n{}",
            err_inline_shadow
        );

        let mut cache = ModuleCache::new();
        let mut host = Host::new();
        let cmod = Module::from_parts(
            Source::named(
                "@pub { Box }\nrecord Box = { v :: Int }\nimpl Eq for Box do\n    eq = _ _ -> false\nend\n",
                "r14_cmod.kk",
            ),
            Vec::new(),
        )
        .with_name("r14_cmod");
        let smod = Module::from_parts(
            Source::named(
                "@pub { Eq, eq }\nuse r14_cmod.{ Box }\ntrait Eq[a] = do\n    eq :: a -> a -> String\nend\nimpl Eq for Int do\n    eq = _ _ -> \"INT\"\nend\nimpl Eq for Box do\n    eq = _ _ -> \"BOX\"\nend\n",
                "r14_smod.kk",
            ),
            Vec::new(),
        )
        .with_name("r14_smod");
        let sep_coexist = Module::from_parts(
            Source::named(
                "use r14_cmod.{ Box }\nuse r14_smod.{ Eq, eq }\nb = Box { v = 1 }\n(eq 1 2, 1 == 2, eq b b, b == b)\n",
                "r14_main_coexist.kk",
            ),
            vec![cmod.clone(), smod.clone()],
        );
        let bc_coexist = host
            .compile_module_bytecode_with_cache(&sep_coexist, &mut cache)
            .expect("R14-B-MED-2 separately compiled canonical and non-canonical Eq impls must coexist");
        assert_eq!(
            host.run_bytecode(bc_coexist)
                .expect("R14-B-MED-2 separately compiled coexist program must run"),
            Data::tuple(vec![
                Data::string("INT"),
                Data::Boolean(false),
                Data::string("BOX"),
                Data::Boolean(false),
            ]),
            "R14-B-MED-2 separate compilation must dispatch canonical == and shadowed eq independently"
        );

        let smod2 = Module::from_parts(
            Source::named(
                "@pub { tag2 }\ntag2 = 2\ntrait Eq[a] = do\n    eq :: a -> a -> String\nend\nimpl Eq for Int do\n    eq = _ _ -> \"INT2\"\nend\n",
                "r14_smod2.kk",
            ),
            Vec::new(),
        )
        .with_name("r14_smod2");
        let sep_shadow_conflict = Module::from_parts(
            Source::named(
                "use r14_smod.{ Eq, eq }\nuse r14_smod2.{ tag2 }\n(eq 1 2, tag2)\n",
                "r14_main_shadow_conflict.kk",
            ),
            vec![cmod, smod, smod2],
        );
        let sep_shadow_err = host
            .compile_module_bytecode_with_cache(&sep_shadow_conflict, &mut cache)
            .expect_err("R14-B-MED-2 two separately compiled non-canonical impl Eq for Int must conflict")
            .to_string();
        assert!(
            sep_shadow_err.contains("Conflicting") && sep_shadow_err.contains("Eq"),
            "R14-B-MED-2 separate compilation shadow conflict must report conflicting Eq impl, got:\n{}",
            sep_shadow_err
        );
    }
}

#[test]
fn audit_r15_metering_contravariance_callables_inhabitation_and_variants() {
    use kikkoscript::Inject;

    // 1. [R15-A-HIGH-1] Many long shared-prefix `impl Eq for R_i` declarations
    //    and shadowed non-canonical `impl Eq` with wide tuples hit `unify_steps` cleanly.
    {
        let prefix = "R".repeat(4096);
        let mut long_src = String::new();
        for i in 0..80 {
            long_src.push_str(&format!(
                "record {prefix}_{i} = {{ x :: Int }}\nimpl Eq for {prefix}_{i} do\n    eq = _ _ -> true\nend\n"
            ));
        }
        long_src.push_str("0\n");
        let err = check_err_msg(&long_src);
        assert!(
            err.contains("complexity limit") || err.contains("budget") || err.contains("exceeded"),
            "R15-A-HIGH-1 long shared-prefix impl Eq registrations must hit unify_steps cleanly, got:\n{}",
            err
        );

        let mut wide_shadow_src = String::from(
            "trait Eq[a] = do\n    eq :: a -> a -> String\nend\n\
             type W0 = (Int, Int, Int, Int)\n\
             type W1 = (W0, W0, W0, W0)\n\
             type W2 = (W1, W1, W1, W1)\n",
        );
        for i in 0..55 {
            wide_shadow_src.push_str(&format!(
                "record Tag{i} = {{ v :: Int }}\n\
                 impl Eq for (Tag{i}, W2, W2, W2) do\n    eq = _ _ -> \"x\"\nend\n"
            ));
        }
        wide_shadow_src.push_str("0\n");
        let err_wide = check_err_msg(&wide_shadow_src);
        assert!(
            err_wide.contains("complexity limit")
                || err_wide.contains("budget")
                || err_wide.contains("exceeded"),
            "R15-A-HIGH-1 wide-tuple shadowed non-canonical impl Eq registrations must hit unify_steps cleanly, got:\n{}",
            err_wide
        );
    }

    // 2. [R15-B-HIGH-1] Contravariant nominal types (`Sink[Int]` vs `Sink[String]` and
    //    `NotBox[Int]` vs `NotBox[String]`) must be rejected for coherence AND structural fallback.
    {
        let sink_coherence = r#"
record Sink[a] = { f :: a -> Int }
impl Eq for Sink[Int] do
    eq = _ _ -> false
end
impl Eq for Sink[String] do
    eq = _ _ -> true
end
0
"#;
        let err_sink_coh = check_err_msg(sink_coherence);
        assert!(
            err_sink_coh.contains("Duplicate") || err_sink_coh.contains("overlapping"),
            "R15-B-HIGH-1 Sink[Int] and Sink[String] impl Eq must fail coherence, got:\n{}",
            err_sink_coh
        );

        let notbox_coherence = r#"
record NotBox[a] = { f :: not a }
impl Eq for NotBox[Int] do
    eq = _ _ -> false
end
impl Eq for NotBox[String] do
    eq = _ _ -> true
end
0
"#;
        let err_nb_coh = check_err_msg(notbox_coherence);
        assert!(
            err_nb_coh.contains("Duplicate") || err_nb_coh.contains("overlapping"),
            "R15-B-HIGH-1 NotBox[Int] and NotBox[String] impl Eq must fail coherence, got:\n{}",
            err_nb_coh
        );

        let notbox_fallback = r#"
record NotBox[a] = { f :: not a }
impl Eq for NotBox[Int] do
    eq = _ _ -> false
end
cmp :: NotBox[String] -> Bool
cmp = x -> x == x
0
"#;
        let err_nb_fb = check_err_msg(notbox_fallback);
        assert!(
            err_nb_fb.contains("Eq") && err_nb_fb.contains("overlapping"),
            "R15-B-HIGH-1 NotBox[String] must be blocked by overlapping impl Eq for NotBox[Int], got:\n{}",
            err_nb_fb
        );

        let sink_fallback = r#"
record Sink[a] = { f :: a -> Int }
impl Eq for Sink[Int] do
    eq = _ _ -> false
end
cmp :: Sink[String] -> Bool
cmp = x -> x == x
0
"#;
        let err_sink_fb = check_err_msg(sink_fallback);
        assert!(
            err_sink_fb.contains("Eq") && err_sink_fb.contains("overlapping"),
            "R15-B-HIGH-1 Sink[String] must be blocked by overlapping impl Eq for Sink[Int], got:\n{}",
            err_sink_fb
        );
    }

    // 3. [R15-B-HIGH-2] Callable `Regex`, `EffectHandle`, and bare-label `Variant` vs `Function`.
    {
        let regex_coherence = r#"
record Box[a] = { x :: a }
impl Eq for Box[Regex] do
    eq = _ _ -> false
end
impl Eq for Box[String -> Bool] do
    eq = _ _ -> true
end
0
"#;
        let err_rx = check_err_msg(regex_coherence);
        assert!(
            err_rx.contains("Duplicate") || err_rx.contains("overlapping"),
            "R15-B-HIGH-2 Box[Regex] and Box[String -> Bool] must fail coherence, got:\n{}",
            err_rx
        );

        let regex_fallback = r#"
record Phantom[a] = { id :: Int }
impl Eq for Phantom[String -> Bool] do
    eq = _ _ -> false
end
p :: Phantom[Regex] = Phantom { id = 1 }
p == p
"#;
        let err_rx_fb = check_err_msg(regex_fallback);
        assert!(
            err_rx_fb.contains("Eq") && err_rx_fb.contains("overlapping"),
            "R15-B-HIGH-2 Phantom[Regex] must be blocked by impl Eq for Phantom[String -> Bool], got:\n{}",
            err_rx_fb
        );

        let effect_handle_fallback = r#"
effect Ask
record Phantom[a] = { id :: Int }
impl Eq for Phantom[Int -> String can Ask] do
    eq = _ _ -> false
end
_ :: String = handle (Ask 1) with k do
    | Ask _ -> k.resume "ok"
end
mk :: a -> Phantom[a]
mk = _ -> Phantom { id = 1 }
p = mk Ask
p == p
"#;
        let err_eh = check_err_msg(effect_handle_fallback);
        assert!(
            err_eh.contains("Eq") && err_eh.contains("overlapping"),
            "R15-B-HIGH-2 Phantom[EffectHandle(Ask)] must be blocked by impl Eq for Phantom[Int -> String can Ask], got:\n{}",
            err_eh
        );

        struct BareWrapLabel;
        impl kikkoscript::common::Inject for BareWrapLabel {
            fn serialize(_: Self) -> Data {
                Data::label("Wrap", Data::Unit)
            }
            fn deserialize(_: Data) -> Option<Self> {
                Some(BareWrapLabel)
            }
            fn ty() -> kikkoscript::common::Ty {
                use kikkoscript::common::{FieldRow, RowVarId, Ty};
                Ty::Variant(FieldRow::Extend {
                    label: "Wrap".to_string(),
                    ty: Box::new(Ty::Unit),
                    tail: Box::new(FieldRow::Var(RowVarId(0))),
                })
            }
        }

        let bare_label_fallback = r#"
type Wrap[a] = | Wrap a
record Phantom[a] = { id :: Int }
impl Eq for Phantom[Int -> Wrap[Int]] do
    eq = _ _ -> false
end
mk :: a -> Phantom[a]
mk = _ -> Phantom { id = 1 }
p = mk bare_wrap
p == p
"#;
        let err_bl = Host::new()
            .with_value("bare_wrap", BareWrapLabel)
            .eval_str(bare_label_fallback)
            .expect_err("R15-B-HIGH-2 Phantom[bare-label Wrap] must be blocked by impl Eq for Phantom[Int -> Wrap[Int]]")
            .to_string();
        assert!(
            err_bl.contains("Eq") && err_bl.contains("overlapping"),
            "R15-B-HIGH-2 Phantom[bare-label Wrap] must be blocked by impl Eq for Phantom[Int -> Wrap[Int]], got:\n{}",
            err_bl
        );

        let bare_label_disjoint = r#"
type Wrap[a] = | Wrap a
record Phantom[a] = { id :: Int }
impl Eq for Phantom[Int -> Wrap[String]] do
    eq = _ _ -> false
end
mk :: a -> Phantom[a]
mk = _ -> Phantom { id = 1 }
p = mk bare_wrap
p == p
"#;
        assert_eq!(
            Host::new()
                .with_value("bare_wrap", BareWrapLabel)
                .eval_str(bare_label_disjoint)
                .expect("disjoint Phantom[bare-label Wrap] vs Phantom[Int -> Wrap[String]] must succeed"),
            Data::Boolean(true),
            "R15-B-HIGH-2 bare-label Wrap must remain disjoint from Int -> Wrap[String]"
        );
    }

    // 4. [R15-B-HIGH-3] Empty-inhabited `List`/`Set`/`Map` and `Never`-inhabited covariant
    //    ADTs/records (`Opt`, `Box` with `List[a]`, `Either[Int, Bool]` vs `Either[String, Bool]`)
    //    must fail statically, while provably uninhabited-at-`Never` `Pair`, `Wrap`, and
    //    `Either[Int, Int]` vs `Either[String, String]` still succeed.
    {
        for (label, src) in [
            (
                "(List[Int], Int) vs (List[String], Int)",
                r#"
impl Eq for (List[Int], Int) do
    eq = _ _ -> false
end
([] :: List[String], 1) == ([] :: List[String], 1)
"#,
            ),
            (
                "(Set[Int], Int) vs (Set[String], Int)",
                r#"
impl Eq for (Set[Int], Int) do
    eq = _ _ -> false
end
(#{} :: Set[String], 1) == (#{} :: Set[String], 1)
"#,
            ),
            (
                "(Map[Int, Bool], Int) vs (Map[String, Bool], Int)",
                r#"
impl Eq for (Map[Int, Bool], Int) do
    eq = _ _ -> false
end
({} :: Map[String, Bool], 1) == ({} :: Map[String, Bool], 1)
"#,
            ),
            (
                "Opt[Int] vs Opt[String] coherence",
                r#"
type Opt[a] = | Empty | Just a
impl Eq for Opt[Int] do
    eq = _ _ -> false
end
impl Eq for Opt[String] do
    eq = _ _ -> true
end
0
"#,
            ),
            (
                "Box[Int] (xs :: List[a]) vs Box[String] fallback",
                r#"
record Box[a] = { xs :: List[a] }
impl Eq for Box[Int] do
    eq = _ _ -> false
end
b :: Box[String] = Box { xs = [] }
b == b
"#,
            ),
            (
                "Either[Int, Bool] vs Either[String, Bool] fallback",
                r#"
type Either[a, b] = | Left a | Right b
impl Eq for Either[Int, Bool] do
    eq = _ _ -> false
end
e :: Either[String, Bool] = Right true
e == e
"#,
            ),
        ] {
            let err = check_err_msg(src);
            assert!(
                err.contains("Duplicate")
                    || err.contains("overlapping")
                    || err.contains("Eq"),
                "R15-B-HIGH-3 ({}) must be rejected statically, got:\n{}",
                label,
                err
            );
        }

        let uninhabited_ok = r#"
record Pair[a, b] = { fst :: a, snd :: b }
type Wrap[a] = | Wrap a
type Either[a, b] = | Left a | Right b

impl Eq for Pair[Int, String] do
    eq = _ _ -> false
end
impl Eq for Pair[String, Int] do
    eq = _ _ -> true
end
impl Eq for Wrap[Int] do
    eq = _ _ -> false
end
impl Eq for Wrap[String] do
    eq = _ _ -> true
end
impl Eq for Either[Int, Int] do
    eq = _ _ -> false
end
impl Eq for Either[String, String] do
    eq = _ _ -> true
end

p1 = Pair { fst = 1, snd = "a" }
p2 = Pair { fst = "a", snd = 1 }
e1 :: Either[Int, Int] = Left 1
e2 :: Either[String, String] = Right "a"
(
    p1 == p1,
    p2 == p2,
    Wrap 1 == Wrap 1,
    Wrap "a" == Wrap "b",
    e1 == e1,
    e2 == e2,
)
"#;
        assert_eq!(
            eval_ok(uninhabited_ok),
            Data::tuple(vec![
                Data::Boolean(false),
                Data::Boolean(true),
                Data::Boolean(false),
                Data::Boolean(true),
                Data::Boolean(false),
                Data::Boolean(true),
            ]),
            "R15-B-HIGH-3 provably uninhabited-at-Never Pair/Wrap/Either disjoint specializations must still coexist"
        );
    }

    // 5. [R15-B-HIGH-4] Both closed host-global `Ty::Variant([Red (), Blue ()])` and
    //    `#[derive(Inject)]` host enum must overlap `impl Eq for Color`, while annotated
    //    `c :: Color = host_color` dispatches custom `Eq` and a disjoint closed host
    //    variant `[Green ()]` still uses structural `Eq`.
    {
        #[derive(Debug, Clone, PartialEq, Inject)]
        enum DerivedColor {
            Red,
            Blue,
        }

        struct ClosedHostColor;
        impl kikkoscript::common::Inject for ClosedHostColor {
            fn serialize(_: Self) -> Data {
                Data::label("Red", Data::Unit)
            }
            fn deserialize(_: Data) -> Option<Self> {
                Some(ClosedHostColor)
            }
            fn ty() -> kikkoscript::common::Ty {
                use kikkoscript::common::{FieldRow, Ty};
                let mut fields = std::collections::BTreeMap::new();
                fields.insert("Red".to_string(), Ty::Unit);
                fields.insert("Blue".to_string(), Ty::Unit);
                Ty::Variant(FieldRow::from_fields(fields, None))
            }
        }

        struct ClosedHostOther;
        impl kikkoscript::common::Inject for ClosedHostOther {
            fn serialize(_: Self) -> Data {
                Data::label("Green", Data::Unit)
            }
            fn deserialize(_: Data) -> Option<Self> {
                Some(ClosedHostOther)
            }
            fn ty() -> kikkoscript::common::Ty {
                use kikkoscript::common::{FieldRow, Ty};
                let mut fields = std::collections::BTreeMap::new();
                fields.insert("Green".to_string(), Ty::Unit);
                Ty::Variant(FieldRow::from_fields(fields, None))
            }
        }

        let variant_overlap_src = r#"
type Color = | Red | Blue
impl Eq for Color do
    eq = _ _ -> false
end
host_color == host_color
"#;
        let err_closed_var = Host::new()
            .with_value("host_color", ClosedHostColor)
            .eval_str(variant_overlap_src)
            .expect_err("R15-B-HIGH-4 closed host Ty::Variant([Red (), Blue ()]) must be blocked by impl Eq for Color")
            .to_string();
        assert!(
            err_closed_var.contains("Eq") && err_closed_var.contains("overlapping"),
            "R15-B-HIGH-4 expected overlapping Eq error for closed host variant vs Color, got:\n{}",
            err_closed_var
        );

        let err_derived_var = Host::new()
            .with_value("host_color", DerivedColor::Red)
            .eval_str(variant_overlap_src)
            .expect_err("R15-B-HIGH-4 derived host enum must be rejected against impl Eq for Color")
            .to_string();
        assert!(
            err_derived_var.contains("Eq"),
            "R15-B-HIGH-4 expected Eq error for unannotated derived host enum, got:\n{}",
            err_derived_var
        );

        let variant_annotated_and_disjoint = r#"
type Color = | Red | Blue
impl Eq for Color do
    eq = _ _ -> false
end
c1 :: Color = closed_color
c2 :: Color = derived_color
(c1 == c1, c2 == c2, host_other == host_other)
"#;
        let res = Host::new()
            .with_value("closed_color", ClosedHostColor)
            .with_value("derived_color", DerivedColor::Red)
            .with_value("host_other", ClosedHostOther)
            .eval_str(variant_annotated_and_disjoint)
            .expect("annotated Color and disjoint closed host_other must succeed");
        assert_eq!(
            res,
            Data::tuple(vec![
                Data::Boolean(false),
                Data::Boolean(false),
                Data::Boolean(true),
            ]),
            "R15-B-HIGH-4 annotated Color must dispatch custom Eq while disjoint closed HostOther uses structural Eq"
        );
    }
}

#[test]
fn wave13b_r16_soundness_set_fn_variant_adt_and_shadowed_eq() {
    use kikkoscript::{Data, Host};

    // 1. [R16-B-HIGH-1] Set[T1] <: Set[T1 | T2] <: (T1 | T2) -> Bool <: T2 -> Bool:
    //    both two-impl coherence (`Box[Set[Int]]` vs `Box[String -> Bool]`) and
    //    single-impl structural fallback must fail statically, while `Box[Set[Int]]`
    //    vs `Box[String -> Int]` stays disjoint.
    {
        let two_impl_set_fn = r#"
record Box[a] = { val :: a }
impl Eq for Box[Set[Int]] do
    eq = _ _ -> false
end
impl Eq for Box[String -> Bool] do
    eq = _ _ -> true
end
0
"#;
        let err_two = check_err_msg(two_impl_set_fn);
        assert!(
            err_two.contains("Duplicate") || err_two.contains("overlapping"),
            "R16-B-HIGH-1 two-impl Box[Set[Int]] vs Box[String -> Bool] must be rejected, got:\n{}",
            err_two
        );

        let single_impl_box_fallback = r#"
record Box[a] = { val :: a }
impl Eq for Box[String -> Bool] do
    eq = _ _ -> false
end
b :: Box[Set[Int]] = Box { val = #{1} }
b == b
"#;
        let err_box_fb = check_err_msg(single_impl_box_fallback);
        assert!(
            err_box_fb.contains("Eq") && err_box_fb.contains("overlapping"),
            "R16-B-HIGH-1 Box[Set[Int]] structural fallback must be blocked by impl Eq for Box[String -> Bool], got:\n{}",
            err_box_fb
        );

        let single_impl_set_fallback = r#"
impl Eq for String -> Bool do
    eq = _ _ -> false
end
s :: Set[Int] = #{1}
s == s
"#;
        let err_set_fb = check_err_msg(single_impl_set_fallback);
        assert!(
            err_set_fb.contains("Eq") && err_set_fb.contains("overlapping"),
            "R16-B-HIGH-1 Set[Int] structural fallback must be blocked by impl Eq for String -> Bool, got:\n{}",
            err_set_fb
        );

        let disjoint_set_fn_int = r#"
record Box[a] = { val :: a }
impl Eq for Box[Set[Int]] do
    eq = _ _ -> false
end
impl Eq for Box[String -> Int] do
    eq = _ _ -> true
end
b :: Box[Set[Int]] = Box { val = #{1} }
b == b
"#;
        assert_eq!(
            eval_ok(disjoint_set_fn_int),
            Data::Boolean(false),
            "R16-B-HIGH-1 Box[Set[Int]] and Box[String -> Int] remain disjoint and coexist"
        );
    }

    // 2. [R16-B-HIGH-2] Closed bare-label variants after tail closure (Repro A),
    //    unit-compatible ADTs `Wrap[Unit]` vs `Int -> Wrap[Int]` (Repro B),
    //    multi-tag `[Wrap (), Other Int]`, and open `[Other Int | r]` vs `Int -> Wrap[Int]`.
    {
        // Repro A: `bare_wrap` has open bare-label type `[Wrap () | r]`;
        // `g :: Int -> Wrap[Int] = bare_wrap` triggers `unify_bare_label_ctor_fn` which
        // closes `r` so `bare_wrap` now has closed `[Wrap ()]`; `bare_wrap == bare_wrap`
        // must still be blocked by `impl Eq for Int -> Wrap[Int]`.
        struct BareWrapHostLabel;
        impl kikkoscript::common::Inject for BareWrapHostLabel {
            fn serialize(_: Self) -> Data {
                Data::label("Wrap", Data::Unit)
            }
            fn deserialize(_: Data) -> Option<Self> {
                Some(BareWrapHostLabel)
            }
            fn ty() -> kikkoscript::common::Ty {
                use kikkoscript::common::{FieldRow, RowVarId, Ty};
                Ty::Variant(FieldRow::Extend {
                    label: "Wrap".to_string(),
                    ty: Box::new(Ty::Unit),
                    tail: Box::new(FieldRow::Var(RowVarId(0))),
                })
            }
        }
        let repro_a_direct = r#"
type Wrap[a] = | Wrap a
impl Eq for Int -> Wrap[Int] do
    eq = _ _ -> false
end
g :: Int -> Wrap[Int] = bare_wrap
bare_wrap == bare_wrap
"#;
        let err_a = Host::new()
            .with_value("bare_wrap", BareWrapHostLabel)
            .eval_str(repro_a_direct)
            .expect_err("R16-B-HIGH-2 Repro A closed [Wrap ()] after unify_bare_label_ctor_fn must be blocked")
            .to_string();
        assert!(
            err_a.contains("Eq") && err_a.contains("overlapping"),
            "R16-B-HIGH-2 Repro A closed [Wrap ()] after unify_bare_label_ctor_fn must be blocked, got:\n{}",
            err_a
        );

        // Repro B (1): single-impl structural fallback on `Wrap[()]` against `Int -> Wrap[Int]`.
        let repro_b_fallback = r#"
type Wrap[a] = | Wrap a
impl Eq for Int -> Wrap[Int] do
    eq = _ _ -> false
end
w :: Wrap[()] = Wrap ()
w == w
"#;
        let err_b_fb = check_err_msg(repro_b_fallback);
        assert!(
            err_b_fb.contains("Eq") && err_b_fb.contains("overlapping"),
            "R16-B-HIGH-2 Repro B Wrap[()] structural fallback must be blocked by impl Eq for Int -> Wrap[Int], got:\n{}",
            err_b_fb
        );

        // Repro B (2): two-impl coherence rejection for `Wrap[()]` and `Int -> Wrap[Int]`.
        let repro_b_two_impl = r#"
type Wrap[a] = | Wrap a
impl Eq for Wrap[()] do
    eq = _ _ -> true
end
impl Eq for Int -> Wrap[Int] do
    eq = _ _ -> false
end
0
"#;
        let err_b_two = check_err_msg(repro_b_two_impl);
        assert!(
            err_b_two.contains("Duplicate") || err_b_two.contains("overlapping"),
            "R16-B-HIGH-2 Repro B two-impl Wrap[()] vs Int -> Wrap[Int] must be rejected, got:\n{}",
            err_b_two
        );

        // Repro B negative control: `Wrap[Int]` cannot hold `Wrap ()`, so it coexists with `Int -> Wrap[Int]`.
        let repro_b_disjoint = r#"
type Wrap[a] = | Wrap a
impl Eq for Wrap[Int] do
    eq = _ _ -> false
end
impl Eq for Int -> Wrap[Int] do
    eq = _ _ -> true
end
Wrap 1 == Wrap 1
"#;
        assert_eq!(
            eval_ok(repro_b_disjoint),
            Data::Boolean(false),
            "R16-B-HIGH-2 Wrap[Int] and Int -> Wrap[Int] stay disjoint and coexist"
        );

        // Multi-tag closed variant `[Wrap (), Other Int]` vs `Int -> Wrap[Int]`.
        struct MultiTagHostVar;
        impl kikkoscript::common::Inject for MultiTagHostVar {
            fn serialize(_: Self) -> Data {
                Data::label("Wrap", Data::Unit)
            }
            fn deserialize(_: Data) -> Option<Self> {
                Some(MultiTagHostVar)
            }
            fn ty() -> kikkoscript::common::Ty {
                use kikkoscript::common::{FieldRow, Ty};
                let mut fields = std::collections::BTreeMap::new();
                fields.insert("Wrap".to_string(), Ty::Unit);
                fields.insert("Other".to_string(), Ty::Int);
                Ty::Variant(FieldRow::from_fields(fields, None))
            }
        }

        // Open variant `[Other Int | r]` vs `Int -> Wrap[Int]` (overlaps) and vs `Int -> Int` (disjoint).
        struct OpenOtherHostVar;
        impl kikkoscript::common::Inject for OpenOtherHostVar {
            fn serialize(_: Self) -> Data {
                Data::label("Other", Data::Integer(7))
            }
            fn deserialize(_: Data) -> Option<Self> {
                Some(OpenOtherHostVar)
            }
            fn ty() -> kikkoscript::common::Ty {
                use kikkoscript::common::{FieldRow, RowVarId, Ty};
                Ty::Variant(FieldRow::Extend {
                    label: "Other".to_string(),
                    ty: Box::new(Ty::Int),
                    tail: Box::new(FieldRow::Var(RowVarId(0))),
                })
            }
        }

        let variant_vs_fn_wrap = r#"
type Wrap[a] = | Wrap a
impl Eq for Int -> Wrap[Int] do
    eq = _ _ -> false
end
v == v
"#;
        let err_multi = Host::new()
            .with_value("v", MultiTagHostVar)
            .eval_str(variant_vs_fn_wrap)
            .expect_err("R16-B-HIGH-2 multi-tag [Wrap (), Other Int] must be blocked by impl Eq for Int -> Wrap[Int]")
            .to_string();
        assert!(
            err_multi.contains("Eq") && err_multi.contains("overlapping"),
            "R16-B-HIGH-2 expected overlapping Eq error for [Wrap (), Other Int], got:\n{}",
            err_multi
        );

        let open_vs_fn_wrap_phantom = r#"
type Wrap[a] = | Wrap a
record Phantom[a] = { id :: Int }
impl Eq for Phantom[Int -> Wrap[Int]] do
    eq = _ _ -> false
end
mk :: a -> Phantom[a]
mk = _ -> Phantom { id = 1 }
p = mk v
p == p
"#;
        let err_open = Host::new()
            .with_value("v", OpenOtherHostVar)
            .eval_str(open_vs_fn_wrap_phantom)
            .expect_err("R16-B-HIGH-2 Phantom[[Other Int | r]] must be blocked by impl Eq for Phantom[Int -> Wrap[Int]]")
            .to_string();
        assert!(
            err_open.contains("Eq") && err_open.contains("overlapping"),
            "R16-B-HIGH-2 expected overlapping Eq error for Phantom[[Other Int | r]], got:\n{}",
            err_open
        );

        let open_vs_fn_int_ok = r#"
record Phantom[a] = { id :: Int }
impl Eq for Phantom[Int -> Int] do
    eq = _ _ -> false
end
mk :: a -> Phantom[a]
mk = _ -> Phantom { id = 1 }
p = mk v
p == p
"#;
        assert_eq!(
            Host::new()
                .with_value("v", OpenOtherHostVar)
                .eval_str(open_vs_fn_int_ok)
                .expect("R16-B-HIGH-2 Phantom[[Other Int | r]] must remain disjoint from Phantom[Int -> Int]"),
            Data::Boolean(true),
            "R16-B-HIGH-2 Phantom[[Other Int | r]] uses structural Eq when only Phantom[Int -> Int] is in scope"
        );
    }

    // 3. [R16-A-LOW-1] Shadowed non-canonical `trait Eq` impls keep `custom_canonical_eq_count == 0`
    //    and never interfere with structural `==`.
    {
        let shadowed_eq_src = r#"
trait Eq[a] do
    tag :: a -> Int
end
record R1 = { x :: Int }
record R2 = { y :: Int }
impl Eq for R1 do
    tag = r -> r.x
end
impl Eq for R2 do
    tag = r -> r.y
end
(R1 { x = 1 } == R1 { x = 1 }, R2 { y = 2 } == R2 { y = 3 }, tag (R1 { x = 4 }))
"#;
        assert_eq!(
            eval_ok(shadowed_eq_src),
            Data::tuple(vec![
                Data::Boolean(true),
                Data::Boolean(false),
                Data::Integer(4),
            ]),
            "R16-A-LOW-1 shadowed non-canonical trait Eq must leave structural == unaffected"
        );
    }
}

#[test]
fn wave13b_r17_curried_bare_label_and_sealed_opaque_adt_ctor_overlap() {
    use kikkoscript::{Data, Host, Module, ModuleCache};

    // 1. [R17-B-HIGH-1] Curried bare-label constructor functions:
    //    Repro 1 (`g :: () -> Int -> Wrap[Int] = bare_wrap`),
    //    Repro 2 (`impl Eq for Wrap[()]` + `impl Eq for () -> Int -> Wrap[Int]`),
    //    Repro 3 (`Phantom[[Other Int | r]]` vs `Phantom[() -> Int -> Wrap[Int]]`),
    //    plus negative controls.
    {
        struct BareWrapHostLabel;
        impl kikkoscript::common::Inject for BareWrapHostLabel {
            fn serialize(_: Self) -> Data {
                Data::label("Wrap", Data::Unit)
            }
            fn deserialize(_: Data) -> Option<Self> {
                Some(BareWrapHostLabel)
            }
            fn ty() -> kikkoscript::common::Ty {
                use kikkoscript::common::{FieldRow, RowVarId, Ty};
                Ty::Variant(FieldRow::Extend {
                    label: "Wrap".to_string(),
                    ty: Box::new(Ty::Unit),
                    tail: Box::new(FieldRow::Var(RowVarId(0))),
                })
            }
        }

        struct OpenOtherHostVar;
        impl kikkoscript::common::Inject for OpenOtherHostVar {
            fn serialize(_: Self) -> Data {
                Data::label("Other", Data::Integer(7))
            }
            fn deserialize(_: Data) -> Option<Self> {
                Some(OpenOtherHostVar)
            }
            fn ty() -> kikkoscript::common::Ty {
                use kikkoscript::common::{FieldRow, RowVarId, Ty};
                Ty::Variant(FieldRow::Extend {
                    label: "Other".to_string(),
                    ty: Box::new(Ty::Int),
                    tail: Box::new(FieldRow::Var(RowVarId(0))),
                })
            }
        }

        // Repro 1a: `g :: () -> Int -> Wrap[Int] = bare_wrap` closes tail, then `bare_wrap == bare_wrap`.
        let repro1_unit = r#"
type Wrap[a] = | Wrap a
impl Eq for () -> Int -> Wrap[Int] do
    eq = _ _ -> false
end
g :: () -> Int -> Wrap[Int] = bare_wrap
bare_wrap == bare_wrap
"#;
        let err_r1_unit = Host::new()
            .with_value("bare_wrap", BareWrapHostLabel)
            .eval_str(repro1_unit)
            .expect_err("R17-B-HIGH-1 Repro 1 () -> Int -> Wrap[Int] must block bare_wrap == bare_wrap")
            .to_string();
        assert!(
            err_r1_unit.contains("Eq") && err_r1_unit.contains("overlapping"),
            "R17-B-HIGH-1 Repro 1 expected overlapping Eq error, got:\n{}",
            err_r1_unit
        );

        // Repro 1b: polymorphic first argument `impl Eq for a -> Int -> Wrap[Int]`.
        let repro1_poly = r#"
type Wrap[a] = | Wrap a
impl Eq for a -> Int -> Wrap[Int] do
    eq = _ _ -> false
end
g :: () -> Int -> Wrap[Int] = bare_wrap
bare_wrap == bare_wrap
"#;
        let err_r1_poly = Host::new()
            .with_value("bare_wrap", BareWrapHostLabel)
            .eval_str(repro1_poly)
            .expect_err("R17-B-HIGH-1 Repro 1 a -> Int -> Wrap[Int] must block bare_wrap == bare_wrap")
            .to_string();
        assert!(
            err_r1_poly.contains("Eq") && err_r1_poly.contains("overlapping"),
            "R17-B-HIGH-1 Repro 1 poly expected overlapping Eq error, got:\n{}",
            err_r1_poly
        );

        // Repro 2a: two-impl coherence `impl Eq for Wrap[()]` + `impl Eq for () -> Int -> Wrap[Int]`.
        let repro2_coherence = r#"
type Wrap[a] = | Wrap a
impl Eq for Wrap[()] do
    eq = _ _ -> true
end
impl Eq for () -> Int -> Wrap[Int] do
    eq = _ _ -> false
end
0
"#;
        let err_r2_coh = check_err_msg(repro2_coherence);
        assert!(
            err_r2_coh.contains("Duplicate") || err_r2_coh.contains("overlapping"),
            "R17-B-HIGH-1 Repro 2 two-impl Wrap[()] vs () -> Int -> Wrap[Int] must fail coherence, got:\n{}",
            err_r2_coh
        );

        // Repro 2b: single-impl structural fallback `Wrap[()]` vs `impl Eq for () -> Int -> Wrap[Int]`.
        let repro2_fallback = r#"
type Wrap[a] = | Wrap a
impl Eq for () -> Int -> Wrap[Int] do
    eq = _ _ -> false
end
w :: Wrap[()] = Wrap ()
w == w
"#;
        let err_r2_fb = check_err_msg(repro2_fallback);
        assert!(
            err_r2_fb.contains("Eq") && err_r2_fb.contains("overlapping"),
            "R17-B-HIGH-1 Repro 2 Wrap[()] fallback must be blocked by () -> Int -> Wrap[Int], got:\n{}",
            err_r2_fb
        );

        // Repro 3: `Phantom[[Other Int | r]]` vs `Phantom[() -> Int -> Wrap[Int]]`.
        let repro3_open = r#"
type Wrap[a] = | Wrap a
record Phantom[a] = { id :: Int }
impl Eq for Phantom[() -> Int -> Wrap[Int]] do
    eq = _ _ -> false
end
mk :: a -> Phantom[a]
mk = _ -> Phantom { id = 1 }
p = mk v
p == p
"#;
        let err_r3 = Host::new()
            .with_value("v", OpenOtherHostVar)
            .eval_str(repro3_open)
            .expect_err("R17-B-HIGH-1 Repro 3 Phantom[[Other Int | r]] must be blocked by Phantom[() -> Int -> Wrap[Int]]")
            .to_string();
        assert!(
            err_r3.contains("Eq") && err_r3.contains("overlapping"),
            "R17-B-HIGH-1 Repro 3 expected overlapping Eq error, got:\n{}",
            err_r3
        );

        // Negative controls: disjoint curried functions coexist cleanly.
        let repro_neg_coexist = r#"
type Wrap[a] = | Wrap a
impl Eq for Wrap[()] do
    eq = _ _ -> false
end
impl Eq for Int -> Int -> Wrap[Int] do
    eq = _ _ -> true
end
w :: Wrap[()] = Wrap ()
w == w
"#;
        assert_eq!(
            eval_ok(repro_neg_coexist),
            Data::Boolean(false),
            "R17-B-HIGH-1 Wrap[()] and Int -> Int -> Wrap[Int] remain disjoint and coexist"
        );

        let repro3_neg_open = r#"
record Phantom[a] = { id :: Int }
impl Eq for Phantom[() -> Int -> Int] do
    eq = _ _ -> false
end
mk :: a -> Phantom[a]
mk = _ -> Phantom { id = 1 }
p = mk v
p == p
"#;
        assert_eq!(
            Host::new()
                .with_value("v", OpenOtherHostVar)
                .eval_str(repro3_neg_open)
                .expect("R17-B-HIGH-1 Phantom[[Other Int | r]] must stay disjoint from Phantom[() -> Int -> Int]"),
            Data::Boolean(true),
            "R17-B-HIGH-1 Phantom[[Other Int | r]] uses structural Eq against Phantom[() -> Int -> Int]"
        );
    }

    // 2. [R17-B-HIGH-2] Sealed opaque ADT vs its own unapplied payload constructor
    //    across same-file inline modules and separate compilation (`ModuleCache`),
    //    plus positive controls (`SealedColor` and `Secret[Int]`).
    {
        // Same-file pure-KK repro: `opaque type Secret[a] = | Wrap a` outside `m`
        // with `impl Eq for Secret[()]` + `impl Eq for Int -> Secret[Int]`.
        let same_file_two_impl = r#"
m = module do
    @pub { Secret, mk-unit, mk-ctor }
    opaque type Secret[a] = | Wrap a
    mk-unit = () -> Wrap ()
    mk-ctor = () -> Wrap
end
use m.{ Secret }
impl Eq for Secret[()] do
    eq = _ _ -> true
end
impl Eq for Int -> Secret[Int] do
    eq = _ _ -> false
end
0
"#;
        let err_sf_two = check_err_msg(same_file_two_impl);
        assert!(
            err_sf_two.contains("Duplicate") || err_sf_two.contains("overlapping"),
            "R17-B-HIGH-2 same-file Secret[()] vs Int -> Secret[Int] must fail coherence, got:\n{}",
            err_sf_two
        );

        // Same-file curried sealed opaque ADT: `Secret[()]` vs `() -> Int -> Secret[Int]`.
        let same_file_curried = r#"
m = module do
    @pub { Secret, mk-unit }
    opaque type Secret[a] = | Wrap a
    mk-unit = () -> Wrap ()
end
use m.{ Secret }
impl Eq for Secret[()] do
    eq = _ _ -> true
end
impl Eq for () -> Int -> Secret[Int] do
    eq = _ _ -> false
end
0
"#;
        let err_sf_curried = check_err_msg(same_file_curried);
        assert!(
            err_sf_curried.contains("Duplicate") || err_sf_curried.contains("overlapping"),
            "R17-B-HIGH-2 same-file Secret[()] vs () -> Int -> Secret[Int] must fail coherence, got:\n{}",
            err_sf_curried
        );

        // Same-file structural fallback on `Phantom[Secret[()]]` vs `impl Eq for Phantom[Int -> Secret[Int]]`.
        let same_file_phantom_fb = r#"
m = module do
    @pub { Secret }
    opaque type Secret[a] = | Wrap a
end
use m.{ Secret }
record Phantom[a] = { id :: Int }
impl Eq for Phantom[Int -> Secret[Int]] do
    eq = _ _ -> false
end
p :: Phantom[Secret[()]] = Phantom { id = 1 }
p == p
"#;
        let err_sf_fb = check_err_msg(same_file_phantom_fb);
        assert!(
            err_sf_fb.contains("Eq") && err_sf_fb.contains("overlapping"),
            "R17-B-HIGH-2 Phantom[Secret[()]] structural fallback must be blocked by Phantom[Int -> Secret[Int]], got:\n{}",
            err_sf_fb
        );

        // Positive control 1: nullary `SealedColor` coexists with `Int -> SealedColor`.
        let sealed_color_ok = r#"
m = module do
    @pub { SealedColor, mk-red }
    opaque type SealedColor = | Red | Blue
    mk-red = () -> Red
end
use m.{ SealedColor, mk-red }
impl Eq for SealedColor do
    eq = _ _ -> false
end
impl Eq for Int -> SealedColor do
    eq = _ _ -> true
end
c = mk-red ()
c == c
"#;
        assert_eq!(
            eval_ok(sealed_color_ok),
            Data::Boolean(false),
            "R17-B-HIGH-2 nullary SealedColor must still coexist with Int -> SealedColor"
        );

        // Positive control 2: `Secret[Int]` (non-unit payload) coexists with `Int -> Secret[Int]`.
        let secret_int_ok = r#"
m = module do
    @pub { Secret, mk-int }
    opaque type Secret[a] = | Wrap a
    mk-int = n -> Wrap n
end
use m.{ Secret, mk-int }
impl Eq for Secret[Int] do
    eq = _ _ -> false
end
impl Eq for Int -> Secret[Int] do
    eq = _ _ -> true
end
s = mk-int 7
s == s
"#;
        assert_eq!(
            eval_ok(secret_int_ok),
            Data::Boolean(false),
            "R17-B-HIGH-2 Secret[Int] must still coexist with Int -> Secret[Int]"
        );

        // Separate-compilation `ModuleCache` repro: `opaque type Secret = | Wrap ()`
        // imported with erased constructors overlaps `impl Eq for () -> Secret`,
        // while remaining disjoint from `Int -> Int` and `Int -> OtherAdt`.
        let mut cache = ModuleCache::new();
        let mut host = Host::new();
        let sec_mod = Module::from_parts(
            Source::named(
                "@pub { Secret, mk-val, mk-ctor }\nopaque type Secret = | Wrap ()\nmk-val = () -> Wrap ()\nmk-ctor = () -> Wrap\n",
                "r17_sec.kk",
            ),
            Vec::new(),
        )
        .with_name("r17_sec");

        let sep_two_impl = Module::from_parts(
            Source::named(
                "use r17_sec.{ Secret }\nimpl Eq for Secret do\n    eq = _ _ -> true\nend\nimpl Eq for () -> Secret do\n    eq = _ _ -> false\nend\n0\n",
                "r17_main_overlap.kk",
            ),
            vec![sec_mod.clone()],
        );
        let err_sep_two = host
            .compile_module_bytecode_with_cache(&sep_two_impl, &mut cache)
            .expect_err("R17-B-HIGH-2 separate-compilation Secret vs () -> Secret must fail coherence")
            .to_string();
        assert!(
            err_sep_two.contains("Duplicate") || err_sep_two.contains("overlapping"),
            "R17-B-HIGH-2 separate-compilation expected coherence error, got:\n{}",
            err_sep_two
        );

        let sep_phantom_fb = Module::from_parts(
            Source::named(
                "use r17_sec.{ Secret }\nrecord Phantom[a] = { id :: Int }\nimpl Eq for Phantom[() -> Secret] do\n    eq = _ _ -> false\nend\np :: Phantom[Secret] = Phantom { id = 1 }\np == p\n",
                "r17_main_phantom.kk",
            ),
            vec![sec_mod.clone()],
        );
        let err_sep_fb = host
            .compile_module_bytecode_with_cache(&sep_phantom_fb, &mut cache)
            .expect_err("R17-B-HIGH-2 separate-compilation Phantom[Secret] must be blocked by Phantom[() -> Secret]")
            .to_string();
        assert!(
            err_sep_fb.contains("Eq") && err_sep_fb.contains("overlapping"),
            "R17-B-HIGH-2 separate-compilation Phantom expected overlapping Eq error, got:\n{}",
            err_sep_fb
        );

        let sep_disjoint_int = Module::from_parts(
            Source::named(
                "use r17_sec.{ Secret, mk-val }\nimpl Eq for Secret do\n    eq = _ _ -> false\nend\nimpl Eq for Int -> Int do\n    eq = _ _ -> true\nend\ns = mk-val ()\ns == s\n",
                "r17_main_disjoint_int.kk",
            ),
            vec![sec_mod.clone()],
        );
        let bc_disjoint_int = host
            .compile_module_bytecode_with_cache(&sep_disjoint_int, &mut cache)
            .expect("R17-B-HIGH-2 separate-compilation Secret must coexist with Int -> Int");
        assert_eq!(
            host.run_bytecode(bc_disjoint_int)
                .expect("R17-B-HIGH-2 separate-compilation Secret + Int -> Int must run"),
            Data::Boolean(false),
            "R17-B-HIGH-2 separate-compilation Secret dispatches custom Eq while coexisting with Int -> Int"
        );

        let sep_disjoint_other = Module::from_parts(
            Source::named(
                "use r17_sec.{ Secret, mk-val }\ntype OtherAdt = | Other Int\nimpl Eq for Secret do\n    eq = _ _ -> false\nend\nimpl Eq for Int -> OtherAdt do\n    eq = _ _ -> true\nend\ns = mk-val ()\ns == s\n",
                "r17_main_disjoint_other.kk",
            ),
            vec![sec_mod],
        );
        let bc_disjoint_other = host
            .compile_module_bytecode_with_cache(&sep_disjoint_other, &mut cache)
            .expect("R17-B-HIGH-2 separate-compilation Secret must coexist with Int -> OtherAdt");
        assert_eq!(
            host.run_bytecode(bc_disjoint_other)
                .expect("R17-B-HIGH-2 separate-compilation Secret + Int -> OtherAdt must run"),
            Data::Boolean(false),
            "R17-B-HIGH-2 separate-compilation Secret dispatches custom Eq while coexisting with Int -> OtherAdt"
        );
    }
}
