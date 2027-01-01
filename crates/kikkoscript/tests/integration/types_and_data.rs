//! Integration tests for Hindley-Milner + Rémy row + effect-row inference, ADTs, exhaustiveness, Vaporization, Maps/Sets, Strings, formatting, and Open Protocols.
use std::path::PathBuf;

use kikkoscript::*;

#[test]
fn kebab_case_naming_and_subtraction_hint() {
    let src = r#"
macro do-twice = [expr] -> Block [expr, expr]

record User-Profile = {
    first-name :: String,
    retry-count :: Int,
}

record Not-Found-Item = {
    item-id :: Int,
}

my-math = module do
    @pub { base-10, sub-one, diff-pair }
    base-10 = 10
    sub-one = n->n - 1
    diff-pair = (first-val, second-val) -> first-val - second-val
end

use my-math.{base-10, sub-one, diff-pair}

user-profile = User-Profile {
    first-name = "Ada",
    retry-count = 3,
}

describe-status = st -> match st do
    | Not-Found (Not-Found-Item { item-id = id }) -> id
    | Ok-Result val                               -> val
end

step-count = 0
do-twice do step-count = step-count + 1 end

(
    sub-one base-10,
    diff-pair (base-10, 1-2),
    user-profile.first-name,
    user-profile.retry-count,
    describe-status (Not-Found (Not-Found-Item { item-id = 404 })),
    describe-status (Ok-Result 200),
    step-count,
)
"#;
    let closure = compile(Source::source(src)).expect("kebab-case program should compile");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::Integer(9),
            Data::Integer(11),
            Data::String("Ada".into()),
            Data::Integer(3),
            Data::Integer(404),
            Data::Integer(200),
            Data::Integer(2),
        ])
    );

    // Multi-file kebab-case module (`my-math.kk`) via `Module::from_parts`
    let child = Module::from_parts(
        Source::new("@pub { double-it }\ndouble-it = n -> n * 2\n", &PathBuf::from("src/my-math.kk")),
        vec![],
    );
    let root = Module::from_parts(
        Source::new("use my-math.{double-it}\ndouble-it 21\n", &PathBuf::from("src/main.kk")),
        vec![child],
    );
    assert_eq!(
        run(compile_module(&root).unwrap()).unwrap(),
        Data::Integer(42)
    );

    // Unspaced `x-y` produces a friendly kebab-case subtraction hint
    let err = compile(Source::source("x = 5\ny = 3\nx-y"))
        .expect_err("undefined kebab-case `x-y` must error with subtraction hint");
    let msg = err.to_string();
    assert!(
        msg.contains("kebab-case") && msg.contains("x - y"),
        "expected subtraction hint, got:\n{}",
        msg
    );
}

#[test]
fn hm_type_inference_polymorphism_and_constrained_operators() {
    use kikkoscript::{compile_checked, typecheck};

    // 1. Polymorphic functions, direct recursion, mutual recursion, and
    //    constrained `Num` operators all infer cleanly without annotations.
    let src = r#"
id = x -> x
add = (a, b) -> a + b
sq = x -> x * x
fib = n -> if n <= 1 do n else fib (n - 1) + fib (n - 2) end
even = n -> if n == 0 do true else odd (n - 1) end
odd  = n -> if n == 0 do false else even (n - 1) end

(
    id 1,
    id "hi",
    add (1, 2),
    "a" ~ "b",
    [1] ++ [2],
    sq 5,
    sq 2.5,
    fib 6,
    even 4,
)
"#;
    let (closure, inferred) =
        compile_checked(Source::source(src)).expect("valid polymorphic program must type-check");
    assert!(inferred.effects.is_empty(), "program should be pure");
    assert_eq!(
        inferred.to_string(),
        "(Int, String, Int, String, List[Int], Int, Rat, Int, Bool)"
    );
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::Integer(1),
            Data::String("hi".into()),
            Data::Integer(3),
            Data::String("ab".into()),
            Data::list(vec![Data::Integer(1), Data::Integer(2)]),
            Data::Integer(25),
            Data::rat(Rat::new(25, 4).unwrap()),
            Data::Integer(8),
            Data::Boolean(true),
        ])
    );

    // Constrained operator schemes pretty-print cleanly.
    assert_eq!(
        typecheck(Source::source("(a, b) -> a + b")).unwrap().to_string(),
        "Num[a] => (a, a) -> a"
    );
    assert_eq!(
        typecheck(Source::source("x -> x * x")).unwrap().to_string(),
        "Num[a] => a -> a"
    );

    // 2. Static type errors caught BEFORE execution
    assert!(typecheck(Source::source("1 + \"hi\"")).is_err());
    assert!(typecheck(Source::source("true + false")).is_err());
    assert!(typecheck(Source::source("\"a\" + \"b\"")).is_err());
    assert!(typecheck(Source::source("\"a\" - \"b\"")).is_err());
    assert!(typecheck(Source::source("if 123 do 1 else 2 end")).is_err());
    assert!(typecheck(Source::source("if true do 1 else \"no\" end")).is_err());
    assert!(typecheck(Source::source("(1, 2) == (1, 2, 3)")).is_err());

    // 3. Occurs check catches unguarded infinite type (`x -> x x`)
    let err_inf = typecheck(Source::source("x -> x x")).expect_err("x -> x x must fail occurs check");
    assert!(
        err_inf.to_string().contains("Infinite type"),
        "expected infinite type error, got:\n{}",
        err_inf
    );
}

#[test]
fn remy_open_records_variants_polymorphic_modules_and_mut_soundness() {
    use kikkoscript::{compile_checked, typecheck};

    // 1. Open Rémy structural records + declared ADTs + polymorphic modules
    let src = r#"
type Option[a] =
    | Some a
    | None

record Not-Found-Info = { item-id :: Int, url :: String }

type Lookup-Status =
    | Not-Found Not-Found-Info
    | Ok-Result Int

record Point-Extra = { x :: Int, y :: Int, extra :: Bool }
record Open-Other = { x :: String, other :: Int }

get-x = r -> r.x

m = module do
    @pub { id, pair }
    id = x -> x
    pair = x -> (x, x)
end
use m.{id}

describe = st -> match st do
    | Not-Found (Not-Found-Info { item-id = n, .. }) -> n
    | Ok-Result n                                    -> n
end

opts = [Some 1, None]

(
    get-x (Point-Extra { x = 10, y = 20, extra = true }),
    get-x (Open-Other { x = "open", other = 99 }),
    m.id 42,
    m.id "poly",
    id true,
    id [1, 2],
    describe (Not-Found (Not-Found-Info { item-id = 404, url = "/x" })),
    describe (Ok-Result 200),
    opts,
)
"#;
    let (closure, inferred) =
        compile_checked(Source::source(src)).expect("open rows & poly modules must type-check");
    assert!(inferred.effects.is_empty());
    assert!(inferred.to_string().contains("List[Option[Int]]"));
    assert!(run(closure).is_ok());

    // Open record function prints round-trippable `{ x :: a, .. } -> a`
    assert_eq!(
        typecheck(Source::source("r -> r.x")).unwrap().to_string(),
        "{ x :: a, .. } -> a"
    );

    // Missing field caught statically
    let err_field = typecheck(Source::source(
        "record Host-Only = { host :: String }\n(Host-Only { host = \"localhost\" }).port",
    ))
    .expect_err("missing field must fail static type check");
    assert!(
        err_field.to_string().contains("missing required field"),
        "unexpected error:\n{}",
        err_field
    );

    // Undeclared data constructors and patterns are rejected statically (mandatory `type` ADTs).
    let err_undeclared_ctor = typecheck(Source::source("Som 1"))
        .expect_err("undeclared constructor must fail static check");
    assert!(
        err_undeclared_ctor.to_string().contains("Unknown constructor `Som`"),
        "unexpected error:\n{}",
        err_undeclared_ctor
    );
    let err_undeclared_pat = typecheck(Source::source(
        "match 1 do | Som x -> x | _ -> 0 end",
    ))
    .expect_err("undeclared pattern constructor must fail static check");
    assert!(
        err_undeclared_pat.to_string().contains("Unknown constructor `Som`"),
        "unexpected error:\n{}",
        err_undeclared_pat
    );
    // Declared ADT constructors check exhaustiveness strictly unless `_` is provided.
    let err_var = typecheck(Source::source(
        "type Choice = | Pick Int | Empty | Other Int\nmatch (Other 1) do | Pick x -> x | Empty -> 0 end",
    ))
    .expect_err("non-exhaustive ADT match must fail static check");
    assert!(
        err_var.to_string().contains("Non-exhaustive") || err_var.to_string().contains("Other"),
        "unexpected error:\n{}",
        err_var
    );
    assert_eq!(
        typecheck(Source::source(
            "type Choice = | Pick Int | Empty | Other Int\nmatch (Other 1) do | Pick x -> x | Empty -> 0 | _ -> -1 end"
        ))
        .unwrap()
        .to_string(),
        "Int"
    );

    // 2. Monomorphic `mut` soundness (Value Restriction) vs. immutable shadowing
    let err_mut_poly = typecheck(Source::source(
        r#"
mut bucket = []
bucket := [1]
bucket := ["oops"]
bucket
"#,
    ))
    .expect_err("mutating a mutable list with incompatible element types must fail");
    assert!(
        err_mut_poly.to_string().contains("Type mismatch"),
        "unexpected error:\n{}",
        err_mut_poly
    );

    // Same-scope immutable shadowing across types is 100% sound.
    assert_eq!(
        typecheck(Source::source("v = 1\nv = \"str\"\nv = n -> n + 1\nv 41"))
            .unwrap()
            .to_string(),
        "Int"
    );
}

#[test]
fn effect_row_inference_discharge_conditions_and_full_prelude() {
    use kikkoscript::{
        compile_module_with_prelude_checked, compile_with_prelude_checked, prelude_source,
        typecheck, typecheck_with_prelude, Session,
    };

    // 1. Generative nominal effect isolation: handling `m1.Read` discharges
    //    ONLY `m1.Read`, leaving `m2.Read` in the residual effect row.
    let src_partial_discharge = r#"
m1 = module do
    @pub { Read, get }
    effect Read
    get = () -> Read ()
end
m2 = module do
    @pub { Read, get }
    effect Read
    get = () -> Read ()
end
handle (m1.get () + m2.get ()) with k do
    | m1.Read () -> k.resume 10
end
"#;
    let partial = typecheck(Source::source(src_partial_discharge)).unwrap();
    assert_eq!(partial.effects.len(), 1);
    assert_eq!(partial.effects.iter().next().unwrap().name, "Read");

    // Handling BOTH discharges everything -> pure `Int`
    let src_full_discharge = r#"
m1 = module do
    @pub { Read, get }
    effect Read
    get = () -> Read ()
end
m2 = module do
    @pub { Read, get }
    effect Read
    get = () -> Read ()
end
handle do
    handle (m1.get () + m2.get ()) with k do
        | m1.Read () -> k.resume 10
    end
end with k do
    | m2.Read () -> k.resume 32
end
"#;
    let full = typecheck(Source::source(src_full_discharge)).unwrap();
    assert_eq!(full.to_string(), "Int");
    assert!(full.effects.is_empty());

    // 2. First-class effect passed into higher-order `map`: `map Ask [1, 2, 3]`
    let src_ho_eff = r#"
effect Ask
map Ask [1, 2, 3]
"#;
    let ho_eff = typecheck_with_prelude(Source::source(src_ho_eff)).unwrap();
    assert!(
        ho_eff.effects.iter().any(|t| t.name == "Ask"),
        "expected Ask in effect row, got: {}",
        ho_eff
    );

    // 3. Row-typed conditions, warnings, and keyword restarts in the type/effect system
    let cond_res = typecheck(Source::source("raise :bad 1")).unwrap();
    assert!(cond_res.effects.iter().any(|t| t.name == "raise :bad" && t.is_condition()));

    let warn_res = typecheck(Source::source("warn :old 1")).unwrap();
    assert_eq!(warn_res.to_string(), "() can warn :old");

    // Restart arm return type mismatch caught statically
    assert!(typecheck(Source::source(
        "restart (1 + 2) with do | :use-str s -> \"wrong\" end"
    ))
    .is_err());

    // `k.restart` accepts both payloadless (`:skip ()`) and payloaded (`:use-value 42`)
    // keyword restarts in the SAME handler arm, while rejecting invalid tag types
    // such as `Int` or stringly-typed `"Use-Value"`.
    let ok_restarts = typecheck_with_prelude(Source::source(
        r#"
handle (
    restart (raise :bad 1) with do
        | :use-value v -> if is-int v do v else 0 end
        | :skip        -> 0
    end
) with k do
    | raise :bad _ -> if k.has-restart :use-value do
        k.restart :use-value 42
    else
        k.restart :skip ()
    end
end
"#,
    ))
    .expect("both keyword restart forms must type-check in one arm");
    assert_eq!(ok_restarts.to_string(), "Int");
    assert!(ok_restarts.effects.is_empty());

    assert!(typecheck(Source::source(
        "handle (raise :bad 1) with k do | raise :bad _ -> k.restart 123 () end"
    ))
    .is_err());
    assert!(typecheck(Source::source(
        "handle (raise :bad 1) with k do | raise :bad _ -> k.restart \"Use-Value\" () end"
    ))
    .is_err());

    // 4. ENTIRE `prelude.kk` standard library passes static HM + row + effect checking.
    let prelude_ty =
        typecheck(prelude_source()).expect("entire pure-KikkoScript prelude.kk must type-check");
    assert!(prelude_ty.effects.is_empty());

    // Verify exact inferred types of key prelude functions via `Session::type_of`
    let session = Session::with_prelude().unwrap();
    assert_eq!(session.type_of("count").unwrap().to_string(), "List[a] -> Int");
    assert_eq!(
        session.type_of("map").unwrap().to_string(),
        "(a -> b can e) -> List[a] -> List[b] can e"
    );
    assert_eq!(
        session.type_of("filter").unwrap().to_string(),
        "(a -> Bool can e) -> List[a] -> List[a] can e"
    );
    assert_eq!(
        session.type_of("first").unwrap().to_string(),
        "List[a] -> a can raise :std/empty-list"
    );
    assert_eq!(
        session.type_of("run-state").unwrap().to_string(),
        "a -> (() -> b can (State-Get, State-Put, ..e)) -> (b, a) can e"
    );
    assert_eq!(
        session.type_of("with-default 0 (-> first [])").unwrap().to_string(),
        "Int"
    );
    assert_eq!(
        session.type_of("map Some [1, 2]").unwrap().to_string(),
        "List[Option[Int]]"
    );
    // Polymorphic `[&]` `unwrap` & `unwrap-or` narrow return type AND exact condition row per arm,
    // while pure-HM split helpers (`option-unwrap`, `ok-unwrap`, `option-or`, `result-or`) work in HOFs.
    assert_eq!(
        session.type_of("unwrap (Some 42)").unwrap().to_string(),
        "Int can raise :std/unwrap-none"
    );
    assert_eq!(
        session.type_of("unwrap (Ok 42)").unwrap().to_string(),
        "Int can raise :std/unwrap-err"
    );
    assert_eq!(
        session.type_of("unwrap-or 0 (Some 42)").unwrap().to_string(),
        "Int"
    );
    assert_eq!(
        session.type_of("unwrap-or 0 (Ok 42)").unwrap().to_string(),
        "Int"
    );
    assert_eq!(
        session.type_of("map option-unwrap [Some 1, Some 2]").unwrap().to_string(),
        "List[Int] can raise :std/unwrap-none"
    );
    assert_eq!(
        session.type_of("map ok-unwrap [Ok 1, Ok 2]").unwrap().to_string(),
        "List[Int] can raise :std/unwrap-err"
    );
    assert_eq!(
        session.type_of("map (option-or 0) [Some 1, None]").unwrap().to_string(),
        "List[Int]"
    );
    assert_eq!(
        session.type_of("map (result-or 0) [Ok 1, Err 'bad']").unwrap().to_string(),
        "List[Int]"
    );
    assert!(
        session.type_of("unwrap 42").is_err(),
        "unwrap must reject non-Option/Result arguments statically"
    );
    assert!(
        session.type_of("unwrap-or 0 42").is_err(),
        "unwrap-or must reject non-Option/Result arguments statically"
    );
    assert!(
        session.type_of("Som 42").is_err(),
        "typo constructor Som must be rejected statically"
    );
    // Split-domain union call `(Option[Int] | Result[Int, String])` combines both arms cleanly.
    let split_unwrap_ty = typecheck_with_prelude(Source::source(
        "f = (x :: Option[Int] | Result[Int, String]) -> unwrap x\nf",
    ))
    .expect("unwrap on explicit Option[Int] | Result[Int, String] union must typecheck");
    assert_eq!(
        split_unwrap_ty.to_string(),
        "(Option[Int] | Result[Int, String]) -> Int can (raise :std/unwrap-err, raise :std/unwrap-none)"
    );

    // 5. End-to-end checked compile + run with prelude and multi-file module tree
    let (checked_closure, checked_ty) = compile_with_prelude_checked(Source::source(
        "run-state 10 (() -> do\n    a = get-state ()\n    put-state (a + 5)\n    a * 2\nend)",
    ))
    .unwrap();
    assert_eq!(checked_ty.to_string(), "(Int, Int)");
    assert_eq!(
        run(checked_closure).unwrap(),
        Data::tuple(vec![Data::Integer(20), Data::Integer(15)])
    );

    let child = Module::from_parts(
        Source::new("@pub { double-all }\ndouble-all = map (x -> x * 2)\n", &PathBuf::from("src/m.kk")),
        vec![],
    );
    let root = Module::from_parts(
        Source::new("use m.{double-all}\ndouble-all [1, 2, 3]\n", &PathBuf::from("src/main.kk")),
        vec![child],
    );
    let (pkg_closure, pkg_ty) = compile_module_with_prelude_checked(&root).unwrap();
    assert_eq!(pkg_ty.to_string(), "List[Int]");
    assert_eq!(
        run(pkg_closure).unwrap(),
        Data::list(vec![Data::Integer(2), Data::Integer(4), Data::Integer(6)])
    );
}

#[test]
fn inline_type_annotations_records_functions_and_effects() {
    use kikkoscript::{compile_with_prelude_checked, typecheck, typecheck_with_prelude};

    let src = r#"
;; Variable, mutable variable, expression ascription, and parameter annotations
answer :: Int = (40 + 2) :: Int
mut counter :: Int = 0
counter := counter + 1

;; Parameter + return annotations with polymorphic type variables (`a`, `b`)
swap-pair = (x :: a, y :: b) -> (y, x) :: (b, a)

record User-Info = { name :: String, age :: Int, active :: Bool }
record Point = { x :: Int, y :: Int }

;; Open structural record annotation `{ name :: String, .. }` accepts extra fields.
greet = (user :: { name :: String, .. }) -> "Hi, " ~ user.name

;; Nominal record annotation `Point` and open record annotation `{ x :: Int, .. }`
origin :: Point = Point { x = 0, y = 0 }
origin-open :: { x :: Int, .. } = Point { x = 0, y = 0 }

;; Higher-order function parameter annotation + effect row annotation
apply-twice = (f :: (Int -> Int), n :: Int) -> f (f n)
safe-run = (f :: (() -> Int can Condition)) -> with-default 0 f

;; Unparenthesized typed parameter (`x :: Int -> ...`) & recursive signature annotation
inc = x :: Int -> x + 1
fact :: (Int -> Int) = n -> if n <= 1 do 1 else n * fact (n - 1) end

;; Block containing a single annotated binding
from-block = do
    inner :: Int = 7
    inc inner
end

(
    answer,
    counter,
    swap-pair (1, "ok"),
    greet (User-Info { name = "Ada", age = 36, active = true }),
    origin.x,
    apply-twice (n -> n + 3, 10),
    safe-run (() -> first []),
    fact 5,
    from-block,
)
"#;
    let (closure, inferred) = compile_with_prelude_checked(Source::source(src))
        .expect("annotated program must type-check");
    assert!(closure.lambda.verify());
    assert!(inferred.effects.is_empty());
    assert_eq!(
        inferred.to_string(),
        "(Int, Int, (String, Int), String, Int, Int, Int, Int, Int)"
    );
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::Integer(42),
            Data::Integer(1),
            Data::tuple(vec![Data::String("ok".into()), Data::Integer(1)]),
            Data::String("Hi, Ada".into()),
            Data::Integer(0),
            Data::Integer(16),
            Data::Integer(0),
            Data::Integer(120),
            Data::Integer(8),
        ])
    );

    // Mismatched inline annotations fail statically
    assert!(typecheck(Source::source("x :: String = 42")).is_err());
    assert!(typecheck(Source::source("(1 + 2) :: Bool")).is_err());
    assert!(typecheck(Source::source("f = (x :: Int) -> x :: String")).is_err());
    // Closed record annotation rejects extra fields, while open `{ x :: Int, .. }` accepts them.
    assert!(typecheck(Source::source(
        "record Extra-Rec = { x :: Int, extra :: Int }\nr :: { x :: Int } = Extra-Rec { x = 1, extra = 2 }\nr"
    ))
    .is_err());
    assert!(typecheck(Source::source(
        "record Extra-Rec = { x :: Int, extra :: Int }\nr :: { x :: Int, .. } = Extra-Rec { x = 1, extra = 2 }\nr.x"
    ))
    .is_ok());
    // Type annotation restricting `Num a` to `Int` rejects `String` and `Rat`
    assert!(typecheck(Source::source(
        "add-ints = (a :: Int, b :: Int) -> a + b\nadd-ints (\"a\", \"b\")"
    ))
    .is_err());
    assert!(typecheck(Source::source(
        "add-ints = (a :: Int, b :: Int) -> a + b\nadd-ints (1.5, 2.5)"
    ))
    .is_err());
    // Prelude assertion helpers also type-check cleanly
    let assert_ty = typecheck_with_prelude(Source::source("assert-eq 1 1")).unwrap();
    assert_eq!(assert_ty.to_string(), "() can raise :std/assertion-failed");
}

#[test]
fn vaporization_last_use_moves_fbip_and_record_updates() {
    use kikkoscript::{
        common::opcode::Opcode, compile_checked, compile_with_prelude_checked, typecheck,
    };

    // 1. Static bytecode proof: dead last-use locals emit `Opcode::Move`
    let dead_append = compile(Source::source("xs = [1, 2]\nxs ++ [3]")).unwrap();
    assert!(dead_append.lambda.verify());
    assert_eq!(dead_append.lambda.count_opcode(Opcode::Move), 1);
    assert_eq!(dead_append.lambda.count_opcode(Opcode::Load), 0);
    assert_eq!(
        run(dead_append).unwrap(),
        Data::list(vec![Data::Integer(1), Data::Integer(2), Data::Integer(3)])
    );

    // 2. Aliasing safety proof: live `xs` uses `Load` first, `Move` at final read;
    //    immutable value semantics are 100% preserved.
    let aliased = compile(Source::source("xs = [1, 2]\nys = xs ++ [3]\n(xs, ys)")).unwrap();
    assert!(aliased.lambda.verify());
    assert_eq!(aliased.lambda.count_opcode(Opcode::Load), 1); // first `xs`
    assert_eq!(aliased.lambda.count_opcode(Opcode::Move), 2); // final `xs` and `ys`
    assert_eq!(
        run(aliased).unwrap(),
        Data::tuple(vec![
            Data::list(vec![Data::Integer(1), Data::Integer(2)]),
            Data::list(vec![Data::Integer(1), Data::Integer(2), Data::Integer(3)]),
        ])
    );

    // 3. Captured locals are NEVER moved (always `Load`)
    let captured = compile(Source::source("xs = [1, 2]\nf = () -> xs\n(xs ++ [3], f ())")).unwrap();
    assert!(captured.lambda.verify());
    assert_eq!(
        run(captured).unwrap(),
        Data::tuple(vec![
            Data::list(vec![Data::Integer(1), Data::Integer(2), Data::Integer(3)]),
            Data::list(vec![Data::Integer(1), Data::Integer(2)]),
        ])
    );

    // 4. Functional record update `User { ..user, age = user.age + 1 }`:
    //    reads `user.age` via `Load`, then moves `user` via `Move` into `RecordUpdate`,
    //    preserving immutability under CoW aliasing.
    let rec_src = r#"
record User = { name :: String, age :: Int }
record Server-Cfg = { host :: String, port :: Int, tls :: Bool }

user = User { name = "Ada", age = 36 }
older = User { ..user, age = user.age + 1 }

;; Aliased record update preserves original immutably (CoW copy)
cfg = Server-Cfg { host = "localhost", port = 8080, tls = false }
prod = Server-Cfg { ..cfg, port = 443, tls = true }

;; Branch liveness: `xs` moved in BOTH branches when dead after `if`,
;; and preserved in BOTH branches when live after `if`.
pick = (flag, xs) -> if flag do [..xs, 1] else [..xs, 2] end
keep = (flag, xs) -> do
    next = if flag do [..xs, 1] else [..xs, 2] end
    (xs, next)
end

;; `mut` kill-set Vaporization: each `:=` kills previous `s`, moving `s` in-place.
mut s = "kikko"
s := s ~ "-"
s := s ~ "script"

(older, cfg.port, prod.port, prod.tls, pick (true, [0]), keep (false, [0]), s)
"#;
    let (rec_closure, rec_ty) =
        compile_checked(Source::source(rec_src)).expect("record update program must type-check");
    assert!(rec_closure.lambda.verify());
    assert!(rec_closure.lambda.count_opcode(Opcode::RecordUpdate) >= 2);
    assert!(rec_closure.lambda.count_opcode(Opcode::Move) >= 6);
    assert!(
        rec_ty.to_string().starts_with("(User, "),
        "unexpected record update type: {}",
        rec_ty
    );
    assert_eq!(
        run(rec_closure).unwrap(),
        Data::tuple(vec![
            Data::record(
                [
                    ("age".into(), Data::Integer(37)),
                    ("name".into(), Data::String("Ada".into())),
                ]
                .into_iter()
                .collect()
            ),
            Data::Integer(8080),
            Data::Integer(443),
            Data::Boolean(true),
            Data::list(vec![Data::Integer(0), Data::Integer(1)]),
            Data::tuple(vec![
                Data::list(vec![Data::Integer(0)]),
                Data::list(vec![Data::Integer(0), Data::Integer(2)]),
            ]),
            Data::String("kikko-script".into()),
        ])
    );

    // Record update on a non-record fails static type checking
    assert!(typecheck(Source::source("record Box-A = { a :: Int }\nBox-A { ..42, a = 1 }")).is_err());

    // 5. Large-scale O(N) FbiP scale test:
    //    10,000-element Vaporized list pipeline (`range` -> `map` -> `filter`) +
    //    5,000-step Functional-but-in-Place record update loop.
    let scale_src = r#"
record Counter = { count :: Int, tag :: String }
xs = range 0 10000
evens = filter (n -> n mod 2 == 0) xs

bump = (n, rec) -> if n == 0 do
    rec
else
    bump (n - 1, Counter { ..rec, count = rec.count + 1 })
end
final-rec = bump (5000, Counter { count = 0, tag = "fbip" })

(count xs, count evens, final-rec.count, final-rec.tag)
"#;
    let (scale_closure, scale_ty) =
        compile_with_prelude_checked(Source::source(scale_src)).unwrap();
    assert!(scale_closure.lambda.verify());
    assert_eq!(scale_ty.to_string(), "(Int, Int, Int, String)");
    assert_eq!(
        run(scale_closure).unwrap(),
        Data::tuple(vec![
            Data::Integer(10000),
            Data::Integer(5000),
            Data::Integer(5000),
            Data::String("fbip".into()),
        ])
    );
}

#[test]
fn named_recursive_types_and_match_exhaustiveness() {
    use kikkoscript::{compile_with_prelude_checked, typecheck, typecheck_with_prelude};

    // 1. Parametric recursive ADT (`Tree[a]`), first-class constructor `Leaf`,
    //    multi-line `Json` ADT, mutually recursive ADTs, and transparent aliases.
    let src = r#"
type Tree[a] =
    | Leaf a
    | Branch List[Tree[a]]

type Json =
    | J-Null
    | J-Bool Bool
    | J-Int Int
    | J-Str String
    | J-Arr List[Json]
    | J-Obj List[(String, Json)]

type Expr =
    | E-Num Int
    | E-Run Stmt

type Stmt =
    | S-Expr Expr
    | S-Done

record Point = { x :: Int, y :: Int }
type Pair[a] = (a, a)

tree-sum = (t :: Tree[Int]) -> match t do
    | Leaf n    -> n
    | Branch xs -> reduce (acc child -> acc + tree-sum child) 0 xs
end

tree-map = f t -> match t do
    | Leaf v    -> Leaf (f v)
    | Branch xs -> Branch (map (tree-map f) xs)
end

json-nodes = (j :: Json) -> match j do
    | J-Null     -> 1
    | J-Bool _   -> 1
    | J-Int _    -> 1
    | J-Str _    -> 1
    | J-Arr xs   -> 1 + reduce (acc item -> acc + json-nodes item) 0 xs
    | J-Obj kvs  -> 1 + reduce (acc pair -> do
        (_, v) = pair
        acc + json-nodes v
    end) 0 kvs
end

eval-expr = e -> match e do
    | E-Num n -> n
    | E-Run s -> eval-stmt s
end

eval-stmt = s -> match s do
    | S-Expr e -> eval-expr e
    | S-Done   -> 0
end

add-point = (p :: Point) -> p.x + p.y
swap-pair = (p :: Pair[a]) -> do
    (l, r) = p
    (r, l)
end

leaves = map Leaf [1, 2, 3]
sample-tree = Branch [Leaf 10, Branch leaves]
doubled-tree = tree-map (n -> n * 2) sample-tree

sample-json = J-Obj [
    ("ok", J-Bool true),
    ("items", J-Arr [J-Null, J-Int 7, J-Str "hi"]),
]

(
    tree-sum sample-tree,
    tree-sum doubled-tree,
    json-nodes sample-json,
    eval-expr (E-Run (S-Expr (E-Num 99))),
    eval-expr (E-Run S-Done),
    add-point (Point { x = 3, y = 4 }),
    swap-pair (1, 2),
)
"#;
    let (closure, inferred) = compile_with_prelude_checked(Source::source(src))
        .expect("recursive types & exhaustive matches should typecheck");
    assert!(closure.lambda.verify());
    assert_eq!(inferred.to_string(), "(Int, Int, Int, Int, Int, Int, (Int, Int))");
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::Integer(16),
            Data::Integer(32),
            Data::Integer(6),
            Data::Integer(99),
            Data::Integer(0),
            Data::Integer(7),
            Data::tuple(vec![Data::Integer(2), Data::Integer(1)]),
        ])
    );

    // Heterogeneous Tree rejected statically:
    assert!(typecheck(Source::source(
        "type Tree[a] = | Leaf a | Branch List[Tree[a]]\nBranch [Leaf 1, Leaf \"oops\"]\n"
    ))
    .is_err());

    // Cyclic type alias rejected cleanly:
    let cyclic = typecheck(Source::source("type Loop = Loop\nx :: Loop = 1\n"))
        .expect_err("cyclic alias must fail");
    assert!(
        cyclic.to_string().contains("Cyclic type alias"),
        "expected cyclic alias diagnostic, got:\n{}",
        cyclic
    );

    // 2. Compile-time exhaustiveness checks with concrete counterexamples:
    let bool_err = typecheck(Source::source("match true do | true -> 1 end"))
        .expect_err("missing false arm must fail");
    assert!(
        bool_err.to_string().contains("Non-exhaustive match")
            && bool_err.to_string().contains("false"),
        "got:\n{}",
        bool_err
    );

    let adt_err = typecheck(Source::source(
        "type Tree[a] = | Leaf a | Branch List[Tree[a]]\nf = t -> match t do | Leaf x -> x end\n",
    ))
    .expect_err("missing Branch arm must fail");
    assert!(
        adt_err.to_string().contains("Non-exhaustive match")
            && adt_err.to_string().contains("Branch _"),
        "got:\n{}",
        adt_err
    );

    let nested_adt_err = typecheck(Source::source(
        "type Tree[a] = | Leaf a | Branch List[Tree[a]]\nf = t -> match t do | Leaf true -> 1 | Branch _ -> 0 end\n",
    ))
    .expect_err("missing Leaf false must fail");
    assert!(
        nested_adt_err.to_string().contains("Leaf false"),
        "got:\n{}",
        nested_adt_err
    );

    let list_err = typecheck(Source::source("f = xs -> match xs do | [] -> 0 | [x] -> x end"))
        .expect_err("missing [_, _, .._] must fail");
    assert!(
        list_err.to_string().contains("[_, _, .._]"),
        "got:\n{}",
        list_err
    );

    let tuple_err = typecheck(Source::source(
        "f = p -> match p do | (true, true) -> 1 | (true, false) -> 2 | (false, false) -> 3 end",
    ))
    .expect_err("missing (false, true) must fail");
    assert!(
        tuple_err.to_string().contains("(false, true)"),
        "got:\n{}",
        tuple_err
    );

    let rec_err = typecheck(Source::source(
        "record Status = { ok :: Bool }\nf = r -> match r do | Status { ok = true } -> 1 end",
    ))
    .expect_err("missing { ok = false } must fail");
    assert!(
        rec_err.to_string().contains("{ ok = false }"),
        "got:\n{}",
        rec_err
    );

    let int_err = typecheck(Source::source("f = n -> match n do | 0 -> \"zero\" | 1 -> \"one\" end"))
        .expect_err("infinite Int match without wildcard must fail");
    assert!(
        int_err.to_string().contains("Non-exhaustive match"),
        "got:\n{}",
        int_err
    );

    // 3. Compile-time redundancy / unreachable arm checks:
    for (label, bad_src) in [
        ("arm after wildcard", "match 5 do | _ -> 1 | 5 -> 2 end"),
        ("duplicate Bool", "match true do | true -> 1 | true -> 2 | false -> 3 end"),
        ("duplicate Int literal", "match 1 do | 1 -> \"a\" | 1 -> \"b\" | _ -> \"c\" end"),
        (
            "narrow list after cons",
            "f = xs -> match xs do | [] -> 0 | [h, .._] -> h | [only] -> only end",
        ),
        (
            "duplicate ADT arm",
            "type Box[a] = | Wrap a\nf = b -> match b do | Wrap x -> x | Wrap _ -> 0 end\n",
        ),
    ] {
        let err = typecheck_with_prelude(Source::source(bad_src))
            .expect_err(&format!("expected redundant arm error for: {}", label));
        assert!(
            err.to_string().contains("Unreachable match arm"),
            "expected Unreachable match arm for {}, got:\n{}",
            label,
            err
        );
    }
}

#[test]
fn immutable_maps_and_sets_vaporized_structural_eq_and_inject() {
    use std::collections::{BTreeMap, BTreeSet};
    use kikkoscript::{compile_with_prelude_checked, typecheck, Host};

    let src = r#"
;; 1. Immutable Maps with inline type annotations & aliasing CoW safety
m1 :: Map[String, Int] = map-from [("a", 1), ("b", 2)]
m2 = map-assoc "c" 3 m1
m3 = map-dissoc "a" m2
m4 = m3 |> map-merge (map-from [("b", 20), ("d", 4)])
m5 = m4 |> map-update "b" 0 (n -> n + 5)
m6 = m5 |> select-keys ["b", "d", "missing"]
m7 = m5 |> map-filter (_ v -> v >= 10)

;; Compound structural keys (tuples & records) with universal structural equality.
coord-a = map-assoc (1, "north") 100 (map-empty ())
coord-b = map-from [((1, "north"), 100)]
same-coord-map = coord-a == coord-b

;; 2. Immutable Sets with algebraic set operations & structural equality
s1 :: Set[Int] = set-from [3, 1, 2, 2, 3]
s2 = set-conj 4 s1
s3 = set-disj 1 s2
s-other = set-from [3, 4, 5]
s-union = s3 |> set-union s-other
s-inter = set-intersect s3 s-other
s-diff = s3 |> set-diff s-other

;; 3. Vaporized scale test: 5,000-entry Map and 5,000-element Set built via TCO
build-map = (n, acc) -> if n == 0 do
    acc
else
    build-map (n - 1, map-assoc n (n * 2) acc)
end
big-map = build-map (5000, map-empty ())

build-set = (n, acc) -> if n == 0 do
    acc
else
    build-set (n - 1, set-conj n acc)
end
big-set = build-set (5000, set-empty ())

;; 4. Built-ins are 100% shadowable inside lexical closure scopes
shadowed = (() -> do
    map-count = n -> n + 100
    map-count 5
end) ()

(
    map-count m1,
    map-has "c" m1,
    map-get "b" m5,
    map-get "nope" m5,
    map-keys m6,
    map-vals m6,
    map-entries m7,
    same-coord-map,
    set-to-list s1,
    set-to-list s-union,
    set-to-list s-inter,
    set-to-list s-diff,
    s-inter |> set-is-subset s-union,
    s-union == set-from [2, 3, 4, 5],
    map-count big-map,
    map-get-or 2500 (-1) big-map,
    set-count big-set,
    set-has 4999 big-set,
    shadowed,
)
"#;
    let (closure, _) =
        compile_with_prelude_checked(Source::source(src)).expect("Map/Set program must typecheck");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::Integer(2),
            Data::Boolean(false),
            Data::label("Some", Data::Integer(25)),
            Data::label("None", Data::Unit),
            Data::list(vec![Data::String("b".into()), Data::String("d".into())]),
            Data::list(vec![Data::Integer(25), Data::Integer(4)]),
            Data::list(vec![Data::tuple(vec![
                Data::String("b".into()),
                Data::Integer(25),
            ])]),
            Data::Boolean(true),
            Data::list(vec![Data::Integer(1), Data::Integer(2), Data::Integer(3)]),
            Data::list(vec![
                Data::Integer(2),
                Data::Integer(3),
                Data::Integer(4),
                Data::Integer(5),
            ]),
            Data::list(vec![Data::Integer(3), Data::Integer(4)]),
            Data::list(vec![Data::Integer(2)]),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Integer(5000),
            Data::Integer(5000),
            Data::Integer(5000),
            Data::Boolean(true),
            Data::Integer(105),
        ])
    );

    // Static HM type errors caught for mismatched Map/Set element/key types:
    assert!(typecheck(Source::source(
        "m = map-from [(\"a\", 1)]\nmap-assoc 99 2 m\n"
    ))
    .is_err());
    assert!(typecheck(Source::source(
        "s = set-from [1, 2]\nset-conj \"oops\" s\n"
    ))
    .is_err());

    // Direct Rust Host + Inject round-trip for BTreeMap and BTreeSet.
    let mut host = Host::new();
    let rust_map: BTreeMap<String, i64> = host
        .eval_str_as("map-from [(\"port\", 8080), (\"workers\", 4)]")
        .unwrap();
    assert_eq!(rust_map.get("port"), Some(&8080));
    assert_eq!(rust_map.get("workers"), Some(&4));

    let rust_set: BTreeSet<i64> = host
        .eval_str_as("set-union (set-from [1, 2]) (set-from [2, 3])")
        .unwrap();
    assert_eq!(rust_set, [1, 2, 3].into_iter().collect());
}

#[test]
fn string_primitives_and_source_formatter() {
    let src = r#"
greeting = "  Hello, 世界!  "
trimmed = str-trim greeting
parts = str-split "," "alpha,beta,gamma"
joined = str-join " | " parts
replaced = str-replace "beta" "stable" "kikko-beta-v1"
chars = str-scalars "AλZ"
sliced = str-slice 1 5 "héllo-world"
clamped = str-slice (-5) 99 "abc"
empty-slice = str-slice 3 1 "abc"
lines = str-lines "one\ntwo\nthree"
words = str-words "  foo   bar  baz  "
rep = str-repeat 3 "ab"

(
    str-len "héllo",
    trimmed,
    joined,
    str-contains "script" "kikkoscript",
    str-starts-with "kikko" "kikko-core",
    str-ends-with ".kk" "main.kk",
    replaced,
    str-upper "kikko",
    str-lower "KIKKO",
    chars,
    sliced,
    clamped,
    empty-slice,
    to-string 42,
    to-string (Some 7),
    str-is-empty "",
    lines,
    words,
    rep,
)
"#;
    let (closure, _) =
        compile_with_prelude_checked(Source::source(src)).expect("string program should typecheck");
    assert!(closure.lambda.verify());
    let val = run(closure).expect("string program should evaluate");
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::Integer(5),
            Data::String("Hello, 世界!".into()),
            Data::String("alpha | beta | gamma".into()),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::String("kikko-stable-v1".into()),
            Data::String("KIKKO".into()),
            Data::String("kikko".into()),
            Data::list(vec![
                Data::String("A".into()),
                Data::String("λ".into()),
                Data::String("Z".into()),
            ]),
            Data::String("éllo".into()),
            Data::String("abc".into()),
            Data::String("".into()),
            Data::String("42".into()),
            Data::String("Some 7".into()),
            Data::Boolean(true),
            Data::list(vec![
                Data::String("one".into()),
                Data::String("two".into()),
                Data::String("three".into()),
            ]),
            Data::list(vec![
                Data::String("foo".into()),
                Data::String("bar".into()),
                Data::String("baz".into()),
            ]),
            Data::String("ababab".into()),
        ])
    );

    // Static type safety: passing non-String to `str-len` is rejected at compile time.
    assert!(
        typecheck_with_prelude(Source::source("str-len 123")).is_err(),
        "str-len on Int must be rejected statically"
    );
    assert!(
        typecheck_with_prelude(Source::source("str-join \", \" [1, 2]")).is_err(),
        "str-join on [Int] must be rejected statically"
    );

    // Opinionated source formatter preserves semantics and is idempotent.
    let formatted = kikkoscript::format_source(src).expect("format_source should succeed");
    assert_eq!(
        kikkoscript::format_source(&formatted).unwrap(),
        formatted,
        "format_source must be idempotent"
    );
    let (recompiled, _) = compile_with_prelude_checked(Source::source(&formatted))
        .expect("formatted program should still compile and typecheck");
    assert_eq!(run(recompiled).unwrap(), val);
}

#[test]
fn static_traits_dictionary_elaboration_coherence_lifecycle_and_record_dicts() {
    // 1. Both Option A (explicit plain record-of-functions dictionaries) and
    //    Option B (static single-parameter `trait` / `impl` elaborated to
    //    immutable records of functions), including constrained recursive ADTs,
    //    multi-constraint tuples, explicit `Describe[a] => ...` signatures,
    //    inferred context reduction, self-recursive constrained functions,
    //    nested constrained scopes, higher-order `map`, and lexical `mod`/`use`.
    let src = r#"
;; Option A: explicit plain record-of-functions dictionary (zero magic)
record Int-Renderer = { render :: Int -> String }
render-with = (dict, x) -> "<" ~ dict.render x ~ ">"
int-renderer = Int-Renderer { render = n -> "raw:" ~ to-string n }
opt-a = render-with (int-renderer, 7)

;; Option B: static single-parameter traits + constrained impls
type Tree[a] =
    | Leaf a
    | Branch List[Tree[a]]

fmt-mod = module do
    @pub { Describe, describe, shout-mod }
    trait Describe[a] = do
        describe :: a -> String
    end

    impl Describe for Int = do
        describe = n -> "Int(" ~ to-string n ~ ")"
    end

    impl Describe for String = do
        describe = s -> "Str(" ~ s ~ ")"
    end

    shout-mod = x -> str-upper (describe x)
end

use fmt-mod.{Describe, describe, shout-mod}

;; Built-in function used directly as trait method implementation
impl Describe for Bool = do
    describe = to-string
end

;; Constrained impl for lists
impl Describe[a] => Describe for List[a] = do
    describe = xs -> "[" ~ str-join ", " (map describe xs) ~ "]"
end

;; Recursive constrained impl over a parametric ADT
impl Describe[a] => Describe for Tree[a] = do
    describe = node -> match node do
        | Leaf v -> "Leaf(" ~ describe v ~ ")"
        | Branch kids -> "Branch[" ~ str-join ", " (map describe kids) ~ "]"
    end
end

;; Multi-constraint impl over tuples
impl (Describe[a], Describe[b]) => Describe for (a, b) = do
    describe = (x, y) -> "(" ~ describe x ~ ", " ~ describe y ~ ")"
end

;; Explicit constrained type annotation
banner :: (Describe[a] => a -> String) = x -> "<<" ~ describe x ~ ">>"

;; Inferred constrained function with context reduction (`Describe[List[a]]` -> `Describe[a]`)
wrap-desc = x -> describe [x]

;; Directly self-recursive constrained polymorphic function
repeat-desc = (n, x) ->
    if n <= 1 do describe x else describe x ~ "|" ~ repeat-desc (n - 1, x) end

;; Nested constrained function referencing both outer and inner dictionaries
outer-inner = x -> do
    inner = y -> describe x ~ ":" ~ describe y
    inner true
end

tree = Branch [Leaf 1, Branch [Leaf 2, Leaf 3]]

(
    opt-a,
    describe 42,
    describe "kikko",
    describe true,
    describe tree,
    describe (1, "ok"),
    map describe [1, 2],
    shout-mod "hi",
    banner 9,
    wrap-desc "z",
    repeat-desc (3, 5),
    outer-inner 42,
)
"#;
    let (closure, _) = compile_with_prelude_checked(Source::source(src))
        .expect("static trait program should typecheck");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::String("<raw:7>".into()),
            Data::String("Int(42)".into()),
            Data::String("Str(kikko)".into()),
            Data::String("true".into()),
            Data::String(
                "Branch[Leaf(Int(1)), Branch[Leaf(Int(2)), Leaf(Int(3))]]".into()
            ),
            Data::String("(Int(1), Str(ok))".into()),
            Data::list(vec![
                Data::String("Int(1)".into()),
                Data::String("Int(2)".into()),
            ]),
            Data::String("STR(HI)".into()),
            Data::String("<<Int(9)>>".into()),
            Data::String("[Str(z)]".into()),
            Data::String("Int(5)|Int(5)|Int(5)".into()),
            Data::String("Int(42):true".into()),
        ])
    );

    // 2. Mini Integrant-style `Lifecycle` trait paired with `defer` and `Write`
    let mut out = Vec::new();
    let port = {
        let mut host = Host::new().with_stdout(&mut out);
        let lifecycle_src = r#"
effect Write

record Db-Cfg = { url :: String, connected :: Bool }
record Http-Cfg = { port :: Int, listening :: Bool }
type Db-Pool = | Db-Pool Db-Cfg
type Http-Server = | Http-Server Http-Cfg

trait Lifecycle[a] = do
    start :: a -> a can Write
    stop :: a -> () can Write
end

impl Lifecycle for Db-Pool = do
    start = Db-Pool cfg -> do
        Write ("start:db:" ~ cfg.url ~ ",")
        Db-Pool (Db-Cfg { ..cfg, connected = true })
    end
    stop = Db-Pool cfg -> Write ("stop:db:" ~ cfg.url ~ ",")
end

impl Lifecycle for Http-Server = do
    start = Http-Server cfg -> do
        Write ("start:http:" ~ to-string cfg.port ~ ",")
        Http-Server (Http-Cfg { ..cfg, listening = true })
    end
    stop = Http-Server cfg -> Write ("stop:http:" ~ to-string cfg.port ~ ",")
end

boot = () -> do
    db = start (Db-Pool (Db-Cfg { url = "pg://local", connected = false }))
    defer (stop db)
    srv = start (Http-Server (Http-Cfg { port = 8080, listening = false }))
    defer (stop srv)
    match srv do
        | Http-Server cfg -> cfg.port
    end
end

boot ()
"#;
        i64::deserialize(
            host.eval_str(lifecycle_src)
                .expect("lifecycle program must succeed"),
        )
        .unwrap()
    };
    assert_eq!(port, 8080);
    assert_eq!(
        String::from_utf8(out).unwrap(),
        "start:db:pg://local,start:http:8080,stop:http:8080,stop:db:pg://local,"
    );

    // 3. Static type-checker rejections for invalid `trait` / `impl` usage and coherence.
    for (desc, bad_src) in [
        (
            "unknown trait method in impl",
            "trait P[a] = do f :: a -> String end\nimpl P for Int = do g = x -> \"no\" end\n",
        ),
        (
            "missing required trait method in impl",
            "trait P[a] = do f :: a -> String, g :: a -> Int end\nimpl P for Int = do f = x -> \"ok\" end\n",
        ),
        (
            "wrong return type in trait impl",
            "trait P[a] = do f :: a -> String end\nimpl P for Int = do f = n -> n + 1 end\n",
        ),
        (
            "missing impl at concrete call site",
            "trait P[a] = do f :: a -> String end\nimpl P for Int = do f = n -> to-string n end\nf \"oops\"\n",
        ),
        (
            "duplicate impl coherence violation",
            "trait P[a] = do f :: a -> String end\nimpl P for Int = do f = _ -> \"a\" end\nimpl P for Int = do f = _ -> \"b\" end\n",
        ),
        (
            "overlapping parametric impl coherence violation",
            "trait P[a] = do f :: a -> Int end\nimpl P for List[a] = do f = xs -> count xs end\nimpl P for List[Int] = do f = _ -> 0 end\n",
        ),
        (
            "blanket unconstrained impl over type variable",
            "trait P[a] = do f :: a -> Int end\nimpl P for a = do f = _ -> 0 end\n",
        ),
        (
            "non-exhaustive ADT match inside trait impl",
            "type Color = | Red | Blue\ntrait P[a] = do show :: a -> String end\nimpl P for Color = do show = c -> match c do | Red -> \"r\" end end\n",
        ),
        (
            "missing trait constraint in explicit constrained annotation",
            "trait A[a] = do fa :: a -> String end\ntrait B[a] = do fb :: a -> String end\nbad :: (A[a] => a -> String) = x -> fb x\n",
        ),
        (
            "specialized constrained type variable in explicit annotation",
            "trait A[a] = do fa :: a -> String end\nbad :: (A[a] => a -> Int) = x -> x + 1\n",
        ),
        (
            "trait method not referencing trait parameter",
            "trait Bad[a] = do const-zero :: () -> Int end\n",
        ),
    ] {
        assert!(
            typecheck_with_prelude(Source::source(bad_src)).is_err(),
            "invalid trait program must be rejected ({})",
            desc
        );
    }

    // 4. Incremental `Session` persistence across separate prompts (including
    //    coherence checks and constrained polymorphic helpers).
    let mut session = Session::with_prelude().unwrap();
    session
        .eval_str("trait Render[a] = do render :: a -> String end")
        .unwrap();
    session
        .eval_str("impl Render for Int = do render = n -> \"#\" ~ to-string n end")
        .unwrap();
    assert_eq!(
        session.eval_str("render 7").unwrap(),
        Data::String("#7".into())
    );
    assert!(
        session
            .eval_str("impl Render for Int = do render = _ -> \"dup\" end")
            .is_err(),
        "duplicate impl across Session prompts must be rejected by coherence"
    );
    session.eval_str("wrap = x -> \"[\" ~ render x ~ \"]\"").unwrap();
    assert_eq!(
        session.eval_str("wrap 42").unwrap(),
        Data::String("[#42]".into())
    );
}

#[test]
fn math_bitwise_record_map_bridges_and_data_selectors() {
    let src = r#"
;; 1. Core math, conversions & bitwise ops
a = abs (-42)
b = min 9 3
c = max 2.5 7.5
d = clamp 0 100 150
fl = floor 3.9
cl = ceil 3.1
rd = round 3.6
sq = round (sqrt 81.0)
el = round (ln (exp 4.0))
tr = round (cos 0.0 + sin 0.0 + tan 0.0)
conv = float-to-int (int-to-float 19)
p-ok = result-or 0 (parse-int " 42 ")
p-err = is-err (parse-int "nope")
pf-ok = round (result-or 0.0 (parse-float "3.5"))
bw = (
    bit-and 12 10,
    bit-or 12 10,
    bit-xor 12 10,
    bit-shl 1 4,
    bit-shr 32 2,
    bit-not 0,
)

;; 2. Record <-> Map bridges & Clojure 1.13-style data-driven `std.map.{ select, select-all }`
use std.map.{ select, select-all }
record Cfg-Rec = { host :: String, user :: String }
cfg-rec = Cfg-Rec { host = "localhost", user = "admin" }
r-keys = record-keys cfg-rec
r-has = (record-has "host" cfg-rec, record-has "nope" cfg-rec)
cfg-map = record-to-map cfg-rec

schema = Map-Select-Spec {
    required = ["host", "db"],
    defaults = map-from [("port", "5432"), ("tls", "true")],
}
incoming = map-from [("host", "db.local"), ("extra", "ignored")]
sel = incoming |> select schema
sel-all = incoming |> select-all schema

(
    (a, b, c, d, fl, cl, rd, sq, el, tr, conv, p-ok, p-err, pf-ok),
    bw,
    (r-keys, r-has, map-get "user" cfg-map),
    (
        map-get "host" sel.selected,
        map-get "port" sel.selected,
        sel.missing,
        map-keys sel.excess,
        map-has "extra" sel-all.selected,
        sel-all.missing,
    ),
)
"#;
    let (closure, _) =
        compile_with_prelude_checked(Source::source(src)).expect("program should typecheck");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::tuple(vec![
                Data::Integer(42),
                Data::Integer(3),
                Data::rat(Rat::new(15, 2).unwrap()),
                Data::Integer(100),
                Data::Integer(3),
                Data::Integer(4),
                Data::Integer(4),
                Data::Integer(9),
                Data::Integer(4),
                Data::Integer(1),
                Data::Integer(19),
                Data::Integer(42),
                Data::Boolean(true),
                Data::Integer(4),
            ]),
            Data::tuple(vec![
                Data::Integer(8),
                Data::Integer(14),
                Data::Integer(6),
                Data::Integer(16),
                Data::Integer(8),
                Data::Integer(-1),
            ]),
            Data::tuple(vec![
                Data::list(vec![
                    Data::String("host".into()),
                    Data::String("user".into()),
                ]),
                Data::tuple(vec![Data::Boolean(true), Data::Boolean(false)]),
                Data::label("Some", Data::String("admin".into())),
            ]),
            Data::tuple(vec![
                Data::label("Some", Data::String("db.local".into())),
                Data::label("Some", Data::String("5432".into())),
                Data::list(vec![Data::String("db".into())]),
                Data::list(vec![Data::String("extra".into())]),
                Data::Boolean(true),
                Data::list(vec![Data::String("db".into())]),
            ]),
        ])
    );

    // Soundness: `record-to-map` statically rejects heterogeneous records.
    assert!(
        typecheck_with_prelude(Source::source(
            "record Mixed-Cfg = { host :: String, port :: Int }\nrecord-to-map (Mixed-Cfg { host = \"localhost\", port = 5432 })"
        ))
        .is_err(),
        "record-to-map on heterogeneous record must be rejected statically"
    );
}

#[test]
fn exact_rat_bytes_and_dense_f64_arrays() {
    use kikkoscript::{Bytes, FloatArray, Host, Inject, Rat};

    assert!(std::mem::size_of::<Data>() <= 32);

    let src = r#"
;; 1. Exact rational arithmetic (`Rat`): Raku-style decimals (`0.1`) and `rat n d` constructor.
a :: Rat = 0.1
b :: Rat = rat 2 10
dyn-n = 1
dyn-d = 10
sum-exact = a + b == 0.3 and 0.1 == rat dyn-n dyn-d and 1/2 == 1 / 2
prod = rat 2 3 * rat 9 4
quot = rat 3 4 / rat 3 8
neg-abs = abs (-prod) == prod
clamped = clamp (rat 0 1) (rat 2 1) (rat 5 2)
ord-ok = rat 1 3 < rat 1 2 and rat 2 3 >= rat 4 6
zero-recovered = handle (rat 1 0) with do
    | raise :std/zero-div _ -> rat-from-int 0
end

;; 2. Immutable `Bytes` with binary framing, hex, XOR, UTF-8, and Vaporized `++`
hdr :: Bytes = bytes-write-u32-be 0x12345678
body = bytes-from-str "hi"
frame = hdr ++ body
u32-back = bytes-read-u32-be 0 frame
u64-buf = bytes-write-u64-be 9876543210123
u64-back = bytes-read-u64-be 0 u64-buf
sliced = bytes-slice 4 6 frame
text-back = bytes-to-str sliced
hex-str = bytes-to-hex (bytes-from-list [0xde, 0xad, 0xbe, 0xef])
hex-rt = match bytes-from-hex hex-str do
    | Ok bs -> bytes-len bs
    | Err _ -> -1
end
xored = bytes-to-hex (bytes-xor (bytes-from-list [0xff, 0x0f]) (bytes-from-list [0x0f, 0xf0]))
mut b-acc = bytes-empty ()
b-acc := bytes-push 65 b-acc
b-acc := bytes-push 66 b-acc
b-acc := bytes-set 1 90 b-acc
b-mut-str = bytes-to-str b-acc

;; 3. Dense contiguous `F64Array`
v1 :: F64Array = f64-from-list [1.0, 2.0, 3.0]
v2 = f64-scale 2.0 v1
v3 = f64-add v1 v2
dot-val = f64-dot v1 v2
sum-val = f64-sum v3
mut z = f64-zeros 2
z := f64-set 1 4.5 z
z := f64-push 5.5 z
z-slice = f64-slice 1 3 z

(
    sum-exact,
    rat-num prod,
    rat-den prod,
    rat-num quot,
    neg-abs,
    rat-num clamped,
    ord-ok,
    rat-num zero-recovered,
    u32-back,
    u64-back,
    text-back,
    hex-str,
    hex-rt,
    xored,
    b-mut-str,
    dot-val,
    sum-val,
    f64-get 0 z-slice,
    f64-to-list z-slice,
)
"#;

    let (closure, _) =
        compile_with_prelude_checked(Source::source(src)).expect("Rat/Bytes/F64Array check");
    assert!(closure.lambda.verify());

    let val = run(closure).expect("Rat/Bytes/F64Array runtime");
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Integer(3),
            Data::Integer(2),
            Data::Integer(2),
            Data::Boolean(true),
            Data::Integer(2),
            Data::Boolean(true),
            Data::Integer(0),
            Data::label("Some", Data::Integer(0x12345678)),
            Data::label("Some", Data::Integer(9876543210123)),
            Data::label("Ok", Data::String("hi".into())),
            Data::String("deadbeef".into()),
            Data::Integer(4),
            Data::String("f0ff".into()),
            Data::label("Ok", Data::String("AZ".into())),
            Data::Float(28.0),
            Data::Float(18.0),
            Data::label("Some", Data::Float(4.5)),
            Data::list(vec![Data::Float(4.5), Data::Float(5.5)]),
        ])
    );

    // Rust `Inject` round-trip for Rat, Bytes, and FloatArray + Host boundary.
    let r = Rat::new(7, 12).unwrap();
    assert_eq!(Rat::deserialize(Rat::serialize(r)), Some(r));
    let bs = Bytes(vec![1, 2, 3, 255]);
    assert_eq!(Bytes::deserialize(Bytes::serialize(bs.clone())), Some(bs));
    let fa = FloatArray(vec![1.5, -2.25, 3.0]);
    assert_eq!(
        FloatArray::deserialize(FloatArray::serialize(fa.clone())),
        Some(fa)
    );

    // Sandbox memory budget halts oversized dense F64Array allocations cleanly.
    let mut host = Host::sandbox(100_000).with_memory_budget(4096);
    assert!(
        host.eval_str("f64-zeros 10000").is_err(),
        "f64-zeros exceeding sandbox memory budget must fail cleanly"
    );
}

#[test]
fn o1_list_slice_on_linear_traversals_rat_rem_pow_and_dag_format_budget() {
    // 1. O(1) ListSlice + O(N) list-reverse/count/map/filter on a 2,000-element list
    //    fits effortlessly inside a tight 256 KB memory budget (the previous
    //    O(N^2) `to_vec()` tail copy would have needed ~64 MB).
    let linear_src = r#"
build = (n, acc) -> if n == 0 do acc else build (n - 1, [..acc, n]) end
xs = build (2000, [])
len = count xs
rev = list-reverse xs
evens = filter (x -> x mod 2 == 0) rev
mapped = map (x -> x + 1) evens
(len, count rev, count mapped, first mapped)
"#;
    let mut host = Host::sandbox(2_000_000).with_memory_budget(1024 * 1024);
    let val = host
        .eval_str(linear_src)
        .expect("2,000-element O(N) list pipeline should fit in 1 MB budget");
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::Integer(2000),
            Data::Integer(2000),
            Data::Integer(1000),
            Data::Integer(3),
        ])
    );

    // 2. Exact `Rat` `rem` / `mod` and `**` (integer exponentiation + :std/zero-div)
    let rat_ops = r#"
a = rat 7 4
b = 0.5
r1 = a rem b
r2 = rat (-1) 4 rem rat 1 2
r3 = rat (-1) 4 mod rat 1 2
p1 = rat 2 3 ** rat 3 1
p2 = rat 2 3 ** rat (-2) 1
p0 = rat 5 7 ** rat 0 1
zdiv = handle do rat 0 1 ** rat (-1) 1 end with do
    | raise :std/zero-div _ -> rat 0 1
end
(
    r1 == 0.25,
    r2 == rat (-1) 4,
    r3 == rat 1 4,
    p1 == rat 8 27,
    p2 == rat 9 4,
    p0 == rat 1 1,
    zdiv == rat 0 1,
)
"#;
    let (closure, _) =
        compile_with_prelude_checked(Source::source(rat_ops)).expect("Rat rem/mod and ** HM check");
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
        ])
    );

    // 3. Shared DAG `inspect` bomb halts cleanly at the memory budget instead of OOMing.
    let dag_bomb = r#"
type Tree =
    | Leaf String
    | Node (Tree, Tree)
dup = (n, x) -> if n == 0 do x else dup (n - 1, Node (x, x)) end
boom = dup (30, Leaf "abcdef")
inspect boom
"#;
    let mut strict = Host::sandbox(100_000).with_memory_budget(4096);
    let err = strict
        .eval_str(dag_bomb)
        .expect_err("inspect on 2^30 DAG must hit memory budget cleanly");
    assert!(
        err.to_string().contains("Memory budget") || err.to_string().contains("Resource"),
        "expected Resource/Memory budget error, got: {}",
        err
    );
}

#[test]
fn hm_scoped_labels_soundness_annotations_and_dos_caps() {
    use kikkoscript::{compile_with_prelude_checked, typecheck_with_prelude};

    // 1. Nominal record updates + row-polymorphic projection + conditional branch soundness.
    let scoped_src = r#"
record Server-Cfg = {
    host :: String,
    port :: Int,
    workers :: Int,
    tls :: Bool,
    metrics :: String,
    firewall :: List[Int],
}
record Str-Port-Cfg = { host :: String, port :: String, workers :: Int }
record Tagged = { tag :: String, id :: Int }

with-tls = cfg -> Server-Cfg { ..cfg, tls = true, port = 443 }
with-metrics = cfg -> Server-Cfg { ..cfg, metrics = "/metrics" }
with-firewall = cfg -> Server-Cfg { ..cfg, firewall = if cfg.tls do [cfg.port] else [80] end }

base = Server-Cfg {
    host = "kikko.local",
    port = 80,
    workers = 4,
    tls = false,
    metrics = "",
    firewall = [],
}
final-cfg = base |> with-tls |> with-metrics |> with-firewall

;; Projecting fields into a record with a DIFFERENT port type preserves untouched fields
retype-port = r -> Str-Port-Cfg { host = r.host, port = to-string r.port, workers = r.workers }
str-cfg = retype-port base

;; Conditional branch `if flag do Tagged { ..r, tag = "yes" } else r end` requires `r :: Tagged`
maybe-tag = (flag, r) -> if flag do Tagged { ..r, tag = "yes" } else r end
tagged = maybe-tag (true, Tagged { tag = "init", id = 1 })

(final-cfg.host, final-cfg.port, final-cfg.tls, final-cfg.metrics, final-cfg.workers, final-cfg.firewall, str-cfg.port, str-cfg.host, tagged.tag, tagged.id)
"#;
    let (closure, inferred) =
        compile_with_prelude_checked(Source::source(scoped_src)).expect("scoped labels must check");
    assert_eq!(
        inferred.to_string(),
        "(String, Int, Bool, String, Int, List[Int], String, String, String, Int)"
    );
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::string("kikko.local"),
            Data::Integer(443),
            Data::Boolean(true),
            Data::string("/metrics"),
            Data::Integer(4),
            Data::list(vec![Data::Integer(443)]),
            Data::string("80"),
            Data::string("kikko.local"),
            Data::string("yes"),
            Data::Integer(1),
        ])
    );

    // Calling `maybe-tag` without `tag` must STILL be rejected statically.
    assert!(
        typecheck_with_prelude(Source::source(
            r#"
record Tagged = { tag :: String, id :: Int }
record Id-Only = { id :: Int }
maybe-tag = (flag, r) -> if flag do Tagged { ..r, tag = "yes" } else r end
maybe-tag (false, Id-Only { id = 1 })
"#
        ))
        .is_err(),
        "conditional record update must require matching record fields on non-updating branch"
    );

    // 2. Hole 1 — Rigid skolems reject unsound parametric `impl` bodies
    for (desc, bad_impl) in [
        (
            "impl List[a] assuming Int elements",
            "trait P[a] = do f :: a -> Int end\nimpl P for List[a] = do f = xs -> first xs + 1 end",
        ),
        (
            "impl open Record assuming arbitrary field `.foo`",
            "trait P[a] = do f :: a -> Int end\nimpl P for { name :: String, .. } = do f = r -> r.foo end",
        ),
        (
            "impl parametric ADT assuming Int payload",
            "type Box[a] = | Box a\ntrait P[a] = do f :: a -> Int end\nimpl P for Box[a] = do f = b -> match b do | Box v -> v + 1 end end",
        ),
        (
            "impl (a, b) assuming Num on rigid param",
            "trait P[a] = do f :: a -> a end\nimpl P for (a, b) = do f = (x, y) -> (x + 1, y) end",
        ),
    ] {
        assert!(
            typecheck_with_prelude(Source::source(bad_impl)).is_err(),
            "unsound parametric trait impl must be rejected ({})",
            desc
        );
    }

    // Valid polymorphic trait impls over `List[a]`, open `{ name :: String, .. }`, and `Box[a]` pass.
    typecheck_with_prelude(Source::source(
        r#"
type Box[a] = | Box a
record Named-Extra = { name :: String, extra :: Int }
trait Size[a] = do size-of :: a -> Int end
impl Size for Int = do size-of = _ -> 1 end
impl Size for List[a] = do size-of = xs -> count xs end
impl Size for { name :: String, .. } = do size-of = r -> str-len r.name end
impl Size for Box[a] = do size-of = b -> match b do | Box _ -> 1 end end
(size-of 1, size-of [1, 2], size-of (Named-Extra { name = "abc", extra = 9 }), size-of (Box "ok"))
"#,
    ))
    .expect("valid polymorphic trait impls must succeed");

    // 3. Hole 2 — `record-to-map` first-class & higher-order homogeneity soundness.
    assert!(
        typecheck_with_prelude(Source::source(
            "record Mixed = { a :: Int, b :: String }\nf = r -> record-to-map r\nf (Mixed { a = 1, b = \"hi\" })"
        ))
        .is_err(),
        "first-class wrapper around record-to-map must reject heterogeneous record"
    );
    assert!(
        typecheck_with_prelude(Source::source(
            "record Mixed = { a :: Int, b :: String }\nmap record-to-map [Mixed { a = 1, b = \"hi\" }]"
        ))
        .is_err(),
        "higher-order `map record-to-map ...` must reject heterogeneous record"
    );
    let poly_rtm = typecheck_with_prelude(Source::source(
        "record Ints = { a :: Int, b :: Int }\nrecord Strs = { x :: String, y :: String }\nf = r -> record-to-map r\n(f (Ints { a = 1, b = 2 }), f (Strs { x = \"a\", y = \"b\" }))",
    ))
    .expect("polymorphic wrapper around record-to-map must accept distinct homogeneous records");
    assert_eq!(poly_rtm.to_string(), "(Map[String, Int], Map[String, String])");

    // 4. Hole 3 — guarded wildcard does NOT count as open-variant catch-all.
    assert!(
        typecheck_with_prelude(Source::source(
            r#"
f = v -> match v do
    | Some n -> n
    | _ if false -> 0
end
f None
"#
        ))
        .is_err(),
        "guarded wildcard must not act as catch-all for missing variant arm"
    );

    // 5. Hole 4 — partial-pattern `handle` arm MUST NOT discharge its effect.
    let partial_eff = typecheck_with_prelude(Source::source(
        r#"
effect Ask
f = () -> handle (Ask 1) with k do
    | Ask 0 -> k.resume 42
end
f
"#,
    ))
    .expect("partial handle arm checks cleanly");
    assert!(
        partial_eff.to_string().contains("Ask"),
        "partial pattern `| Ask 0` must NOT discharge `Ask` from effect row, got: {}",
        partial_eff
    );
    let full_eff = typecheck_with_prelude(Source::source(
        r#"
effect Ask
f = () -> handle (Ask 1) with k do
    | Ask _ -> k.resume 42
end
f
"#,
    ))
    .expect("irrefutable handle arm checks cleanly");
    assert!(
        !full_eff.to_string().contains("Ask"),
        "irrefutable `| Ask _` must discharge `Ask`, got: {}",
        full_eff
    );

    // 6. Higher-order, multi-arg, and open-record type annotations.
    let ann_src = r#"
record With-X = { x :: Int, extra :: String }
apply-fn = (f :: ((Int -> Int) -> Int)) -> f (x -> x + 1)
lookup-len = (f :: (Map[String, Int] -> Int)) -> f (map-from [("a", 1)])
read-x = (f :: ({ x :: Int, .. } -> Int)) -> f (With-X { x = 10, extra = "ok" })
(apply-fn (g -> g 41), lookup-len map-count, read-x (r -> r.x))
"#;
    let (ann_closure, ann_ty) = compile_with_prelude_checked(Source::source(ann_src))
        .expect("higher-order / Map / open-record annotations must check");
    assert_eq!(ann_ty.to_string(), "(Int, Int, Int)");
    assert_eq!(
        run(ann_closure).unwrap(),
        Data::tuple(vec![Data::Integer(42), Data::Integer(1), Data::Integer(10)])
    );

    // 7. Typed self-recursion & mutual recursion (unwrapping `Pattern::Typed` & `TypeAscribe`)
    let rec_src = r#"
fact :: (Int -> Int) = n -> if n <= 1 do 1 else n * fact (n - 1) end
is-ev :: (Int -> Bool) = n -> if n == 0 do true else is-od (n - 1) end
is-od :: (Int -> Bool) = n -> if n == 0 do false else is-ev (n - 1) end
(fact 5, is-ev 6, is-od 5)
"#;
    let (rec_closure, _) = compile_with_prelude_checked(Source::source(rec_src))
        .expect("typed self/mutual recursion must check and compile with LoadSelf");
    assert_eq!(
        run(rec_closure).unwrap(),
        Data::tuple(vec![
            Data::Integer(120),
            Data::Boolean(true),
            Data::Boolean(true),
        ])
    );

    // 8. Missing-field diagnostic includes the actual record type for easy typo spotting.
    let typo_err = typecheck_with_prelude(Source::source(
        "record Server = { host :: String, port :: Int }\ncfg = Server { host = \"kikko.local\", port = 8080 }\ncfg.hsot",
    ))
    .unwrap_err()
    .to_string();
    assert!(
        typo_err.contains("host :: String") && typo_err.contains("hsot"),
        "missing-field error should display the actual record fields, got:\n{}",
        typo_err
    );

    // 9. Compile-time HM unification DoS cap stops exponential pair-doubling cleanly.
    let hm_bomb = r#"
p = x -> (x, x)
f1 = x -> p (p x)
f2 = x -> f1 (f1 x)
f3 = x -> f2 (f2 x)
f4 = x -> f3 (f3 x)
f5 = x -> f4 (f4 x)
f5 1
"#;
    let bomb_err = typecheck_with_prelude(Source::source(hm_bomb))
        .expect_err("exponential HM pair-doubling bomb must hit step budget instead of OOMing");
    assert!(
        bomb_err.to_string().contains("complexity limit"),
        "expected complexity limit error, got: {}",
        bomb_err
    );
}

#[test]
fn u64_wrapping_arithmetic_and_binary_type_predicates() {
    let src = r#"
;; Wrapping u64 arithmetic over 64-bit bit patterns (e.g. XitDB hashes & offsets)
max-u64 = -1
wrapped = u64-add max-u64 1
underflowed = u64-sub 0 1
fnv-prime = 1099511628211
h = u64-mul (u64-add max-u64 42) fnv-prime
half-max = u64-div max-u64 2
rem-max = u64-rem max-u64 10
div-zero = handle (u64-div 10 0) with do
    | raise :std/zero-div _ -> 0
end
unsigned-ord = u64-lt 1 max-u64 and u64-le half-max max-u64
logical-shr = u64-shr max-u64 60
rot = u64-rotr (u64-rotl 0x12345678 13) 13
max-str = u64-to-string max-u64
b-ok = is-bytes (bytes-empty ()) and not (is-bytes "hi")
f-ok = is-f64-array (f64-zeros 2) and not (is-f64-array [1.0])
(wrapped, underflowed, h == h, half-max, rem-max, div-zero, unsigned-ord, logical-shr, rot, max-str, b-ok, f-ok)
"#;
    let (closure, _) = compile_with_prelude_checked(Source::source(src))
        .expect("u64-* and is-bytes/is-f64-array must type-check");
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::Integer(0),
            Data::Integer(-1),
            Data::Boolean(true),
            Data::Integer(i64::MAX),
            Data::Integer(5),
            Data::Integer(0),
            Data::Boolean(true),
            Data::Integer(0xF),
            Data::Integer(0x1234_5678),
            Data::string("18446744073709551615"),
            Data::Boolean(true),
            Data::Boolean(true),
        ])
    );
}

#[test]
fn castagna_function_intersections_raku_reduce_singletons_negation_and_stress_suite() {
    // 1. Two-arm exact singleton + negation dispatch (stacked overloads, `not "a"`).
    let two_arm = r#"
is-a :: "a" -> true
is-a :: (String & not "a") -> false
is-a = s ->
    match s do
        | "a" -> true
        | _   -> false
    end

t :: true = is-a "a"
f :: false = is-a "b"
apply-str :: ((String -> Bool) -> Bool) = fn -> fn "hello"
dyn-res :: Bool = apply-str is-a
(t, f, dyn-res)
"#;
    let (cl, _) = compile_with_prelude_checked(Source::source(two_arm))
        .expect("two-arm Castagna singleton intersection must typecheck");
    assert_eq!(
        run(cl).unwrap(),
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(false),
        ])
    );

    // Passing `is-a` where `String -> true` is required must fail.
    let bad_ho = r#"
is-a :: "a" -> true
is-a :: (String & not "a") -> false
is-a = s ->
    match s do
        | "a" -> true
        | _   -> false
    end
needs-true :: ((String -> true) -> true) = fn -> fn "hello"
needs-true is-a
"#;
    assert!(
        typecheck_with_prelude(Source::source(bad_ho)).is_err(),
        "passing String -> Bool intersection where String -> true is required must fail"
    );

    // 2. Andrew's exact 4-arm snippet — BUGGY body missing Int handling:
    //    must fail specifically on arm 4 of 4 `(Int & not 0) -> true` and point
    //    its span directly at `false` on `| _ -> false`.
    let buggy_four_arm = r#"is-a :: "a" -> true
is-a :: (String & not "a") -> false
is-a :: 0 -> false
is-a :: (Int & not 0) -> true
is-a = s ->
    match s do
        | "a" -> true
        | _   -> false
    end
"#;
    let err = typecheck_with_prelude(Source::source(buggy_four_arm))
        .expect_err("buggy 4-arm is-a must be rejected on arm 4");
    let rendered = err.to_string();
    assert!(
        rendered.contains("Intersection arm 4 of 4")
            && rendered.contains("(Int & not 0) -> true")
            && rendered.contains("s : Int & not 0")
            && rendered.contains("returns `false` instead of expected `true`"),
        "expected pinpointed arm-4 diagnostic, got:\n{}",
        rendered
    );
    assert!(
        rendered.contains("| _   -> false"),
        "diagnostic span must point directly at the offending `false` branch, got:\n{}",
        rendered
    );
    assert!(
        rendered.contains("catch-all pattern intercepted `s : Int & not 0`")
            && rendered.contains("required by intersection arm 4 of 4 `(Int & not 0) -> true`"),
        "expected multi-span diagnostic notes for catch-all and signature arm, got:\n{}",
        rendered
    );
    assert_eq!(
        err.notes().len(),
        3,
        "expected 3 pinpointed diagnostic notes (return expr, catch-all pattern, signature arm), got:\n{}",
        rendered
    );

    // 3. Fixed 4-arm snippet — Idiom A (`| n if is-int n -> n != 0`),
    //    Idiom B (explicit `| 0 -> false | n if is-int n -> true`), and
    //    Idiom C (pure `if` chain with `is-string` and `s == "a"` / `s != 0`).
    let fixed_idiom_a = r#"
is-a :: "a" -> true
is-a :: (String & not "a") -> false
is-a :: 0 -> false
is-a :: (Int & not 0) -> true
is-a = s ->
    match s do
        | "a" -> true
        | n if is-int n -> n != 0
        | _   -> false
    end

r1 :: true  = is-a "a"
r2 :: false = is-a "hello"
r3 :: false = is-a 0
r4 :: true  = is-a 42
r5 :: true  = is-a (-7)
check-union :: ((Int | String) -> Bool) = u -> is-a u
(r1, r2, r3, r4, r5, check-union "a", check-union 0, check-union 9)
"#;
    let (cl_a, _) = compile_with_prelude_checked(Source::source(fixed_idiom_a))
        .expect("fixed 4-arm stacked signature with `n != 0` must typecheck");
    assert_eq!(
        run(cl_a).unwrap(),
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
        ])
    );

    let fixed_idiom_b = r#"
is-a :: "a" -> true
is-a :: (String & not "a") -> false
is-a :: 0 -> false
is-a :: (Int & not 0) -> true
is-a = s ->
    match s do
        | "a" -> true
        | 0   -> false
        | n if is-int n -> true
        | _   -> false
    end
(is-a "a", is-a "z", is-a 0, is-a 99)
"#;
    let (cl_b, _) = compile_with_prelude_checked(Source::source(fixed_idiom_b))
        .expect("fixed 4-arm stacked signature with explicit `0` arm must typecheck");
    assert_eq!(
        run(cl_b).unwrap(),
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(false),
            Data::Boolean(true),
        ])
    );

    let fixed_idiom_c = r#"
is-a :: "a" -> true
is-a :: (String & not "a") -> false
is-a :: 0 -> false
is-a :: (Int & not 0) -> true
is-a = s ->
    if is-string s do
        s == "a"
    else
        s != 0
    end
(is-a "a", is-a "z", is-a 0, is-a 99)
"#;
    let (cl_c, _) = compile_with_prelude_checked(Source::source(fixed_idiom_c))
        .expect("fixed 4-arm stacked signature with `if is-string` must typecheck");
    assert_eq!(
        run(cl_c).unwrap(),
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(false),
            Data::Boolean(true),
        ])
    );

    // Calling outside intersection domain (`Bool`) must fail with clean domain error.
    let bad_call_domain = r#"
is-a :: "a" -> true
is-a :: (String & not "a") -> false
is-a :: 0 -> false
is-a :: (Int & not 0) -> true
is-a = s ->
    match s do
        | "a" -> true
        | n if is-int n -> n != 0
        | _   -> false
    end
is-a true
"#;
    let dom_err = typecheck_with_prelude(Source::source(bad_call_domain))
        .expect_err("calling is-a with Bool must be rejected")
        .to_string();
    assert!(
        dom_err.contains("outside intersection function domain")
            && dom_err.contains("Int | String"),
        "expected clean domain mismatch error, got:\n{}",
        dom_err
    );

    // 4. Stress Test 1 — Wrong constant `n != 1` instead of `n != 0`:
    //    must reject BOTH arm 3 (`0 != 1` is true) and arm 4 (`Int & not 0` includes 1 -> Bool).
    let wrong_const = r#"
is-a :: "a" -> true
is-a :: (String & not "a") -> false
is-a :: 0 -> false
is-a :: (Int & not 0) -> true
is-a = s ->
    match s do
        | "a" -> true
        | n if is-int n -> n != 1
        | _   -> false
    end
"#;
    let wc_err = typecheck_with_prelude(Source::source(wrong_const))
        .expect_err("n != 1 must be rejected for 0 and Int & not 0")
        .to_string();
    assert!(
        wc_err.contains("Intersection arm 3 of 4")
            && wc_err.contains("Intersection arm 4 of 4")
            && wc_err.contains("cannot prove value is always `true`"),
        "expected multi-arm diagnostic with precision hint, got:\n{}",
        wc_err
    );

    // 5. Stress Test 2 — Swapped polarity `n == 0` instead of `n != 0`:
    //    must fail on both arm 3 and arm 4.
    let swapped_op = r#"
is-a :: "a" -> true
is-a :: (String & not "a") -> false
is-a :: 0 -> false
is-a :: (Int & not 0) -> true
is-a = s ->
    match s do
        | "a" -> true
        | n if is-int n -> n == 0
        | _   -> false
    end
"#;
    let sw_err = typecheck_with_prelude(Source::source(swapped_op))
        .expect_err("swapped `n == 0` must fail")
        .to_string();
    assert!(
        sw_err.contains("Intersection arm 3 of 4") && sw_err.contains("Intersection arm 4 of 4"),
        "expected both arm 3 and arm 4 failures, got:\n{}",
        sw_err
    );

    // 6. Stress Test 3 — Off-by-one singleton leak (`| 1 -> false` under `(Int & not 0) -> true`):
    //    diagnostic must narrow all the way down to `s : 1`.
    let off_by_one = r#"
is-a :: "a" -> true
is-a :: (String & not "a") -> false
is-a :: 0 -> false
is-a :: (Int & not 0) -> true
is-a = s ->
    match s do
        | "a" -> true
        | 0   -> false
        | 1   -> false
        | n if is-int n -> true
        | _   -> false
    end
"#;
    let obo_err = typecheck_with_prelude(Source::source(off_by_one))
        .expect_err("off-by-one `| 1 -> false` must violate arm 4")
        .to_string();
    assert!(
        obo_err.contains("Intersection arm 4 of 4")
            && obo_err.contains("s : 1")
            && obo_err.contains("returns `false` instead of expected `true`"),
        "expected pinpointed `s : 1` counterexample diagnostic, got:\n{}",
        obo_err
    );

    // 7. Stress Test 4 — Non-exhaustive match inside an intersection arm:
    //    forgetting `| _ -> false` leaves `String & not "a"` unhandled.
    let non_exhaustive = r#"
is-a :: "a" -> true
is-a :: (String & not "a") -> false
is-a :: 0 -> false
is-a :: (Int & not 0) -> true
is-a = s ->
    match s do
        | "a" -> true
        | n if is-int n -> n != 0
    end
"#;
    let ne_err = typecheck_with_prelude(Source::source(non_exhaustive))
        .expect_err("missing catch-all must fail non-exhaustiveness on arm 2")
        .to_string();
    assert!(
        ne_err.contains("Intersection arm 2 of 4")
            && ne_err.contains("non-exhaustive match")
            && ne_err.contains("String & not \"a\""),
        "expected pinpointed non-exhaustive arm-2 error, got:\n{}",
        ne_err
    );

    // 8. Stress Test 5 — Overloaded multi-dispatch (stacked `Int -> String` / `String -> Int`)
    //    plus negative singletons, union types, and De Morgan negation.
    let multi_and_neg = r#"
flip :: Int -> String
flip :: String -> Int
flip = x ->
    match x do
        | n if is-int n -> to-string n
        | s if is-string s -> str-len s
    end

sign-tag :: 0 -> "zero"
sign-tag :: -1 -> "neg-one"
sign-tag :: (Int & not 0 & not -1) -> "other"
sign-tag = n ->
    match n do
        | 0  -> "zero"
        | -1 -> "neg-one"
        | _  -> "other"
    end

a :: String = flip 42
b :: Int = flip "hello"
ok-bool :: Bool & not true = false
ok-union :: ("x" | "y" | "z") = "y"
ok-demorgan :: String & not ("a" | "b") = "c"
t0 :: "zero" = sign-tag 0
tm1 :: "neg-one" = sign-tag (-1)
to :: "other" = sign-tag 7
(a ~ "?", b + 1, ok-bool, ok-union, ok-demorgan, t0, tm1, to)
"#;
    let (cl_m, _) = compile_with_prelude_checked(Source::source(multi_and_neg))
        .expect("multi-dispatch, negative singletons, unions, and De Morgan negation must pass");
    assert_eq!(
        run(cl_m).unwrap(),
        Data::tuple(vec![
            Data::string("42?"),
            Data::Integer(6),
            Data::Boolean(false),
            Data::string("y"),
            Data::string("c"),
            Data::string("zero"),
            Data::string("neg-one"),
            Data::string("other"),
        ])
    );

    let bad_demorgan = r#"bad :: String & not ("a" | "b") = "b""#;
    let dm_err = typecheck_with_prelude(Source::source(bad_demorgan))
        .expect_err("\"b\" violates String & not (\"a\" | \"b\")")
        .to_string();
    assert!(
        dm_err.contains("\"b\""),
        "expected De Morgan negation error mentioning \"b\", got:\n{}",
        dm_err
    );

    // 9. Stress Test 6 — Effect-sensitive Castagna intersection arms:
    //    pure arm `"a"` must not perform `Log`; calling `f "a"` in `can ()` passes,
    //    calling `f "b"` in `can ()` fails with unhandled `Log`.
    let eff_inter_ok = r#"
effect Log
f :: "a" -> true can ()
f :: (String & not "a") -> false can Log
f = s ->
    match s do
        | "a" -> true
        | other -> do
            _ = Log other
            false
        end
    end
pure-caller :: (() -> true can ()) = () -> f "a"
pure-caller ()
"#;
    typecheck_with_prelude(Source::source(eff_inter_ok))
        .expect("pure arm call inside can () must pass");

    let eff_inter_bad_call = r#"
effect Log
f :: "a" -> true can ()
f :: (String & not "a") -> false can Log
f = s ->
    match s do
        | "a" -> true
        | other -> do
            _ = Log other
            false
        end
    end
pure-caller :: (() -> false can ()) = () -> f "b"
pure-caller ()
"#;
    let eff_err = typecheck_with_prelude(Source::source(eff_inter_bad_call))
        .expect_err("effectful arm call inside can () must fail")
        .to_string();
    assert!(
        eff_err.contains("Log"),
        "expected unhandled Log effect error, got:\n{}",
        eff_err
    );

    let eff_inter_bad_arm = r#"
effect Log
f :: "a" -> true can ()
f :: (String & not "a") -> false can Log
f = s -> do
    _ = Log s
    match s do
        | "a" -> true
        | _   -> false
    end
end
"#;
    let arm_eff_err = typecheck_with_prelude(Source::source(eff_inter_bad_arm))
        .expect_err("performing Log on pure arm 1 must fail")
        .to_string();
    assert!(
        arm_eff_err.contains("Intersection arm 1 of 2") && arm_eff_err.contains("Log"),
        "expected arm-1 effect error, got:\n{}",
        arm_eff_err
    );

    // 10. Adversarial Stress Test 7 — Intermediate `let` binding, `mut` escape,
    //     non-exhaustive partial guard (`n > 0`), and tuple-of-singletons dispatch.
    let bad_via_let = r#"
is-a :: "a" -> true
is-a :: (String & not "a") -> false
is-a :: 0 -> false
is-a :: (Int & not 0) -> true
is-a = s -> do
    res = match s do
        | "a" -> true
        | _   -> false
    end
    res
end
"#;
    let bvl_err = typecheck_with_prelude(Source::source(bad_via_let))
        .expect_err("buggy body routed through local `res` must still be rejected on arm 4")
        .to_string();
    assert!(
        bvl_err.contains("Intersection arm 4 of 4")
            && bvl_err.contains("returns `false` instead of expected `true`"),
        "expected sharp `false` vs `true` error through local binding, got:\n{}",
        bvl_err
    );

    let ok_via_let = r#"
is-a :: "a" -> true
is-a :: (String & not "a") -> false
is-a :: 0 -> false
is-a :: (Int & not 0) -> true
is-a = s -> do
    res = match s do
        | "a" -> true
        | n if is-int n -> n != 0
        | _   -> false
    end
    res
end
(is-a "a", is-a 0, is-a 5)
"#;
    typecheck_with_prelude(Source::source(ok_via_let))
        .expect("valid body routed through local `res` must preserve singleton precision");

    let bad_mut_escape = r#"
bad :: "a" -> true
bad :: (String & not "a") -> false
bad = _ -> do
    mut x = true
    x := false
    x
end
"#;
    assert!(
        typecheck_with_prelude(Source::source(bad_mut_escape)).is_err(),
        "mutable variable cannot unsoundly satisfy singleton true arm"
    );

    let bad_partial_guard = r#"
is-a :: "a" -> true
is-a :: (String & not "a") -> false
is-a :: 0 -> false
is-a :: (Int & not 0) -> true
is-a = s ->
    match s do
        | "a" -> true
        | n if is-int n and n > 0 -> true
        | _   -> false
    end
"#;
    let pg_err = typecheck_with_prelude(Source::source(bad_partial_guard))
        .expect_err("partial guard `n > 0` leaks negative ints into `| _ -> false`")
        .to_string();
    assert!(
        pg_err.contains("Intersection arm 4 of 4"),
        "expected arm-4 rejection on partial guard, got:\n{}",
        pg_err
    );

    let tuple_singletons = r#"
pair-check :: ("a", 0) -> true
pair-check :: ("a", Int & not 0) -> false
pair-check = pair ->
    match pair do
        | ("a", 0) -> true
        | _        -> false
    end
t :: true = pair-check ("a", 0)
f :: false = pair-check ("a", 7)
(t, f)
"#;
    let (cl_tp, _) = compile_with_prelude_checked(Source::source(tuple_singletons))
        .expect("tuple-of-singletons Castagna intersection must typecheck");
    assert_eq!(
        run(cl_tp).unwrap(),
        Data::tuple(vec![Data::Boolean(true), Data::Boolean(false)])
    );

    let bad_tuple_singletons = r#"
pair-check :: ("a", 0) -> true
pair-check :: ("a", Int & not 0) -> false
pair-check = pair ->
    match pair do
        | ("a", 1) -> true
        | _        -> false
    end
"#;
    let bts_err = typecheck_with_prelude(Source::source(bad_tuple_singletons))
        .expect_err("wrong tuple singleton arm must fail on BOTH arms")
        .to_string();
    assert!(
        bts_err.contains("Intersection arm 1 of 2") && bts_err.contains("Intersection arm 2 of 2"),
        "expected both tuple intersection arms to fail, got:\n{}",
        bts_err
    );

    // 11. Pathological DNF distribution guard: 12-way union intersection stays
    //     fast and bounded without panicking or blowing up memory.
    let dnf_stress = r#"
f :: ((("a" | "b") & ("a" | "b") & ("a" | "b") & ("a" | "b") & ("a" | "b") & ("a" | "b") & ("a" | "b") & ("a" | "b") & ("a" | "b") & ("a" | "b") & ("a" | "b") & ("a" | "b")) -> Bool) = s ->
    match s do
        | "a" -> true
        | "b" -> false
    end
f "a"
"#;
    typecheck_with_prelude(Source::source(dnf_stress))
        .expect("12-way union-intersection distribution must stay bounded and pass");

    // 12. Overlapping / Clojure-style diamond ambiguity rejection vs. consistent agreement:
    //     (a) Conflicting diamond: `("a", 0)` belongs to BOTH `("a", Int) -> true` and
    //         `(String, 0) -> false`. No body can satisfy both simultaneously.
    let diamond_conflict_1 = r#"
collide :: ("a", Int) -> true
collide :: (String, 0) -> false
collide = p ->
    match p do
        | ("a", _) -> true
        | (_, 0)   -> false
    end
"#;
    let dc1 = typecheck_with_prelude(Source::source(diamond_conflict_1))
        .expect_err("conflicting diamond returning true for (\"a\", 0) must fail arm 2")
        .to_string();
    assert!(
        dc1.contains("Intersection arm 2 of 2")
            && dc1.contains("(\"a\", 0)")
            && dc1.contains("returns `true` instead of expected `false`"),
        "expected pinpointed diamond overlap conflict on (\"a\", 0), got:\n{}",
        dc1
    );

    let diamond_conflict_2 = r#"
collide :: ("a", Int) -> true
collide :: (String, 0) -> false
collide = p ->
    match p do
        | (_, 0)   -> false
        | ("a", _) -> true
    end
"#;
    let dc2 = typecheck_with_prelude(Source::source(diamond_conflict_2))
        .expect_err("conflicting diamond returning false for (\"a\", 0) must fail arm 1")
        .to_string();
    assert!(
        dc2.contains("Intersection arm 1 of 2")
            && dc2.contains("(\"a\", 0)")
            && dc2.contains("returns `false` instead of expected `true`"),
        "expected pinpointed diamond overlap conflict on arm 1 for (\"a\", 0), got:\n{}",
        dc2
    );

    //     (b) Consistent diamond: both overlapping arms agree on `"hit"` for `("a", 0)`.
    let diamond_agree = r#"
collide :: ("a", Int) -> "hit"
collide :: (String, 0) -> "hit"
collide :: (String & not "a", Int & not 0) -> "miss"
collide = p ->
    match p do
        | ("a", _) -> "hit"
        | (_, 0)   -> "hit"
        | _        -> "miss"
    end
h1 :: "hit"  = collide ("a", 0)
h2 :: "hit"  = collide ("a", 9)
h3 :: "hit"  = collide ("z", 0)
m1 :: "miss" = collide ("z", 9)
(h1, h2, h3, m1)
"#;
    let (cl_da, _) = compile_with_prelude_checked(Source::source(diamond_agree))
        .expect("agreeing diamond intersection must typecheck cleanly");
    assert_eq!(
        run(cl_da).unwrap(),
        Data::tuple(vec![
            Data::string("hit"),
            Data::string("hit"),
            Data::string("hit"),
            Data::string("miss"),
        ])
    );

    //     (c) Subsumed arm conflict (`"a" -> true` & `String -> false`) must reject loudly.
    let subsumed_conflict = r#"
bad :: "a" -> true
bad :: String -> false
bad = s ->
    match s do
        | "a" -> true
        | _   -> false
    end
"#;
    let sc_err = typecheck_with_prelude(Source::source(subsumed_conflict))
        .expect_err("subsumed conflicting arm must fail on arm 2 for input \"a\"")
        .to_string();
    assert!(
        sc_err.contains("Intersection arm 2 of 2") && sc_err.contains("s : \"a\""),
        "expected subsumed overlap failure naming `s : \"a\"`, got:\n{}",
        sc_err
    );

    //     (d) Subsumed arm agreement (`"a" -> true` & `String -> Bool`): `true <: Bool`,
    //         so calling with `"a"` refines to `true` (`true & Bool = true`) while `"b"` is `Bool`.
    let subsumed_agree = r#"
ok :: "a" -> true
ok :: String -> Bool
ok = s ->
    match s do
        | "a" -> true
        | _   -> false
    end
exact-a :: true = ok "a"
gen-b :: Bool   = ok "b"
(exact-a, gen-b)
"#;
    let (cl_sa, _) = compile_with_prelude_checked(Source::source(subsumed_agree))
        .expect("subsumed agreeing arms (`true <: Bool`) must pass");
    assert_eq!(
        run(cl_sa).unwrap(),
        Data::tuple(vec![Data::Boolean(true), Data::Boolean(false)])
    );
}

#[test]
fn pure_ml_pipelines_and_ml_if_then_else_syntax_and_errors() {
    use kikkoscript::{format_source, Host};

    // 1. Pure ML pipelines (`x |> f === f x`) with curried data-last functions,
    //    explicit lambdas for operators/record updates/constructors, `flip`,
    //    macros, Castagna literal precision, and module-level pipes.
    let src = r#"
record User-Score = { name :: String, active :: Bool, score :: Int }
record Active-User = { name :: String, active :: Bool }
record Http-Ok-Body = { body :: String, status :: Int }
type Http-Resp = | Http-Ok Http-Ok-Body

users = [
    User-Score { name = "Ada", active = true, score = 10 },
    User-Score { name = "Bob", active = false, score = 99 },
    User-Score { name = "Lin", active = true, score = 25 },
    User-Score { name = "Kai", active = true, score = 7 },
]

top-score = users
    |> filter (u -> u.active)
    |> map (u -> u.score)
    |> take 2
    |> reduce (acc n -> acc + n) 0

cfg = map-from [("debug", "1"), ("retries", "2")]
    |> map-assoc "env" "prod"
    |> map-dissoc "debug"
    |> map-get-or "env" "dev"

slug = "  Hello World  "
    |> str-trim
    |> str-lower
    |> str-replace " " "-"
    |> str-split "-"

sub = a b -> a - b
mid = 150 |> clamp 0 100
flipped = 10 |> flip sub 3
arith = 10 |> (x -> x * 2) |> (x -> x + 1)
rec-up = Active-User { name = "Ada", active = false }
    |> (r -> Active-User { ..r, active = true })
    |> (r -> r.active)
wrapped = "ok" |> (b -> Http-Ok (Http-Ok-Body { body = b, status = 200 }))
spread = [2, 3] |> (xs -> [1, ..xs])
matched = Some 7 |> (opt -> match opt do
    | Some v -> v * 3
    | None   -> 0
end)

;; Macro expansion & quote hygiene with pure `|>`
macro pipe-inc = [expr] -> quote do ($expr) |> inc end
mac-res = pipe-inc 41

;; Castagna literal singleton precision preserved across pure `|>`
eq-a :: ("a", "a") -> true
eq-a :: ("a", String & not "a") -> false
eq-a = (x, y) -> x == y
lit-pipe :: true = "a" |> (s -> eq-a (s, "a"))

;; Module top-level pipes must not leak synthetic temps as exports
m = module do
    @pub { exported }
    exported = [1, 2, 3] |> map inc
end

;; Unparenthesized lambda body containing `|>` chain (including inside tuples)
pipe-fn = xs -> xs |> filter is-even |> map inc
(fn-a, fn-b) = (x -> x |> inc, y -> y |> dec)
fn-pipe-res = (pipe-fn [1, 2, 3, 4], fn-a 9, fn-b 9)

(
    top-score,
    cfg,
    slug,
    mid,
    flipped,
    arith,
    rec-up,
    wrapped,
    spread,
    matched,
    mac-res,
    lit-pipe,
    m.exported,
    fn-pipe-res,
)
"#;
    let (closure, _) = compile_with_prelude_checked(Source::source(src))
        .expect("pure ML pipeline program must typecheck");
    assert!(closure.lambda.verify_detailed().is_ok());
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::Integer(35),
            Data::string("prod"),
            Data::list(vec![Data::string("hello"), Data::string("world")]),
            Data::Integer(100),
            Data::Integer(7),
            Data::Integer(21),
            Data::Boolean(true),
            Data::label(
                "Http-Ok",
                Data::record(
                    [
                        ("body".into(), Data::string("ok")),
                        ("status".into(), Data::Integer(200)),
                    ]
                    .into_iter()
                    .collect()
                )
            ),
            Data::list(vec![Data::Integer(1), Data::Integer(2), Data::Integer(3)]),
            Data::Integer(21),
            Data::Integer(42),
            Data::Boolean(true),
            Data::list(vec![Data::Integer(2), Data::Integer(3), Data::Integer(4)]),
            Data::tuple(vec![
                Data::list(vec![Data::Integer(3), Data::Integer(5)]),
                Data::Integer(10),
                Data::Integer(8),
            ]),
        ])
    );

    // 2. Strict left-to-right effect order with explicit lambda on pipe RHS.
    let order_src = r#"
effect Write
step = tag -> do
    _ = Write (tag ~ ";")
    tag
end
pair = (a, b) -> (a, b)
step "first" |> (x -> pair (step "second", x))
"#;
    let mut out = Vec::new();
    let val = {
        let mut h = Host::sandbox(50_000).with_stdout(&mut out);
        h.eval_str(order_src).expect("effect-order pipe must succeed")
    };
    assert_eq!(
        String::from_utf8(out).unwrap(),
        "first;second;",
        "pipe LHS must evaluate before RHS lambda body"
    );
    assert_eq!(
        val,
        Data::tuple(vec![Data::string("second"), Data::string("first")])
    );

    // 3. Reject `_` in expression positions, including on the RHS of `|>`.
    for (desc, bad) in [
        ("operator hole on pipe RHS", "10 |> _ * 2\n"),
        (
            "record spread hole on pipe RHS",
            "record Rec-Ab = { a :: Int, b :: Int }\nRec-Ab { a = 1, b = 0 } |> Rec-Ab { .._, b = 2 }\n",
        ),
        ("hole inside nested lambda on pipe RHS", "10 |> (y -> y + _)\n"),
        ("bare `_` outside `|>`", "x = _ + 1\n"),
    ] {
        let err = typecheck_with_prelude(Source::source(bad))
            .expect_err(&format!("{} must be rejected", desc))
            .to_string();
        assert!(
            err.contains("wildcard pattern"),
            "expected wildcard pattern error for {}, got:\n{}",
            desc,
            err
        );
    }

    // 4. Exhaustive Option I `if <cond> do ... [else ...] end` coverage:
    //    one-liners, nested `if` in cond/branch/else, chained `else if`, multi-line
    //    layouts, multi-statement branches, omitted `else`, `defer` in branches,
    //    `then` as ordinary identifier and record key, `.else` field access,
    //    `else if match ... do ... end do`, inline macros, unary minus, pipes, and lambdas.
    let if_src = r#"
record Open-Ports = { open :: List[Int] }
record Tls-Cfg = { tls :: Bool, port :: Int }
record Kw-Rec = { cond :: Bool, then :: Int, else :: Int }
record Ok-Rec = { ok :: Bool }

one-liner = cfg -> Open-Ports { open = if cfg.tls do [cfg.port] else [80] end }
nested-cond = (a, b, c) -> if if a do b else c end do 1 else 2 end
nested-then = (a, b) -> if a do if b do 1 else 2 end else 3 end
else-if = n -> if n < 0 do -1 else if n == 0 do 0 else 1 end

ml-layout-1 = flag ->
    if flag do
        10
    else
        20
    end

ml-layout-2 = (a, b) ->
    if a do
        10
    else
        if b do
            20
        else
            30
        end
    end

block-branches = flag -> if flag do
    a = 10
    a + 5
else
    b = 20
    b + 7
end

match-in-else-if = x ->
    if x == 0 do
        "zero"
    else if match x do | 1 -> true | _ -> false end do
        "one"
    else
        "other"
    end

mut hit = 0
if true do hit := 1 end

;; Branch-scoped `defer` runs on exit of the taken `if` branch
mut defer-log = []
_ = if true do
    defer (defer-log := [..defer-log, :then-defer])
    defer-log := [..defer-log, :then-body]
    1
else
    defer (defer-log := [..defer-log, :else-defer])
    2
end
defer-log := [..defer-log, :after]

;; `then` is an ordinary identifier and record key; `.else` remains a legal field access
then = 41
rec = Kw-Rec { cond = true, then = then, else = 99 }
rec-cond = if (Ok-Rec { ok = true }).ok do rec.then + 1 else rec.else end
else-field = if false do rec.then else rec.else end

;; Inline macros in `if` condition and branches
mac-if = (a, b, c, d, e) -> if if-not a false b do if-not c d true else if-not e true false end

;; Unary minus, pipes, binary ops, and lambdas directly inside branches
neg-branch = c -> if c do -1 else -2 end
pipe-branch = c -> if c do [1, 2] |> map inc else [0] end
lam-branch = c -> if c do x -> x + 1 else x -> x - 1 end
in-expr = (if true do 10 else 20 end) + 5 + if false do 1 else 2 end

(
    (one-liner (Tls-Cfg { tls = true, port = 443 })).open,
    (one-liner (Tls-Cfg { tls = false, port = 443 })).open,
    nested-cond (true, false, true),
    nested-cond (false, false, true),
    nested-then (true, false),
    nested-then (false, true),
    else-if (-5),
    else-if 0,
    else-if 9,
    ml-layout-1 true,
    ml-layout-2 (false, true),
    ml-layout-2 (false, false),
    block-branches true,
    block-branches false,
    match-in-else-if 1,
    hit,
    defer-log,
    rec-cond,
    else-field,
    mac-if (true, true, false, true, false),
    mac-if (true, false, false, false, false),
    neg-branch true,
    neg-branch false,
    pipe-branch true,
    (lam-branch true) 10,
    (lam-branch false) 10,
    in-expr,
)
"#;
    let (if_closure, _) = compile_with_prelude_checked(Source::source(if_src))
        .expect("Option I `if ... do ... [else ...] end` suite must typecheck");
    assert!(if_closure.lambda.verify_detailed().is_ok());
    assert_eq!(
        run(if_closure).unwrap(),
        Data::tuple(vec![
            Data::list(vec![Data::Integer(443)]),
            Data::list(vec![Data::Integer(80)]),
            Data::Integer(2),
            Data::Integer(1),
            Data::Integer(2),
            Data::Integer(3),
            Data::Integer(-1),
            Data::Integer(0),
            Data::Integer(1),
            Data::Integer(10),
            Data::Integer(20),
            Data::Integer(30),
            Data::Integer(15),
            Data::Integer(27),
            Data::string("one"),
            Data::Integer(1),
            Data::list(vec![
                Data::keyword("then-body"),
                Data::keyword("then-defer"),
                Data::keyword("after"),
            ]),
            Data::Integer(42),
            Data::Integer(99),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Integer(-1),
            Data::Integer(-2),
            Data::list(vec![Data::Integer(2), Data::Integer(3)]),
            Data::Integer(11),
            Data::Integer(9),
            Data::Integer(17),
        ])
    );

    // 5. Reject retired `then` syntax, malformed `if`/`else`, and adversarial deep `else if` chains
    //    cleanly with zero migration hints and zero stack overflow.
    for (label, bad_src) in [
        ("retired `if ... then`", "if true then 1 else 2\n"),
        ("retired `if ... do ... end else ...`", "if true do 1 end else do 2 end\n"),
        ("retired `if-let ... then`", "if-let x = Some 1 then x else 0\n"),
        ("retired `if-let ... do ... end else`", "if-let x = Some 1 do x end else 0\n"),
        ("retired `when-match ... then`", "when-match Ok v = Ok 1 then v else 0\n"),
        ("duplicate `else`", "if true do 1 else 2 else 3 end\n"),
        ("`else if` after `else`", "if true do 1 else 2 else if false do 3 end\n"),
        ("missing condition", "if do 1 end\n"),
        ("missing `do`", "if true 1 end\n"),
        ("empty then branch before `else`", "if true do else 2 end\n"),
        ("empty `else` branch", "if true do 1 else end\n"),
        ("stray `else`", "else 2\n"),
    ] {
        let err = typecheck_with_prelude(Source::source(bad_src))
            .expect_err(&format!("{label} must be rejected"))
            .to_string();
        let lower = err.to_lowercase();
        assert!(
            !lower.contains("migrat") && !lower.contains("retired") && !lower.contains("instead of"),
            "{label} error must not contain migration hints, got:\n{err}"
        );
    }

    // Adversarial deep `else if` chain bomb (500 chained branches) returns clean `Err` without stack overflow.
    let mut deep_chain = String::from("if false do 0");
    for i in 1..500 {
        deep_chain.push_str(&format!(" else if false do {i}"));
    }
    deep_chain.push_str(" else 500 end\n");
    let deep_err = typecheck_with_prelude(Source::source(&deep_chain))
        .expect_err("deep 500-branch else-if chain must hit nesting cap cleanly")
        .to_string();
    assert!(
        deep_err.contains("nesting depth") || deep_err.contains("Syntax Error"),
        "expected clean nesting-depth syntax error, got:\n{deep_err}"
    );

    // 6. Formatter idempotence on pure `|>`, Option I `if ... do ... else ... end`, and infix `and`/`or`.
    let fmt_src = "top = users\n    |> filter (u -> u.active)\n    |> map (u -> u.score)\n\nclassify = n ->\n    if n > 0\n        and n < 100\n        and -n < 0 do\n        1\n    else\n        -1\n    end\n\ntags = Flags {\n    and = true,\n    or = false,\n}\n";
    let once = format_source(fmt_src).expect("format pure pipe, if do/end, and infix and/or");
    let twice = format_source(&once).expect("format pure pipe, if do/end, and infix and/or twice");
    assert_eq!(once, twice, "formatting pure `|>`, Option I `if`, and infix `and`/`or` must be idempotent");
    assert!(once.contains("filter (u -> u.active)"));
    assert!(once.contains("and -n < 0 do"));
    assert!(once.contains("    and = true,"));

    // 7. Comprehensive built-in short-circuiting infix `and` / `or` coverage:
    //    precedence (`or < and < |> < -> < ==`), right-assoc chained occurrence
    //    narrowing, short-circuiting, multi-line continuations, record keys &
    //    field accesses, macro quote hygiene, and prefix-usage diagnostics.
    let logic_src = r#"
;; Precedence: `and` binds tighter than `or`, comparisons & `|>` bind tighter than `and`
prec-1 = true or false and false
prec-2 = false and true or true
prec-3 = [1, 2, 3] |> any is-even and [2, 4] |> all is-even
prec-4 = not false and not false
prec-5 = 5 > 0 and -5 < 0

;; Contract `where` predicate with zero extra parens
type Port = Int where n -> n >= 1 and n <= 65535
ok-port :: Port = 443

;; Multi-line leading and trailing `and` / `or`
ml-lead = n -> n >= 1
    and n <= 65535
    and n != 8080
ml-trail = n -> n == 80 or
    n == 443

;; Short-circuiting (must never evaluate division by zero)
sc-and = false and (1 / 0 == 0)
sc-or = true or (1 / 0 == 0)

;; Chained occurrence narrowing through right-associative `and` and `or`
narrow-and = (x :: Int | String) ->
    if is-string x and str-len x > 0 and str-starts-with "k" x do
        str-len x
    else
        0
    end
narrow-or = (x :: Int | String) ->
    not (is-string x) or str-len x == 0 or str-starts-with "k" x

;; `and` / `or` remain legal as record keys and field accesses
record Logic-Flags = { and :: Bool, or :: Bool }
flags = Logic-Flags { and = true, or = false }
flag-res = flags.and and not flags.or

;; Hygienic `quote` preserves `and` / `or` without alpha-renaming
macro both-pos = [a, b] -> quote do $a > 0 and $b > 0 end
mac-and = both-pos 3 4

(
    prec-1,
    prec-2,
    prec-3,
    prec-4,
    prec-5,
    ok-port,
    ml-lead 443,
    ml-lead 8080,
    ml-trail 443,
    ml-trail 22,
    sc-and,
    sc-or,
    narrow-and "kikko",
    narrow-and "other",
    narrow-and 42,
    narrow-or "kikko",
    narrow-or "other",
    narrow-or 42,
    flag-res,
    mac-and,
)
"#;
    let (logic_closure, _) = compile_with_prelude_checked(Source::source(logic_src))
        .expect("built-in infix `and` / `or` suite must typecheck");
    assert!(logic_closure.lambda.verify_detailed().is_ok());
    assert_eq!(
        run(logic_closure).unwrap(),
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Integer(443),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Integer(5),
            Data::Integer(0),
            Data::Integer(0),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
        ])
    );

    // Actionable diagnostics for legacy prefix `and` / `or` and missing RHS
    let prefix_and_err = typecheck_with_prelude(Source::source("and true false\n"))
        .expect_err("prefix `and` must be rejected")
        .to_string();
    assert!(
        prefix_and_err.contains("infix operator"),
        "expected actionable infix hint for prefix `and`, got:\n{}",
        prefix_and_err
    );
    let prefix_or_err = typecheck_with_prelude(Source::source("or true false\n"))
        .expect_err("prefix `or` must be rejected")
        .to_string();
    assert!(
        prefix_or_err.contains("infix operator"),
        "expected actionable infix hint for prefix `or`, got:\n{}",
        prefix_or_err
    );
    assert!(
        typecheck_with_prelude(Source::source("true and\n")).is_err(),
        "trailing `and` without RHS must fail"
    );
    assert!(
        typecheck_with_prelude(Source::source("false or\n")).is_err(),
        "trailing `or` without RHS must fail"
    );
}

#[test]
fn ml_curried_lambdas_partial_builtins_purity_and_host_call_fn() {
    use kikkoscript::{format_source, Host};

    // 1. Multi-parameter curried lambdas with identifiers, wildcards, tuples,
    //    typed parameters, and constructor patterns (`Some x`, `(Some x) y`, `x (Some y)`).
    let src = r#"
linear = m b x -> b + m * x
scale-shift = linear 3 10
ignore-mid = a _ c -> a + c
pair-scale = (a, b) k -> (a * k, b * k)
typed-add = (x :: Int) (y :: Int) -> x + y
add-opt-l = (Some x) y -> x + y
add-opt-r = x (Some y) -> x + y
unwrap-single = Some x -> x

;; First-class partial application of prelude functions AND VM builtins
double-all = map (n -> n * 2)
split-csv = str-split ','
with-host = map-assoc 'host' 'kikko.local'
clamp-pct = clamp 0 100
mask-digits = regex-replace (/:r <digit>+/) 'X'

;; Partial application of a Condition-raising builtin is PURE until saturated
pure-partial :: (Bytes -> Bytes can Condition) = bytes-set 0 65
bs-updated = pure-partial (bytes-from-str 'hi')

;; Zero-`_` curried data-last pipelines
nums-res = [1, 2, 3, 4, 5, 6]
    |> filter is-even
    |> double-all
    |> take 2
    |> reduce (acc n -> acc + n) 0

cfg-res = map-empty ()
    |> with-host
    |> map-assoc 'port' '443'
    |> map-get 'host'
    |> unwrap-or 'none'

(
    scale-shift 4,
    ignore-mid 10 'ignored' 32,
    pair-scale (2, 5) 3,
    typed-add 19 23,
    add-opt-l (Some 10) 5,
    add-opt-r 7 (Some 8),
    unwrap-single (Some 99),
    split-csv 'a,b,c',
    clamp-pct 150,
    mask-digits 'v1.23',
    bytes-to-str bs-updated,
    nums-res,
    cfg-res,
)
"#;
    let (closure, _) = compile_with_prelude_checked(Source::source(src))
        .expect("ML curried lambdas and partial builtins must typecheck");
    assert!(closure.lambda.verify_detailed().is_ok());
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::Integer(22),
            Data::Integer(42),
            Data::tuple(vec![Data::Integer(6), Data::Integer(15)]),
            Data::Integer(42),
            Data::Integer(15),
            Data::Integer(15),
            Data::Integer(99),
            Data::list(vec![
                Data::string("a"),
                Data::string("b"),
                Data::string("c"),
            ]),
            Data::Integer(100),
            Data::string("vX.X"),
            Data::label("Ok", Data::string("Ai")),
            Data::Integer(12),
            Data::string("kikko.local"),
        ])
    );

    // 2. Partial application of a Condition-raising builtin itself carries ZERO effects
    //    at the definition site (only the final saturated arrow raises Condition).
    let pure_check = typecheck_with_prelude(Source::source(
        "f = bytes-set 0 65\ng = rat 1\n(f, g)",
    ))
    .expect("partial application of effectful builtins must typecheck");
    assert!(
        pure_check.effects.is_empty(),
        "partially applying effectful builtins must be pure, got effects: {:?}",
        pure_check.effects
    );

    // 3. `PartialBuiltin` structural equality, ordering, formatting, and direct Rust
    //    `Host::call_fn` / `Host::par_call` invocation.
    let mut host = Host::new();
    let pb1 = host.eval_str("str-split ','").expect("partial builtin 1");
    let pb2 = host.eval_str("str-split ','").expect("partial builtin 2");
    let pb3 = host.eval_str("str-split ';'").expect("partial builtin 3");
    assert_eq!(pb1, pb2);
    assert_ne!(pb1, pb3);
    assert!(pb1.to_string().contains("str-split"));

    let single = host
        .call_fn(&pb1, Data::string("x,y,z"))
        .expect("Host::call_fn must invoke Data::PartialBuiltin");
    assert_eq!(
        single,
        Data::list(vec![
            Data::string("x"),
            Data::string("y"),
            Data::string("z"),
        ])
    );

    let batch: Vec<Vec<String>> = host
        .par_call(
            &pb1,
            vec!["a,b".to_string(), "c,d,e".to_string()],
        )
        .expect("Host::par_call must invoke Data::PartialBuiltin");
    assert_eq!(
        batch,
        vec![
            vec!["a".to_string(), "b".to_string()],
            vec!["c".to_string(), "d".to_string(), "e".to_string()],
        ]
    );

    // 4. Formatter idempotence on curried lambdas and zero-`_` pipelines.
    let formatted = format_source(src).expect("format curried ML source");
    assert_eq!(
        format_source(&formatted).unwrap(),
        formatted,
        "formatting curried lambdas must be idempotent"
    );
}

#[test]
fn nominal_record_discard_open_maps_and_rest_rejection() {
    // 1. 2-concept model: nominal records support `Name { field, .. }` discard and
    //    `Name { ..base, field = val }` update; open `{ :key val }` maps handle dynamic
    //    key stripping via `map-dissoc`.
    let src = r##"
record Db-Cfg = { secret :: String, host :: String, port :: Int, tls :: Bool }
record Api-Cfg = { secret :: Int, host :: String }
record Redacted-Api = { secret :: String, host :: String }
record Tagged-Payload = { tag :: String, code :: Int, extra :: Bool }
record Raw-Payload = { raw :: String }

redact-secret = Api-Cfg { host, .. } -> Redacted-Api { secret = "REDACTED", host }
cfg = Db-Cfg { secret = "tok-99", host = "db.local", port = 5432, tls = true }
redacted = redact-secret (Api-Cfg { secret = 12345, host = "api.local" })

;; Explicit rename + punning + discard `..` in let binding
Db-Cfg { host = h, port, .. } = cfg

;; Open map stripping with `map-dissoc`
open-cfg = { :db/secret "tok-99", :db/host "db.local", :db/port "5432" }
pub-map = map-dissoc :db/secret open-cfg

;; Fallible `match` over a Hybrid B union with `Name { field, .. }`
type Payload = Int | Tagged-Payload | Raw-Payload

describe :: (Payload -> String) = p -> match p do
    | Tagged-Payload { tag, code, .. } -> "${tag}:${code}"
    | Raw-Payload { raw }              -> "other:${raw}"
    | n                                -> "num:${n}"
end

(
    h,
    port,
    redacted.secret,
    redacted.host,
    map-has :db/secret pub-map,
    :db/host pub-map,
    describe (Tagged-Payload { tag = "ok", code = 200, extra = true }),
    describe (Raw-Payload { raw = "hello" }),
    describe 42,
)
"##;
    let (closure, _) = compile_with_prelude_checked(Source::source(src))
        .expect("2-concept record discard + open map program must typecheck");
    assert!(closure.lambda.verify_detailed().is_ok());

    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::string("db.local"),
            Data::Integer(5432),
            Data::string("REDACTED"),
            Data::string("api.local"),
            Data::Boolean(false),
            Data::label("Some", Data::string("db.local")),
            Data::string("ok:200"),
            Data::string("other:hello"),
            Data::string("num:42"),
        ])
    );

    // 2. Nominal record `..rest` capture is explicitly rejected with a clear diagnostic.
    for bad in [
        "record Secret-Cfg = { secret :: String, host :: String }\nstrip = Secret-Cfg { secret, ..rest } -> rest\nstrip",
        "record Point = { x :: Int, y :: Int }\nPoint { ..cloned } = Point { x = 1, y = 2 }\ncloned",
        "record Db-Cfg = { secret :: String, host :: String }\nDb-Cfg { secret, .._ } = Db-Cfg { secret = 'x', host = 'h' }\nsecret",
    ] {
        let err = compile_with_prelude_checked(Source::source(bad))
            .expect_err("nominal record `..rest` capture must be rejected")
            .to_string();
        assert!(
            err.contains("does not support `..rest`"),
            "expected clear 2-concept diagnostic, got: {}",
            err
        );
    }

    // 3. Misplaced `..base` in pattern, expression, and type positions still fail cleanly.
    let bad_pattern_order = compile_with_prelude_checked(Source::source(
        "record Rec-Ab = { a :: Int, b :: Int }\nRec-Ab { ..rest, a = x } = Rec-Ab { a = 1, b = 2 }\nx",
    ));
    assert!(bad_pattern_order.is_err());

    let bad_expr_pos = compile_with_prelude_checked(Source::source(
        "record Rec-Ab = { a :: Int, b :: Int }\nbase = Rec-Ab { a = 0, b = 2 }\nRec-Ab { a = 1, ..base }",
    ));
    assert!(bad_expr_pos.is_err());

    let bad_type_pos = compile_with_prelude_checked(Source::source(
        "record Rec-A = { a :: Int }\nf :: ({ a :: Int, ..rest } -> Int) = r -> r.a\nf (Rec-A { a = 1 })",
    ));
    assert!(bad_type_pos.is_err());

    // 4. Formatter idempotency on `Name { field, .. }`.
    let formatted = format_source(src).expect("format nominal record discard source");
    assert_eq!(
        format_source(&formatted).unwrap(),
        formatted,
        "formatting nominal record discard syntax must be idempotent"
    );
}

#[test]
fn pattern_aliases_field_sections_and_clean_impl_syntax() {
    let src = r##"
record Db-Cfg = { secret :: String, host :: String, port :: Int }
record Tag-Event = { tag :: String, code :: Int }
record Db-Endpoint = { host :: String, port :: Int }
record User-Db = { name :: String, active :: Bool, db :: Db-Endpoint }
record Port-Host = { port :: Int, host :: String }

;; 1. Postfix whole-pattern aliases (`pattern as name`) across `=`, `mut`, `:=`, lambdas, and `match`
Db-Cfg { secret, host = cfg-host, .. } as cfg = Db-Cfg { secret = 'tok', host = 'db.local', port = 5432 }
[head, ..tail] as xs = [10, 20, 30]
(p0, p1) as pair = ('a', 'b')
Ok unwrapped as res = Ok 42

;; Nested record alias + lambda parameter alias
audit = Db-Cfg { host, port, .. } as whole -> "${whole.host}:${port}"
audit-res = audit cfg

;; Hybrid B union match + occurrence narrowing + Maranget exhaustiveness with `as`
type Event = Int | Tag-Event | List[Int]

describe-event :: (Event -> String) = ev -> match ev do
    | Tag-Event { tag, .. } as whole -> "${tag}:${whole.code}"
    | [h, .._] as all                -> "list:${h}:len=${count all}"
    | [] as empty                    -> "empty:${count empty}"
    | n                              -> "int:${n}"
end

;; `mut` whole-pattern alias + `:=` reassignment
mut (lo, hi) as whole-pair = (1, 9)
(lo, hi) as whole-pair := (hi, lo)

;; 2. Field-accessor sections (`.field` and chained `.a.b`) in pipelines and direct calls
users = [
    User-Db { name = 'Ada', active = true, db = Db-Endpoint { host = 'db1', port = 5432 } },
    User-Db { name = 'Bob', active = false, db = Db-Endpoint { host = 'db2', port = 5433 } },
    User-Db { name = 'Lin', active = true, db = Db-Endpoint { host = 'db3', port = 5434 } },
]
active-names = users |> filter .active |> map .name
active-ports = users |> filter .active |> map .db.port
direct-host = .db.host (first users)
standalone = .port
standalone-res = standalone (Port-Host { port = 8080, host = 'x' })

;; 3. Clean `trait Name[a] do ... end` + `impl Trait for Type [where Constraint] do ... end` syntax
fmt = module do
    @pub { Show, show }
    trait Show[a] do
        show :: a -> String
    end
    impl Show for Int do
        show = n -> "Int(${n})"
    end
    impl Show for String do
        show = s -> "Str(${s})"
    end
end
use fmt.{ Show, show }

impl Show for List[a] where Show[a] do
    show = items -> "[" ~ str-join ', ' (map show items) ~ "]"
end

shown-ints = show [1, 2, 3]
shown-strs = show ['a', 'b']

(
    cfg.secret,
    cfg-host,
    head,
    count xs,
    count tail,
    pair,
    p0,
    p1,
    res,
    unwrapped,
    audit-res,
    describe-event (Tag-Event { tag = 'ok', code = 200 }),
    describe-event [7, 8, 9],
    describe-event [],
    describe-event 5,
    whole-pair,
    (lo, hi),
    active-names,
    active-ports,
    direct-host,
    standalone-res,
    shown-ints,
    shown-strs,
)
"##;

    let (closure, _) = compile_with_prelude_checked(Source::source(src))
        .expect("pattern aliases, field sections, and clean impl syntax must typecheck");
    assert!(closure.lambda.verify_detailed().is_ok());
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::string("tok"),
            Data::string("db.local"),
            Data::Integer(10),
            Data::Integer(3),
            Data::Integer(2),
            Data::tuple(vec![Data::string("a"), Data::string("b")]),
            Data::string("a"),
            Data::string("b"),
            Data::label("Ok", Data::Integer(42)),
            Data::Integer(42),
            Data::string("db.local:5432"),
            Data::string("ok:200"),
            Data::string("list:7:len=3"),
            Data::string("empty:0"),
            Data::string("int:5"),
            Data::tuple(vec![Data::Integer(9), Data::Integer(1)]),
            Data::tuple(vec![Data::Integer(9), Data::Integer(1)]),
            Data::list(vec![Data::string("Ada"), Data::string("Lin")]),
            Data::list(vec![Data::Integer(5432), Data::Integer(5434)]),
            Data::string("db1"),
            Data::Integer(8080),
            Data::string("[Int(1), Int(2), Int(3)]"),
            Data::string("[Str(a), Str(b)]"),
        ])
    );

    // 4. Static safety checks for `as`, removed `@`, and `impl`:
    //    - Removed `@` is rejected cleanly.
    assert!(
        compile_with_prelude_checked(Source::source("x @ y = 1\nx")).is_err(),
        "removed `@` pattern alias must fail"
    );
    //    - `as` outside pattern position is rejected cleanly.
    let bad_as_expr = compile_with_prelude_checked(Source::source("x = 1\ny = x as z\ny"))
        .expect_err("`as` in expression position must fail")
        .to_string();
    assert!(
        bad_as_expr.contains("destructuring patterns"),
        "expected pattern-only diagnostic for `as`, got: {}",
        bad_as_expr
    );
    //    - Invalid RHS after `as` is rejected cleanly.
    let bad_as_rhs = compile_with_prelude_checked(Source::source("x as 1 = 1\nx"))
        .expect_err("non-variable after `as` must fail")
        .to_string();
    assert!(
        bad_as_rhs.contains("variable name after `as`"),
        "expected variable-name diagnostic after `as`, got: {}",
        bad_as_rhs
    );
    //    - Refutable pattern under `as` without catch-all still fails Maranget exhaustiveness.
    assert!(
        compile_with_prelude_checked(Source::source(
            "type Bit = | Zero | One\nf = b -> match b do | Zero as whole -> whole end\nf Zero",
        ))
        .is_err(),
        "`as` must remain transparent to Maranget exhaustiveness"
    );
    //    - Mixing both `=>` and `where` in `impl` fails cleanly.
    assert!(
        compile_with_prelude_checked(Source::source(
            "trait T[a] do f :: a -> Int end\nimpl T[a] => T for List[a] where T[a] do f = _ -> 0 end\n0",
        ))
        .is_err(),
        "mixing both `=>` and `where` in impl header must be rejected"
    );

    // 5. Hygienic `quote` macros using `$rec.field` (postfix) vs `$fn .field` (prefix section)
    //    and `... as whole` (never capturing caller's `whole`).
    let macro_src = r#"
record Host-Cfg = { host :: String, port :: Int }
record Person = { name :: String }

macro read-host = [rec] -> quote do $rec.host end
macro map-names = [xs] -> quote do
    [first-item, .._] as whole = $xs
    (count whole, map .name $xs, first-item.name)
end

whole = "caller-whole"
cfg = Host-Cfg { host = "kikko.dev", port = 443 }
h = read-host cfg
names-res = map-names [Person { name = "Ada" }, Person { name = "Lin" }]
(whole, h, names-res)
"#;
    let (m_closure, _) = compile_with_prelude_checked(Source::source(macro_src))
        .expect("hygienic macros with `$rec.field`, `.name`, and `... as whole` must compile");
    assert_eq!(
        run(m_closure).unwrap(),
        Data::tuple(vec![
            Data::string("caller-whole"),
            Data::string("kikko.dev"),
            Data::tuple(vec![
                Data::Integer(2),
                Data::list(vec![Data::string("Ada"), Data::string("Lin")]),
                Data::string("Ada"),
            ]),
        ])
    );

    // 6. Formatter idempotency preserves `filter .active |> map .db.port` and `Db-Cfg { ... } as cfg`.
    let formatted = format_source(src).expect("format source with as, .field, and impl for");
    assert!(
        formatted.contains("filter .active |> map .name"),
        "formatter must preserve space before prefix `.active` / `.name`, got:\n{}",
        formatted
    );
    assert!(
        formatted.contains("map .db.port"),
        "formatter must preserve `.db.port` chained section, got:\n{}",
        formatted
    );
    assert!(
        formatted.contains("Db-Cfg { secret, host = cfg-host, .. } as cfg"),
        "formatter must space `as` cleanly, got:\n{}",
        formatted
    );
    assert_eq!(
        format_source(&formatted).unwrap(),
        formatted,
        "formatting as, .field, and impl-for must be idempotent"
    );

    // 7. LSP hover reports nominal record type on `cfg` alias and full fields on `Db-Cfg`.
    let analysis = inspect::analyze_document(Source::source(
        "record Db-Cfg = { secret :: String, host :: String, port :: Int }\nDb-Cfg { secret, .. } as cfg = Db-Cfg { secret = 'tok', host = 'db', port = 5432 }\ncfg",
    ));
    assert!(
        analysis.diagnostics.is_empty(),
        "LSP analysis on `as` pattern must have zero diagnostics, got: {:?}",
        analysis.diagnostics
    );
    let has_cfg_hover = analysis
        .hovers
        .iter()
        .any(|h| h.contents.contains("cfg :: Db-Cfg"));
    let has_def_hover = analysis.hovers.iter().any(|h| {
        h.contents.contains("record Db-Cfg")
            && h.contents.contains("secret")
            && h.contents.contains("host")
    });
    assert!(
        has_cfg_hover && has_def_hover,
        "LSP hover for `cfg` alias must show `cfg :: Db-Cfg` and record definition must show `secret`/`host`, got: {:?}",
        analysis.hovers
    );
}

#[test]
fn effect_parameterized_static_traits_soundness_polymorphism_and_aliases() {
    use kikkoscript::{compile_with_prelude_checked, format_source, inspect, typecheck_with_prelude};

    // 1. End-to-end pure, effectful, propagating, augmenting, alias, and module-exported traits.
    let prog = r##"
effect Ask-Config
effect Audit
effect Tcp-Open
effect Tcp-Close
effect Net-IO = (Tcp-Open, Tcp-Close)

type Remote-User = | Remote-User String
type Peer = | Peer String

m = module do
    @pub { Render, render }
    trait Render[a] can e do
        render :: a -> String can e
    end
    impl Render for Int do
        render = n -> to-string n
    end
end
use m.{ Render, render }

impl Render for Remote-User can Ask-Config do
    render = u -> match u do
        | Remote-User name -> "${Ask-Config 'prefix'}:${name}"
    end
end

impl Render for Peer can Net-IO do
    render = p -> match p do
        | Peer host -> do
            sock = Tcp-Open host
            _ = Tcp-Close sock
            "peer:${host}"
        end
    end
end

impl Render for List[a] can e where Render[a] can e do
    render = xs -> "[" ~ str-join ', ' (map render xs) ~ "]"
end

impl Render for (a, b) can (Audit, ..e) where (Render[a] can e, Render[b] can e) do
    render = (x, y) -> do
        _ = Audit ()
        "(${render x}, ${render y})"
    end
end

;; Unannotated inferred polymorphic function: infers `Render[a] can e => List[a] -> List[String] can e`
render-all = xs -> map render xs

;; Explicitly annotated polymorphic function
render-all-ann :: Render[a] can e => List[a] -> List[String] can e = xs -> map render xs

;; Pure-only constrained function (`Render[a]` with no `can` requires pure impls)
pure-render-all :: Render[a] => List[a] -> List[String] = xs -> map render xs

;; Mixed-effect inferred function
log-render = x -> do
    _ = Audit ()
    render x
end

pure-val :: String = render [1, 2]
pure-list :: List[String] = pure-render-all [3, 4]

eff-val = do
    on-effect k do | Ask-Config key -> k.resume (if key == 'prefix' do 'usr' else key end) end
    on-effect k do | Audit () -> k.resume () end
    on-effect k do | Tcp-Open h -> k.resume h end
    on-effect k do | Tcp-Close _ -> k.resume () end
    a = render [Remote-User 'ada', Remote-User 'bob']
    b = render (7, Remote-User 'ada')
    c = render-all [Remote-User 'cy']
    d = render-all-ann [10, 20]
    e = log-render (Remote-User 'zed')
    f = render (Peer 'db')
    (a, b, c, d, e, f)
end

(pure-val, pure-list, eff-val)
"##;
    let (closure, ty) = compile_with_prelude_checked(Source::source(prog))
        .expect("effect-parameterized trait program must typecheck and compile");
    assert!(
        ty.effects.is_empty(),
        "handled program must have empty residual effect row, got: {}",
        ty
    );
    let val = run(closure).expect("effect-parameterized trait program must evaluate cleanly");
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::string("[1, 2]"),
            Data::list(vec![Data::string("3"), Data::string("4")]),
            Data::tuple(vec![
                Data::string("[usr:ada, usr:bob]"),
                Data::string("(7, usr:ada)"),
                Data::list(vec![Data::string("usr:cy")]),
                Data::list(vec![Data::string("10"), Data::string("20")]),
                Data::string("usr:zed"),
                Data::string("peer:db"),
            ]),
        ])
    );

    // 2. Verify exact inferred scheme and effect-row propagation on helper functions.
    let base_defs = r##"
effect Ask-Config
effect Audit
type Remote-User = | Remote-User String
trait Render[a] can e do render :: a -> String can e end
impl Render for Int do render = n -> to-string n end
impl Render for Remote-User can Ask-Config do
    render = u -> match u do | Remote-User s -> "${(Ask-Config 'p') :: String}:${s}" end
end
impl Render for List[a] can e where Render[a] can e do
    render = xs -> "[" ~ str-join ', ' (map render xs) ~ "]"
end
impl Render for (a, b) can (Audit, ..e) where (Render[a] can e, Render[b] can e) do
    render = (x, y) -> do
        _ = Audit ()
        "(${render x}, ${render y})"
    end
end
"##;
    let poly_doc = inspect::analyze_document(Source::source(&format!(
        "{}\nrender-all = xs -> map render xs\n()",
        base_defs
    )));
    let render_all_sym = poly_doc
        .symbols
        .iter()
        .find(|s| s.name == "render-all")
        .expect("render-all symbol must be extracted");
    assert_eq!(
        render_all_sym.detail.as_deref(),
        Some("Render[a] can e => List[a] -> List[String] can e")
    );

    let pure_call = typecheck_with_prelude(Source::source(&format!(
        "{}\nrender [1, 2]",
        base_defs
    )))
    .unwrap();
    assert_eq!(pure_call.to_string(), "String");
    assert!(pure_call.effects.is_empty());

    let eff_call = typecheck_with_prelude(Source::source(&format!(
        "{}\nrender [Remote-User 'a']",
        base_defs
    )))
    .unwrap();
    assert_eq!(eff_call.to_string(), "String can Ask-Config");

    let aug_call = typecheck_with_prelude(Source::source(&format!(
        "{}\nrender (1, Remote-User 'a')",
        base_defs
    )))
    .unwrap();
    assert_eq!(aug_call.to_string(), "String can (Ask-Config, Audit)");

    let log_render_int = typecheck_with_prelude(Source::source(&format!(
        "{}\nlog-render = x -> do\n    _ = Audit ()\n    render x\nend\nlog-render 42",
        base_defs
    )))
    .unwrap();
    assert_eq!(log_render_int.to_string(), "String can Audit");

    let log_render_remote = typecheck_with_prelude(Source::source(&format!(
        "{}\nlog-render = x -> do\n    _ = Audit ()\n    render x\nend\nlog-render (Remote-User 'a')",
        base_defs
    )))
    .unwrap();
    assert_eq!(
        log_render_remote.to_string(),
        "String can (Ask-Config, Audit)"
    );

    // 3. Static soundness rejections:
    // (a) Effectful body inside a pure impl (omitting `can`) must be rejected.
    assert!(
        typecheck_with_prelude(Source::source(
            "effect Ask\ntrait Render[a] can e do render :: a -> String can e end\nimpl Render for Int do render = n -> Ask n end\n()"
        ))
        .is_err(),
        "effectful body inside pure impl Render for Int must be rejected"
    );

    // (b) Undeclared effect smuggled inside polymorphic `impl Render for List[a] can e` must be rejected (Skolem rigidity).
    assert!(
        typecheck_with_prelude(Source::source(&format!(
            "{}\ntype Box[a] = | Box a\nimpl Render for Box[a] can e where Render[a] can e do\n    render = b -> match b do | Box x -> do\n        _ = Ask-Config 'sneak'\n        render x\n    end end\nend\n()",
            base_defs
        )))
        .is_err(),
        "undeclared Ask-Config inside polymorphic impl `can e` must be rejected"
    );

    // (c) Calling effectful `render (Remote-User 'a')` inside a pure annotated function must report Effect mismatch.
    let err_pure_ctx = typecheck_with_prelude(Source::source(&format!(
        "{}\nbad :: Remote-User -> String = u -> render u\nbad",
        base_defs
    )))
    .expect_err("calling effectful render inside pure function must fail");
    assert!(
        err_pure_ctx.to_string().contains("Ask-Config"),
        "expected Ask-Config effect mismatch diagnostic, got: {}",
        err_pure_ctx
    );

    // (d) Pure-only constrained function `Render[a] => ...` must reject effectful Remote-User.
    assert!(
        typecheck_with_prelude(Source::source(&format!(
            "{}\npure-all :: Render[a] => List[a] -> List[String] = xs -> map render xs\npure-all [Remote-User 'a']",
            base_defs
        )))
        .is_err(),
        "pure-only Render[a] => constraint must reject Remote-User can Ask-Config"
    );

    // (e) Cheating annotation dropping `can e` from return arrow must be rejected.
    assert!(
        typecheck_with_prelude(Source::source(&format!(
            "{}\nbad-all :: Render[a] can e => List[a] -> List[String] = xs -> map render xs\nbad-all",
            base_defs
        )))
        .is_err(),
        "Render[a] can e => List[a] -> List[String] dropping `can e` must be rejected"
    );

    // (f) Coherence: duplicate impl for same target with different effect is rejected.
    assert!(
        typecheck_with_prelude(Source::source(&format!(
            "{}\nimpl Render for Int can Ask-Config do render = n -> Ask-Config (to-string n) end\n()",
            base_defs
        )))
        .is_err(),
        "duplicate impl Render for Int with different effect must fail coherence"
    );

    // (g) Non-effect-parameterized trait rejects `can` on impl.
    assert!(
        typecheck_with_prelude(Source::source(
            "effect Ask\ntrait Show[a] do show :: a -> String end\nimpl Show for Int can Ask do show = n -> Ask n end\n()"
        ))
        .is_err(),
        "non-effect-parameterized trait must reject `can` on impl"
    );

    // 4. Formatter idempotency and LSP document analysis.
    let fmt1 = format_source(prog).expect("formatter must accept effect-parameterized traits");
    let fmt2 = format_source(&fmt1).expect("second format pass must succeed");
    assert_eq!(fmt1, fmt2, "formatting effect-parameterized traits must be idempotent");

    let analysis = inspect::analyze_document(Source::source(prog));
    assert!(
        analysis.diagnostics.is_empty(),
        "LSP analysis must report zero diagnostics on valid effect-parameterized traits: {:?}",
        analysis.diagnostics
    );
}

#[test]
fn struct_variant_adt_construction_destructuring_and_lazy_field_at_bytecode() {
    use kikkoscript::common::{opcode::Opcode, Data, Source};

    // 1. End-to-end struct-variant ADT construction, `match` destructuring, nested
    //    patterns, generic struct variants, single-variant irrefutable lambda
    //    destructuring, payload `where` contracts, and Castagna record unions
    //    nested inside struct variants.
    let prog = r#"
type Shape =
    | Circle { radius :: Float }
    | Rect { width :: Float, height :: Float }

type Node =
    | Node { rule :: String, alias :: Option[String], text :: String }

type Boxed[a] =
    | Boxed { item :: a, tag :: String }

type Non-Neg-Rec = { n :: Int } where (r -> r.n >= 0)
type Checked-Box =
    | Checked-Box Non-Neg-Rec

record Rec-A = { a :: Int }
record Rec-B = { b :: String }
type Holder =
    | Hold { item :: Rec-A | Rec-B }

area = s -> match s do
    | Circle { radius = 0.0e0 } -> 0.0e0
    | Circle { radius }         -> 3.0e0 * radius * radius
    | Rect { width, height = h } -> width * h
end

;; Single-variant struct ADT supports irrefutable lambda parameter destructuring.
node-matches = target alias-opt Node { alias, rule, .. } ->
    rule == target and match alias-opt do
        | Some _ -> alias == alias-opt
        | None   -> true
    end

unbox-tag = Boxed { item, tag } -> (tag, item)

describe-holder = h -> match h do
    | Hold { item = Rec-A { a } } -> "A:" ~ to-string a
    | Hold { item = Rec-B { b } } -> "B:" ~ b
end

;; Single-variant struct ADT is irrefutable in Hybrid-B union matching (`Node | Int`).
describe-node-or-int :: (Node | Int) -> String
describe-node-or-int = v -> match v do
    | Node { rule, .. } -> "node:" ~ rule
    | n if is-int n -> "int:" ~ to-string n
end

c0 = Circle { radius = 0.0e0 }
c2 = Circle { radius = 2.0e0 }
r = Rect { width = 3.0e0, height = 4.0e0 }
n1 = Node { rule = "num", alias = Some "lhs", text = "42" }
n2 = Node { rule = "op", alias = None, text = "+" }
bx = Boxed { item = 99, tag = "k" }
cb-ok = Checked-Box { n = 7 }
cb-bad = do
    on-raise do
        | :std/contract-failed _ -> :caught
    end
    _ = Checked-Box { n = -1 }
    :missed
end

h-a = Hold { item = Rec-A { a = 5 } }
h-b = Hold { item = Rec-B { b = "hi" } }

assert-eq (area c0, area c2, area r) (0.0e0, 12.0e0, 12.0e0)
assert-eq (node-matches "num" (Some "lhs") n1, node-matches "num" (Some "rhs") n1, node-matches "op" None n2, node-matches "num" None n2) (true, false, true, false)
assert-eq (unbox-tag bx) ("k", 99)
assert-eq (match cb-ok do | Checked-Box { n } -> n end) 7
assert-eq cb-bad :caught
assert-eq (describe-holder h-a, describe-holder h-b) ("A:5", "B:hi")
assert-eq (describe-node-or-int n1, describe-node-or-int 7) ("node:num", "int:7")
:ok
"#;
    let out = Host::new().eval_str(prog).expect("struct-variant ADT program must succeed");
    assert_eq!(out, Data::keyword("ok"));

    // Formatter idempotency and LSP diagnostics stay clean.
    let fmt1 = format_source(prog).expect("formatter must accept struct-variant ADTs");
    let fmt2 = format_source(&fmt1).expect("second format pass must succeed");
    assert_eq!(fmt1, fmt2);
    let analysis = inspect::analyze_document(Source::source(prog));
    assert!(
        analysis.diagnostics.is_empty(),
        "LSP diagnostics must be empty on struct-variant ADTs: {:?}",
        analysis.diagnostics
    );

    // 2. Static soundness checks (exhaustiveness, refutability, opaque sealing, field errors).
    let static_errors = [
        (
            "non-exhaustive multi-variant struct ADT match",
            "type Shape = | Circle { radius :: Float } | Rect { width :: Float, height :: Float }\nf = s -> match s do | Circle { radius } -> radius end\nf",
            "Non-exhaustive",
        ),
        (
            "unreachable duplicate struct-variant match arm",
            "type Shape = | Circle { radius :: Float } | Rect { width :: Float, height :: Float }\nf = s -> match s do | Circle { radius } -> radius | Circle { radius } -> radius | Rect { width, height } -> width + height end\nf",
            "Unreachable",
        ),
        (
            "non-exhaustive multi-variant struct ADT in Hybrid-B union match",
            "type Shape = | Circle { radius :: Float } | Rect { width :: Float, height :: Float }\nf :: (Shape | Int) -> Float = v -> match v do | Circle { radius } -> radius | n if is-int n -> 0.0e0 end\nf",
            "Non-exhaustive",
        ),
        (
            "missing required field in struct-variant construction",
            "type Shape = | Circle { radius :: Float } | Rect { width :: Float, height :: Float }\nRect { width = 1.0e0 }",
            "Missing required field",
        ),
        (
            "unknown field in struct-variant construction",
            "type Shape = | Circle { radius :: Float }\nCircle { radius = 1.0e0, extra = 2.0e0 }",
            "Unknown field",
        ),
        (
            "unknown field in struct-variant pattern",
            "type Shape = | Circle { radius :: Float }\nf = Circle { nope } -> nope\nf",
            "Unknown field",
        ),
        (
            "non-record ADT variant rejected with brace syntax",
            "type Wrap = | Wrap Int\nWrap { x = 1 }",
            "does not have named record fields",
        ),
        (
            "record update syntax rejected on struct-variant ADT",
            "type Shape = | Circle { radius :: Float }\nc = Circle { radius = 1.0e0 }\nCircle { ..c, radius = 2.0e0 }",
            "ADT variant",
        ),
        (
            "opaque struct-variant ADT sealed outside defining module",
            "m = module do\n    @pub { Secret, make }\n    opaque type Secret = | Secret { code :: Int }\n    make = n -> Secret { code = n }\nend\nuse m.{ Secret, make }\ns = make 1\nmatch s do | Secret { code } -> code end",
            "opaque",
        ),
    ];
    for (label, bad_src, expected_sub) in static_errors {
        let err = typecheck_with_prelude(Source::source(bad_src)).expect_err(label);
        let msg = err.to_string();
        assert!(
            msg.contains(expected_sub),
            "case `{}`: expected `{}` in error, got:\n{}",
            label,
            expected_sub,
            msg
        );
    }

    // Runtime safety: refutable struct-variant lambda rejects wrong variant cleanly via `UnLabel`.
    let wrong_variant_res = Host::new().eval_str(
        "type Shape = | Circle { radius :: Float } | Rect { width :: Float, height :: Float }\n(Circle { radius } -> radius) (Rect { width = 3.0e0, height = 4.0e0 })",
    );
    assert!(
        wrong_variant_res.is_err(),
        "passing Rect to `Circle {{ radius }} -> radius` must fail at runtime via UnLabel"
    );

    // 3. Part B bytecode inspection:
    // (a) Irrefutable eager record destructuring (each field used twice) emits O(1)
    //     `Opcode::FieldAt` and zero string-keyed `Opcode::UnRecord`.
    let eager_src = r#"
record Point = { x :: Int, y :: Int }
sq-norm = Point { x, y } -> x * x + y * y
sq-norm (Point { x = 3, y = 4 })
"#;
    let (eager_lam, _) = compile_source_checked(Source::source(eager_src)).expect("compile eager");
    assert!(
        eager_lam.count_opcode(Opcode::FieldAt) >= 2,
        "expected O(1) FieldAt for multi-use Point {{ x, y }}"
    );
    assert_eq!(
        eager_lam.count_opcode(Opcode::UnRecord),
        0,
        "irrefutable statically slotted record pattern must not emit string-keyed UnRecord"
    );
    assert_eq!(
        Host::new().eval_str(eager_src).expect("eval eager"),
        Data::Integer(25)
    );

    // (b) Short-circuiting single-use struct-variant destructuring emits lazy
    //     slotted accesses (`LoadFieldAt` on live read + Vaporized `Move; FieldAt`
    //     on final read), zero `UnRecord`, zero `Field`, and places the second
    //     field load strictly AFTER the short-circuit `JumpIfFalse` for `rule == target`.
    let lazy_src = r#"
type Node =
    | Node { alias :: String, rule :: String, payload :: String }
check = target want-alias Node { alias, rule, .. } ->
    rule == target and alias == want-alias
(check "num" "lhs" (Node { alias = "lhs", rule = "num", payload = "x" }),
 check "op" "lhs" (Node { alias = "lhs", rule = "num", payload = "x" }))
"#;
    let (lazy_lam, _) = compile_source_checked(Source::source(lazy_src)).expect("compile lazy");
    assert_eq!(
        lazy_lam.count_opcode(Opcode::UnRecord),
        0,
        "lazy struct-variant pattern must emit zero UnRecord"
    );
    assert_eq!(
        lazy_lam.count_opcode(Opcode::Field),
        0,
        "lazy struct-variant pattern must use slotted FieldAt/LoadFieldAt, not string-keyed Field"
    );
    assert!(
        lazy_lam.count_opcode(Opcode::LoadFieldAt) >= 1
            && lazy_lam.count_opcode(Opcode::LoadFieldAt) + lazy_lam.count_opcode(Opcode::FieldAt)
                == 2,
        "expected exactly 2 slotted field accesses (LoadFieldAt for `rule`, Move+FieldAt for `alias`), got LoadFieldAt={}, FieldAt={}",
        lazy_lam.count_opcode(Opcode::LoadFieldAt),
        lazy_lam.count_opcode(Opcode::FieldAt)
    );

    // Inspect the inner lambda containing the two slotted field accesses to verify
    // `JumpIfFalse` sits strictly between the first (`rule`) and second (`alias`) load.
    fn collect_all_lambdas(
        lam: &kikkoscript::common::lambda::Lambda,
        out: &mut Vec<std::sync::Arc<kikkoscript::common::lambda::Lambda>>,
    ) {
        for c in &lam.constants {
            if let Data::Lambda(sub) = c {
                out.push(sub.clone());
                collect_all_lambdas(sub, out);
            }
        }
    }
    let mut sub_lams = Vec::new();
    collect_all_lambdas(&lazy_lam, &mut sub_lams);
    let mut saw_short_circuit_order = false;
    for sub in &sub_lams {
        let mut ops = Vec::new();
        let mut pc = 0usize;
        while let Some((op, next_pc)) = sub.decode_instr_at(pc) {
            ops.push(op);
            pc = next_pc;
        }
        let load_positions: Vec<usize> = ops
            .iter()
            .enumerate()
            .filter_map(|(i, op)| {
                matches!(op, Opcode::LoadFieldAt | Opcode::FieldAt).then_some(i)
            })
            .collect();
        if load_positions.len() == 2 {
            let has_branch_between = ops[load_positions[0]..load_positions[1]]
                .iter()
                .any(|op| matches!(op, Opcode::JumpIfFalse | Opcode::LoadJumpIfFalse));
            if has_branch_between {
                saw_short_circuit_order = true;
            }
        }
    }
    assert!(
        saw_short_circuit_order,
        "expected second slotted field access (`alias`) to appear strictly after short-circuit JumpIfFalse"
    );
    assert_eq!(
        Host::new().eval_str(lazy_src).expect("eval lazy"),
        Data::tuple(vec![Data::Boolean(true), Data::Boolean(false)])
    );

    // (c) Dead fields in record pattern are eliminated completely (only the 1 used field loads).
    let dead_src = r#"
record Big = { a :: Int, b :: Int, c :: Int }
only-a = Big { a, b, c } -> a
only-a (Big { a = 42, b = 1, c = 2 })
"#;
    let (dead_lam, _) = compile_source_checked(Source::source(dead_src)).expect("compile dead");
    assert_eq!(dead_lam.count_opcode(Opcode::UnRecord), 0);
    assert_eq!(dead_lam.count_opcode(Opcode::Field), 0);
    assert_eq!(
        dead_lam.count_opcode(Opcode::LoadFieldAt) + dead_lam.count_opcode(Opcode::FieldAt),
        1,
        "dead fields `b` and `c` must not emit any field loads"
    );
    assert_eq!(
        Host::new().eval_str(dead_src).expect("eval dead"),
        Data::Integer(42)
    );

    // (d) Escaping closure does NOT defer field extraction into the closure (preventing
    //     retention of sibling fields like `huge`).
    let esc_src = r#"
record Big = { id :: Int, huge :: String }
keep-id = Big { id, huge } -> (-> id)
(keep-id (Big { id = 7, huge = "big" })) ()
"#;
    let (esc_lam, _) = compile_source_checked(Source::source(esc_src)).expect("compile escape");
    assert_eq!(esc_lam.count_opcode(Opcode::UnRecord), 0);
    assert_eq!(
        esc_lam.count_opcode(Opcode::FieldAt),
        1,
        "escaping closure field `id` must extract eagerly via FieldAt in outer function"
    );
    assert_eq!(
        esc_lam.count_opcode(Opcode::LoadFieldAt),
        0,
        "escaping closure must not lazily capture whole record via LoadFieldAt"
    );
    assert_eq!(
        Host::new().eval_str(esc_src).expect("eval escape"),
        Data::Integer(7)
    );
}

#[test]
fn wave11a_c2_generics_list_and_mandatory_impl_for() {
    use kikkoscript::{compile_with_prelude_checked, format_source, inspect, typecheck_with_prelude};

    // 1. Positive coverage of C2 generics, List[a]/Set[a]/Map[k, v], reductions,
    //    and mandatory `for` in 1-param and multi-param trait impls.
    let positive_src = r#"
type Unit-Flag = | Flag-On | Flag-Off
record Plain-Tag = { name :: String }

type Pair-Box[a, b] =
    | Pair-Box (a, b)

record Entry[k, v] = {
    key :: k,
    val :: v,
}

sealed = module do
    @pub { Vault, Secret-Pair, make-vault, open-vault, make-pair, pair-first }

    opaque type Vault[a] =
        | Vault a

    opaque record Secret-Pair[a, b] = {
        first :: a,
        second :: b,
    }

    make-vault :: a -> Vault[a] = x -> Vault x
    open-vault :: Vault[a] -> a = v -> match v do | Vault x -> x end
    make-pair :: (a, b) -> Secret-Pair[a, b] = (x, y) -> Secret-Pair { first = x, second = y }
    pair-first :: Secret-Pair[a, b] -> a = p -> p.first
end
use sealed.{ Vault, Secret-Pair, make-vault, open-vault, make-pair, pair-first }

trait Render-C2[a] do
    render-c2 :: a -> String
end

impl Render-C2 for Int do
    render-c2 = n -> to-string n
end

impl Render-C2 for String do
    render-c2 = s -> s
end

impl Render-C2 for List[a] where Render-C2[a] do
    render-c2 = xs -> "[" ~ str-join ", " (map render-c2 xs) ~ "]"
end

impl Render-C2 for (a, b) where (Render-C2[a], Render-C2[b]) do
    render-c2 = (x, y) -> "(" ~ render-c2 x ~ ", " ~ render-c2 y ~ ")"
end

trait Pair-Combine[a, b] do
    combine-pair :: (a, b) -> Int
end

impl Pair-Combine for [List[a], Set[a]] do
    combine-pair = (xs, ys) -> count xs + set-count ys
end

effect Audit-Check

trait Check-With[p, v] can e do
    check-with :: (p, v) -> Bool can e
end

impl Check-With for [a -> Bool can e, a] can e do
    check-with = (pred, x) -> pred x
end

;; Type applications: unions inside brackets, wildcards, nested List[List[Token-Tree]], Map, Set
opt-union :: Option[Int | String] = Some 42
res-wild :: Result[Int, _] = Ok 7
nested-tokens :: List[List[Token-Tree]] = []
m :: Map[String, List[Int]] = map-from [("nums", [1, 2, 3])]
s :: Set[Int] = set-from [10, 20]
e1 :: Entry[String, Int] = Entry { key = "k", val = 9 }
pb :: Pair-Box[Int, String] = Pair-Box (3, "ok")
v1 :: Vault[Int] = make-vault 99
sp :: Secret-Pair[String, Bool] = make-pair ("hi", true)
flag :: Unit-Flag = Flag-On
pt :: Plain-Tag = Plain-Tag { name = "t" }

;; Stacked overload signatures and union types work seamlessly alongside List[a]
overloaded :: Int -> Int
overloaded :: String -> Int
overloaded = x -> match x do
    | n if is-int n -> n + 1
    | s if is-string s -> str-len s
end
union-id :: (Int | String) -> Int = x -> overloaded x

checked-eff = do
    on-effect k do | Audit-Check _ -> k.resume () end
    check-with (n -> do
        _ = Audit-Check n
        n > 0
    end, 5)
end

(
    render-c2 [1, 2],
    render-c2 (3, "four"),
    combine-pair ([1, 2, 3], s),
    checked-eff,
    open-vault v1,
    pair-first sp,
    e1.val,
    match pb do | Pair-Box (n, _) -> n end,
    map-count m,
    count nested-tokens,
    union-id 41,
    union-id "abc",
    match (opt-union, res-wild, flag, pt.name) do
        | (Some _, Ok r, Flag-On, nm) -> r + str-len nm
        | _ -> 0
    end,
)
"#;
    let (closure, inferred) = compile_with_prelude_checked(Source::source(positive_src))
        .expect("C2 generics, List[a], reductions, and mandatory impl `for` must compile");
    assert!(inferred.effects.is_empty());
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::string("[1, 2]"),
            Data::string("(3, four)"),
            Data::Integer(5),
            Data::Boolean(true),
            Data::Integer(99),
            Data::string("hi"),
            Data::Integer(9),
            Data::Integer(3),
            Data::Integer(1),
            Data::Integer(0),
            Data::Integer(42),
            Data::Integer(3),
            Data::Integer(8),
        ])
    );

    // Formatter idempotency and zero LSP diagnostics on C2 syntax.
    let fmt1 = format_source(positive_src).expect("formatter must accept C2 syntax");
    let fmt2 = format_source(&fmt1).expect("formatter second pass must succeed");
    assert_eq!(fmt1, fmt2, "formatter must be idempotent on C2 syntax");
    let analysis = inspect::analyze_document(Source::source(positive_src));
    assert!(
        analysis.diagnostics.is_empty(),
        "LSP analysis must report zero diagnostics on C2 syntax: {:?}",
        analysis.diagnostics
    );

    // 2. Clean negative rejections for retired syntax and malformed C2 forms (zero migration hints).
    let invalid_cases = [
        ("bare list type sugar [Int]", "xs :: [Int] = [1, 2]\nxs"),
        ("old space-juxtaposed Option Int", "x :: Option Int = Some 1\nx"),
        ("old space-juxtaposed Result a e", "f :: Result Int String -> Int = r -> 0\nf"),
        ("old space-juxtaposed type decl", "type My-Opt a = | My-Some a | My-None\nMy-None"),
        ("old space-juxtaposed record decl", "record My-Box a = { item :: a }\n0"),
        ("old space-juxtaposed trait decl", "trait Old-Show a do old-show :: a -> String end\n0"),
        (
            "old tuple-packed trait constraint",
            "trait Conv[a, b] do conv :: a -> b end\nf :: Conv (a, b) => a -> b = x -> conv x\nf",
        ),
        (
            "missing `for` in 1-param impl",
            "trait My-Show[a] do my-show :: a -> String end\nimpl My-Show Int do my-show = _ -> \"\" end\n0",
        ),
        (
            "missing `for` in multi-param impl",
            "trait Pair-T[a, b] do pt :: (a, b) -> Int end\nimpl Pair-T [Int, String] do pt = _ -> 0 end\n0",
        ),
        (
            "1-param trait given multi-target brackets",
            "trait My-Show[a] do my-show :: a -> String end\nimpl My-Show for [Int, String] do my-show = _ -> \"\" end\n0",
        ),
        (
            "multi-param trait given tuple target instead of brackets",
            "trait Pair-T[a, b] do pt :: (a, b) -> Int end\nimpl Pair-T for (Int, String) do pt = _ -> 0 end\n0",
        ),
        (
            "multi-param trait given single-element bracket target",
            "trait Pair-T[a, b] do pt :: (a, b) -> Int end\nimpl Pair-T for [Int] do pt = _ -> 0 end\n0",
        ),
        ("empty type application Option[]", "x :: Option[] = None\nx"),
        ("empty type params type Box[]", "type Box[] = | Wrap Int\n0"),
        ("empty record params record Empty[]", "record Empty[] = { x :: Int }\n0"),
        ("empty trait params trait Bad[]", "trait Bad[] do bad-fn :: Int -> Int end\n0"),
    ];
    let banned_hint_substrings = ["migrate", "deprecated", "formerly", "old syntax", "instead of"];
    for (label, bad_src) in invalid_cases {
        let err = typecheck_with_prelude(Source::source(bad_src))
            .expect_err(&format!("case `{}` must be rejected cleanly", label));
        let msg_lower = err.to_string().to_lowercase();
        for banned in banned_hint_substrings {
            assert!(
                !msg_lower.contains(banned),
                "case `{}` diagnostic must not include migration hint `{}`:\n{}",
                label,
                banned,
                err
            );
        }
    }
}

#[test]
fn wave11a1_prelude_list_verbs_token_tree_contract_and_macro_dedup() {
    use kikkoscript::{
        analyze_document, docgen::extract_module_doc, prelude_source, typecheck_with_prelude,
        Host, Session,
    };

    // 1. Orthogonal list verbs: `list-last`, `list-get-or`, and `list-update`
    //    (in-bounds, negative, OOB, empty, CoW aliasing, pure, and effect-polymorphic).
    let list_verbs_src = r#"
;; `list-last`
last-empty = list-last []
last-one = list-last [42]
last-many = [10, 20, 30] |> list-last
last-chained = [[1, 2], [3, 4]] |> list-last |?> list-last |> option-or 0

;; `list-get-or`
get-hit = list-get-or 1 99 [10, 20, 30]
get-neg = list-get-or (-1) 99 [10, 20, 30]
get-oob = list-get-or 5 99 [10, 20, 30]
get-empty = list-get-or 0 99 []
get-curried = [7, 8, 9] |> list-get-or 2 0

;; `list-update` pure, bounds, callback skipped on OOB/negative, CoW aliasing safety
orig = [1, 2, 3]
upd-ok = orig |> list-update 1 (n -> n * 10)
mut oob-calls = 0
upd-oob = orig |> list-update 3 (n -> do
    oob-calls := oob-calls + 1
    n + 1
end)
upd-neg = orig |> list-update (-1) (n -> do
    oob-calls := oob-calls + 1
    n + 1
end)
upd-empty = ([] :: List[Int]) |> list-update 0 inc

;; `list-update` effect-polymorphic callback (custom effect + advisory warning)
effect Delta
eff-upd = do
    on-effect k do
        | Delta () -> k.resume 100
    end
    [10, 20, 30] |> list-update 1 (n -> n + Delta ())
end
(warn-upd, warnings) = collect-warnings (-> [5, 6] |> list-update 0 (n -> tap (n + 1)))

(
    last-empty,
    last-one,
    last-many,
    last-chained,
    get-hit,
    get-neg,
    get-oob,
    get-empty,
    get-curried,
    upd-ok,
    orig,
    upd-oob,
    upd-neg,
    upd-empty,
    oob-calls,
    eff-upd,
    warn-upd,
    count warnings,
)
"#;
    let out = Host::sandbox(200_000)
        .eval_str(list_verbs_src)
        .expect("list-last, list-get-or, and list-update must compile and evaluate cleanly");
    assert_eq!(
        out,
        Data::tuple(vec![
            Data::label("None", Data::Unit),
            Data::label("Some", Data::Integer(42)),
            Data::label("Some", Data::Integer(30)),
            Data::Integer(4),
            Data::Integer(20),
            Data::Integer(99),
            Data::Integer(99),
            Data::Integer(99),
            Data::Integer(9),
            Data::label(
                "Some",
                Data::list(vec![Data::Integer(1), Data::Integer(20), Data::Integer(3)]),
            ),
            Data::list(vec![Data::Integer(1), Data::Integer(2), Data::Integer(3)]),
            Data::label("None", Data::Unit),
            Data::label("None", Data::Unit),
            Data::label("None", Data::Unit),
            Data::Integer(0),
            Data::label(
                "Some",
                Data::list(vec![Data::Integer(10), Data::Integer(120), Data::Integer(30)]),
            ),
            Data::label("Some", Data::list(vec![Data::Integer(6), Data::Integer(6)])),
            Data::Integer(1),
        ])
    );

    // 2. `list-update` FBIP: 1,500 in-place updates on a 1,500-element list fit inside 512 KiB
    //    (a copying implementation would exceed ~54 MiB).
    let fbip_src = r#"
build = (n, acc) -> if n == 0 do acc else build (n - 1, [..acc, 0]) end
bump-all = (i, xs) -> if i == 0 do xs else
    match list-update (i - 1) (v -> v + i) xs do
        | Some next -> bump-all (i - 1, next)
        | None -> []
    end
end
res = bump-all (1500, build (1500, []))
(list-len res, list-get-or 0 (-1) res, list-last res)
"#;
    let fbip_out = Host::sandbox(3_000_000)
        .with_memory_budget(512 * 1024)
        .eval_str(fbip_src)
        .expect("1500-step FBIP list-update loop must stay inside 512 KiB memory budget");
    assert_eq!(
        fbip_out,
        Data::tuple(vec![
            Data::Integer(1500),
            Data::Integer(1),
            Data::label("Some", Data::Integer(1500)),
        ])
    );

    // 3. `Spanned-Token` & `Token-Node` contract alignment + bare `Token-Tree` covariance.
    let token_tree_src = r#"
sp :: Spanned-Token = Spanned-Token { item = Lit 7, span = 3 }
bare :: Token-Tree = Iden "ok"
mixed :: List[Token-Node] = [bare, sp]
nested-bare :: List[List[Token-Tree]] = [[Lit 1, Iden "x"]]

b-tree :: Token-Tree = Block [[bare, sp]]
br-tree :: Token-Tree = Brace [[sp]]
fn-tree :: Token-Tree = Fn-Form [Placeholder 0, Op "+", Lit 1]
l-tree :: Token-Tree = List mixed
s-tree :: Token-Tree = Set [Lit 1, Lit 2]
f-tree :: Token-Tree = Form [Iden "f", sp]

unwrap-node :: Token-Node -> Token-Tree
unwrap-node = node -> match node do
    | Spanned-Token { item, .. } -> item
    | tree -> tree
end

count-form :: Token-Tree -> Int
count-form = t -> match t do
    | Form elems -> count (map unwrap-node elems)
    | Fn-Form elems -> count elems
    | Set elems -> count elems
    | Block lines -> count lines
    | Brace lines -> count lines
    | List elems -> count elems
    | _ -> 0
end

(
    sp.span,
    count nested-bare,
    count-form b-tree + count-form br-tree + count-form fn-tree + count-form l-tree + count-form s-tree + count-form f-tree,
)
"#;
    let tt_out: (i64, i64, i64) = Host::sandbox(100_000)
        .eval_str_as(token_tree_src)
        .expect("Spanned-Token, Token-Node, and Token-Tree containers must typecheck and run");
    assert_eq!(tt_out, (3, 1, 11));

    // 4. `when-pipe` and `some-pipe` with all 4 `Op*` variants (`Op`, `Op-Tight`, `Op-Prefix`,
    //    `Op-Postfix`), plus `if-let` / `when-match` edge cases (`rec.else` field, guards, errors).
    let macro_ops_src = r#"
;; Surface spacing variants on `when-pipe` and `some-pipe`
r-spaced = when-pipe [1, 2, 3, 4] do
    | true -> filter is-even
    | false -> map (x -> x * 100)
    | true -> map inc
end
r-tight = when-pipe [1, 2, 3, 4] do
    |true->filter is-even
    |true ->map inc
    | true-> take 1
end
r-some = some-pipe (Some 5) do
    |n -> Some (n + 1)
    | n -> Some (n * 2)
end

;; Macro-generated `when-pipe` exercising all four `Op*` constructors directly
macro emit-all-op-when-pipe = [init] -> Form [
    Iden "when-pipe",
    init,
    Block [
        [Op "|", Lit true, Op "->", Form [Iden "map", Iden "inc"]],
        [Op-Tight "|", Lit true, Op-Tight "->", Form [Iden "map", Iden "inc"]],
        [Op-Prefix "|", Lit true, Op-Prefix "->", Form [Iden "map", Iden "inc"]],
        [Op-Postfix "|", Lit true, Op-Postfix "->", Form [Iden "map", Iden "inc"]],
    ],
]
macro emit-all-op-some-pipe = [init] -> Form [
    Iden "some-pipe",
    init,
    Block [
        [Op "|", Form [Iden "x", Op "->", Form [Label "Some", Form [Iden "x", Op "+", Lit 1]]]],
        [Op-Tight "|", Form [Iden "x", Op "->", Form [Label "Some", Form [Iden "x", Op "+", Lit 1]]]],
        [Op-Prefix "|", Form [Iden "x", Op "->", Form [Label "Some", Form [Iden "x", Op "+", Lit 1]]]],
        [Op-Postfix "|", Form [Iden "x", Op "->", Form [Label "Some", Form [Iden "x", Op "+", Lit 1]]]],
    ],
]
r-all-ops-when = emit-all-op-when-pipe [10, 20]
r-all-ops-some = emit-all-op-some-pipe (Some 1)

;; `rec.else` (`Op-Tight "."`) and `.else` (`Op-Prefix "."`) inside `if-let` / `when-match` must not split as `else`
record Kw-Field = { else :: Int }
r-dot-if-let = if-let box = Some (Kw-Field { else = 77 }) do box.else else 0 end
r-prefix-dot-if-let = if-let boxes = Some [Kw-Field { else = 33 }] do map .else boxes else [] end
r-dot-when-match = when-match Ok box if box.else > 50 = Ok (Kw-Field { else = 88 }) do box.else else 0 end
r-no-else = when-match Ok _ = Err "skip" do () end

(r-spaced, r-tight, r-some, r-all-ops-when, r-all-ops-some, r-dot-if-let, r-prefix-dot-if-let, r-dot-when-match, r-no-else)
"#;
    let macro_out = Host::sandbox(200_000)
        .eval_str(macro_ops_src)
        .expect("deduplicated prelude macros and all Op* variants must expand and run cleanly");
    assert_eq!(
        macro_out,
        Data::tuple(vec![
            Data::list(vec![Data::Integer(3), Data::Integer(5)]),
            Data::list(vec![Data::Integer(3)]),
            Data::label("Some", Data::Integer(12)),
            Data::list(vec![Data::Integer(14), Data::Integer(24)]),
            Data::label("Some", Data::Integer(5)),
            Data::Integer(77),
            Data::list(vec![Data::Integer(33)]),
            Data::Integer(88),
            Data::Unit,
        ])
    );

    // Deduplicated macro error messages remain exact for malformed forms.
    for (bad_src, expected_sub) in [
        (
            "if-let x = Some 1 do x else 1 else 2 end",
            "Duplicate `else` branch in `if-let`",
        ),
        (
            "when-match Ok x = Ok 1 do x else 1 else 2 end",
            "Duplicate `else` branch in `when-match`",
        ),
        (
            "when-pipe [1, 2] do | true -> map inc | end",
            "Unexpected trailing `|` in `when-pipe`",
        ),
        (
            "when-pipe [1, 2] do | | true -> map inc end",
            "Unexpected empty clause after `|` in `when-pipe`",
        ),
        (
            "some-pipe (Some 1) do | | Some end",
            "Unexpected empty step after `|` in `some-pipe`",
        ),
    ] {
        let err = typecheck_with_prelude(Source::source(bad_src))
            .expect_err(&format!("malformed macro call `{}` must fail cleanly", bad_src));
        assert!(
            err.to_string().contains(expected_sub),
            "expected `{}` in error for `{}`, got:\n{}",
            expected_sub,
            bad_src,
            err
        );
    }

    // 5. Private `__*` macro helpers in `prelude.kk` must NEVER leak to user code, `kk doc`, or LSP.
    for leaked in [
        "__macro-is-op",
        "__macro-split-last",
        "__macro-cond-match",
        "__macro-pipe-block",
    ] {
        let err = typecheck_with_prelude(Source::source(&format!("{} 1\n", leaked)))
            .expect_err(&format!("private helper `{}` must not leak to user code", leaked));
        let msg = err.to_string();
        assert!(
            msg.contains("referenced before assignment"),
            "expected unbound error for private macro helper `{}`, got:\n{}",
            leaked,
            msg
        );
    }

    let prelude_doc = extract_module_doc(prelude_source());
    assert!(
        prelude_doc.symbols.iter().all(|s| !s.name.starts_with("__")),
        "`kk doc` on prelude.kk must never list private `__*` helpers, got: {:?}",
        prelude_doc
            .symbols
            .iter()
            .filter(|s| s.name.starts_with("__"))
            .map(|s| &s.name)
            .collect::<Vec<_>>()
    );
    for expected_doc in [
        "Spanned-Token",
        "Token-Node",
        "Token-Tree",
        "if-let",
        "when-match",
        "when-pipe",
        "some-pipe",
        "list-last",
        "list-get-or",
        "list-update",
    ] {
        assert!(
            prelude_doc.symbols.iter().any(|s| s.name == expected_doc),
            "`kk doc` on prelude.kk must still expose `{}`",
            expected_doc
        );
    }

    let prelude_analysis = analyze_document(prelude_source());
    assert!(
        prelude_analysis.diagnostics.is_empty(),
        "LSP analysis of prelude.kk must report zero diagnostics: {:?}",
        prelude_analysis.diagnostics
    );
    assert!(
        prelude_analysis
            .symbols
            .iter()
            .all(|s| !s.name.starts_with("__")),
        "LSP symbols for prelude.kk must never list private `__*` helpers"
    );

    // 6. Verify inferred prelude signatures for new list verbs (pure + effect-polymorphic).
    let session = Session::with_prelude().expect("prelude session");
    assert_eq!(
        session.type_of("list-last [1, 2]").unwrap().to_string(),
        "Option[Int]"
    );
    assert_eq!(
        session.type_of("list-get-or 0 9 [1, 2]").unwrap().to_string(),
        "Int"
    );
    assert_eq!(
        session
            .type_of("list-update 0 inc [1, 2]")
            .unwrap()
            .to_string(),
        "Option[List[Int]]"
    );
    let eff_ty = typecheck_with_prelude(Source::source(
        "effect Tick\nlist-update 0 (n -> n + Tick ()) [1, 2]\n",
    ))
    .expect("effectful list-update must typecheck with effect row");
    assert_eq!(eff_ty.to_string(), "Option[List[Int]] can Tick");
}

#[test]
fn std_map_nested_path_direct_calls_and_annotated_selectors() {
    let src = r#"
use std.map.{ select, select-all, get-in, assoc-in, update-in, deep-merge }

nested = { :db { :port 5432, :replicas 3 } }
cfgs = [
    { :db { :port 5432 } },
    { :db { :port 6432 } },
]

p1 = Some nested |?> (c -> std.map.get-in [:db, :port] c) |> option-or 0
p2 = Some nested |?> (c -> get-in [:db, :port] c) |> option-or 0
p3 = Some nested |?> (c -> std.map.get-in [:db, :missing] c) |> option-or 99

updated-1 = cfgs |> map (c -> std.map.update-in [:db, :port] 0 inc c)
updated-2 = cfgs |> map (c -> update-in [:db, :port] 0 (n -> n + 10) c)
assoced-1 = cfgs |> map (c -> std.map.assoc-in [:db, :port] 9000 c)
assoced-2 = cfgs |> map (c -> assoc-in [:db, :replicas] 5 c)

ports-u1 = updated-1 |> map (c -> std.map.get-in [:db, :port] c |> option-or 0)
ports-u2 = updated-2 |> map (c -> get-in [:db, :port] c |> option-or 0)
ports-a1 = assoced-1 |> map (c -> std.map.get-in [:db, :port] c |> option-or 0)
reps-a2 = assoced-2 |> map (c -> get-in [:db, :replicas] c |> option-or 0)

spec = Map-Select-Spec { required = [:a], defaults = { :b 2 } }
sel = select spec { :a 1, :c 3 }
sel-all = select-all spec { :a 1, :c 3 }
merged = deep-merge { :db { :port 6000 } } nested
merged-port = get-in [:db, :port] merged |> option-or 0

(p1, p2, p3, ports-u1, ports-u2, ports-a1, reps-a2, sel.selected, sel-all.missing, merged-port)
"#;
    let ty = typecheck_with_prelude(Source::source(src))
        .expect("std.map nested paths and annotated selectors must typecheck");
    assert_eq!(
        ty.to_string(),
        "(Int, Int, Int, List[Int], List[Int], List[Int], List[Int], Map[Keyword, Int], List[Keyword], Int)"
    );
    let closure = compile_with_prelude(Source::source(src))
        .expect("std.map nested paths and annotated selectors must compile");
    assert!(closure.lambda.verify());
    let mut expected_sel = std::collections::BTreeMap::new();
    expected_sel.insert(Data::Keyword("a".into()), Data::Integer(1));
    expected_sel.insert(Data::Keyword("b".into()), Data::Integer(2));
    assert_eq!(
        run(closure).expect("std.map nested paths and annotated selectors must evaluate"),
        Data::tuple(vec![
            Data::Integer(5432),
            Data::Integer(5432),
            Data::Integer(99),
            Data::list(vec![Data::Integer(5433), Data::Integer(6433)]),
            Data::list(vec![Data::Integer(5442), Data::Integer(6442)]),
            Data::list(vec![Data::Integer(9000), Data::Integer(9000)]),
            Data::list(vec![Data::Integer(5), Data::Integer(5)]),
            Data::map(expected_sel),
            Data::list(vec![]),
            Data::Integer(6000),
        ])
    );

    // Effect-polymorphic `std.map.update-in` / `update-in` in direct calls.
    let eff_src = r#"
use std.map.{ update-in }
effect Step
cfgs = [{ :db { :port 10 } }]
u1 = cfgs |> map (c -> std.map.update-in [:db, :port] 0 (n -> n + Step ()) c)
u2 = u1 |> map (c -> update-in [:db, :port] 0 (n -> n + Step ()) c)
u2 |> map (c -> get-in [:db, :port] c |> option-or 0)
"#;
    let eff_ty = typecheck_with_prelude(Source::source(eff_src))
        .expect("effectful std.map update-in must typecheck");
    assert_eq!(eff_ty.to_string(), "List[Int] can Step");
}

#[test]
fn wave13a2_r6_forward_mut_clamping_and_value_restriction_soundness() {
    // --- R6-B-C1 (1): 8-line pure-prelude exploit (compound `mut (x, cell) = (1, [])`
    //     completing a forward-referenced symbol group) must be rejected at compile time. ---
    let r6_c1_compound = r#"
_peek = () -> x
mut (x, cell) = (1, [])
put = v -> do
    cell := [v]
    ()
end
get = () -> cell
put 42
xs :: List[String] = get ()
"#;
    let err_c1_compound = typecheck_with_prelude(Source::source(r6_c1_compound))
        .expect_err("R6-B-C1 compound `mut (x, cell) = (1, [])` forward-group exploit must be rejected at compile time");
    assert!(
        err_c1_compound.to_string().contains("Type mismatch"),
        "R6-B-C1 compound exploit expected Type mismatch, got: {}",
        err_c1_compound
    );

    // --- R6-B-C1 (2): nested non-scoped block variant (`_ = do x = 1; mut cell = []; () end`)
    //     completing a forward-referenced symbol group must be rejected at compile time. ---
    let r6_c1_nested = r#"
_peek = () -> x
_ = do
    x = 1
    mut cell = []
    ()
end
put = v -> do
    cell := [v]
    ()
end
get = () -> cell
put 42
xs :: List[String] = get ()
"#;
    let err_c1_nested = typecheck_with_prelude(Source::source(r6_c1_nested))
        .expect_err("R6-B-C1 nested `do x = 1; mut cell = []; () end` forward-group exploit must be rejected at compile time");
    assert!(
        err_c1_nested.to_string().contains("Type mismatch"),
        "R6-B-C1 nested exploit expected Type mismatch, got: {}",
        err_c1_nested
    );

    // --- R6-B-C1 positive control: benign non-mut polymorphic forward-ref block still works. ---
    let r6_c1_ok = r#"
peek = () -> x
(x, id) = (41, a -> a)
(peek () + id 1, id "ok")
"#;
    let c1_ok_closure = compile_with_prelude(Source::source(r6_c1_ok))
        .expect("R6-B-C1 benign non-mut forward-ref block must compile");
    assert_eq!(
        run(c1_ok_closure).expect("R6-B-C1 benign non-mut forward-ref block must run"),
        Data::tuple(vec![Data::Integer(42), Data::String("ok".into())])
    );

    // --- R6-B-L1: compound non-expansive RHS defining a non-scoped monomorphic binding
    //     must clamp that binding's free type vars down to outer level (both polymorphic
    //     and monomorphic-fallback paths of `infer_assign_compound_pat`). ---
    let r6_b_l1_src = r#"
(a, b) = do
    _ = () -> x
    (x, y) = ([], 1)
    (x, y)
end
f = () -> x
xs :: List[Int] = f ()
ys :: List[String] = f ()
(a, b, xs, ys)
"#;
    let err_b_l1 = typecheck_with_prelude(Source::source(r6_b_l1_src))
        .expect_err("R6-B-L1 non-scoped monomorphic binding inside compound non-expansive RHS must stay monomorphic");
    assert!(
        err_b_l1.to_string().contains("Type mismatch"),
        "R6-B-L1 expected Type mismatch, got: {}",
        err_b_l1
    );

    let r6_b_l1_mono_fallback = r#"
type Pos = Int
(a, b :: Pos) = do
    _ = () -> x
    (x, y) = ([], 1)
    type Pos = Int where n -> n > 0
    (x, y)
end
f = () -> x
xs :: List[Int] = f ()
ys :: List[String] = f ()
(a, b, xs, ys)
"#;
    let err_b_l1_fb = typecheck_with_prelude(Source::source(r6_b_l1_mono_fallback))
        .expect_err("R6-B-L1 monomorphic fallback in infer_assign_compound_pat must clamp rhs non-scoped bindings");
    assert!(
        err_b_l1_fb.to_string().contains("Type mismatch"),
        "R6-B-L1 monomorphic fallback expected Type mismatch, got: {}",
        err_b_l1_fb
    );

    // --- R6-A-H1 Exploit A: trailing `type Inner = Strict` after `type Alias = Inner`,
    //     `use m-plain.{ Inner }`, and `_ = (-1) :: Alias`. ---
    // (a) Value restriction prevents polymorphic generalization of `None` across the block.
    let r6_a_h1_exploit_a_poly = r#"
type Strict = Int where n -> n > 0
m-plain = module do
    @pub { Inner }
    type Inner = Int
end
res = do
    _ = do
        type Alias = Inner
        use m-plain.{ Inner }
        _ = (-1) :: Alias
        type Inner = Strict
    end
    None
end
a :: Option[Int] = res
b :: Option[String] = res
(a, b)
"#;
    let err_h1a_poly = typecheck_with_prelude(Source::source(r6_a_h1_exploit_a_poly))
        .expect_err("R6-A-H1 Exploit A must not generalize polymorphic Option across trailing-TypeDecl contract block");
    assert!(
        err_h1a_poly.to_string().contains("Type mismatch"),
        "R6-A-H1 Exploit A poly expected Type mismatch, got: {}",
        err_h1a_poly
    );

    // (b) `handle` + `fn_dict_params` effect-escape variant: `g` must evaluate eagerly
    //     inside `handle` (catching `:std/contract-failed`) rather than deferring into a
    //     `Tag` dictionary thunk that escapes unhandled Condition to `f ()`.
    let r6_a_h1_exploit_a_handle = r#"
trait Tag[a] do tag :: a -> String end
impl Tag for Int do tag = _ -> "int" end
type Strict = Int where n -> n > 0
m-plain = module do
    @pub { Inner }
    type Inner = Int
end
f = handle (do
    g = do
        _ = do
            type Alias = Inner
            use m-plain.{ Inner }
            _ = (-1) :: Alias
            type Inner = Strict
        end
        a -> tag a
    end
    () -> g 42
end) with k do
    | raise :std/contract-failed _ -> (() -> "caught")
end
f ()
"#;
    let h1a_closure = compile_with_prelude(Source::source(r6_a_h1_exploit_a_handle))
        .expect("R6-A-H1 Exploit A handle variant must compile");
    assert_eq!(
        run(h1a_closure).expect("R6-A-H1 Exploit A handle variant must catch Condition inside handle"),
        Data::String("caught".into())
    );

    // --- R6-A-H1 Exploit B (same-block & outer): ADT struct variant `Foo` shadowed by
    //     trailing contracted `record Foo`. ---
    // (a) Value restriction prevents polymorphic generalization of `Option`.
    let r6_a_h1_exploit_b_same_poly = r#"
res = do
    _ = do
        type T = | Foo { x :: Int }
        _ = Foo { x = -1 }
        record Foo = { x :: Int } where r -> r.x > 0
    end
    None
end
a :: Option[Int] = res
b :: Option[String] = res
(a, b)
"#;
    let err_h1b_same = typecheck_with_prelude(Source::source(r6_a_h1_exploit_b_same_poly))
        .expect_err("R6-A-H1 Exploit B same-block must prevent polymorphic generalization of Option");
    assert!(
        err_h1b_same.to_string().contains("Type mismatch"),
        "R6-A-H1 Exploit B same-block poly expected Type mismatch, got: {}",
        err_h1b_same
    );

    let r6_a_h1_exploit_b_outer_poly = r#"
type T = | Foo { x :: Int }
res = do
    _ = do
        _ = Foo { x = -1 }
        record Foo = { x :: Int } where r -> r.x > 0
    end
    None
end
a :: Option[Int] = res
b :: Option[String] = res
(a, b)
"#;
    let err_h1b_outer = typecheck_with_prelude(Source::source(r6_a_h1_exploit_b_outer_poly))
        .expect_err("R6-A-H1 Exploit B outer must prevent polymorphic generalization of Option");
    assert!(
        err_h1b_outer.to_string().contains("Type mismatch"),
        "R6-A-H1 Exploit B outer poly expected Type mismatch, got: {}",
        err_h1b_outer
    );

    // (b) `handle` + `fn_dict_params` check: even without calling `f ()`, `g` must
    //     evaluate eagerly inside `handle` (never deferred into a dictionary thunk).
    let r6_a_h1_exploit_b_same = r#"
trait Tag[a] do tag :: a -> String end
impl Tag for Int do tag = _ -> "int" end
f = handle (do
    g = do
        _ = do
            type T = | Foo { x :: Int }
            _ = Foo { x = -1 }
            record Foo = { x :: Int } where r -> r.x > 0
        end
        a -> tag a
    end
    () -> g 42
end) with k do
    | raise :std/contract-failed _ -> (() -> "caught-same")
end
"must-not-defer"
"#;
    let h1b_same = compile_with_prelude(Source::source(r6_a_h1_exploit_b_same))
        .expect("R6-A-H1 Exploit B same-block must compile");
    let h1b_same_err = run(h1b_same)
        .expect_err("R6-A-H1 Exploit B same-block must evaluate eagerly inside handle instead of deferring");
    assert!(
        h1b_same_err.to_string().contains("Foo { x = -1 }"),
        "R6-A-H1 Exploit B same-block expected eager Foo check error, got: {}",
        h1b_same_err
    );

    let r6_a_h1_exploit_b_outer = r#"
trait Tag[a] do tag :: a -> String end
impl Tag for Int do tag = _ -> "int" end
type T = | Foo { x :: Int }
f = handle (do
    g = do
        _ = do
            _ = Foo { x = -1 }
            record Foo = { x :: Int } where r -> r.x > 0
        end
        a -> tag a
    end
    () -> g 42
end) with k do
    | raise :std/contract-failed _ -> (() -> "caught-outer")
end
"must-not-defer"
"#;
    let h1b_outer = compile_with_prelude(Source::source(r6_a_h1_exploit_b_outer))
        .expect("R6-A-H1 Exploit B outer must compile");
    let h1b_outer_err = run(h1b_outer)
        .expect_err("R6-A-H1 Exploit B outer must evaluate eagerly inside handle instead of deferring");
    assert!(
        h1b_outer_err.to_string().contains("Foo { x = -1 }"),
        "R6-A-H1 Exploit B outer expected eager Foo check error, got: {}",
        h1b_outer_err
    );

    // --- R6-B-H1: prelude `Result.Ok` shadowed by trailing contracted `record Ok`. ---
    let r6_b_h1_handle = r#"
trait Tag[a] do tag :: a -> String end
impl Tag for Int do tag = _ -> "int" end
f = handle (do
    g = do
        _ = do
            _x = Ok { a = 0 }
            record Ok = { a :: Int } where r -> r.a > 0
        end
        a -> tag a
    end
    () -> g 42
end) with k do
    | raise :std/contract-failed _ -> (() -> "caught-ok")
end
"must-not-defer"
"#;
    let h1_ok = compile_with_prelude(Source::source(r6_b_h1_handle))
        .expect("R6-B-H1 trailing record Ok must compile");
    let h1_ok_err = run(h1_ok)
        .expect_err("R6-B-H1 trailing record Ok must evaluate eagerly inside handle instead of deferring");
    assert!(
        h1_ok_err.to_string().contains("Ok { a = 0 }"),
        "R6-B-H1 trailing record Ok expected eager Ok check error, got: {}",
        h1_ok_err
    );

    let r6_b_h1_poly = r#"
res = do
    _ = do
        _x = Ok { a = 0 }
        record Ok = { a :: Int } where r -> r.a > 0
    end
    None
end
a :: Option[Int] = res
b :: Option[String] = res
(a, b)
"#;
    let err_h1_ok = typecheck_with_prelude(Source::source(r6_b_h1_poly))
        .expect_err("R6-B-H1 trailing record Ok must prevent polymorphic generalization of Option");
    assert!(
        err_h1_ok.to_string().contains("Type mismatch"),
        "R6-B-H1 trailing record Ok poly expected Type mismatch, got: {}",
        err_h1_ok
    );

    // --- R6-B-H2 (1): inline `mod` exposing contracted `record Ok` shadowed over `Result.Ok`. ---
    let r6_b_h2_inline_poly = r#"
res = do
    m = module do
        @pub { Ok }
        record Ok = { a :: Int } where r -> r.a > 0
    end
    use m.{ Ok }
    _x = Ok { a = 0 }
    None
end
a :: Option[Int] = res
b :: Option[String] = res
(a, b)
"#;
    let err_h2_inline = typecheck_with_prelude(Source::source(r6_b_h2_inline_poly))
        .expect_err("R6-B-H2 inline mod exposing record Ok must prevent polymorphic generalization");
    assert!(
        err_h2_inline.to_string().contains("Type mismatch"),
        "R6-B-H2 inline mod poly expected Type mismatch, got: {}",
        err_h2_inline
    );

    let r6_b_h2_inline_handle = r#"
trait Tag[a] do tag :: a -> String end
impl Tag for Int do tag = _ -> "int" end
f = handle (do
    g = do
        m = module do
            @pub { Ok }
            record Ok = { a :: Int } where r -> r.a > 0
        end
        use m.{ Ok }
        _x = Ok { a = 0 }
        a -> tag a
    end
    () -> g 42
end) with k do
    | raise :std/contract-failed _ -> (() -> "caught-mod-ok")
end
f ()
"#;
    let h2_inline = compile_with_prelude(Source::source(r6_b_h2_inline_handle))
        .expect("R6-B-H2 inline mod handle variant must compile");
    assert_eq!(
        run(h2_inline).expect("R6-B-H2 inline mod must catch Condition inside handle"),
        Data::String("caught-mod-ok".into())
    );

    // --- R6-B-H2 (2): nested `@pub { sub }` wrapping `sub` exposing contracted `record Ok`. ---
    let r6_b_h2_nested_poly = r#"
res = do
    m = module do
        @pub { sub }
        sub = module do
            @pub { Ok }
            record Ok = { a :: Int } where r -> r.a > 0
        end
    end
    use m.sub.{ Ok }
    _x = Ok { a = 0 }
    None
end
a :: Option[Int] = res
b :: Option[String] = res
(a, b)
"#;
    let err_h2_nested = typecheck_with_prelude(Source::source(r6_b_h2_nested_poly))
        .expect_err("R6-B-H2 nested @pub sub exposing record Ok must prevent polymorphic generalization");
    assert!(
        err_h2_nested.to_string().contains("Type mismatch"),
        "R6-B-H2 nested @pub sub poly expected Type mismatch, got: {}",
        err_h2_nested
    );

    let r6_b_h2_nested_handle = r#"
trait Tag[a] do tag :: a -> String end
impl Tag for Int do tag = _ -> "int" end
f = handle (do
    g = do
        m = module do
            @pub { sub }
            sub = module do
                @pub { Ok }
                record Ok = { a :: Int } where r -> r.a > 0
            end
        end
        use m.sub.{ Ok }
        _x = Ok { a = 0 }
        a -> tag a
    end
    () -> g 42
end) with k do
    | raise :std/contract-failed _ -> (() -> "caught-nested-mod-ok")
end
f ()
"#;
    let h2_nested = compile_with_prelude(Source::source(r6_b_h2_nested_handle))
        .expect("R6-B-H2 nested @pub sub handle variant must compile");
    assert_eq!(
        run(h2_nested).expect("R6-B-H2 nested @pub sub must catch Condition inside handle"),
        Data::String("caught-nested-mod-ok".into())
    );

    // --- R6-B-H2 (3): `_ = std.json` + inline `mod` declaring contracted `type Json`. ---
    let r6_b_h2_json_poly = r#"
_ = std.json
res = do
    m = module do
        @pub { Json }
        type Json = Int where x -> x > 0
    end
    use m.{ Json }
    _ = (0 :: Json)
    None
end
a :: Option[Int] = res
b :: Option[String] = res
(a, b)
"#;
    let err_h2_json = typecheck_with_prelude(Source::source(r6_b_h2_json_poly))
        .expect_err("R6-B-H2 std.json canonical_type_defs shadow must prevent polymorphic generalization");
    assert!(
        err_h2_json.to_string().contains("Type mismatch"),
        "R6-B-H2 std.json poly expected Type mismatch, got: {}",
        err_h2_json
    );

    let r6_b_h2_json_handle = r#"
trait Tag[a] do tag :: a -> String end
impl Tag for Int do tag = _ -> "int" end
_ = std.json
f = handle (do
    g = do
        m = module do
            @pub { Json }
            type Json = Int where x -> x > 0
        end
        use m.{ Json }
        _ = (0 :: Json)
        a -> tag a
    end
    () -> g 42
end) with k do
    | raise :std/contract-failed _ -> (() -> "caught-json")
end
f ()
"#;
    let h2_json = compile_with_prelude(Source::source(r6_b_h2_json_handle))
        .expect("R6-B-H2 std.json handle variant must compile");
    assert_eq!(
        run(h2_json).expect("R6-B-H2 std.json shadow must catch Condition inside handle"),
        Data::String("caught-json".into())
    );
}
