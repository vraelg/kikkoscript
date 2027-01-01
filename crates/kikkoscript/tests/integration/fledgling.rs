//! Snippet tests for the KikkoScript compiler pipeline as a whole.
use std::{collections::HashMap, fs, path::PathBuf, sync::Arc};

use kikkoscript::*;

/// Represents specific success/failure modes of a snippet test.
#[derive(Debug, PartialEq, Eq)]
pub enum Outcome {
    Success,
    Syntax,
    Trace,
}

impl Outcome {
    pub fn parse(outcome: &str) -> Outcome {
        match outcome {
            "success" => Outcome::Success,
            "syntax" => Outcome::Syntax,
            "trace" => Outcome::Trace,
            invalid => {
                println!("invalid: '{}'", invalid);
                panic!("invalid outcome in strat heading");
            }
        }
    }
}

/// Represents what part of the compiler a snippet tests.
#[derive(Debug, PartialEq, Eq)]
pub enum Action {
    Lex,
    Parse,
    Read,
    Desugar,
    Hoist,
    Gen,
    Run,
}

impl Action {
    pub fn parse(action: &str) -> Action {
        match action {
            "lex" => Action::Lex,
            "parse" => Action::Parse,
            "read" => Action::Read,
            "desugar" => Action::Desugar,
            "hoist" => Action::Hoist,
            "gen" => Action::Gen,
            "run" => Action::Run,
            invalid => {
                println!("invalid: '{}'", invalid);
                panic!("invalid action in strat heading");
            }
        }
    }
}

/// Represents a test strategy for executing a snippet,
/// Found at the top of each file.
#[derive(Debug)]
pub struct TestStrat {
    /// How to run the test.
    action: Action,
    /// The expected outcome.
    outcome: Outcome,
    /// Optional data to check against.
    /// Should only be used with Action::Run
    expect: Option<Data>,
}

impl TestStrat {
    /// Uses a heading to construct a test strat
    pub fn heading(heading: HashMap<String, String>) -> TestStrat {
        let mut outcome = None;
        let mut action = None;
        let mut expect = None;

        for (strat, result) in heading.iter() {
            match strat {
                o if o == "outcome" => outcome = Some(Outcome::parse(result)),
                a if a == "action" => action = Some(Action::parse(result)),
                e if e == "expect" => {
                    let closure = compile(Source::source(result))
                        .expect("Could not compile expected expression in test heading");
                    let value =
                        run(closure).expect("Could not evaluate expected expression in test heading");
                    expect = Some(value);
                }
                invalid => {
                    println!("invalid: '{}'", invalid);
                    panic!("invalid strat in strat heading");
                }
            }
        }

        TestStrat {
            outcome: outcome.expect("no outcome provided"),
            action: action.expect("no action provided"),
            expect,
        }
    }

    /// Parses the Test Strat from a given snippet.
    pub fn snippet(source: &Arc<Source>) -> TestStrat {
        let mut heading = HashMap::new();
        let lines = source.contents.lines();

        // build up a list of key-value pairs
        for line in lines {
            let Some(rest) = line.strip_prefix(";;") else {
                break;
            };

            let spliced = rest.trim().split(":").collect::<Vec<&str>>();
            if spliced.len() <= 1 {
                panic!("Missing colon in test strat heading")
            }

            let strat = spliced[0];
            let result = spliced[1..].join(":");
            if heading
                .insert(strat.trim().to_string(), result.trim().to_string())
                .is_some()
            {
                panic!("Key present twice in test strat heading");
            }
        }

        TestStrat::heading(heading)
    }
}

fn outcome<T>(t: Result<T, Syntax>) -> Outcome {
    if let Err(e) = t {
        eprintln!("{}", e);
        Outcome::Syntax
    } else {
        Outcome::Success
    }
}

fn snippet_outcome(source: Arc<Source>, strat: &TestStrat) -> Outcome {
    let result = match strat.action {
        Action::Lex => return outcome(check_lex(source)),
        Action::Parse => return outcome(parse_syntax(source)),
        Action::Read => return outcome(check_read(source)),
        Action::Desugar | Action::Hoist | Action::Gen => return outcome(compile_source(source)),
        Action::Run => compile_source(source),
    };

    let lambda = match result {
        Ok(l) => l,
        Err(e) => {
            eprintln!("{}", e);
            return Outcome::Syntax;
        }
    };

    let mut fiber = Fiber::init(Closure::wrap(lambda));

    match fiber.eval() {
        Ok(top) => {
            if let Some(expected) = &strat.expect {
                if expected != &top {
                    println!("Top: {:?}", top);
                    println!("Expected: {:?}", expected);
                    panic!("Top stack data does not match")
                }
            }
            Outcome::Success
        }
        Err(e) => {
            eprintln!("{}", e);
            Outcome::Trace
        }
    }
}

fn test_snippet(source: Arc<Source>, strat: &TestStrat) {
    let outcome = snippet_outcome(source, strat);
    if outcome != strat.outcome {
        println!("expected outcome {:?}", strat.outcome);
        println!("actual outcome {:?}", outcome);
        panic!("test failed, outcomes are not the same");
    }
}

fn snippets(dir: &str) {
    let paths = fs::read_dir(dir)
        .expect("You must be in the kikkoscript crate directory, snippets in ./tests/snippets");

    let mut to_run: Vec<PathBuf> = vec![];
    for path in paths {
        to_run.push(path.expect("Could not read path").path())
    }
    to_run.sort();

    println!("\nRunning {} snippet test(s)...", to_run.len());

    // TODO: subdirectories of tests
    for (counter, path) in to_run.into_iter().enumerate() {
        println!("test {}: {}...", counter, path.display());

        let source = Source::path(&path).expect("Could not get snippet source");
        let test_strat = TestStrat::snippet(&source);

        test_snippet(source, &test_strat);
    }

    println!("All tests passed.\n");
}

#[test]
fn test_snippets() {
    snippets("./tests/snippets")
}

#[test]
fn uninitialized_hoisted_capture_returns_trace_not_panic() {
    let source = Source::source("f = () -> x\nf ()\nx = 42\n");
    let closure = compile(source).expect("hoisted forward reference should compile");
    let err = run(closure).expect_err("calling f before x is initialized should return Trace");
    assert!(
        err.to_string().contains("Reference"),
        "unexpected error: {}",
        err
    );
}

#[test]
fn arithmetic_negation_concat_and_comparisons() {
    let cases: &[(&str, Data)] = &[
        ("1 + 3 - 2", Data::Integer(2)),
        ("3.0 rem 2.0", Data::rat(kikkoscript::Rat::from_int(1))),
        ("3e0 rem 2e0", Data::Float(1.0)),
        ("0.1 + 0.2 == 0.3", Data::Boolean(true)),
        ("rat 1 10 + rat 2 10 == 0.3", Data::Boolean(true)),
        ("1/2 == 0", Data::Boolean(true)),
        ("10/2 == 5", Data::Boolean(true)),
        ("(-3) rem 5", Data::Integer(-3)),
        ("(-3) mod 5", Data::Integer(2)),
        ("x = -4\n(-x)", Data::Integer(4)),
        ("-2 ** 2", Data::Integer(4)),
        ("-(2 ** 2)", Data::Integer(-4)),
        ("2 * -3", Data::Integer(-6)),
        ("10\n- 4", Data::Integer(6)),
        ("2 ** 3 ** 2", Data::Integer(512)),
        ("\"Hello, \" ~ \"KikkoScript!\"", Data::String("Hello, KikkoScript!".into())),
        ("1 + 2 == 3", Data::Boolean(true)),
        ("1 != 2", Data::Boolean(true)),
        ("2 < 3", Data::Boolean(true)),
        ("3 <= 3", Data::Boolean(true)),
        ("4 > 5", Data::Boolean(false)),
        ("5.0 >= 4.5", Data::Boolean(true)),
    ];

    for (src, expected) in cases {
        let closure = compile(Source::source(src))
            .unwrap_or_else(|e| panic!("failed to compile `{}`:\n{}", src, e));
        let got = run(closure)
            .unwrap_or_else(|e| panic!("failed to run `{}`:\n{}", src, e));
        assert_eq!(&got, expected, "mismatch for `{}`", src);
    }
}

#[test]
fn division_by_zero_and_type_mismatch_return_trace() {
    for src in ["1 / 0", "1.0 / 0.0", "5 rem 0", "5 mod 0", "1 + 2.0", "2 ** -1"] {
        let closure = compile(Source::source(src)).expect("should compile");
        assert!(
            run(closure).is_err(),
            "expected runtime Trace error for `{}`",
            src
        );
    }
}

#[test]
fn conditionals_recursion_mutual_recursion_and_tco() {
    // Native if / else if / else and omitted else
    let src_if = r#"
classify = n ->
    if n < 0 do "neg"
    else if n == 0 do "zero"
    else "pos"
    end

(classify (-5), classify 0, classify 7, if false do 1 end)
"#;
    let val = run(compile(Source::source(src_if)).unwrap()).unwrap();
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::String("neg".into()),
            Data::String("zero".into()),
            Data::String("pos".into()),
            Data::Unit,
        ])
    );

    // Recursive Fibonacci
    let src_fib = r#"
fib = n -> if n <= 1 do n else fib (n - 1) + fib (n - 2) end
fib 15
"#;
    let closure = compile(Source::source(src_fib)).unwrap();
    assert!(closure.lambda.verify());
    assert_eq!(run(closure).unwrap(), Data::Integer(610));

    // Mutual recursion (even / odd) via hoisting
    let src_mutual = r#"
even = n -> if n == 0 do true else odd (n - 1) end
odd  = n -> if n == 0 do false else even (n - 1) end
(even 34, even 35, odd 35)
"#;
    assert_eq!(
        run(compile(Source::source(src_mutual)).unwrap()).unwrap(),
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
        ])
    );

    // Deep tail recursion (10,000 steps) proves TCO inside `else` branch
    let src_tco = r#"
countdown = n -> if n == 0 do 0 else countdown (n - 1) end
countdown 10000
"#;
    assert_eq!(
        run(compile(Source::source(src_tco)).unwrap()).unwrap(),
        Data::Integer(0)
    );

    // Non-boolean condition returns a clean runtime Type Trace
    let bad = compile(Source::source("if 123 do 1 else 2 end")).unwrap();
    let err = run(bad).expect_err("non-boolean condition must return Trace");
    assert!(err.to_string().contains("Boolean"));
}

#[test]
fn labels_wildcards_and_fallible_match_pattern_matching() {
    // First-class label constructors, bare None, and ML-style `|` match arms
    let src_opt = r#"
apply = f -> f 41
unwrap_or = (opt, default) -> match opt do
    | Some n -> n + 1
    | None   -> default
end

(unwrap_or (apply Some, 0), unwrap_or (None, 99))
"#;
    let closure = compile(Source::source(src_opt)).unwrap();
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![Data::Integer(42), Data::Integer(99)])
    );

    // Deep nested backtracking: verifies exact stack cleanup across failed tuple/label arms
    let src_nested = r#"
classify = v -> match v do
    Some (1, (2, x)) -> x + 100
    Some (1, (3, x)) -> x + 200
    Some (a, (_, b)) -> a + b
    Ok (Err msg)     -> msg
    (-1)             -> -10
    _                -> 0
end

(
    classify (Some (1, (2, 5))),
    classify (Some (1, (3, 7))),
    classify (Some (9, (8, 6))),
    classify (Ok (Err "boom")),
    classify (-1),
    classify "anything",
)
"#;
    let closure = compile(Source::source(src_nested)).unwrap();
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::Integer(105),
            Data::Integer(207),
            Data::Integer(15),
            Data::String("boom".into()),
            Data::Integer(-10),
            Data::Integer(0),
        ])
    );

    // Arm shadowing does NOT leak to sibling arms or outer scope,
    // and closures inside an arm capture the arm's shadowed binding cleanly.
    let src_scope = r#"
x = 10
make_getter = v -> match v do
    | Some x -> -> x * 2
    | None   -> -> x
end

g1 = make_getter (Some 7)
g2 = make_getter None
(g1 (), g2 (), x)
"#;
    assert_eq!(
        run(compile(Source::source(src_scope)).unwrap()).unwrap(),
        Data::tuple(vec![
            Data::Integer(14),
            Data::Integer(10),
            Data::Integer(10),
        ])
    );

    // Multiple wildcards in destructuring assignment
    let src_wild = "(_, _, keep, _) = (1, 2, 3, 4)\nkeep";
    assert_eq!(
        run(compile(Source::source(src_wild)).unwrap()).unwrap(),
        Data::Integer(3)
    );

    // Wildcard used as a value is rejected at compile time
    assert!(compile(Source::source("x = _")).is_err());

    // ML-style `|` bars allow unparenthesized negative literal patterns too
    let src_bar_neg = "match (-1) do\n | -1 -> 100\n | _ -> 0\nend";
    assert_eq!(
        run(compile(Source::source(src_bar_neg)).unwrap()).unwrap(),
        Data::Integer(100)
    );

    // Non-exhaustive match raises a clean runtime Trace error
    let src_fail = "match Some 1 do | None -> 0 end";
    let err = run(compile(Source::source(src_fail)).unwrap())
        .expect_err("non-exhaustive match must return Trace");
    assert!(err.to_string().contains("Non-exhaustive match"));
}

#[test]
fn lists_spread_and_recursive_pattern_matching() {
    // Construction, multiline trailing comma, `++` concatenation, and symmetric `..spread`
    let src_ops = r#"
xs = [
    1,
    2,
    3,
]
ys = [4, 5]
([0, ..xs, ..ys, 6], [] ++ [7], [..xs])
"#;
    let closure = compile(Source::source(src_ops)).expect("list literals should compile");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::list((0..=6).map(Data::Integer).collect()),
            Data::list(vec![Data::Integer(7)]),
            Data::list(vec![Data::Integer(1), Data::Integer(2), Data::Integer(3)]),
        ])
    );

    // Recursive `sum`, `map`, and `filter` using `[head, ..tail]` patterns & spread construction
    let src_rec = r#"
sum = xs -> match xs do
    | []        -> 0
    | [x, ..ys] -> x + sum ys
end

map = (f, xs) -> match xs do
    | []        -> []
    | [x, ..ys] -> [f x, ..(map (f, ys))]
end

describe = xs -> match xs do
    | []            -> "empty"
    | [x]           -> "one"
    | [1, 2]        -> "one-two"
    | [1, ..rest]   -> "starts-one"
    | [_, _, .._]   -> "many"
end

doubled = map (x -> x * 2, [1, 2, 3, 4])
(
    sum doubled,
    doubled,
    describe [],
    describe [9],
    describe [1, 2],
    describe [1, 2, 3],
    describe [9, 8, 7],
)
"#;
    let closure = compile(Source::source(src_rec)).expect("recursive lists should compile");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::Integer(20),
            Data::list(vec![
                Data::Integer(2),
                Data::Integer(4),
                Data::Integer(6),
                Data::Integer(8),
            ]),
            Data::String("empty".into()),
            Data::String("one".into()),
            Data::String("one-two".into()),
            Data::String("starts-one".into()),
            Data::String("many".into()),
        ])
    );

    // Irrefutable list destructuring succeeds on matching length and errors cleanly on mismatch
    let src_destr = r#"
[a, b] = [10, 20]
[head, ..tail] = [1, 2, 3]
(a, b, head, tail)
"#;
    assert_eq!(
        run(compile(Source::source(src_destr)).unwrap()).unwrap(),
        Data::tuple(vec![
            Data::Integer(10),
            Data::Integer(20),
            Data::Integer(1),
            Data::list(vec![Data::Integer(2), Data::Integer(3)]),
        ])
    );

    for bad in [
        "[a, b] = [1, 2, 3]",
        "[] = [1]",
        "[] = 42",
        "[..42]",
    ] {
        let closure = compile(Source::source(bad)).unwrap();
        assert!(run(closure).is_err(), "expected runtime Trace error for `{}`", bad);
    }

    // Spread not in final position is rejected at compile time
    assert!(compile(Source::source("[..a, b] = [1, 2]")).is_err());
}

#[test]
fn records_field_access_and_structural_match() {
    // Declared nominal records, precedence (`k = 1 + 2`), multiline without/with commas,
    // lambda fields, and labeled nominal records (`Spanned (Span-Item { ... })`)
    let src = r#"
record Point = { x :: Int, y :: Int }
record Point-Extra = { x :: Int, y :: Int, extra :: Bool }
record Only-X = { only_x :: Int }
record Ops[f, g] = { inc :: f, scale :: g }
record Span-Range = { offset :: Int, length :: Int }
record Span-Item[a] = { item :: a, span :: Span-Range }

point = Point { x = 1 + 2, y = 3 * 4 }
ops = Ops {
    inc = n -> n + 1
    scale = (k, n) -> k * n,
}

node = Spanned (Span-Item {
    item = Block [
        10
        20
    ]
    span = Span-Range {
        offset = 0
        length = 8,
    }
})

inspect = v -> match v do
    | Spanned (Span-Item { item = Block [a, ..rest], span = Span-Range { length = len } }) -> (a, rest, len)
    | Point { x = 0, y = y } -> (y, [], 0)
    | Point { x = x, y = y } -> (x + y, [], 1)
    | _ -> (-1, [], -1)
end

Point { x = px, y = py } = point
(
    px,
    py,
    point.x + point.y,
    ops.inc (ops.scale (2, point.x)),
    inspect node,
    inspect (Point { x = 0, y = 7 }),
    inspect (Point-Extra { x = 3, y = 4, extra = true }),
    inspect (Only-X { only_x = 1 }),
    inspect 99,
)
"#;
    let closure = compile(Source::source(src)).expect("records should compile");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::Integer(3),
            Data::Integer(12),
            Data::Integer(15),
            Data::Integer(7),
            Data::tuple(vec![
                Data::Integer(10),
                Data::list(vec![Data::Integer(20)]),
                Data::Integer(8),
            ]),
            Data::tuple(vec![Data::Integer(7), Data::list(vec![]), Data::Integer(0)]),
            Data::tuple(vec![Data::Integer(7), Data::list(vec![]), Data::Integer(1)]),
            Data::tuple(vec![Data::Integer(-1), Data::list(vec![]), Data::Integer(-1)]),
            Data::tuple(vec![Data::Integer(-1), Data::list(vec![]), Data::Integer(-1)]),
        ])
    );

    // Missing field & non-record field access produce clean runtime Trace errors
    for bad in ["record R = { a :: Int }\nr = R { a = 1 }\nr.missing", "42.x"] {
        let closure = compile(Source::source(bad)).unwrap();
        assert!(run(closure).is_err(), "expected runtime Trace error for `{}`", bad);
    }
}

#[test]
fn modules_isolation_mutual_recursion_and_functors() {
    // Scope isolation, re-binding inside mod, sibling capture, mutual recursion,
    // nested modules, parameterized modules (ML functors), and non-leaking match locals
    let src = r#"
x = 10

math = module do
    @pub { x, y, count, square, cube, even, odd, derived }
    x = 20
    y = x + 1
    count = 1
    count = count + 4
    square = n -> n * n
    cube = n -> n * square n
    even = n -> if n == 0 do true else odd (n - 1) end
    odd  = n -> if n == 0 do false else even (n - 1) end
    derived = match x do
        | secret -> secret * 2
    end
end

make_adder = base -> module do
    @pub { add, twice }
    add = n -> n + base
    twice = n -> add (add n)
end

outer = module do
    @pub { inner }
    inner = module do
        @pub { value }
        value = x + 5
    end
end

add3 = make_adder 3
add10 = make_adder 10

(
    x,
    math.x,
    math.y,
    math.count,
    math.cube 3,
    math.even 8,
    math.odd 9,
    math.derived,
    add3.twice 1,
    add10.add 5,
    outer.inner.value,
)
"#;
    let closure = compile(Source::source(src)).expect("modules should compile");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::Integer(10),
            Data::Integer(20),
            Data::Integer(21),
            Data::Integer(5),
            Data::Integer(27),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Integer(40),
            Data::Integer(7),
            Data::Integer(15),
            Data::Integer(15),
        ])
    );

    // Transient `match`-arm bindings inside `mod` must NOT leak into module exports
    let src_no_leak = r#"
m = module do
    val = match 5 do
        | secret -> secret + 1
    end
end
m.secret
"#;
    let err = run(compile(Source::source(src_no_leak)).unwrap())
        .expect_err("match arm local must not be exported from mod");
    assert!(err.to_string().contains("no field `secret`"));
}

#[test]
fn use_imports_named_aliased_wildcard_and_scoped() {
    let src = r#"
math = module do
    @pub { pi, square }
    pi = 3
    square = n -> n * n
end

outer = module do
    @pub { inner }
    inner = module do
        @pub { secret, bump }
        secret = 7
        bump = n -> n + secret
    end
end

reexport = module do
    @pub { quad }
    use math.{..}
    quad = n -> square (square n)
end

;; Wildcard import from re-exported module & nested submodule
use reexport.{quad}
use outer.inner.{..}

;; Aliased import and single-item import
use math.{square as sq}
use math.pi

;; Function-scoped `use` must NOT clobber outer `square`
square = n -> n + 100
use_inside_fn = -> do
    use math.{square}
    square 4
end

;; Explicit `use` also works on functor-returned runtime records
make_adder = base -> module do
    @pub { add, twice }
    add = n -> n + base
    twice = n -> add (add n)
end
add5 = make_adder 5
use add5.{add, twice as add_twice}

(
    quad 2,
    bump 3,
    sq 5,
    pi,
    use_inside_fn (),
    square 4,
    add 1,
    add_twice 1,
)
"#;
    let closure = compile(Source::source(src)).expect("use imports should compile");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::Integer(16),
            Data::Integer(10),
            Data::Integer(25),
            Data::Integer(3),
            Data::Integer(16),
            Data::Integer(104),
            Data::Integer(6),
            Data::Integer(11),
        ])
    );

    // Wildcard import of a module that exports an `effect`
    let src_eff = r#"
io = module do
    @pub { Write, say }
    effect Write
    say = msg -> Write msg
end
use io.{..}
Write "a"
say "b"
"#;
    let closure = compile(Source::source(src_eff)).expect("effect export/use should compile");
    let mut out = Vec::new();
    run_with_handler(closure, |mut eff| {
        kernel::handle_io(&mut eff, &mut out)
            .map(|r| r.map_err(|e| e.to_string()))
            .unwrap_or_else(|| Err(format!("Unhandled effect `{}`", eff.name())))
    })
    .unwrap();
    assert_eq!(String::from_utf8(out).unwrap(), "ab");

    // Wildcard import on a non-static runtime record returns a clear Syntax error
    let src_dyn_wildcard = r#"
record Pair = { a :: Int, b :: Int }
r = Pair { a = 1, b = 2 }
use r.{..}
a
"#;
    let err = compile(Source::source(src_dyn_wildcard))
        .expect_err("wildcard import of non-static record must fail at compile time");
    assert!(err.to_string().contains("statically known module"));
}

#[test]
fn multi_file_module_tree_loading_and_cycle_detection() {
    use std::time::{SystemTime, UNIX_EPOCH};

    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let root = std::env::temp_dir().join(format!("kikkoscript_mod_test_{}", nonce));
    let src_dir = root.join("src");
    let geom_dir = src_dir.join("geom");
    fs::create_dir_all(&geom_dir).unwrap();

    // `a.kk` depends at top-level on `b.kk` even though `a` < `b` alphabetically.
    fs::write(
        src_dir.join("a.kk"),
        "@pub { computed }\nuse b.{base}\ncomputed = base * 2\n",
    )
    .unwrap();
    fs::write(src_dir.join("b.kk"), "@pub { base }\nbase = 21\n").unwrap();
    fs::write(
        geom_dir.join("constants.kk"),
        "@pub { pi }\npi = 3\n",
    )
    .unwrap();
    fs::write(
        geom_dir.join("main.kk"),
        "@pub { area, from_a }\n@pub use constants\nuse constants.{pi}\nuse a.{computed}\narea = r -> pi * r * r\nfrom_a = computed\n",
    )
    .unwrap();
    fs::write(
        src_dir.join("main.kk"),
        r#"
use a.{computed}
use geom.{area, from_a}
use geom.constants.{..}

(computed, area 4, from_a, pi)
"#,
    )
    .unwrap();

    let module = Module::new_from_dir(&src_dir).expect("should load multi-file module tree");
    let closure = compile_module(&module).expect("multi-file module tree should compile");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::Integer(42),
            Data::Integer(48),
            Data::Integer(42),
            Data::Integer(3),
        ])
    );

    // Runtime Trace inside a child file preserves the child file's path
    let boom_root = root.join("boom_pkg");
    fs::create_dir_all(&boom_root).unwrap();
    fs::write(boom_root.join("boom.kk"), "@pub { fail }\nfail = () -> 1 / 0\n").unwrap();
    fs::write(boom_root.join("main.kk"), "use boom\nboom.fail ()\n").unwrap();
    let boom_mod = Module::new_from_dir(&boom_root).unwrap();
    let boom_err = run(compile_module(&boom_mod).unwrap()).expect_err("must raise Trace");
    assert!(
        boom_err.to_string().contains("boom.kk"),
        "expected Trace to reference boom.kk, got:\n{}",
        boom_err
    );

    // Circular top-level `use` imports are rejected cleanly at compile time
    let cyc_root = root.join("cyc_pkg");
    fs::create_dir_all(&cyc_root).unwrap();
    fs::write(cyc_root.join("x.kk"), "@pub { a }\nuse y.{b}\na = b + 1\n").unwrap();
    fs::write(cyc_root.join("y.kk"), "@pub { b }\nuse x.{a}\nb = a + 1\n").unwrap();
    fs::write(cyc_root.join("main.kk"), "use x\nx.a\n").unwrap();
    let cyc_mod = Module::new_from_dir(&cyc_root).unwrap();
    let cyc_err = compile_module(&cyc_mod).expect_err("circular imports must fail");
    assert!(
        cyc_err.to_string().contains("Circular"),
        "expected circular import error, got:\n{}",
        cyc_err
    );

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn hygienic_token_tree_macros_expand_and_preserve_hygiene() {
    // 1. Isaac's `std/mod.kk` `do_twice`, hygienic `swap` (including `swap tmp y`),
    //    nested macro `rot` calling `swap` (from upstream `macro_in_macro.kk`),
    //    defining macro `defconst`, short-circuit `or_else`, variadic recursive `sum_all`,
    //    token inspection (`tok.item`), and RHS invocations after `=` and `->`.
    let src = r#"
macro do_twice = [expr] -> Spanned (Rec {
    item = Block [expr, expr]
    span = expr.span,
})

macro swap = [a, b] -> Block [
    [Iden "tmp", Op "=", a],
    [a, Op "=", b],
    [b, Op "=", Iden "tmp"],
]

macro rot = [a, b, c] -> Block [
    [Iden "swap", a, b],
    [Iden "swap", b, c],
]

macro defconst = [name, val] -> Form [name, Op "=", val]

macro or_else = [a, b] -> Form [
    Iden "if", a, Block [[Lit true], [Iden "else"], [b]],
]

macro sum_all = do
    fold_add = xs -> match xs do
        | []        -> Lit 0
        | [x]       -> x
        | [x, ..ys] -> Form [x, Op "+", fold_add ys]
    end
    xs -> fold_add xs
end

macro iden_name = [tok] -> match tok.item do
    | Iden name -> Ok (Lit name)
    | _         -> Err "expected an identifier"
end

;; `do_twice` executes body twice
counter = 0
do_twice do counter = counter + 1 end

;; Hygiene test A: caller has `tmp`, macro introduces `tmp` -> caller's `tmp` untouched
tmp = 100
x = 1
y = 2
swap x y

;; Hygiene test B: caller literally passes `tmp` INTO `swap tmp y`
t_before = tmp
swap tmp y
;; Now `tmp == 1` (old y was 1 after first swap) and `y == 100` (old tmp)

;; Nested macro `rot` calling `swap` twice
a = 10
b = 20
c = 30
rot a b c

;; Defining macro binds caller-supplied name
defconst answer 42

;; Short-circuiting macro does NOT evaluate `1 / 0`
short_ok = or_else true (1 / 0)

;; Variadic recursive macro in `=`, `->`, `match`, and `(...)` positions
total = sum_all 1 2 3 4 5
empty_sum = (sum_all)
add_via_macro = n -> sum_all n 10 20
name_str = iden_name hello_world

(
    counter,
    t_before,
    tmp,
    x,
    y,
    a,
    b,
    c,
    answer,
    short_ok,
    total,
    empty_sum,
    add_via_macro 5,
    name_str,
)
"#;
    let closure = compile(Source::source(src)).expect("macros should compile");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::Integer(2),
            Data::Integer(100),
            Data::Integer(1),
            Data::Integer(2),
            Data::Integer(100),
            Data::Integer(20),
            Data::Integer(30),
            Data::Integer(10),
            Data::Integer(42),
            Data::Boolean(true),
            Data::Integer(15),
            Data::Integer(0),
            Data::Integer(35),
            Data::String("hello_world".into()),
        ])
    );

    // Custom compile-time `Err` from a macro reports a clean Syntax error
    let src_err = r#"
macro expect_iden = [tok] -> match tok.item do
    | Iden name -> Ok (Lit name)
    | _         -> Err "must pass an identifier"
end
expect_iden 123
"#;
    let err = compile(Source::source(src_err)).expect_err("macro Err must fail compile");
    assert!(
        err.to_string().contains("must pass an identifier"),
        "unexpected error: {}",
        err
    );

    // Infinite macro recursion hits depth guard cleanly (no stack overflow)
    let src_inf = r#"
macro loop_forever = [] -> Form [Iden "loop_forever"]
(loop_forever)
"#;
    let inf_err = compile(Source::source(src_inf)).expect_err("infinite macro must fail");
    assert!(inf_err.to_string().contains("maximum expansion depth"));

    // Macros are pure: raising a runtime effect during expansion fails cleanly
    let src_impure = r#"
macro impure = [] -> do
    effect Write
    Write "side effect"
    Lit 1
end
(impure)
"#;
    let impure_err = compile(Source::source(src_impure)).expect_err("impure macro must fail");
    assert!(impure_err.to_string().contains("Unhandled effect"));

    // Macros are lexically scoped to the block where they are declared
    let src_scoped = r#"
inside = do
    macro only_here = [] -> Lit 7
    (only_here)
end
(only_here)
"#;
    assert!(
        compile(Source::source(src_scoped)).is_err(),
        "block-scoped macro must not leak outside its block"
    );
}

#[test]
fn recursive_closures_drop_with_zero_leaks() {
    use std::sync::Weak;
    use kikkoscript::common::lambda::Lambda;

    fn collect_weak_lambdas(lambda: &Arc<Lambda>, out: &mut Vec<Weak<Lambda>>) {
        out.push(Arc::downgrade(lambda));
        for constant in &lambda.constants {
            if let Data::Lambda(inner) = constant {
                collect_weak_lambdas(inner, out);
            }
        }
    }

    let cases: &[(&str, Data)] = &[
        // 1. Tier 1 (`Opcode::LoadSelf`): direct self-recursion + equality check (no stack overflow)
        (
            r#"
fib = n -> if n <= 1 do n else fib (n - 1) + fib (n - 2) end
(fib 12, fib == fib)
"#,
            Data::tuple(vec![Data::Integer(144), Data::Boolean(true)]),
        ),
        // 2. Tier 2 (`RecGroup`): top-level mutual recursion + equality comparison
        (
            r#"
even = n -> if n == 0 do true else odd (n - 1) end
odd  = n -> if n == 0 do false else even (n - 1) end
(even 20, odd 21, even == even, even != odd)
"#,
            Data::tuple(vec![
                Data::Boolean(true),
                Data::Boolean(true),
                Data::Boolean(true),
                Data::Boolean(true),
            ]),
        ),
        // 3. Tier 2 returned out of a function (external owner keeps group alive, then drops cleanly)
        (
            r#"
make_even = -> do
    even = n -> if n == 0 do true else odd (n - 1) end
    odd  = n -> if n == 0 do false else even (n - 1) end
    even
end
e = make_even ()
e 34
"#,
            Data::Boolean(true),
        ),
        // 4. Tier 2 captured by an escaping child closure
        (
            r#"
make_checker = k -> do
    even = n -> if n == 0 do true else odd (n - 1) end
    odd  = n -> if n == 0 do false else even (n - 1) end
    -> even k
end
check = make_checker 18
check ()
"#,
            Data::Boolean(true),
        ),
        // 5. Direct self-recursion captured by a nested closure inside itself
        (
            r#"
countdown = n -> do
    step = -> countdown (n - 1)
    if n == 0 do 0 else step () end
end
countdown 25
"#,
            Data::Integer(0),
        ),
        // 6. Mutual recursion exported from a parameterized module functor
        (
            r#"
make_parity = -> module do
    @pub { even, odd }
    even = n -> if n == 0 do true else odd (n - 1) end
    odd  = n -> if n == 0 do false else even (n - 1) end
end
p = make_parity ()
(p.even 10, p.odd 11)
"#,
            Data::tuple(vec![Data::Boolean(true), Data::Boolean(true)]),
        ),
    ];

    for (src, expected) in cases {
        let closure = compile(Source::source(src)).expect("recursive case should compile");
        assert!(closure.lambda.verify());

        let mut weaks = Vec::new();
        collect_weak_lambdas(&closure.lambda, &mut weaks);
        assert!(weaks.len() >= 2, "expected at least one nested lambda");

        let result = run(closure).expect("recursive case should run");
        assert_eq!(&result, expected, "unexpected result for:\n{}", src);
        drop(result);

        for (i, w) in weaks.iter().enumerate() {
            assert_eq!(
                w.strong_count(),
                0,
                "MEMORY LEAK: lambda #{} still has strong_count={} after drop in:\n{}",
                i,
                w.strong_count(),
                src
            );
        }
    }

    // 7. Also verify returning a live recursive closure keeps it alive until dropped.
    let src_live = r#"
make_even = -> do
    even = n -> if n == 0 do true else odd (n - 1) end
    odd  = n -> if n == 0 do false else even (n - 1) end
    even
end
make_even ()
"#;
    let closure = compile(Source::source(src_live)).unwrap();
    let mut weaks = Vec::new();
    collect_weak_lambdas(&closure.lambda, &mut weaks);
    let returned_closure = run(closure).unwrap();
    // Root lambda has dropped, while returned `even` keeps the RecGroup alive.
    assert!(
        weaks.iter().any(|w| w.strong_count() > 0),
        "returned closure must keep its lambdas alive"
    );
    drop(returned_closure);
    for (i, w) in weaks.iter().enumerate() {
        assert_eq!(
            w.strong_count(),
            0,
            "MEMORY LEAK: returned lambda #{} leaked with strong_count={}",
            i,
            w.strong_count()
        );
    }
}

#[test]
fn compiler_fuzz_never_panics_and_verifies_recursively() {
    use proptest::prelude::*;

    let mut runner = proptest::test_runner::TestRunner::new(proptest::test_runner::Config {
        cases: 250,
        failure_persistence: None,
        ..proptest::test_runner::Config::default()
    });

    // 1. Arbitrary Unicode strings
    runner
        .run(&".*", |src| {
            if let Ok(closure) = compile(Source::source(&src)) {
                prop_assert!(
                    closure.lambda.verify(),
                    "compiled lambda failed recursive verify() for:\n{}",
                    src
                );
            }
            Ok(())
        })
        .unwrap();

    // 2. Grammar-dense token soup combining KikkoScript keywords, operators, and brackets
    let token_pool = prop::sample::select(vec![
        "x", "y", "f", "Some", "None", "0", "1", "\"s\"", ":k", "_", "()",
        "=", ":=", "->", "|", "::", ".", "..", ",", "+", "-", "*", "==",
        "mut", "if", "else", "match", "mod", "use", "effect", "handle", "restart",
        "raise", "warn", "macro", "type", "record", "grammar", "do", "end",
        "{", "}", "[", "]", "(", ")", "do x = 1 end", "(x)", "[x]", "\n", ";",
    ]);
    let program_strategy = prop::collection::vec(token_pool, 0..16)
        .prop_map(|parts| parts.join(" "));

    runner
        .run(&program_strategy, |src| {
            let source = Source::source(&src);
            if let Ok(closure) = compile(Arc::clone(&source)) {
                prop_assert!(
                    closure.lambda.verify(),
                    "compiled lambda failed recursive verify() for:\n{}",
                    src
                );
            }
            // Static HM + row + effect unifier must also never panic on any input.
            let _ = kikkoscript::typecheck(source);
            Ok(())
        })
        .unwrap();

    // 3. Former compiler panic inputs must return clean `Err(Syntax)`, never panic
    for bad in [
        "(-)",
        "x :: Int",
        "1 2 = 3",
        "type Foo",
        "x = effect",
        "raise",
        "warn",
        "restart",
        "restart 1",
        "restart 1 do end",
        "mut",
        "mut x",
        "mut 1 = 2",
        "x := 1",
    ] {
        assert!(compile(Source::source(bad)).is_err(), "`{}` should return Syntax error", bad);
    }
}

#[test]
fn cross_file_and_module_macro_exports() {
    // 1. Inline `mod { ... }` exporting both macros and runtime functions,
    //    imported selectively, with aliases, and via wildcard `use m.{..}`.
    let src_inline = r#"
helpers = module do
    @pub { when, unless, triple }
    macro when = [cond, body] -> Form [
        Iden "if", cond, Block [[body], [Iden "else"], [Lit ()]],
    ]
    macro unless = [cond, body] -> Form [
        Iden "if", cond, Block [[Lit ()], [Iden "else"], [body]],
    ]
    triple = n -> n * 3
end

use helpers.{when, unless as if-not, triple}

mut acc = 0
when true do acc := acc + triple 5 end
when false do acc := acc + 1000 end
if-not false do acc := acc + 2 end
if-not true do acc := acc + 1000 end

;; Module alias + wildcard import brings both macros and runtime functions
alias = helpers
from-wildcard = do
    use alias.{..}
    unless false do triple 4 end
end

(acc, from-wildcard)
"#;
    let closure = compile(Source::source(src_inline)).expect("inline module macros should compile");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![Data::Integer(17), Data::Integer(12)])
    );

    // 2. Multi-file `.kk` package:
    //    - `src/ctrl.kk` defines pure macros (macro-only module)
    //    - `src/logic.kk` imports macros from sibling `ctrl.kk` AND exports runtime + macro
    //    - `src/main.kk` imports from both `ctrl` (wildcard) and `logic` (mixed macro+value)
    let ctrl_mod = Module::from_parts(
        Source::new(
            r#"
@pub { when, or-else }
macro when = [cond, body] -> Form [
    Iden "if", cond, Block [[body], [Iden "else"], [Lit ()]],
]
macro or-else = [a, b] -> Form [
    Iden "if", a, Block [[Lit true], [Iden "else"], [b]],
]
"#,
            &PathBuf::from("src/ctrl.kk"),
        ),
        vec![],
    );
    let logic_mod = Module::from_parts(
        Source::new(
            r#"
@pub { add-ten, bump-if }
use ctrl.{when, or-else}

macro add-ten = [expr] -> Form [expr, Op "+", Lit 10]

bump-if = (flag, n) -> do
    mut out = n
    when (or-else flag false) do
        out := out + 1
    end
    out
end
"#,
            &PathBuf::from("src/logic.kk"),
        ),
        vec![],
    );
    let main_mod = Module::from_parts(
        Source::new(
            r#"
use ctrl.{..}
use logic.{add-ten, bump-if}

mut total = add-ten (bump-if (true, 5))
when (or-else false true) do
    total := total + bump-if (false, 20)
end
total
"#,
            &PathBuf::from("src/main.kk"),
        ),
        vec![logic_mod, ctrl_mod],
    );

    let pkg_closure = compile_module(&main_mod).expect("multi-file macro package should compile");
    assert!(pkg_closure.lambda.verify());
    assert_eq!(run(pkg_closure).unwrap(), Data::Integer(36));
}

#[test]
fn rounds_7_and_8_lexer_reader_hygiene_and_parser_control_heads() {
    // 1. Uniform `;;` comments strip to end of line; newline separates `-5` from `x = 1`.
    let mut host = Host::new();
    assert_eq!(host.eval_str("x = 1 ;; comment\n-5").unwrap(), Data::Integer(-5));

    // 2. Round 7 (#15): overflow floats (`1e500`) and empty radix (`0x`) error cleanly;
    //    nested string interpolation and mid-identifier `EQ(x)` work cleanly.
    assert!(compile(Source::source("1e500")).is_err());
    let radix_err = compile(Source::source("0x")).unwrap_err();
    assert!(
        radix_err.to_string().contains("Expected digits"),
        "expected missing radix digits error, got: {}",
        radix_err
    );
    assert_eq!(
        host.eval_str(r##" "a ${ "b ${ "c" }" }" "##).unwrap(),
        Data::string("a b c")
    );
    assert_eq!(
        host.eval_str(r##"xQ = x -> x + 1
"${xQ(41)}""##).unwrap(),
        Data::string("42")
    );
    // Freed identifiers: `q`, `qq`, `qx`, `qqx`, `rx`, `xq`, `my-q`, and uppercase
    // `Q` / `Qr` are all ordinary user identifiers / constructors in v2.
    assert_eq!(
        host.eval_str(r##"xq = x -> x + 1
my-q = x -> x + 2
"${xq(41)}:${my-q(40)}""##)
            .unwrap(),
        Data::string("42:42")
    );
    assert_eq!(
        host.eval_str(
            r#"
type Q = | Q Int
type Qr = | Qr String
q :: Int = 7
rx = /:a \d+/
(Q 41, Qr "ok", q, 'raw', rx |> (r -> match regex-match r "99" do | Some m -> m.text | None -> "" end))
"#
        )
        .unwrap(),
        Data::tuple(vec![
            Data::label("Q", Data::Integer(41)),
            Data::label("Qr", Data::string("ok")),
            Data::Integer(7),
            Data::string("raw"),
            Data::string("99"),
        ])
    );

    // 3. Round 8 (#16): macro hygiene on typed bindings (`tmp :: Int = ...`) and
    //    `restart` / `handle` arm heads (`| :retry x -> ...`).
    let macro_hyg = r#"
macro with-tmp = [expr] -> quote do
    tmp :: Int = $expr
    tmp + 1
end
macro with-retry = [body] -> quote do
    restart $body with do
        | :retry v -> if is-int v do v else 0 end
    end
end
tmp = 100
a = with-tmp 41
b = handle do
    with-retry do
        raise :fail 7
    end
end with k do
    | raise :fail n -> k.restart :retry (if is-int n do n * 6 else 0 end)
end
(tmp, a, b)
"#;
    assert_eq!(
        host.eval_str(macro_hyg).unwrap(),
        Data::tuple(vec![Data::Integer(100), Data::Integer(42), Data::Integer(42)])
    );

    // 4. Round 8 (#17): nominal record literals in `match` and `if` heads + union `|` in match arm.
    let ctrl_heads = r#"
record Box-X = { x :: Int }
r1 = match Box-X { x = 41 } do
    | Box-X { x } -> x + 1
end
a = Box-X { x = 1 }
r2 = if a == Box-X { x = 1 } do 10 else 20 end
f = (v :: Int | String) -> match v do
    | x :: Int | String -> if is-int x do x else str-len x end
end
(r1, r2, f 7, f "hi")
"#;
    assert_eq!(
        host.eval_str(ctrl_heads).unwrap(),
        Data::tuple(vec![
            Data::Integer(42),
            Data::Integer(10),
            Data::Integer(7),
            Data::Integer(2),
        ])
    );

    // 5. Round 8 (#18): decimal `1.0` inside `handle` pattern resolves to Float cleanly.
    let dec_handle = r#"
effect Ask
handle (Ask 1e0) with k do
    | Ask 1.0 -> k.resume 42
    | Ask _   -> k.resume 0
end
"#;
    assert_eq!(host.eval_str(dec_handle).unwrap(), Data::Integer(42));
}

#[test]
fn quote_automatic_module_qualification_and_hygiene() {
    use kikkoscript::{compile_module_with_prelude_checked, compile_with_prelude_checked, run};

    // 1. Inline module, nested module, aliased module, caller shadowing immunity,
    //    same-module self-invocation, and module-scoped `effect` auto-qualification.
    let src = r#"
math-mac = module do
    @pub { scale, offset, Ask-Bias, affine, ask-biased, inside }
    scale = n -> n * 2
    offset = 1
    effect Ask-Bias

    macro affine = [e] -> quote do
        tmp = scale ($e)
        tmp + offset
    end

    macro ask-biased = [e] -> quote do
        scale ($e) + Ask-Bias ()
    end

    ;; Same-module invocation stays unqualified (`scale` / `offset` directly in scope)
    inside = affine 5
end

outer = module do
    @pub { inner }
    inner = module do
        @pub { triple, trip-plus }
        triple = x -> x * 3
        macro trip-plus = [x] -> quote do triple ($x) + 1 end
    end
end

use math-mac.{affine, ask-biased}
use outer.inner.{trip-plus}

alias = math-mac
use alias.{affine as aliased-affine}

;; Caller defines conflicting `scale`, `offset`, and `tmp` — macro MUST still call
;; `math-mac.scale` and `math-mac.offset`, while caller's `$e` evaluates caller's `scale`
scale = 20
offset = 999
tmp = 777

r1 = affine 20
r2 = affine scale
r3 = aliased-affine 10
r4 = trip-plus 13
r5 = handle (ask-biased 15) with k do
    | math-mac.Ask-Bias () -> k.resume 12
end

(math-mac.inside, r1, r2, r3, r4, r5, tmp, offset)
"#;
    let (closure, ty) = compile_with_prelude_checked(Source::source(src))
        .expect("module-qualified quote macros must type-check cleanly");
    assert_eq!(ty.to_string(), "(Int, Int, Int, Int, Int, Int, Int, Int)");
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::Integer(11),  // math-mac.inside: 5 * 2 + 1
            Data::Integer(41),  // affine 20: 20 * 2 + 1
            Data::Integer(41),  // affine scale (caller scale=20): 20 * 2 + 1
            Data::Integer(21),  // aliased-affine 10: 10 * 2 + 1
            Data::Integer(40),  // trip-plus 13: 13 * 3 + 1
            Data::Integer(42),  // ask-biased 15 + Ask-Bias (12): 30 + 12
            Data::Integer(777), // caller tmp untouched
            Data::Integer(999), // caller offset untouched
        ])
    );

    // 2. Multi-file module tree: `src/utils.kk` defines helper + macro; `src/main.kk`
    //    imports ONLY the macro and never imports the helper.
    let utils_mod = Module::from_parts(
        Source::new(
            r#"
@pub { double-it, wrap-double }
double-it = x -> x * 2
macro wrap-double = [v] -> quote do double-it ($v) + 2 end
"#,
            &PathBuf::from("src/utils.kk"),
        ),
        vec![],
    );
    let main_mod = Module::from_parts(
        Source::new(
            r#"
use utils.{wrap-double}
double-it = 20
wrap-double double-it
"#,
            &PathBuf::from("src/main.kk"),
        ),
        vec![utils_mod],
    );
    let (pkg_cl, pkg_ty) = compile_module_with_prelude_checked(&main_mod)
        .expect("cross-file auto-qualified macro must compile and type-check");
    assert_eq!(pkg_ty.to_string(), "Int");
    assert_eq!(run(pkg_cl).unwrap(), Data::Integer(42));
}


