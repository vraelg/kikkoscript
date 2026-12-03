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
            s if s == "success" => Outcome::Success,
            s if s == "syntax" => Outcome::Syntax,
            t if t == "trace" => Outcome::Trace,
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
            l if l == "lex" => Action::Lex,
            p if p == "parse" => Action::Parse,
            r if r == "read" => Action::Read,
            d if d == "desugar" => Action::Desugar,
            d if d == "hoist" => Action::Hoist,
            g if g == "gen" => Action::Gen,
            r if r == "run" => Action::Run,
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
            if line.len() <= 1 || &line[0..1] != "#" {
                break;
            };

            let spliced = line[1..].trim().split(":").collect::<Vec<&str>>();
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

        return TestStrat::heading(heading);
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
        Action::Lex => return outcome(compiler::lex(source)),
        Action::Parse => return outcome(compiler::parse(source)),
        Action::Read => return outcome(compiler::read(source)),
        Action::Desugar => return outcome(compiler::desugar(source)),
        Action::Hoist => return outcome(compiler::hoist(source)),
        Action::Gen => return outcome(compiler::gen(source)),
        Action::Run => compiler::gen(source),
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

    let mut counter = 0;
    println!("\nRunning {} snippet test(s)...", to_run.len());

    // TODO: subdirectories of tests
    for path in to_run {
        println!("test {}: {}...", counter, path.display());

        let source = Source::path(&path).expect("Could not get snippet source");
        let test_strat = TestStrat::snippet(&source);

        test_snippet(source, &test_strat);
        counter += 1;
    }

    println!("All tests passed!\n");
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
        ("3.0 % 2.0", Data::Float(1.0)),
        ("(-3) % 5", Data::Integer(2)),
        ("x = -4\n(-x)", Data::Integer(4)),
        ("-2 ** 2", Data::Integer(-4)),
        ("2 * -3", Data::Integer(-6)),
        ("10\n- 4", Data::Integer(6)),
        ("2 ** 3 ** 2", Data::Integer(512)),
        ("\"Hello, \" + \"KikkoScript!\"", Data::String("Hello, KikkoScript!".into())),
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
    for src in ["1 / 0", "1.0 / 0.0", "5 % 0", "1 + 2.0", "2 ** -1"] {
        let closure = compile(Source::source(src)).expect("should compile");
        assert!(
            run(closure).is_err(),
            "expected runtime Trace error for `{}`",
            src
        );
    }
}

#[test]
fn algebraic_effects_write_show_and_choice() {
    let src = r#"
effect Write
effect Show
effect Choice

println = item -> {
    string = Show item + "\n"
    Write string
}

fib = n -> {
    branch = Choice (n <= 1, () -> n, () -> fib (n - 1) + fib (n - 2))
    branch ()
}

result = fib 10
println result
result
"#;
    let closure = compile(Source::source(src)).expect("should compile");
    let mut output = Vec::new();
    let value = run_with_handler(closure, |mut eff| {
        kernel::handle_io(&mut eff, &mut output)
            .unwrap_or_else(|| Err(format!("Unhandled effect `{}`", eff.name())))
    })
    .expect("should execute effects");

    assert_eq!(value, Data::Integer(55));
    assert_eq!(String::from_utf8(output).unwrap(), "55\n");
}

#[test]
fn custom_host_effect_derive_and_unhandled_effect_error() {
    use kikkoscript::common as kikkoscript_common;

    #[derive(Effect, Debug, PartialEq)]
    struct AddSecret(i64);

    let src = r#"
effect AddSecret
AddSecret 40
"#;
    let closure = compile(Source::source(src)).expect("should compile");

    // Running purely without a handler produces an unhandled-effect Trace.
    let err = run(closure.clone()).expect_err("unhandled effect must error");
    assert!(err.to_string().contains("Unhandled effect `AddSecret`"));

    // Running with a typed Rust host handler resolves cleanly.
    let value = run_with_handler(closure, |mut eff| {
        if let Some(AddSecret(n)) = eff.matches::<AddSecret>() {
            Ok(Data::Integer(n + 2))
        } else {
            Err(format!("Unhandled effect `{}`", eff.name()))
        }
    })
    .expect("custom effect should resolve");

    assert_eq!(value, Data::Integer(42));
}

#[test]
fn conditionals_recursion_mutual_recursion_and_tco() {
    // Native if / else if / else and omitted else
    let src_if = r#"
classify = n -> if n < 0 {
    "neg"
} else if n == 0 {
    "zero"
} else {
    "pos"
}

(classify (-5), classify 0, classify 7, if False { 1 })
"#;
    let val = run(compile(Source::source(src_if)).unwrap()).unwrap();
    assert_eq!(
        val,
        Data::Tuple(vec![
            Data::String("neg".into()),
            Data::String("zero".into()),
            Data::String("pos".into()),
            Data::Unit,
        ])
    );

    // Recursive Fibonacci
    let src_fib = r#"
fib = n -> if n <= 1 { n } else { fib (n - 1) + fib (n - 2) }
fib 15
"#;
    let closure = compile(Source::source(src_fib)).unwrap();
    assert!(closure.lambda.verify());
    assert_eq!(run(closure).unwrap(), Data::Integer(610));

    // Mutual recursion (even / odd) via hoisting
    let src_mutual = r#"
even = n -> if n == 0 { True } else { odd (n - 1) }
odd  = n -> if n == 0 { False } else { even (n - 1) }
(even 34, even 35, odd 35)
"#;
    assert_eq!(
        run(compile(Source::source(src_mutual)).unwrap()).unwrap(),
        Data::Tuple(vec![
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
        ])
    );

    // Deep tail recursion (10,000 steps) proves TCO inside `else` branch
    let src_tco = r#"
countdown = n -> if n == 0 { 0 } else { countdown (n - 1) }
countdown 10000
"#;
    assert_eq!(
        run(compile(Source::source(src_tco)).unwrap()).unwrap(),
        Data::Integer(0)
    );

    // Non-boolean condition returns a clean runtime Type Trace
    let bad = compile(Source::source("if 123 { 1 } else { 2 }")).unwrap();
    let err = run(bad).expect_err("non-boolean condition must return Trace");
    assert!(err.to_string().contains("Boolean"));
}

#[test]
fn labels_wildcards_and_fallible_match_pattern_matching() {
    // First-class label constructors, bare None, and ML-style `|` match arms
    let src_opt = r#"
apply = f -> f 41
unwrap_or = (opt, default) -> match opt {
    | Some n -> n + 1
    | None   -> default
}

(unwrap_or (apply Some, 0), unwrap_or (None, 99))
"#;
    let closure = compile(Source::source(src_opt)).unwrap();
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::Tuple(vec![Data::Integer(42), Data::Integer(99)])
    );

    // Deep nested backtracking: verifies exact stack cleanup across failed tuple/label arms
    let src_nested = r#"
classify = v -> match v {
    Some (1, (2, x)) -> x + 100
    Some (1, (3, x)) -> x + 200
    Some (a, (_, b)) -> a + b
    Ok (Err msg)     -> msg
    (-1)             -> -10
    _                -> 0
}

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
        Data::Tuple(vec![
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
make_getter = v -> match v {
    | Some x -> () -> x * 2
    | None   -> () -> x
}

g1 = make_getter (Some 7)
g2 = make_getter None
(g1 (), g2 (), x)
"#;
    assert_eq!(
        run(compile(Source::source(src_scope)).unwrap()).unwrap(),
        Data::Tuple(vec![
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
    let src_bar_neg = "match (-1) {\n | -1 -> 100\n | _ -> 0\n}";
    assert_eq!(
        run(compile(Source::source(src_bar_neg)).unwrap()).unwrap(),
        Data::Integer(100)
    );

    // Non-exhaustive match raises a clean runtime Trace error
    let src_fail = "match Some 1 { | None -> 0 }";
    let err = run(compile(Source::source(src_fail)).unwrap())
        .expect_err("non-exhaustive match must return Trace");
    assert!(err.to_string().contains("Non-exhaustive match"));
}

#[test]
fn lists_spread_and_recursive_pattern_matching() {
    // Construction, multiline trailing comma, `+` concatenation, and symmetric `..spread`
    let src_ops = r#"
xs = [
    1,
    2,
    3,
]
ys = [4, 5]
([0, ..xs, ..ys, 6], [] + [7], [..xs])
"#;
    let closure = compile(Source::source(src_ops)).expect("list literals should compile");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::Tuple(vec![
            Data::list((0..=6).map(Data::Integer).collect()),
            Data::list(vec![Data::Integer(7)]),
            Data::list(vec![Data::Integer(1), Data::Integer(2), Data::Integer(3)]),
        ])
    );

    // Recursive `sum`, `map`, and `filter` using `[head, ..tail]` patterns & spread construction
    let src_rec = r#"
sum = xs -> match xs {
    | []        -> 0
    | [x, ..ys] -> x + sum ys
}

map = (f, xs) -> match xs {
    | []        -> []
    | [x, ..ys] -> [f x, ..(map (f, ys))]
}

describe = xs -> match xs {
    | []            -> "empty"
    | [x]           -> "one"
    | [1, 2]        -> "one-two"
    | [1, ..rest]   -> "starts-one"
    | [_, _, .._]   -> "many"
}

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
        Data::Tuple(vec![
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
        Data::Tuple(vec![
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
    // Structural records, precedence (`k: 1 + 2`), multiline without/with commas,
    // lambda fields, and `std/mod.kk`-style labeled records (`Spanned { item: ..., span: ... }`)
    let src = r#"
point = { x: 1 + 2, y: 3 * 4 }
ops = {
    inc: n -> n + 1
    scale: (k, n) -> k * n,
}

node = Spanned {
    item: Block [
        10,
        20,
    ]
    span: {
        offset: 0
        length: 8,
    }
}

inspect = v -> match v {
    | Spanned { item: Block [a, ..rest], span: { length: len } } -> (a, rest, len)
    | { x: 0, y: y } -> (y, [], 0)
    | { x: x, y: y } -> (x + y, [], 1)
    | _ -> (-1, [], -1)
}

{ x: px, y: py } = point
(
    px,
    py,
    point.x + point.y,
    ops.inc (ops.scale (2, point.x)),
    inspect node,
    inspect { x: 0, y: 7 },
    inspect { x: 3, y: 4, extra: True },
    inspect { only_x: 1 },
    inspect 99,
)
"#;
    let closure = compile(Source::source(src)).expect("records should compile");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::Tuple(vec![
            Data::Integer(3),
            Data::Integer(12),
            Data::Integer(15),
            Data::Integer(7),
            Data::Tuple(vec![
                Data::Integer(10),
                Data::list(vec![Data::Integer(20)]),
                Data::Integer(8),
            ]),
            Data::Tuple(vec![Data::Integer(7), Data::list(vec![]), Data::Integer(0)]),
            Data::Tuple(vec![Data::Integer(7), Data::list(vec![]), Data::Integer(1)]),
            Data::Tuple(vec![Data::Integer(-1), Data::list(vec![]), Data::Integer(-1)]),
            Data::Tuple(vec![Data::Integer(-1), Data::list(vec![]), Data::Integer(-1)]),
        ])
    );

    // Missing field & non-record field access produce clean runtime Trace errors
    for bad in ["r = { a: 1 }\nr.missing", "42.x"] {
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

math = mod {
    x = 20
    y = x + 1
    count = 1
    count = count + 4
    square = n -> n * n
    cube = n -> n * square n
    even = n -> if n == 0 { True } else { odd (n - 1) }
    odd  = n -> if n == 0 { False } else { even (n - 1) }
    derived = match x {
        | secret -> secret * 2
    }
}

make_adder = base -> mod {
    add = n -> n + base
    twice = n -> add (add n)
}

outer = mod {
    inner = mod {
        value = x + 5
    }
}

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
        Data::Tuple(vec![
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
m = mod {
    val = match 5 {
        | secret -> secret + 1
    }
}
m.secret
"#;
    let err = run(compile(Source::source(src_no_leak)).unwrap())
        .expect_err("match arm local must not be exported from mod");
    assert!(err.to_string().contains("no field `secret`"));
}

#[test]
fn use_imports_named_aliased_wildcard_and_scoped() {
    let src = r#"
math = mod {
    pi = 3
    square = n -> n * n
}

outer = mod {
    inner = mod {
        secret = 7
        bump = n -> n + secret
    }
}

reexport = mod {
    use math.{..}
    quad = n -> square (square n)
}

# Wildcard import from re-exported module & nested submodule
use reexport.{quad}
use outer.inner.{..}

# Aliased import and single-item import
use math.{square: sq}
use math.pi

# Function-scoped `use` must NOT clobber outer `square`
square = n -> n + 100
use_inside_fn = () -> {
    use math.{square}
    square 4
}

# Explicit `use` also works on functor-returned runtime records
make_adder = base -> mod {
    add = n -> n + base
    twice = n -> add (add n)
}
add5 = make_adder 5
use add5.{add, twice: add_twice}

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
        Data::Tuple(vec![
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
io = mod {
    effect Write
    say = msg -> Write msg
}
use io.{..}
Write "a"
say "b"
"#;
    let closure = compile(Source::source(src_eff)).expect("effect export/use should compile");
    let mut out = Vec::new();
    run_with_handler(closure, |mut eff| {
        kernel::handle_io(&mut eff, &mut out)
            .unwrap_or_else(|| Err(format!("Unhandled effect `{}`", eff.name())))
    })
    .unwrap();
    assert_eq!(String::from_utf8(out).unwrap(), "ab");

    // Wildcard import on a non-static runtime record returns a clear Syntax error
    let src_dyn_wildcard = r#"
r = { a: 1, b: 2 }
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
        "use b.{base}\ncomputed = base * 2\n",
    )
    .unwrap();
    fs::write(src_dir.join("b.kk"), "base = 21\n").unwrap();
    fs::write(
        geom_dir.join("constants.kk"),
        "pi = 3\n",
    )
    .unwrap();
    fs::write(
        geom_dir.join("main.kk"),
        "use constants.{pi}\nuse a.{computed}\narea = r -> pi * r * r\nfrom_a = computed\n",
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
        Data::Tuple(vec![
            Data::Integer(42),
            Data::Integer(48),
            Data::Integer(42),
            Data::Integer(3),
        ])
    );

    // Runtime Trace inside a child file preserves the child file's path
    let boom_root = root.join("boom_pkg");
    fs::create_dir_all(&boom_root).unwrap();
    fs::write(boom_root.join("boom.kk"), "fail = () -> 1 / 0\n").unwrap();
    fs::write(boom_root.join("main.kk"), "boom.fail ()\n").unwrap();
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
    fs::write(cyc_root.join("x.kk"), "use y.{b}\na = b + 1\n").unwrap();
    fs::write(cyc_root.join("y.kk"), "use x.{a}\nb = a + 1\n").unwrap();
    fs::write(cyc_root.join("main.kk"), "x.a\n").unwrap();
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
    // 1. Isaac's `std/mod.kk` `do_twice`, hygienic `swap` (including `swap tmp y`!),
    //    nested macro `rot` calling `swap` (from upstream `macro_in_macro.kk`),
    //    defining macro `defconst`, short-circuit `or_else`, variadic recursive `sum_all`,
    //    token inspection (`tok.item`), and RHS invocations after `=` and `->`.
    let src = r#"
macro do_twice = [expr] -> Spanned {
    item: Block [expr, expr]
    span: expr.span,
}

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
    Iden "if", a, Block [[Lit True]], Iden "else", Block [[b]],
]

macro sum_all = {
    fold_add = xs -> match xs {
        | []        -> Lit 0
        | [x]       -> x
        | [x, ..ys] -> Form [x, Op "+", fold_add ys]
    }
    xs -> fold_add xs
}

macro iden_name = [tok] -> match tok.item {
    | Iden name -> Ok (Lit name)
    | _         -> Err "expected an identifier"
}

# `do_twice` executes body twice
counter = 0
do_twice { counter = counter + 1 }

# Hygiene test A: caller has `tmp`, macro introduces `tmp` -> caller's `tmp` untouched
tmp = 100
x = 1
y = 2
swap x y

# Hygiene test B: caller literally passes `tmp` INTO `swap tmp y`!
t_before = tmp
swap tmp y
# Now `tmp == 1` (old y was 1 after first swap) and `y == 100` (old tmp)

# Nested macro `rot` calling `swap` twice
a = 10
b = 20
c = 30
rot a b c

# Defining macro binds caller-supplied name
defconst answer 42

# Short-circuiting macro does NOT evaluate `1 / 0`
short_ok = or_else True (1 / 0)

# Variadic recursive macro in `=`, `->`, `match`, and `(...)` positions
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
        Data::Tuple(vec![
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
macro expect_iden = [tok] -> match tok.item {
    | Iden name -> Ok (Lit name)
    | _         -> Err "must pass an identifier"
}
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
macro impure = [] -> {
    effect Write
    Write "side effect!"
    Lit 1
}
(impure)
"#;
    let impure_err = compile(Source::source(src_impure)).expect_err("impure macro must fail");
    assert!(impure_err.to_string().contains("Unhandled effect"));

    // Macros are lexically scoped to the block where they are declared
    let src_scoped = r#"
inside = {
    macro only_here = [] -> Lit 7
    (only_here)
}
(only_here)
"#;
    assert!(
        compile(Source::source(src_scoped)).is_err(),
        "block-scoped macro must not leak outside its block"
    );
}

#[test]
fn in_language_algebraic_effect_handlers_continuations_and_generators() {
    // 1. Fallible payload patterns, resuming, aborting, stateful logging,
    //    deep post-processing, scoped nominal `EffectId` isolation, and
    //    first-class generator coroutines (`Yield` -> `Next (val, () -> resume ())`).
    let src = r#"
effect Ask
effect Fail
effect Write
effect Bump
effect Yield

# Resuming + fallible payload patterns
res_ask = handle (Ask 0 + Ask 5) {
    | Ask 0 -> resume 100
    | Ask n -> resume (n * 2)
}

# Aborting handler (try/catch style)
res_abort = handle (Fail "boom" + 999) {
    | Fail msg -> "caught: " + msg
}

# Mocking `Write` purely in-language with stateful log accumulation
mut log = []
res_log = handle {
    Write "hello "
    Write "world"
    42
} {
    | Write msg -> {
        log := [..log, msg]
        resume ()
    }
}

# Deep post-processing handler: each `Bump ()` resumes with 10 and adds 1 on return
res_post = handle (Bump () + Bump ()) {
    | Bump () -> resume 10 + 1
}

# Scoped nominal `EffectId` isolation across modules AND functor instances
m1 = mod {
    effect Read
    get = () -> Read ()
}
m2 = mod {
    effect Read
    get = () -> Read ()
}
res_scoped = handle {
    handle (m1.get () + m2.get ()) {
        | m1.Read () -> resume 10
    }
} {
    | m2.Read () -> resume 32
}

make_cell = () -> mod {
    effect Get
    get = () -> Get ()
}
c1 = make_cell ()
c2 = make_cell ()
res_gen_id = handle {
    handle (c1.get () * c2.get ()) {
        | c1.Get () -> resume 6
    }
} {
    | c2.Get () -> resume 7
}

# First-class generator coroutine by capturing `resume` in a closure!
gen = () -> {
    Yield 10
    Yield 20
    Yield 30
}
collect = step -> match step {
    | Done ()          -> []
    | Next (val, next) -> [val, ..(collect (next ()))]
}
first_step = handle {
    gen ()
    Done ()
} {
    | Yield x -> Next (x, () -> resume ())
}
yielded = collect first_step

(res_ask, res_abort, res_log, log, res_post, res_scoped, res_gen_id, yielded)
"#;
    let closure = compile(Source::source(src)).expect("handle expressions should compile");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::Tuple(vec![
            Data::Integer(110),
            Data::String("caught: boom".into()),
            Data::Integer(42),
            Data::list(vec![
                Data::String("hello ".into()),
                Data::String("world".into()),
            ]),
            Data::Integer(22),
            Data::Integer(42),
            Data::Integer(42),
            Data::list(vec![
                Data::Integer(10),
                Data::Integer(20),
                Data::Integer(30),
            ]),
        ])
    );

    // 2. Nested forwarding through inner `handle` -> outer `handle` -> Rust host `Write`!
    let src_nested_host = r#"
effect Write
effect Log
effect Ask

mut logs = []
val = handle {
    handle {
        Write "host:"
        Log "inner"
        a = Ask ()
        Write "done"
        a + 1
    } {
        | Ask () -> resume 41
    }
} {
    | Log msg -> {
        logs := [..logs, msg]
        resume ()
    }
}
(val, logs)
"#;
    let closure = compile(Source::source(src_nested_host)).unwrap();
    let mut host_out = Vec::new();
    let got = run_with_handler(closure, |mut eff| {
        kernel::handle_io(&mut eff, &mut host_out)
            .unwrap_or_else(|| Err(format!("Unhandled effect `{}`", eff.name())))
    })
    .unwrap();
    assert_eq!(
        got,
        Data::Tuple(vec![
            Data::Integer(42),
            Data::list(vec![Data::String("inner".into())]),
        ])
    );
    assert_eq!(String::from_utf8(host_out).unwrap(), "host:done");

    // 3. 10,000 tail-resumptive effects run in O(1) stack space via TCO
    let src_tco_eff = r#"
effect Tick
count = n -> if n == 0 { 0 } else {
    Tick ()
    count (n - 1)
}
mut ticks = 0
handle count 10000 {
    | Tick () -> {
        ticks := ticks + 1
        resume ()
    }
}
ticks
"#;
    let closure = compile(Source::source(src_tco_eff)).unwrap();
    assert!(closure.lambda.verify());
    assert_eq!(run(closure).unwrap(), Data::Integer(10000));

    // 4. Invoking a one-shot continuation twice raises a clean runtime Trace
    let src_double_resume = r#"
effect Ping
handle (Ping ()) {
    | Ping () -> {
        r = resume
        r ()
        r ()
    }
}
"#;
    let err = run(compile(Source::source(src_double_resume)).unwrap())
        .expect_err("double-resume must raise Trace");
    assert!(err.to_string().contains("already been invoked"));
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
        // 1. Tier 1 (`Opcode::LoadSelf`): direct self-recursion + equality check (no stack overflow!)
        (
            r#"
fib = n -> if n <= 1 { n } else { fib (n - 1) + fib (n - 2) }
(fib 12, fib == fib)
"#,
            Data::Tuple(vec![Data::Integer(144), Data::Boolean(true)]),
        ),
        // 2. Tier 2 (`RecGroup`): top-level mutual recursion + equality comparison
        (
            r#"
even = n -> if n == 0 { True } else { odd (n - 1) }
odd  = n -> if n == 0 { False } else { even (n - 1) }
(even 20, odd 21, even == even, even != odd)
"#,
            Data::Tuple(vec![
                Data::Boolean(true),
                Data::Boolean(true),
                Data::Boolean(true),
                Data::Boolean(true),
            ]),
        ),
        // 3. Tier 2 returned out of a function (external owner keeps group alive, then drops cleanly)
        (
            r#"
make_even = () -> {
    even = n -> if n == 0 { True } else { odd (n - 1) }
    odd  = n -> if n == 0 { False } else { even (n - 1) }
    even
}
e = make_even ()
e 34
"#,
            Data::Boolean(true),
        ),
        // 4. Tier 2 captured by an escaping child closure
        (
            r#"
make_checker = k -> {
    even = n -> if n == 0 { True } else { odd (n - 1) }
    odd  = n -> if n == 0 { False } else { even (n - 1) }
    () -> even k
}
check = make_checker 18
check ()
"#,
            Data::Boolean(true),
        ),
        // 5. Direct self-recursion captured by a nested closure inside itself
        (
            r#"
countdown = n -> {
    step = () -> countdown (n - 1)
    if n == 0 { 0 } else { step () }
}
countdown 25
"#,
            Data::Integer(0),
        ),
        // 6. Mutual recursion exported from a parameterized module functor
        (
            r#"
make_parity = () -> mod {
    even = n -> if n == 0 { True } else { odd (n - 1) }
    odd  = n -> if n == 0 { False } else { even (n - 1) }
}
p = make_parity ()
(p.even 10, p.odd 11)
"#,
            Data::Tuple(vec![Data::Boolean(true), Data::Boolean(true)]),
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

    // 7. Also verify returning a live recursive closure keeps it alive until dropped!
    let src_live = r#"
make_even = () -> {
    even = n -> if n == 0 { True } else { odd (n - 1) }
    odd  = n -> if n == 0 { False } else { even (n - 1) }
    even
}
make_even ()
"#;
    let closure = compile(Source::source(src_live)).unwrap();
    let mut weaks = Vec::new();
    collect_weak_lambdas(&closure.lambda, &mut weaks);
    let returned_closure = run(closure).unwrap();
    // Root lambda has dropped, while returned `even` keeps the RecGroup alive!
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
fn send_fibers_cross_thread_and_std_errors() {
    fn assert_send<T: Send>() {}
    fn assert_send_sync_error<T: std::error::Error + Send + Sync + 'static>() {}

    assert_send::<Fiber>();
    assert_send::<Closure>();
    assert_send::<Data>();
    assert_send::<RaisedEffect>();
    assert_send::<Module>();
    assert_send_sync_error::<Syntax>();
    assert_send_sync_error::<Trace>();

    // Suspend a Fiber mid-execution on the main thread, move it across an OS
    // thread boundary via `std::thread::spawn`, and resume it on the worker thread!
    let src = r#"
effect Ask
a = Ask ()
b = Ask ()
a * 10 + b
"#;
    let closure = compile(Source::source(src)).unwrap();
    let mut fiber = Fiber::init(closure);

    // Step 1 on main thread -> suspends at first `Ask ()`
    match fiber.resume(None).unwrap() {
        Step::Effect(eff) => assert_eq!(eff.name(), "Ask"),
        Step::Done(v) => panic!("expected first Ask effect, got {:?}", v),
    }

    // Move live suspended `Fiber` to OS thread #2, answer first Ask with 4,
    // suspend at second Ask, and move it back to main thread!
    let mut fiber = std::thread::spawn(move || {
        match fiber.resume(Some(Data::Integer(4))).unwrap() {
            Step::Effect(eff) => assert_eq!(eff.name(), "Ask"),
            Step::Done(v) => panic!("expected second Ask effect, got {:?}", v),
        }
        fiber
    })
    .join()
    .unwrap();

    // Finish on main thread with second Ask = 2 -> 4 * 10 + 2 = 42
    match fiber.resume(Some(Data::Integer(2))).unwrap() {
        Step::Done(val) => assert_eq!(val, Data::Integer(42)),
        Step::Effect(eff) => panic!("unexpected effect {:?}", eff),
    }

    // Verify `?` ergonomics into `Box<dyn std::error::Error + Send + Sync>`
    fn host_wrapper(src: &str) -> Result<Data, Box<dyn std::error::Error + Send + Sync>> {
        let closure = compile(Source::source(src))?;
        let val = run(closure)?;
        Ok(val)
    }
    assert!(host_wrapper("1 +").is_err());
    assert!(host_wrapper("1 / 0").is_err());
    assert_eq!(host_wrapper("20 + 22").unwrap(), Data::Integer(42));
}

#[test]
fn fiber_guardrails_max_frames_and_step_budget() {
    // Non-tail infinite recursion hits `max_frames` cleanly (no OOM / crash)
    let src_overflow = r#"
boom = n -> 1 + boom (n + 1)
boom 0
"#;
    let closure = compile(Source::source(src_overflow)).unwrap();
    let mut fiber = Fiber::init(closure).with_max_frames(64);
    let err = fiber.eval().expect_err("must hit StackOverflow guardrail");
    assert!(
        err.to_string().contains("StackOverflow"),
        "unexpected error: {}",
        err
    );

    // Infinite tail-recursive loop hits `step_budget` cleanly
    let src_spin = r#"
spin = n -> spin (n + 1)
spin 0
"#;
    let closure = compile(Source::source(src_spin)).unwrap();
    let mut fiber = Fiber::init(closure).with_step_budget(500);
    let err = fiber.eval().expect_err("must hit Budget guardrail");
    assert!(
        err.to_string().contains("Budget"),
        "unexpected error: {}",
        err
    );

    // Step budget also bounds execution inside `handle` child fibers!
    let src_handled_spin = r#"
effect Never
spin = n -> spin (n + 1)
handle (spin 0) {
    | Never () -> resume ()
}
"#;
    let closure = compile(Source::source(src_handled_spin)).unwrap();
    let mut fiber = Fiber::init(closure).with_step_budget(500);
    let err = fiber.eval().expect_err("must hit Budget inside handle");
    assert!(
        err.to_string().contains("Budget"),
        "unexpected error: {}",
        err
    );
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
        "x", "y", "f", "Some", "None", "0", "1", "\"s\"", "_", "()",
        "=", ":=", "->", "|", ":", ".", "..", ",", "+", "-", "*", "==",
        "mut", "if", "else", "match", "mod", "use", "effect", "handle", "restart",
        "raise", "warn", "macro", "type",
        "{", "}", "[", "]", "(", ")", "{ x = 1 }", "(x)", "[x]", "\n", ";",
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
            // Static HM + row + effect unifier must also never panic on any input!
            let _ = kikkoscript::typecheck(source);
            Ok(())
        })
        .unwrap();

    // 3. Former compiler panic inputs must return clean `Err(Syntax)`, never panic
    for bad in [
        "(-)",
        "x: Int",
        "a b = 1",
        "type Foo",
        "x = effect",
        "raise",
        "warn",
        "restart",
        "restart 1",
        "restart 1 {}",
        "mut",
        "mut x",
        "mut 1 = 2",
        "x := 1",
    ] {
        assert!(compile(Source::source(bad)).is_err(), "`{}` should return Syntax error", bad);
    }
}

#[test]
fn kebab_case_naming_and_subtraction_hint() {
    let src = r#"
macro do-twice = [expr] -> Block [expr, expr]

my-math = mod {
    base-10 = 10
    sub-one = n->n - 1
    diff-pair = (first-val, second-val) -> first-val - second-val
}

use my-math.{base-10, sub-one, diff-pair}

user-profile = {
    first-name: "Ada",
    retry-count: 3,
}

describe-status = st -> match st {
    | Not-Found { item-id: id } -> id
    | Ok-Result val             -> val
}

step-count = 0
do-twice { step-count = step-count + 1 }

(
    sub-one base-10,
    diff-pair (base-10, 1-2),
    user-profile.first-name,
    user-profile.retry-count,
    describe-status (Not-Found { item-id: 404 }),
    describe-status (Ok-Result 200),
    step-count,
)
"#;
    let closure = compile(Source::source(src)).expect("kebab-case program should compile");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::Tuple(vec![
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
        Source::new("double-it = n -> n * 2\n", &PathBuf::from("src/my-math.kk")),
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
fn conditions_system_restarts_policies_and_introspection() {
    // Classic Common Lisp three-role log parser:
    //   - `parse-entry` detects bad entries and offers `use-value` + `skip-entry` restarts
    //   - `parse-all` wraps the batch and offers an outer `abort-batch` restart
    //   - High-level callers choose completely different recovery policies without
    //     touching either low-level function.
    let src = r#"
parse-entry = raw -> restart {
    match raw {
        | "10" -> Ok 10
        | "30" -> Ok 30
        | other -> raise (Malformed-Entry { raw: other })
    }
} {
    | use-value v  -> Ok v
    | skip-entry _ -> Skipped
}

parse-all = items -> restart {
    loop = xs -> match xs {
        | [] -> []
        | [head, ..tail] -> [parse-entry head] + loop tail
    }
    loop items
} {
    | abort-batch reason -> [Aborted reason]
}

entries = ["10", "bad", "30"]

# Policy 1: substitute a fallback value via parameterized restart
with-fallback = handle (parse-all entries) {
    | Malformed-Entry _ -> invoke-restart ("use-value", 0)
}

# Policy 2: skip malformed entries via zero-arg restart shorthand
with-skip = handle (parse-all entries) {
    | Malformed-Entry _ -> invoke-restart "skip-entry"
}

# Policy 3: abort the entire batch via the outer `parse-all` restart
with-abort = handle (parse-all entries) {
    | Malformed-Entry { raw: r } -> invoke-restart ("abort-batch", r)
}

# Policy 4: dynamically inspect active restarts (innermost first!)
mut observed-restarts = []
mut has-skip = False
mut has-nope = True
with-introspect = handle (parse-all entries) {
    | Malformed-Entry _ -> {
        observed-restarts := available-restarts
        has-skip := has-restart "skip-entry"
        has-nope := has-restart "does-not-exist"
        if has-restart "use-value" {
            invoke-restart ("use-value", 99)
        } else {
            invoke-restart "skip-entry"
        }
    }
}

# Policy 5: handler-case style direct abort (omit resume / invoke-restart)
with-direct-abort = handle (parse-all entries) {
    | Malformed-Entry { raw: r } -> Failed r
}

(
    with-fallback,
    with-skip,
    with-abort,
    observed-restarts,
    has-skip,
    has-nope,
    with-introspect,
    with-direct-abort,
)
"#;
    let closure = compile(Source::source(src)).expect("conditions program should compile");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::Tuple(vec![
            Data::list(vec![
                Data::Label("Ok".into(), Box::new(Data::Integer(10))),
                Data::Label("Ok".into(), Box::new(Data::Integer(0))),
                Data::Label("Ok".into(), Box::new(Data::Integer(30))),
            ]),
            Data::list(vec![
                Data::Label("Ok".into(), Box::new(Data::Integer(10))),
                Data::Label("Skipped".into(), Box::new(Data::Unit)),
                Data::Label("Ok".into(), Box::new(Data::Integer(30))),
            ]),
            Data::list(vec![Data::Label(
                "Aborted".into(),
                Box::new(Data::String("bad".into())),
            )]),
            Data::list(vec![
                Data::String("use-value".into()),
                Data::String("skip-entry".into()),
                Data::String("abort-batch".into()),
            ]),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::list(vec![
                Data::Label("Ok".into(), Box::new(Data::Integer(10))),
                Data::Label("Ok".into(), Box::new(Data::Integer(99))),
                Data::Label("Ok".into(), Box::new(Data::Integer(30))),
            ]),
            Data::Label("Failed".into(), Box::new(Data::String("bad".into()))),
        ])
    );
}

#[test]
fn conditions_decline_observation_warnings_and_effect_isolation() {
    // 1. Non-unwinding observation with `decline ()` across an unrelated
    //    intermediate `effect Ask` handler preserves all live restarts!
    let src_decline = r#"
effect Ask

mut audit-log = []
result = handle (
    handle (
        handle (
            restart {
                base = Ask ()
                val = raise (Bad-Input { seen: base })
                base + val
            } {
                | use-value v -> v + 100
            }
        ) {
            | Ask () -> resume 7
        }
    ) {
        | Bad-Input { seen: s } -> {
            audit-log := audit-log + [s]
            decline ()
        }
    }
) {
    | Bad-Input { seen: s } -> invoke-restart ("use-value", s * 2)
}

# Non-tail `decline ()` also wraps the resumed result cleanly
wrapped = handle (
    handle (
        restart (raise (Step 5)) {
            | use-value v -> v
        }
    ) {
        | Step _ -> (decline ()) + 1000
    }
) {
    | Step n -> invoke-restart ("use-value", n * 2)
}

(audit-log, result, wrapped)
"#;
    let closure = compile(Source::source(src_decline)).expect("decline program should compile");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::Tuple(vec![
            Data::list(vec![Data::Integer(7)]),
            Data::Integer(114),
            Data::Integer(1010),
        ])
    );

    // 2. Advisory `warn`, `| Warning w -> ...`, strict-warnings promotion,
    //    and `| Condition c -> ...` catch-all isolated from lexical `effect Ask`.
    let src_warnings = r#"
effect Ask

# Unhandled warning auto-resumes with ()
unhandled-warn = {
    warn (Deprecated { api: "v1" })
    42
}

# `| Warning w -> ...` intercepts warnings while leaving `raise` untouched
mut seen-warnings = []
warning-filter = handle (
    handle {
        warn (Deprecated { api: "old-fn" })
        raise (Serious 9)
    } {
        | Warning w -> {
            seen-warnings := seen-warnings + [w]
            resume ()
        }
    }
) {
    | Serious n -> resume (n * 2)
}

# Strict warnings mode: promote `Warning` to a serious `raise` condition
strict-warnings = handle (
    handle {
        warn (Deprecated { api: "strict-api" })
        999
    } {
        | Warning w -> raise w
    }
) {
    | Deprecated { api: name } -> name
}

# `| Condition c -> ...` catches any condition without swallowing `effect Ask`
catch-all = handle (
    handle {
        a = Ask ()
        b = raise (Custom-Err a)
        a + b
    } {
        | Condition c -> match c {
            | Custom-Err n -> resume (n * 10)
            | _ -> decline ()
        }
    }
) {
    | Ask () -> resume 3
}

(unhandled-warn, seen-warnings, warning-filter, strict-warnings, catch-all)
"#;
    let closure = compile(Source::source(src_warnings)).expect("warnings program should compile");
    assert!(closure.lambda.verify());
    let mut dep_fields = std::collections::BTreeMap::new();
    dep_fields.insert("api".into(), Data::String("old-fn".into()));
    assert_eq!(
        run(closure).unwrap(),
        Data::Tuple(vec![
            Data::Integer(42),
            Data::list(vec![Data::Label(
                "Deprecated".into(),
                Box::new(Data::record(dep_fields)),
            )]),
            Data::Integer(18),
            Data::String("strict-api".into()),
            Data::Integer(33),
        ])
    );
}

#[test]
fn conditions_builtin_vm_recovery_and_rust_host_restarts() {
    // 1. Built-in recoverable VM conditions: Zero-Div (/ and %), Missing-Field, Match-Fail
    let src_builtin = r#"
div-rec = handle (10 / 0 + 5) {
    | Zero-Div { dividend: d, op: "/" } -> resume d
}
rem-rec = handle (10 % 0) {
    | Zero-Div { op: "%" } -> resume 0
}
fdiv-rec = handle (10.0 / 0.0) {
    | Zero-Div _ -> resume 1.5
}
field-rec = handle ({ host: "localhost" }.port) {
    | Missing-Field { field: "port" } -> resume 8080
}
match-rec = handle (match Some 7 { | None -> 0 }) {
    | Match-Fail { value: Some n } -> resume (n * 100)
}
(div-rec, rem-rec, fdiv-rec, field-rec, match-rec)
"#;
    let closure = compile(Source::source(src_builtin)).expect("builtin recovery should compile");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::Tuple(vec![
            Data::Integer(15),
            Data::Integer(0),
            Data::Float(1.5),
            Data::Integer(8080),
            Data::Integer(700),
        ])
    );

    // 2. Unhandled condition inside `restart` reports descriptive message + available restarts
    let err_unhandled = run(compile(Source::source(
        r#"
restart (10 / 0) {
    | use-value v -> v
    | use-zero _  -> 0
}
"#,
    ))
    .unwrap())
    .expect_err("unhandled Zero-Div must error");
    let err_msg = err_unhandled.to_string();
    assert!(
        err_msg.contains("Zero-Div")
            && err_msg.contains("use-value")
            && err_msg.contains("use-zero"),
        "expected Zero-Div with available restarts, got:\n{}",
        err_msg
    );

    // 3. Rust host interactive restart recovery across an OS thread boundary!
    let src_host = r#"
restart {
    restart {
        raise (Config-Missing { key: "port" })
    } {
        | use-value v -> v
    }
} {
    | use-default _ -> 3000
}
"#;
    let closure = compile(Source::source(src_host)).unwrap();
    assert!(closure.lambda.verify());
    let mut fiber = Fiber::init(closure);
    match fiber.resume(None).unwrap() {
        Step::Effect(eff) => {
            assert!(eff.is_condition());
            assert!(!eff.is_warning());
            assert_eq!(eff.restarts(), &["use-value".to_string(), "use-default".to_string()]);
        }
        Step::Done(v) => panic!("expected condition, got {:?}", v),
    }

    // Move suspended Fiber with nested PendingResume::Restart frames to another OS thread
    let recovered = std::thread::spawn(move || {
        fiber
            .resume_signal(Some(kikkoscript::ResumeSignal::InvokeRestart(
                "use-value".into(),
                Data::Integer(8443),
            )))
            .unwrap()
    })
    .join()
    .unwrap();
    assert_eq!(recovered, Step::Done(Data::Integer(8443)));

    // 4. Error guardrails: nonexistent restart & double-consumption after resume
    let err_missing_restart = run(compile(Source::source(
        r#"
handle (raise (Oops 1)) {
    | Oops _ -> invoke-restart ("nope", 0)
}
"#,
    ))
    .unwrap())
    .expect_err("nonexistent restart must return crisp Trace error");
    assert!(
        err_missing_restart.to_string().contains("Restart")
            && err_missing_restart.to_string().contains("nope"),
        "unexpected error:\n{}",
        err_missing_restart
    );

    let err_double_use = run(compile(Source::source(
        r#"
handle (raise (Oops 1)) {
    | Oops _ -> {
        a = resume 10
        decline ()
    }
}
"#,
    ))
    .unwrap())
    .expect_err("calling decline after resume must error");
    assert!(
        err_double_use.to_string().contains("already been invoked"),
        "unexpected error:\n{}",
        err_double_use
    );
}

#[test]
fn immutability_by_default_explicit_mut_and_state_effect() {
    let src = r#"
# 1. Plain `=` inside a closure shadows locally and NEVER mutates outer bindings
pi = 2.7
try-shadow = () -> () -> {
    pi = 3.14
    pi
}
inner-pi = try-shadow () ()

# 2. Same-scope shadowing preserves values captured by earlier closures
x = 1
read-old = () -> x
x = x + 10
read-new = () -> x

# 3. Type-changing shadowing in the same scope
v = 10
v = "ten"
v = n -> n + 1
v-res = v 41

# 4. Branch-scoped shadowing in `if` and `match` never leaks out
base = 100
from-if = if True {
    base = 200
    base
} else {
    300
}
from-match = match Some 5 {
    | Some base -> {
        base = base + 10
        base
    }
    | None -> 0
}

# 5. Shadowed top-level module bindings export their final value cleanly
shadow-mod = mod {
    val = 1
    val = val + 41
}

# 6. Explicit `mut` + `:=` works across closures, `if` branches, and tuple swaps,
#    while plain `=` in a nested function still shadows instead of mutating!
mut count = 0
inc = () -> { count := count + 1 }
shadow-not-mutate = () -> {
    count = 999
    count
}
inc ()
shadowed-count = shadow-not-mutate ()
if True { count := count + 1 }
mut (a, b) = (10, 20)
(a, b) := (b, a)

# 7. Idiomatic pure zero-`mut` state via algebraic effects!
effect Get
effect Put

# Pure state-passing handler (Rich Hickey + Isaac Clayton style, zero `mut`!)
with-state = (init, thunk) -> {
    runner = handle {
        res = thunk ()
        s -> (res, s)
    } {
        | Get () -> s -> (resume s) s
        | Put s2 -> _ -> (resume ()) s2
    }
    runner init
}

state-result = with-state (10, () -> {
    first = Get ()
    Put (first * 2)
    second = Get ()
    Put (second + 5)
    first + second
})

(
    inner-pi,
    pi,
    read-old (),
    read-new (),
    v-res,
    base,
    from-if,
    from-match,
    shadow-mod.val,
    count,
    shadowed-count,
    (a, b),
    state-result,
)
"#;
    let closure = compile(Source::source(src)).expect("immutability test program should compile");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::Tuple(vec![
            Data::Float(3.14),
            Data::Float(2.7),
            Data::Integer(1),
            Data::Integer(11),
            Data::Integer(42),
            Data::Integer(100),
            Data::Integer(200),
            Data::Integer(15),
            Data::Integer(42),
            Data::Integer(2),
            Data::Integer(999),
            Data::Tuple(vec![Data::Integer(20), Data::Integer(10)]),
            Data::Tuple(vec![Data::Integer(30), Data::Integer(25)]),
        ])
    );

    // 8. Attempting `:=` on an immutable binding yields a crisp compile-time error
    let err_immut = compile(Source::source("x = 1\nx := 2"))
        .expect_err("mutating immutable variable must fail at compile time");
    let msg_immut = err_immut.to_string();
    assert!(
        msg_immut.contains("Cannot mutate immutable variable `x`")
            && msg_immut.contains("mut x = ..."),
        "unexpected immutable mutation error:\n{}",
        msg_immut
    );

    // 9. Attempting `:=` on an immutable variable from an inner closure also fails
    let err_closure = compile(Source::source("x = 1\nf = () -> { x := 2 }\nf ()"))
        .expect_err("mutating outer immutable variable from closure must fail");
    assert!(
        err_closure
            .to_string()
            .contains("Cannot mutate immutable variable `x`"),
        "unexpected closure mutation error:\n{}",
        err_closure
    );

    // 10. Attempting `:=` on an undeclared variable yields a clear compile-time error
    let err_undef = compile(Source::source("ghost := 42"))
        .expect_err("mutating undeclared variable must fail");
    assert!(
        err_undef
            .to_string()
            .contains("Cannot mutate undeclared variable `ghost`"),
        "unexpected undeclared mutation error:\n{}",
        err_undef
    );
}

#[test]
fn cross_file_and_module_macro_exports() {
    // 1. Inline `mod { ... }` exporting both macros and runtime functions,
    //    imported selectively, with aliases, and via wildcard `use m.{..}`.
    let src_inline = r#"
helpers = mod {
    macro when = [cond, body] -> Form [
        Iden "if", cond, body, Iden "else", Block [[Lit ()]],
    ]
    macro unless = [cond, body] -> Form [
        Iden "if", cond, Block [[Lit ()]], Iden "else", body,
    ]
    triple = n -> n * 3
}

use helpers.{when, unless: if-not, triple}

mut acc = 0
when True { acc := acc + triple 5 }
when False { acc := acc + 1000 }
if-not False { acc := acc + 2 }
if-not True { acc := acc + 1000 }

# Module alias + wildcard import brings both macros and runtime functions
alias = helpers
from-wildcard = {
    use alias.{..}
    unless False { triple 4 }
}

(acc, from-wildcard)
"#;
    let closure = compile(Source::source(src_inline)).expect("inline module macros should compile");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::Tuple(vec![Data::Integer(17), Data::Integer(12)])
    );

    // 2. Multi-file `.kk` package:
    //    - `src/ctrl.kk` defines pure macros (macro-only module!)
    //    - `src/logic.kk` imports macros from sibling `ctrl.kk` AND exports runtime + macro
    //    - `src/main.kk` imports from both `ctrl` (wildcard) and `logic` (mixed macro+value)
    let ctrl_mod = Module::from_parts(
        Source::new(
            r#"
macro when = [cond, body] -> Form [
    Iden "if", cond, body, Iden "else", Block [[Lit ()]],
]
macro or-else = [a, b] -> Form [
    Iden "if", a, Block [[Lit True]], Iden "else", Block [[b]],
]
"#,
            &PathBuf::from("src/ctrl.kk"),
        ),
        vec![],
    );
    let logic_mod = Module::from_parts(
        Source::new(
            r#"
use ctrl.{when, or-else}

macro add-ten = [expr] -> Form [expr, Op "+", Lit 10]

bump-if = (flag, n) -> {
    mut out = n
    when (or-else flag False) {
        out := out + 1
    }
    out
}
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

mut total = add-ten (bump-if (True, 5))
when (or-else False True) {
    total := total + bump-if (False, 20)
}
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
fn standard_prelude_lists_conditions_state_and_macros() {
    let src = r#"
# Short-circuiting prelude macros (must NOT trigger 1 / 0)
sc-and = and False (1 / 0)
sc-or  = or True (1 / 0)
w-val  = when True { 7 }
u-val  = unless False { 8 }

# Combinators & tail-recursive immutable list ops
nums = range (1, 6)
evens-doubled = map (x -> x * 2, filter (x -> x % 2 == 0, nums))
sum = fold (0, (acc, x) -> acc + x, nums)
right-diff = fold-right (0, (x, acc) -> x - acc, [1, 2, 3])
flat = flat-map (x -> [x, x * 10], [1, 2])
found = find (x -> x > 3, nums)
zipped = zip (take (2, nums), drop (3, nums))
comp = compose (x -> x + 1, x -> x * 2) 10

# Condition-first partial accessors & restarts
h-ok = head nums
t-ok = tail [10, 20, 30]
a-ok = at (2, [10, 20, 30])
h-fallback = with-default (99, () -> head [])
a-fallback = with-default (-1, () -> at (9, [1, 2]))
u-fallback = with-default ("safe", () -> unwrap None)
err-caught = match try-condition (() -> unwrap (Err "boom")) {
    | Err (Unwrap-Err { error: e }) -> e
    | _ -> "unexpected"
}

# Warning combinators
(warn-res, warn-list) = collect-warnings (() -> {
    warn (Deprecated "old-a")
    warn (Deprecated "old-b")
    123
})
strict-res = match try-condition (() -> strict-warnings (() -> { warn (Old 1); 0 })) {
    | Err (Old n) -> n
    | _ -> -1
}

# Pure algebraic State combinator (zero `mut`)
state-res = run-state (10, () -> {
    a = get-state ()
    modify-state (s -> s * 3)
    b = get-state ()
    put-state (b + 1)
    a + b
})

(
    sc-and,
    sc-or,
    w-val,
    u-val,
    evens-doubled,
    sum,
    right-diff,
    flat,
    found,
    zipped,
    comp,
    length nums,
    any (x -> x == 4, nums),
    all (x -> x > 0, nums),
    h-ok,
    t-ok,
    a-ok,
    h-fallback,
    a-fallback,
    u-fallback,
    err-caught,
    warn-res,
    length warn-list,
    strict-res,
    state-res,
)
"#;
    let closure = kikkoscript::compile_with_prelude(Source::source(src))
        .expect("prelude program should compile");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::Tuple(vec![
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Integer(7),
            Data::Integer(8),
            Data::list(vec![Data::Integer(4), Data::Integer(8)]),
            Data::Integer(15),
            Data::Integer(2),
            Data::list(vec![
                Data::Integer(1),
                Data::Integer(10),
                Data::Integer(2),
                Data::Integer(20),
            ]),
            Data::Label("Some".into(), Box::new(Data::Integer(4))),
            Data::list(vec![
                Data::Tuple(vec![Data::Integer(1), Data::Integer(4)]),
                Data::Tuple(vec![Data::Integer(2), Data::Integer(5)]),
            ]),
            Data::Integer(21),
            Data::Integer(5),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Integer(1),
            Data::list(vec![Data::Integer(20), Data::Integer(30)]),
            Data::Integer(30),
            Data::Integer(99),
            Data::Integer(-1),
            Data::String("safe".into()),
            Data::String("boom".into()),
            Data::Integer(123),
            Data::Integer(2),
            Data::Integer(1),
            Data::Tuple(vec![Data::Integer(40), Data::Integer(31)]),
        ])
    );

    // User diagnostic line numbers must NOT be shifted by prelude source length!
    let err = kikkoscript::compile_with_prelude(Source::new(
        "ok-val = 1\nmissing-ident\n",
        &PathBuf::from("user.kk"),
    ))
    .expect_err("undefined ident must fail");
    let err_str = err.to_string();
    assert!(
        err_str.contains("In user.kk:") && err_str.contains("2 | missing-ident"),
        "expected preserved user line 2, got:\n{}",
        err_str
    );

    // Multi-file package with prelude: both child modules and main get prelude!
    let util = Module::from_parts(
        Source::new(
            "sum-evens = xs -> fold (0, (a, b) -> a + b, filter (x -> x % 2 == 0, xs))\n",
            &PathBuf::from("src/util.kk"),
        ),
        vec![],
    );
    let main_m = Module::from_parts(
        Source::new(
            "use util.{sum-evens}\nwhen True { sum-evens (range (1, 7)) }\n",
            &PathBuf::from("src/main.kk"),
        ),
        vec![util],
    );
    let pkg = kikkoscript::compile_module_with_prelude(&main_m).unwrap();
    assert!(pkg.lambda.verify());
    assert_eq!(run(pkg).unwrap(), Data::Integer(12));

    // Clojure-to-ML prelude vocabulary (statistically typechecked + Vaporized):
    let clj_src = r#"
add-pair = (a, b) -> a + b
add-ten = partial (add-pair, 10)
always-seven = constantly 7
not-even = complement is-even

nums = range (1, 6)
odds = remove (is-even, nums)
kept = keep (n -> if is-even n { Some (inc n) } else { None }, nums)
flattened = concat [[1, 2], [3], [4, 5]]
spaced = interpose (0, [1, 2, 3])
branched = if-not (is-zero 0) { "no" } { "yes" }

(
    add-ten 5,
    always-seven "ignored",
    not-even 3,
    comp (inc, dec) 42,
    count odds,
    first odds,
    rest [10, 20, 30],
    nth (1, kept),
    kept,
    flattened,
    spaced,
    every (is-odd, odds),
    some (is-zero, spaced),
    sum nums,
    product nums,
    mapcat (n -> [n, dec n], [2, 3]),
    is-some (Some 1),
    is-none None,
    is-ok (Ok 1),
    is-err (Err "x"),
    branched,
)
"#;
    let (clj_closure, _) =
        kikkoscript::compile_with_prelude_checked(Source::source(clj_src)).unwrap();
    assert!(clj_closure.lambda.verify());
    assert_eq!(
        run(clj_closure).unwrap(),
        Data::Tuple(vec![
            Data::Integer(15),
            Data::Integer(7),
            Data::Boolean(true),
            Data::Integer(42),
            Data::Integer(3),
            Data::Integer(1),
            Data::list(vec![Data::Integer(20), Data::Integer(30)]),
            Data::Integer(5),
            Data::list(vec![Data::Integer(3), Data::Integer(5)]),
            Data::list(vec![
                Data::Integer(1),
                Data::Integer(2),
                Data::Integer(3),
                Data::Integer(4),
                Data::Integer(5),
            ]),
            Data::list(vec![
                Data::Integer(1),
                Data::Integer(0),
                Data::Integer(2),
                Data::Integer(0),
                Data::Integer(3),
            ]),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Integer(15),
            Data::Integer(120),
            Data::list(vec![
                Data::Integer(2),
                Data::Integer(1),
                Data::Integer(3),
                Data::Integer(2),
            ]),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::String("yes".into()),
        ])
    );
}

#[test]
fn incremental_session_persistence_macros_mut_and_wildcard_use() {
    let mut session = kikkoscript::Session::with_prelude().unwrap();

    // 1. Effectful binding evaluates STRICTLY ONCE (never replayed on later prompts)
    session.eval_str("effect Ask").unwrap();
    let mut ask_calls = 0usize;
    let res = session
        .eval_source(Source::source("cached = Ask ()"), |eff, _| {
            assert_eq!(eff.name(), "Ask");
            ask_calls += 1;
            Ok(kikkoscript::ResumeSignal::Value(Data::Integer(41)))
        })
        .unwrap();
    assert_eq!(res, Data::Unit);
    assert_eq!(ask_calls, 1);
    assert_eq!(session.eval_str("cached + 1").unwrap(), Data::Integer(42));
    assert_eq!(session.eval_str("cached + 2").unwrap(), Data::Integer(43));
    assert_eq!(ask_calls, 1, "persisted binding must never replay side effects");

    // 2. Persisted module exports both runtime values AND macros via `use m.{..}`
    session
        .eval_str(
            r#"
m = mod {
    macro plus-one = [e] -> Form [e, Op "+", Lit 1]
    double = x -> x * 2
}
"#,
        )
        .unwrap();
    session.eval_str("use m.{..}").unwrap();
    assert_eq!(
        session.eval_str("plus-one (double 20)").unwrap(),
        Data::Integer(41)
    );

    // 3. Explicit `mut` persists across prompts, and immutable shadowing locks it again
    session.eval_str("mut counter = 0").unwrap();
    session.eval_str("counter := counter + 5").unwrap();
    assert_eq!(session.eval_str("counter").unwrap(), Data::Integer(5));
    session.eval_str("counter = 100").unwrap();
    assert!(
        session.eval_str("counter := 101").is_err(),
        "shadowing `mut counter` with plain `=` must make it immutable"
    );
    assert_eq!(session.eval_str("counter").unwrap(), Data::Integer(100));

    // 4. Redefining a recursive function recurses into the NEW definition
    session
        .eval_str("f = n -> if n == 0 { 0 } else { 1 + f (n - 1) }")
        .unwrap();
    assert_eq!(session.eval_str("f 3").unwrap(), Data::Integer(3));
    session
        .eval_str("f = n -> if n == 0 { 0 } else { 10 + f (n - 1) }")
        .unwrap();
    assert_eq!(session.eval_str("f 3").unwrap(), Data::Integer(30));

    // 5. Failed prompt leaves session completely uncorrupted
    assert!(session.eval_str("1 + \"bad\"").is_err());
    assert_eq!(session.eval_str("cached + 1").unwrap(), Data::Integer(42));
}

#[test]
fn hm_type_inference_polymorphism_and_constrained_operators() {
    use kikkoscript::{compile_checked, typecheck};

    // 1. Polymorphic functions, direct recursion, mutual recursion, and
    //    constrained `Add` / `Num` operators all infer cleanly without annotations.
    let src = r#"
id = x -> x
add = (a, b) -> a + b
sq = x -> x * x
fib = n -> if n <= 1 { n } else { fib (n - 1) + fib (n - 2) }
even = n -> if n == 0 { True } else { odd (n - 1) }
odd  = n -> if n == 0 { False } else { even (n - 1) }

(
    id 1,
    id "hi",
    add (1, 2),
    add ("a", "b"),
    add ([1], [2]),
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
        "(Int, String, Int, String, [Int], Int, Float, Int, Bool)"
    );
    assert_eq!(
        run(closure).unwrap(),
        Data::Tuple(vec![
            Data::Integer(1),
            Data::String("hi".into()),
            Data::Integer(3),
            Data::String("ab".into()),
            Data::list(vec![Data::Integer(1), Data::Integer(2)]),
            Data::Integer(25),
            Data::Float(6.25),
            Data::Integer(8),
            Data::Boolean(true),
        ])
    );

    // Constrained operator schemes pretty-print cleanly!
    assert_eq!(
        typecheck(Source::source("(a, b) -> a + b")).unwrap().to_string(),
        "Add a => (a, a) -> a"
    );
    assert_eq!(
        typecheck(Source::source("x -> x * x")).unwrap().to_string(),
        "Num a => a -> a"
    );

    // 2. Static type errors caught BEFORE execution
    assert!(typecheck(Source::source("1 + \"hi\"")).is_err());
    assert!(typecheck(Source::source("True + False")).is_err());
    assert!(typecheck(Source::source("\"a\" - \"b\"")).is_err());
    assert!(typecheck(Source::source("if 123 { 1 } else { 2 }")).is_err());
    assert!(typecheck(Source::source("if True { 1 } else { \"no\" }")).is_err());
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

    // 1. Open Rémy structural records + open nominal variants + polymorphic modules
    let src = r#"
get-x = r -> r.x

m = mod {
    id = x -> x
    pair = x -> (x, x)
}
use m.{id}

describe = st -> match st {
    | Not-Found { item-id: n } -> n
    | Ok-Result n              -> n
}

opts = [Some 1, None]

(
    get-x { x: 10, y: 20, extra: True },
    get-x { x: "open", other: 99 },
    m.id 42,
    m.id "poly",
    id True,
    id [1, 2],
    describe (Not-Found { item-id: 404, url: "/x" }),
    describe (Ok-Result 200),
    opts,
)
"#;
    let (closure, inferred) =
        compile_checked(Source::source(src)).expect("open rows & poly modules must type-check");
    assert!(inferred.effects.is_empty());
    assert!(inferred.to_string().contains("None | Some Int"));
    assert!(run(closure).is_ok());

    // Open record function prints with Rémy row variable `r`
    assert_eq!(
        typecheck(Source::source("r -> r.x")).unwrap().to_string(),
        "{ x: a | r } -> a"
    );

    // Missing field caught statically
    let err_field = typecheck(Source::source("{ host: \"localhost\" }.port"))
        .expect_err("missing field must fail static type check");
    assert!(
        err_field.to_string().contains("missing required field"),
        "unexpected error:\n{}",
        err_field
    );

    // Unhandled variant label caught statically when match has no wildcard `_`
    let err_var = typecheck(Source::source(
        "match (Other 1) { | Some x -> x | None -> 0 }",
    ))
    .expect_err("unhandled variant must fail static match check");
    assert!(
        err_var.to_string().contains("Unhandled variant"),
        "unexpected error:\n{}",
        err_var
    );
    // Adding a wildcard `_` opens the variant row cleanly
    assert_eq!(
        typecheck(Source::source(
            "match (Other 1) { | Some x -> x | None -> 0 | _ -> -1 }"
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

    // Same-scope immutable shadowing across types is 100% sound!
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
    //    ONLY `m1.Read`, leaving `m2.Read` in the residual effect row!
    let src_partial_discharge = r#"
m1 = mod {
    effect Read
    get = () -> Read ()
}
m2 = mod {
    effect Read
    get = () -> Read ()
}
handle (m1.get () + m2.get ()) {
    | m1.Read () -> resume 10
}
"#;
    let partial = typecheck(Source::source(src_partial_discharge)).unwrap();
    assert_eq!(partial.effects.len(), 1);
    assert_eq!(partial.effects.iter().next().unwrap().name, "Read");

    // Handling BOTH discharges everything -> pure `Int`!
    let src_full_discharge = r#"
m1 = mod {
    effect Read
    get = () -> Read ()
}
m2 = mod {
    effect Read
    get = () -> Read ()
}
handle {
    handle (m1.get () + m2.get ()) {
        | m1.Read () -> resume 10
    }
} {
    | m2.Read () -> resume 32
}
"#;
    let full = typecheck(Source::source(src_full_discharge)).unwrap();
    assert_eq!(full.to_string(), "Int");
    assert!(full.effects.is_empty());

    // 2. First-class effect passed into higher-order `map`: `map (Ask, [1, 2])`
    let src_ho_eff = r#"
effect Ask
map (Ask, [1, 2, 3])
"#;
    let ho_eff = typecheck_with_prelude(Source::source(src_ho_eff)).unwrap();
    assert!(
        ho_eff.effects.iter().any(|t| t.name == "Ask"),
        "expected Ask in effect row, got: {}",
        ho_eff
    );

    // 3. Conditions, warnings, and restarts in the type/effect system
    let cond_res = typecheck(Source::source("raise (Bad 1)")).unwrap();
    assert!(cond_res.effects.iter().any(|t| t.name == "Condition"));

    let warn_res = typecheck(Source::source("warn (Old 1)")).unwrap();
    assert_eq!(warn_res.to_string(), "() / <Warning>");

    // Restart arm return type mismatch caught statically
    assert!(typecheck(Source::source(
        "restart (1 + 2) { | use-str s -> \"wrong\" }"
    ))
    .is_err());

    // `invoke-restart` accepts both zero-arg String and `(String, val)` in the
    // SAME handler arm, while rejecting invalid argument types like `Int`!
    let ok_restarts = typecheck(Source::source(
        r#"
handle (
    restart (raise (Bad 1)) {
        | use-value v -> v
        | skip _      -> 0
    }
) {
    | Bad _ -> if has-restart "use-value" {
        invoke-restart ("use-value", 42)
    } else {
        invoke-restart "skip"
    }
}
"#,
    ))
    .expect("both invoke-restart forms must type-check in one arm");
    assert_eq!(ok_restarts.scheme.to_string(), "Int");

    assert!(typecheck(Source::source(
        "handle (raise (Bad 1)) { | Bad _ -> invoke-restart 123 }"
    ))
    .is_err());

    // 4. ENTIRE `prelude.kk` standard library passes static HM + row + effect checking!
    let prelude_ty =
        typecheck(prelude_source()).expect("entire pure-KikkoScript prelude.kk must type-check!");
    assert!(prelude_ty.effects.is_empty());

    // Verify exact inferred types of key prelude functions via `Session::type_of`
    let session = Session::with_prelude().unwrap();
    assert_eq!(session.type_of("length").unwrap().to_string(), "[a] -> Int");
    assert_eq!(
        session.type_of("map").unwrap().to_string(),
        "(a -> b / e, [a]) -> [b] / e"
    );
    assert_eq!(
        session.type_of("filter").unwrap().to_string(),
        "(a -> Bool / e, [a]) -> [a] / e"
    );
    assert_eq!(
        session.type_of("head").unwrap().to_string(),
        "[a] -> a / <Condition>"
    );
    assert_eq!(
        session.type_of("run-state").unwrap().to_string(),
        "(a, () -> b / <State-Get, State-Put | e>) -> (b, a) / e"
    );
    assert_eq!(
        session.type_of("with-default (0, () -> head [])").unwrap().to_string(),
        "Int"
    );
    assert_eq!(
        session.type_of("map (Some, [1, 2])").unwrap().to_string(),
        "[[ Some Int | r ]]"
    );

    // 5. End-to-end checked compile + run with prelude and multi-file module tree
    let (checked_closure, checked_ty) = compile_with_prelude_checked(Source::source(
        "run-state (10, () -> { a = get-state (); put-state (a + 5); a * 2 })",
    ))
    .unwrap();
    assert_eq!(checked_ty.to_string(), "(Int, Int)");
    assert_eq!(
        run(checked_closure).unwrap(),
        Data::Tuple(vec![Data::Integer(20), Data::Integer(15)])
    );

    let child = Module::from_parts(
        Source::new("double-all = xs -> map (x -> x * 2, xs)\n", &PathBuf::from("src/m.kk")),
        vec![],
    );
    let root = Module::from_parts(
        Source::new("use m.{double-all}\ndouble-all [1, 2, 3]\n", &PathBuf::from("src/main.kk")),
        vec![child],
    );
    let (pkg_closure, pkg_ty) = compile_module_with_prelude_checked(&root).unwrap();
    assert_eq!(pkg_ty.to_string(), "[Int]");
    assert_eq!(
        run(pkg_closure).unwrap(),
        Data::list(vec![Data::Integer(2), Data::Integer(4), Data::Integer(6)])
    );
}

#[test]
fn inline_type_annotations_records_functions_and_effects() {
    use kikkoscript::{compile_with_prelude_checked, typecheck, typecheck_with_prelude};

    let src = r#"
# Variable, mutable variable, expression ascription, and parameter annotations
answer: Int = (40 + 2): Int
mut counter: Int = 0
counter := counter + 1

# Parameter + return annotations with polymorphic type variables (`a`, `b`)
swap-pair = (x: a, y: b) -> (y, x): (b, a)

# Open structural record annotation `{ name: String, .. }` accepts extra fields!
greet = (user: { name: String, .. }) -> "Hi, " + user.name

# Exact closed record annotation `{ x: Int, y: Int }`
origin: { x: Int, y: Int } = { x: 0, y: 0 }

# Higher-order function parameter annotation + effect row annotation
apply-twice = (f: (Int -> Int), n: Int) -> f (f n)
safe-run = (f: (() -> Int / Condition)) -> with-default (0, f)

# Unparenthesized typed parameter (`x: Int -> ...`) & recursive signature annotation
inc = x: Int -> x + 1
fact: (Int -> Int) = n -> if n <= 1 { 1 } else { n * fact (n - 1) }

# Block containing a single annotated binding must NOT be misparsed as a record!
from-block = {
    inner: Int = 7
    inc inner
}

(
    answer,
    counter,
    swap-pair (1, "ok"),
    greet { name: "Ada", age: 36, active: True },
    origin.x,
    apply-twice (n -> n + 3, 10),
    safe-run (() -> head []),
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
        Data::Tuple(vec![
            Data::Integer(42),
            Data::Integer(1),
            Data::Tuple(vec![Data::String("ok".into()), Data::Integer(1)]),
            Data::String("Hi, Ada".into()),
            Data::Integer(0),
            Data::Integer(16),
            Data::Integer(0),
            Data::Integer(120),
            Data::Integer(8),
        ])
    );

    // Mismatched inline annotations fail statically
    assert!(typecheck(Source::source("x: String = 42")).is_err());
    assert!(typecheck(Source::source("(1 + 2): Bool")).is_err());
    assert!(typecheck(Source::source("f = (x: Int) -> x: String")).is_err());
    // Closed record annotation rejects extra fields, while open `{ x: Int, .. }` accepts them!
    assert!(typecheck(Source::source(
        "r: { x: Int } = { x: 1, extra: 2 }\nr"
    ))
    .is_err());
    assert!(typecheck(Source::source(
        "r: { x: Int, .. } = { x: 1, extra: 2 }\nr.x"
    ))
    .is_ok());
    // Type annotation restricting `Add a` to `Int` rejects `String`
    assert!(typecheck(Source::source(
        "add-ints = (a: Int, b: Int) -> a + b\nadd-ints (\"a\", \"b\")"
    ))
    .is_err());
    // Prelude assertion helpers also type-check cleanly
    let assert_ty = typecheck_with_prelude(Source::source("assert-eq (1, 1)")).unwrap();
    assert_eq!(assert_ty.to_string(), "() / <Condition>");
}

#[test]
fn vaporization_last_use_moves_fbip_and_record_updates() {
    use kikkoscript::{
        common::opcode::Opcode, compile_checked, compile_with_prelude_checked, typecheck,
    };

    // 1. Static bytecode proof: dead last-use locals emit `Opcode::Move`
    let dead_append = compile(Source::source("xs = [1, 2]\nxs + [3]")).unwrap();
    assert!(dead_append.lambda.verify());
    assert_eq!(dead_append.lambda.count_opcode(Opcode::Move), 1);
    assert_eq!(dead_append.lambda.count_opcode(Opcode::Load), 0);
    assert_eq!(
        run(dead_append).unwrap(),
        Data::list(vec![Data::Integer(1), Data::Integer(2), Data::Integer(3)])
    );

    // 2. Aliasing safety proof: live `xs` uses `Load` first, `Move` at final read;
    //    immutable value semantics are 100% preserved!
    let aliased = compile(Source::source("xs = [1, 2]\nys = xs + [3]\n(xs, ys)")).unwrap();
    assert!(aliased.lambda.verify());
    assert_eq!(aliased.lambda.count_opcode(Opcode::Load), 1); // first `xs`
    assert_eq!(aliased.lambda.count_opcode(Opcode::Move), 2); // final `xs` and `ys`
    assert_eq!(
        run(aliased).unwrap(),
        Data::Tuple(vec![
            Data::list(vec![Data::Integer(1), Data::Integer(2)]),
            Data::list(vec![Data::Integer(1), Data::Integer(2), Data::Integer(3)]),
        ])
    );

    // 3. Captured locals are NEVER moved (always `Load`)
    let captured = compile(Source::source("xs = [1, 2]\nf = () -> xs\n(xs + [3], f ())")).unwrap();
    assert!(captured.lambda.verify());
    assert_eq!(
        run(captured).unwrap(),
        Data::Tuple(vec![
            Data::list(vec![Data::Integer(1), Data::Integer(2), Data::Integer(3)]),
            Data::list(vec![Data::Integer(1), Data::Integer(2)]),
        ])
    );

    // 4. Functional record update `{ ..user, age: user.age + 1 }`:
    //    reads `user.age` via `Load`, then moves `user` via `Move` into `RecordUpdate`,
    //    AND extends open record types cleanly in `Unifier`!
    let rec_src = r#"
user = { name: "Ada", age: 36 }
older = { ..user, age: user.age + 1 }

# Aliased record update preserves original immutably (CoW copy)
cfg = { host: "localhost", port: 8080 }
prod = { ..cfg, port: 443, tls: True }

# Branch liveness: `xs` moved in BOTH branches when dead after `if`,
# and preserved in BOTH branches when live after `if`.
pick = (flag, xs) -> if flag { [..xs, 1] } else { [..xs, 2] }
keep = (flag, xs) -> {
    next = if flag { [..xs, 1] } else { [..xs, 2] }
    (xs, next)
}

# `mut` kill-set Vaporization: each `:=` kills previous `s`, moving `s` in-place!
mut s = "kikko"
s := s + "-"
s := s + "script"

(older, cfg.port, prod.port, prod.tls, pick (True, [0]), keep (False, [0]), s)
"#;
    let (rec_closure, rec_ty) =
        compile_checked(Source::source(rec_src)).expect("record update program must type-check");
    assert!(rec_closure.lambda.verify());
    assert!(rec_closure.lambda.count_opcode(Opcode::RecordUpdate) >= 2);
    assert!(rec_closure.lambda.count_opcode(Opcode::Move) >= 6);
    assert!(
        rec_ty.to_string().contains("age: Int") && rec_ty.to_string().contains("name: String"),
        "unexpected record update type: {}",
        rec_ty
    );
    assert_eq!(
        run(rec_closure).unwrap(),
        Data::Tuple(vec![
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
            Data::Tuple(vec![
                Data::list(vec![Data::Integer(0)]),
                Data::list(vec![Data::Integer(0), Data::Integer(2)]),
            ]),
            Data::String("kikko-script".into()),
        ])
    );

    // Record update on a non-record fails static type checking
    assert!(typecheck(Source::source("{ ..42, a: 1 }")).is_err());

    // 5. Large-scale O(N) FbiP scale test:
    //    10,000-element Vaporized list pipeline (`range` -> `map` -> `filter`) +
    //    5,000-step Functional-but-in-Place record update loop!
    let scale_src = r#"
xs = range (0, 10000)
evens = filter (n -> n % 2 == 0, xs)

bump = (n, rec) -> if n == 0 {
    rec
} else {
    bump (n - 1, { ..rec, count: rec.count + 1 })
}
final-rec = bump (5000, { count: 0, tag: "fbip" })

(length xs, length evens, final-rec.count, final-rec.tag)
"#;
    let (scale_closure, scale_ty) =
        compile_with_prelude_checked(Source::source(scale_src)).unwrap();
    assert!(scale_closure.lambda.verify());
    assert_eq!(scale_ty.to_string(), "(Int, Int, Int, String)");
    assert_eq!(
        run(scale_closure).unwrap(),
        Data::Tuple(vec![
            Data::Integer(10000),
            Data::Integer(5000),
            Data::Integer(5000),
            Data::String("fbip".into()),
        ])
    );
}

#[test]
fn host_sandbox_typed_effects_kebab_records_and_restarts() {
    use std::collections::BTreeMap;
    use kikkoscript::{
        kernel::{Log, ReadEnv},
        Host, HostError, ResumeSignal,
    };

    // 1. Compile-time proof that `HostError` is `Error + Send + Sync`.
    fn assert_err_send_sync<E: std::error::Error + Send + Sync>() {}
    assert_err_send_sync::<HostError>();

    // 2. Custom `#[derive(Effect)]` with `#[effect(name = "Title-Kebab")]`
    //    and kebab-cased open-record serialization/deserialization!
    #[derive(kikkoscript::Effect, Debug, Clone, PartialEq)]
    #[effect(name = "Fetch-Pkg")]
    struct FetchPkg {
        pkg_name: String,
        max_retries: i64,
    }

    #[derive(kikkoscript::Effect, Debug, Clone, PartialEq)]
    struct PkgInfo {
        resolved_name: String,
        attempt_limit: i64,
    }

    let mut logs: Vec<Log> = Vec::new();
    let mut warnings: Vec<String> = Vec::new();
    let mut io_out: Vec<u8> = Vec::new();

    let mut env = BTreeMap::new();
    env.insert("KIKKO_ENV".into(), "nixos-prod".into());

    // Prepare a temporary sandboxed root directory with a readable file and a
    // sibling file outside the root to verify traversal rejection.
    let sandbox_base = std::env::temp_dir().join(format!(
        "kikkoscript-host-sandbox-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&sandbox_base);
    let jailed_root = sandbox_base.join("jailed");
    let pkg_dir = sandbox_base.join("pkg");
    fs::create_dir_all(&jailed_root).unwrap();
    fs::create_dir_all(&pkg_dir).unwrap();
    fs::write(jailed_root.join("greeting.txt"), "hello-from-jail").unwrap();
    fs::write(sandbox_base.join("secret.txt"), "top-secret").unwrap();

    fs::write(
        pkg_dir.join("helpers.kk"),
        "format-banner = name -> \"[\" + name + \"]\"\n",
    )
    .unwrap();
    fs::write(
        pkg_dir.join("main.kk"),
        "use helpers.{format-banner}\nformat-banner \"kikko\"\n",
    )
    .unwrap();

    let result: (String, Option<String>, Option<String>, String, bool, bool, i64) = {
        let mut host = Host::new()
            .with_io(&mut io_out)
            .with_env_map(env)
            .with_read_root(&jailed_root)
            .on_effect::<Log, (), _>(|entry| {
                logs.push(entry);
                Ok(())
            })
            .on_effect::<FetchPkg, PkgInfo, _>(|req| {
                Ok(PkgInfo {
                    resolved_name: format!("nix://{}", req.pkg_name),
                    attempt_limit: req.max_retries + 1,
                })
            })
            .on_warning(|eff| {
                warnings.push(eff.data().unwrap().to_string());
                Ok(ResumeSignal::Value(Data::Unit))
            })
            .on_condition(|eff| {
                if eff.restarts().iter().any(|r| r == "use-value") {
                    Some(Ok(ResumeSignal::InvokeRestart(
                        "use-value".into(),
                        Data::Integer(777),
                    )))
                } else {
                    None
                }
            });

        let script = r#"
effect Write
effect Log
effect Read-Env
effect Read-File
effect Fetch-Pkg

Write "booting\n"
Log { level: "info", message: "starting-kikko" }
warn (Deprecated-Flag { flag: "old-mode" })

# Open record passed into `Fetch-Pkg` (extra `extra-tag` field tolerated!)
info = Fetch-Pkg { pkg-name: "kikko-core", max-retries: 2, extra-tag: True }

env-hit = Read-Env "KIKKO_ENV"
env-miss = Read-Env "SECRET_UNLISTED"

good-file = unwrap-ok ("missing", Read-File "greeting.txt")
escaped-blocked = is-err (Read-File "../secret.txt")
abs-blocked = is-err (Read-File "/etc/hostname")

# Unhandled `first []` bubbles out to Rust `.on_condition`, which invokes `use-value 777`!
recovered = first []

(
    info.resolved-name,
    env-hit,
    env-miss,
    good-file,
    escaped-blocked,
    abs-blocked,
    recovered + info.attempt-limit,
)
"#;
        // Deserialize a 7-tuple via nested tuples or BTreeMap/Vec; verify typed return!
        let raw = host.eval_str(script).expect("host script must succeed");
        match raw {
            Data::Tuple(items) => {
                assert_eq!(items.len(), 7);
                (
                    String::deserialize(items[0].clone()).unwrap(),
                    Option::<String>::deserialize(items[1].clone()).unwrap(),
                    Option::<String>::deserialize(items[2].clone()).unwrap(),
                    String::deserialize(items[3].clone()).unwrap(),
                    bool::deserialize(items[4].clone()).unwrap(),
                    bool::deserialize(items[5].clone()).unwrap(),
                    i64::deserialize(items[6].clone()).unwrap(),
                )
            }
            other => panic!("expected 7-tuple, got {:?}", other),
        }
    };

    assert_eq!(
        result,
        (
            "nix://kikko-core".into(),
            Some("nixos-prod".into()),
            None,
            "hello-from-jail".into(),
            true,
            true,
            780,
        )
    );
    assert_eq!(String::from_utf8(io_out).unwrap(), "booting\n");
    assert_eq!(
        logs,
        vec![Log {
            level: "info".into(),
            message: "starting-kikko".into(),
        }]
    );
    assert_eq!(warnings.len(), 1);
    assert!(warnings[0].contains("Deprecated-Flag"));

    // 3. Direct typed deserialization (`eval_str_as`, `eval_module_dir_as`) and
    //    `HostError::TypeMismatch`.
    let mut typed_host = Host::new();
    let doubled: Vec<i64> = typed_host
        .eval_str_as("map (n -> n * 2, range (1, 5))")
        .unwrap();
    assert_eq!(doubled, vec![2, 4, 6, 8]);

    let banner: String = typed_host.eval_module_dir_as(&pkg_dir).unwrap();
    assert_eq!(banner, "[kikko]");

    let mismatch = typed_host.eval_str_as::<i64>("\"not-an-int\"").unwrap_err();
    assert!(matches!(mismatch, HostError::TypeMismatch { .. }));

    // 4. Static type-checking catches bugs BEFORE running bytecode.
    let type_err = typed_host.eval_str("1 + \"oops\"").unwrap_err();
    assert!(matches!(type_err, HostError::Syntax(_)));

    // 5. Resource sandboxing halts infinite loops cleanly via step budget,
    //    and denies unregistered capabilities by default!
    let mut sandbox = Host::sandbox(500);
    let budget_err = sandbox
        .eval_str("spin = n -> spin (n + 1)\nspin 0\n")
        .unwrap_err();
    match budget_err {
        HostError::Runtime(trace) => assert!(
            trace.to_string().contains("Budget"),
            "expected Budget trace, got:\n{}",
            trace
        ),
        other => panic!("expected Budget runtime trace, got {:?}", other),
    }

    let denied_err = sandbox
        .eval_str("effect Read-Env\nRead-Env \"PATH\"\n")
        .unwrap_err();
    assert!(matches!(denied_err, HostError::Runtime(_)));

    // Silence unused import warning by verifying `ReadEnv::NAME == "Read-Env"`.
    assert_eq!(<ReadEnv as kikkoscript::EffectType>::NAME, "Read-Env");

    let _ = fs::remove_dir_all(&sandbox_base);
}

#[test]
fn named_recursive_types_and_match_exhaustiveness() {
    use kikkoscript::{compile_with_prelude_checked, typecheck, typecheck_with_prelude};

    // 1. Parametric recursive ADT (`Tree a`), first-class constructor `Leaf`,
    //    multi-line `Json` ADT, mutually recursive ADTs, and transparent aliases!
    let src = r#"
type Tree a =
    | Leaf a
    | Branch [Tree a]

type Json =
    | J-Null
    | J-Bool Bool
    | J-Int Int
    | J-Str String
    | J-Arr [Json]
    | J-Obj [(String, Json)]

type Expr =
    | E-Num Int
    | E-Run Stmt

type Stmt =
    | S-Expr Expr
    | S-Done

type Point = { x: Int, y: Int }
type Pair a = (a, a)

tree-sum = (t: Tree Int) -> match t {
    | Leaf n    -> n
    | Branch xs -> reduce (0, (acc, child) -> acc + tree-sum child, xs)
}

tree-map = (f, t) -> match t {
    | Leaf v    -> Leaf (f v)
    | Branch xs -> Branch (map (child -> tree-map (f, child), xs))
}

json-nodes = (j: Json) -> match j {
    | J-Null     -> 1
    | J-Bool _   -> 1
    | J-Int _    -> 1
    | J-Str _    -> 1
    | J-Arr xs   -> 1 + reduce (0, (acc, item) -> acc + json-nodes item, xs)
    | J-Obj kvs  -> 1 + reduce (0, (acc, pair) -> { (_, v) = pair; acc + json-nodes v }, kvs)
}

eval-expr = e -> match e {
    | E-Num n -> n
    | E-Run s -> eval-stmt s
}

eval-stmt = s -> match s {
    | S-Expr e -> eval-expr e
    | S-Done   -> 0
}

add-point = (p: Point) -> p.x + p.y
swap-pair = (p: Pair a) -> { (l, r) = p; (r, l) }

leaves = map (Leaf, [1, 2, 3])
sample-tree = Branch [Leaf 10, Branch leaves]
doubled-tree = tree-map (n -> n * 2, sample-tree)

sample-json = J-Obj [
    ("ok", J-Bool True),
    ("items", J-Arr [J-Null, J-Int 7, J-Str "hi"]),
]

(
    tree-sum sample-tree,
    tree-sum doubled-tree,
    json-nodes sample-json,
    eval-expr (E-Run (S-Expr (E-Num 99))),
    eval-expr (E-Run S-Done),
    add-point { x: 3, y: 4 },
    swap-pair (1, 2),
)
"#;
    let (closure, inferred) = compile_with_prelude_checked(Source::source(src))
        .expect("recursive types & exhaustive matches should typecheck");
    assert!(closure.lambda.verify());
    assert_eq!(inferred.to_string(), "(Int, Int, Int, Int, Int, Int, (Int, Int))");
    assert_eq!(
        run(closure).unwrap(),
        Data::Tuple(vec![
            Data::Integer(16),
            Data::Integer(32),
            Data::Integer(6),
            Data::Integer(99),
            Data::Integer(0),
            Data::Integer(7),
            Data::Tuple(vec![Data::Integer(2), Data::Integer(1)]),
        ])
    );

    // Heterogeneous Tree rejected statically:
    assert!(typecheck(Source::source(
        "type Tree a = | Leaf a | Branch [Tree a]\nBranch [Leaf 1, Leaf \"oops\"]\n"
    ))
    .is_err());

    // Cyclic type alias rejected cleanly:
    let cyclic = typecheck(Source::source("type Loop = Loop\nx: Loop = 1\n"))
        .expect_err("cyclic alias must fail");
    assert!(
        cyclic.to_string().contains("Cyclic type alias"),
        "expected cyclic alias diagnostic, got:\n{}",
        cyclic
    );

    // 2. Compile-time exhaustiveness checks with concrete counterexamples:
    let bool_err = typecheck(Source::source("match True { | True -> 1 }"))
        .expect_err("missing False arm must fail");
    assert!(
        bool_err.to_string().contains("Non-exhaustive match")
            && bool_err.to_string().contains("False"),
        "got:\n{}",
        bool_err
    );

    let adt_err = typecheck(Source::source(
        "type Tree a = | Leaf a | Branch [Tree a]\nf = t -> match t { | Leaf x -> x }\n",
    ))
    .expect_err("missing Branch arm must fail");
    assert!(
        adt_err.to_string().contains("Non-exhaustive match")
            && adt_err.to_string().contains("Branch _"),
        "got:\n{}",
        adt_err
    );

    let nested_adt_err = typecheck(Source::source(
        "type Tree a = | Leaf a | Branch [Tree a]\nf = t -> match t { | Leaf True -> 1 | Branch _ -> 0 }\n",
    ))
    .expect_err("missing Leaf False must fail");
    assert!(
        nested_adt_err.to_string().contains("Leaf False"),
        "got:\n{}",
        nested_adt_err
    );

    let list_err = typecheck(Source::source("f = xs -> match xs { | [] -> 0 | [x] -> x }"))
        .expect_err("missing [_, _, .._] must fail");
    assert!(
        list_err.to_string().contains("[_, _, .._]"),
        "got:\n{}",
        list_err
    );

    let tuple_err = typecheck(Source::source(
        "f = p -> match p { | (True, True) -> 1 | (True, False) -> 2 | (False, False) -> 3 }",
    ))
    .expect_err("missing (False, True) must fail");
    assert!(
        tuple_err.to_string().contains("(False, True)"),
        "got:\n{}",
        tuple_err
    );

    let rec_err = typecheck(Source::source("f = r -> match r { | { ok: True } -> 1 }"))
        .expect_err("missing { ok: False } must fail");
    assert!(
        rec_err.to_string().contains("{ ok: False }"),
        "got:\n{}",
        rec_err
    );

    let int_err = typecheck(Source::source("f = n -> match n { | 0 -> \"zero\" | 1 -> \"one\" }"))
        .expect_err("infinite Int match without wildcard must fail");
    assert!(
        int_err.to_string().contains("Non-exhaustive match"),
        "got:\n{}",
        int_err
    );

    // 3. Compile-time redundancy / unreachable arm checks:
    for (label, bad_src) in [
        ("arm after wildcard", "match 5 { | _ -> 1 | 5 -> 2 }"),
        ("duplicate Bool", "match True { | True -> 1 | True -> 2 | False -> 3 }"),
        ("duplicate Int literal", "match 1 { | 1 -> \"a\" | 1 -> \"b\" | _ -> \"c\" }"),
        (
            "narrow list after cons",
            "f = xs -> match xs { | [] -> 0 | [h, .._] -> h | [only] -> only }",
        ),
        (
            "duplicate ADT arm",
            "type Box a = | Wrap a\nf = b -> match b { | Wrap x -> x | Wrap _ -> 0 }\n",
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
# 1. Immutable Maps with inline type annotations & aliasing CoW safety
m1: Map String Int = map-from [("a", 1), ("b", 2)]
m2 = map-assoc (m1, "c", 3)
m3 = map-dissoc (m2, "a")
m4 = map-merge (m3, map-from [("b", 20), ("d", 4)])
m5 = map-update (m4, "b", 0, n -> n + 5)
m6 = map-select-keys (m5, ["b", "d", "missing"])
m7 = map-filter (entry -> { (_, v) = entry; v >= 10 }, m5)

# Compound structural keys (tuples & records) with universal structural equality!
coord-a = map-assoc (map-empty (), (1, "north"), 100)
coord-b = map-from [((1, "north"), 100)]
same-coord-map = coord-a == coord-b

# 2. Immutable Sets with algebraic set operations & structural equality
s1: Set Int = set-from [3, 1, 2, 2, 3]
s2 = set-conj (s1, 4)
s3 = set-disj (s2, 1)
s-other = set-from [3, 4, 5]
s-union = set-union (s3, s-other)
s-inter = set-intersect (s3, s-other)
s-diff = set-diff (s3, s-other)

# 3. Vaporized scale test: 5,000-entry Map and 5,000-element Set built via TCO
build-map = (n, acc) -> if n == 0 {
    acc
} else {
    build-map (n - 1, map-assoc (acc, n, n * 2))
}
big-map = build-map (5000, map-empty ())

build-set = (n, acc) -> if n == 0 {
    acc
} else {
    build-set (n - 1, set-conj (acc, n))
}
big-set = build-set (5000, set-empty ())

# 4. Built-ins are 100% shadowable inside lexical closure scopes
shadowed = (() -> {
    map-count = n -> n + 100
    map-count 5
}) ()

(
    map-count m1,
    map-has (m1, "c"),
    map-get (m5, "b"),
    map-get (m5, "nope"),
    map-keys m6,
    map-vals m6,
    map-entries m7,
    same-coord-map,
    set-to-list s1,
    set-to-list s-union,
    set-to-list s-inter,
    set-to-list s-diff,
    set-is-subset (s-inter, s-union),
    s-union == set-from [2, 3, 4, 5],
    map-count big-map,
    map-get-or (big-map, 2500, -1),
    set-count big-set,
    set-has (big-set, 4999),
    shadowed,
)
"#;
    let (closure, _) =
        compile_with_prelude_checked(Source::source(src)).expect("Map/Set program must typecheck");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::Tuple(vec![
            Data::Integer(2),
            Data::Boolean(false),
            Data::Label("Some".into(), Box::new(Data::Integer(25))),
            Data::Label("None".into(), Box::new(Data::Unit)),
            Data::list(vec![Data::String("b".into()), Data::String("d".into())]),
            Data::list(vec![Data::Integer(25), Data::Integer(4)]),
            Data::list(vec![Data::Tuple(vec![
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
        "m = map-from [(\"a\", 1)]\nmap-assoc (m, 99, 2)\n"
    ))
    .is_err());
    assert!(typecheck(Source::source(
        "s = set-from [1, 2]\nset-conj (s, \"oops\")\n"
    ))
    .is_err());

    // Direct Rust Host + Inject round-trip for BTreeMap and BTreeSet!
    let mut host = Host::new();
    let rust_map: BTreeMap<String, i64> = host
        .eval_str_as("map-from [(\"port\", 8080), (\"workers\", 4)]")
        .unwrap();
    assert_eq!(rust_map.get("port"), Some(&8080));
    assert_eq!(rust_map.get("workers"), Some(&4));

    let rust_set: BTreeSet<i64> = host
        .eval_str_as("set-union (set-from [1, 2], set-from [2, 3])")
        .unwrap();
    assert_eq!(rust_set, [1, 2, 3].into_iter().collect());
}

#[test]
fn defer_cleanup_on_normal_return_errors_restarts_and_aborted_continuations() {
    use kikkoscript::{compile_with_prelude_checked, Host};

    // 1. LIFO order on normal function return + tail-position safety (defer runs
    //    AFTER the returned expression/callee completes, not before!) + root defer
    //    + effectful `defer` emitting `Write` to the Rust Host!
    let mut out = Vec::new();
    let val: (i64, String, i64, String) = {
        let mut host = Host::new().with_io(&mut out);
        let src = r#"
effect Write

# Normal return LIFO order (including tail-call expression inside function!)
work = () -> {
    defer (Write "work-1,")
    defer (Write "work-2,")
    Write "work-body,"
    10
}
work-res = work ()

# Aborting `handle` arm (never calls `resume`): inner `defer`s MUST still run LIFO!
aborted = handle {
    defer (Write "handle-outer,")
    inner = () -> {
        defer (Write "handle-inner,")
        raise (Boom "stop")
        Write "unreachable,"
    }
    inner ()
} {
    | Boom msg -> {
        Write "handler-arm,"
        msg
    }
}

# `invoke-restart` drops the suspended inner fiber: inner `defer` runs BEFORE
# the restart recovery arm executes!
restarted = handle {
    restart {
        defer (Write "restart-defer,")
        raise (Need-Fix 1)
    } {
        | recover v -> {
            Write "restart-arm,"
            v + 40
        }
    }
} {
    | Need-Fix n -> invoke-restart ("recover", n + 1)
}

# Resuming continuation normally runs `defer` only once at normal exit!
resumed = handle {
    defer (Write "resumed-defer,")
    v = handle (raise (Ask-Val ())) {
        | Ask-Val () -> resume "ok"
    }
    Write "resumed-after,"
    v
} {
    | Condition _ -> "unexpected"
}

defer (Write "root-defer")
(work-res, aborted, restarted, resumed)
"#;
        let raw = host.eval_str(src).expect("defer script must succeed");
        match raw {
            Data::Tuple(items) => {
                assert_eq!(items.len(), 4);
                (
                    i64::deserialize(items[0].clone()).unwrap(),
                    String::deserialize(items[1].clone()).unwrap(),
                    i64::deserialize(items[2].clone()).unwrap(),
                    String::deserialize(items[3].clone()).unwrap(),
                )
            }
            other => panic!("expected 4-tuple, got {:?}", other),
        }
    };

    assert_eq!(val, (10, "stop".into(), 42, "ok".into()));
    assert_eq!(
        String::from_utf8(out).unwrap(),
        "work-body,work-2,work-1,\
         handler-arm,handle-inner,handle-outer,\
         restart-defer,restart-arm,\
         resumed-after,resumed-defer,\
         root-defer"
    );

    // 2. Runtime error unwind still runs registered `defer` cleanups LIFO!
    let mut err_out = Vec::new();
    let err_res = {
        let mut host = Host::new().with_io(&mut err_out);
        host.eval_str(
            r#"
effect Write
f = () -> {
    defer (Write "err-1,")
    defer (Write "err-2,")
    1 / 0
}
f ()
"#,
        )
    };
    assert!(err_res.is_err(), "division by zero must still fail");
    assert_eq!(String::from_utf8(err_out).unwrap(), "err-2,err-1,");

    // 3. Static effect-row tracking: effects inside `defer` are tracked on the
    //    enclosing function's effect row!
    let (_, inferred) = compile_with_prelude_checked(Source::source(
        "effect Close\nf = () -> { defer (Close ()); 1 }\nf\n",
    ))
    .unwrap();
    assert!(
        inferred.to_string().contains("Close"),
        "expected Close effect in inferred type, got: {}",
        inferred
    );
}

#[test]
fn string_primitives_and_source_formatter() {
    let src = r#"
greeting = "  Hello, 世界!  "
trimmed = str-trim greeting
parts = str-split ("alpha,beta,gamma", ",")
joined = str-join (" | ", parts)
replaced = str-replace ("kikko-beta-v1", "beta", "stable")
chars = str-chars "AλZ"
sliced = str-slice ("héllo-world", 1, 5)
clamped = str-slice ("abc", -5, 99)
empty-slice = str-slice ("abc", 3, 1)
lines = str-lines "one\ntwo\nthree"
words = str-words "  foo   bar  baz  "
rep = str-repeat ("ab", 3)

(
    str-len "héllo",
    trimmed,
    joined,
    str-contains ("kikkoscript", "script"),
    str-starts-with ("kikko-core", "kikko"),
    str-ends-with ("main.kk", ".kk"),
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
        Data::Tuple(vec![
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
        typecheck_with_prelude(Source::source("str-join (\", \", [1, 2])")).is_err(),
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
fn open_protocols_adt_dispatch_lifecycle_and_conditions() {
    // 1. Primitives, recursive ADTs, higher-order `map`, cross-module extend,
    //    `Any` fallback, and recoverable `Protocol-Not-Implemented` condition!
    let src = r#"
type Tree a =
    | Leaf a
    | Branch [Tree a]

fmt-mod = mod {
    protocol Describe = {
        describe: a -> String
    }

    extend Int with Describe {
        describe = n -> "Int(" + to-string n + ")"
    }

    extend String with Describe {
        describe = s -> "Str(" + s + ")"
    }
}

use fmt-mod.{Describe, describe}

extend Tree with Describe {
    describe = node -> match node {
        | Leaf v -> "Leaf(" + to-string v + ")"
        | Branch kids -> "Branch[" + str-join (", ", map (describe, kids)) + "]"
    }
}

# Built-in function used directly as protocol implementation
extend Bool with Describe {
    describe = to-string
}

# Wildcard `Any` fallback on a separate protocol
protocol Tag-Name = {
    tag-name: a -> String
}
extend Int with Tag-Name {
    tag-name = _ -> "int"
}
extend Any with Tag-Name {
    tag-name = _ -> "other"
}

tree = Branch [Leaf 1, Branch [Leaf 2, Leaf 3]]

# Missing implementation raises recoverable `Protocol-Not-Implemented` condition
recovered = handle (describe 3.5) {
    | Protocol-Not-Implemented { protocol: p, method: m, tag: t } ->
        resume (p + "." + m + ":" + t)
}

(
    describe 42,
    describe "kikko",
    describe True,
    describe tree,
    map (describe, [1, 2]),
    tag-name 99,
    tag-name "hello",
    recovered,
)
"#;
    let (closure, _) = compile_with_prelude_checked(Source::source(src))
        .expect("protocol program should typecheck");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::Tuple(vec![
            Data::String("Int(42)".into()),
            Data::String("Str(kikko)".into()),
            Data::String("True".into()),
            Data::String("Branch[Leaf(1), Branch[Leaf(2), Leaf(3)]]".into()),
            Data::list(vec![
                Data::String("Int(1)".into()),
                Data::String("Int(2)".into()),
            ]),
            Data::String("int".into()),
            Data::String("other".into()),
            Data::String("Describe.describe:Float".into()),
        ])
    );

    // 2. Mini Integrant-style `Lifecycle` protocol paired with `defer` and `Write`!
    let mut out = Vec::new();
    let port = {
        let mut host = Host::new().with_io(&mut out);
        let lifecycle_src = r#"
effect Write

protocol Lifecycle = {
    start: a -> a
    stop: a -> ()
}

extend Db-Pool with Lifecycle {
    start = Db-Pool cfg -> {
        Write ("start:db:" + cfg.url + ",")
        Db-Pool { ..cfg, connected: True }
    }
    stop = Db-Pool cfg -> Write ("stop:db:" + cfg.url + ",")
}

extend Http-Server with Lifecycle {
    start = Http-Server cfg -> {
        Write ("start:http:" + to-string cfg.port + ",")
        Http-Server { ..cfg, listening: True }
    }
    stop = Http-Server cfg -> Write ("stop:http:" + to-string cfg.port + ",")
}

boot = () -> {
    db = start (Db-Pool { url: "pg://local", connected: False })
    defer (stop db)
    srv = start (Http-Server { port: 8080, listening: False })
    defer (stop srv)
    match srv {
        | Http-Server cfg -> cfg.port
    }
}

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

    // 3. Static type-checker rejections for invalid `protocol` / `extend` usage.
    assert!(
        typecheck_with_prelude(Source::source(
            "protocol P = { f: a -> String }\nextend Int with P { g = x -> \"no\" }\n"
        ))
        .is_err(),
        "unknown protocol method in extend must be rejected"
    );
    assert!(
        typecheck_with_prelude(Source::source(
            "protocol P = { f: a -> String, g: a -> Int }\nextend Int with P { f = x -> \"ok\" }\n"
        ))
        .is_err(),
        "missing required protocol method in extend must be rejected"
    );
    assert!(
        typecheck_with_prelude(Source::source(
            "protocol P = { f: a -> String }\nextend Int with P { f = n -> n + 1 }\n"
        ))
        .is_err(),
        "wrong return type in protocol extend must be rejected"
    );
    assert!(
        typecheck_with_prelude(Source::source(
            "protocol P = { id-self: a -> a }\nextend Db-Pool with P { id-self = Db-Pool _ -> Http-Server 1 }\n"
        ))
        .is_err(),
        "mismatched nominal tag return type in a -> a method must be rejected"
    );
    assert!(
        typecheck_with_prelude(Source::source(
            "type Color = | Red | Blue\nprotocol P = { show: a -> String }\nextend Color with P { show = c -> match c { | Red -> \"r\" } }\n"
        ))
        .is_err(),
        "non-exhaustive ADT match inside protocol extend must be rejected"
    );

    // 4. Incremental `Session` persistence across separate prompts!
    let mut session = Session::with_prelude().unwrap();
    session
        .eval_str("protocol Render = { render: a -> String }")
        .unwrap();
    session
        .eval_str("extend Int with Render { render = n -> \"#\" + to-string n }")
        .unwrap();
    assert_eq!(
        session.eval_str("render 7").unwrap(),
        Data::String("#7".into())
    );
}
