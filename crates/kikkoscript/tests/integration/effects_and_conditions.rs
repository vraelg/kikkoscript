//! Integration tests for algebraic effects, delimited continuations, Lisp conditions/restarts, defer, prelude, and REPL sessions.
use std::path::PathBuf;

use kikkoscript::*;

#[test]
fn algebraic_effects_write_show_and_choice() {
    let src = r#"
effect Write
effect Show
effect Choice

println = item -> do
    string = Show item ~ "\n"
    Write string
end

fib = n -> do
    branch = Choice (n <= 1, () -> n, () -> fib (n - 1) + fib (n - 2))
    branch ()
end

result = fib 10
println result
result
"#;
    let closure = compile(Source::source(src)).expect("should compile");
    let mut output = Vec::new();
    let value = run_with_handler(closure, |mut eff| {
        kernel::handle_io(&mut eff, &mut output)
            .map(|r| r.map_err(|e| e.to_string()))
            .unwrap_or_else(|| Err(format!("Unhandled effect `{}`", eff.name())))
    })
    .expect("should execute effects");

    assert_eq!(value, Data::Integer(55));
    assert_eq!(String::from_utf8(output).unwrap(), "55\n");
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

;; Resuming + fallible payload patterns
res_ask = handle (Ask 0 + Ask 5) with k do
    | Ask 0 -> k.resume 100
    | Ask n -> k.resume (n * 2)
end

;; Aborting handler (try/catch style)
res_abort = handle (Fail "boom" + 999) with do
    | Fail msg -> "caught: " ~ msg
end

;; Mocking `Write` purely in-language with stateful log accumulation
mut log = []
res_log = handle do
    Write "hello "
    Write "world"
    42
end with k do
    | Write msg -> do
        log := [..log, msg]
        k.resume ()
    end
end

;; Deep post-processing handler: each `Bump ()` resumes with 10 and adds 1 on return
res_post = handle (Bump () + Bump ()) with k do
    | Bump () -> k.resume 10 + 1
end

;; Scoped nominal `EffectId` isolation across modules AND functor instances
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
res_scoped = handle do
    handle (m1.get () + m2.get ()) with k do
        | m1.Read () -> k.resume 10
    end
end with k do
    | m2.Read () -> k.resume 32
end

make_cell = () -> module do
    @pub { Get, get }
    effect Get
    get = () -> Get ()
end
c1 = make_cell ()
c2 = make_cell ()
res_gen_id = handle do
    handle (c1.get () * c2.get ()) with k do
        | c1.Get () -> k.resume 6
    end
end with k do
    | c2.Get () -> k.resume 7
end

;; First-class generator coroutine by capturing `k.resume` in a closure.
gen = () -> do
    Yield 10
    Yield 20
    Yield 30
end
collect = step -> match step do
    | Done ()          -> []
    | Next (val, next) -> [val, ..(collect (next ()))]
end
first_step = handle do
    gen ()
    Done ()
end with k do
    | Yield x -> Next (x, -> k.resume ())
end
yielded = collect first_step

(res_ask, res_abort, res_log, log, res_post, res_scoped, res_gen_id, yielded)
"#;
    let closure = compile(Source::source(src)).expect("handle expressions should compile");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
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

    // 2. Nested forwarding through inner `handle` -> outer `handle` -> Rust host `Write`
    let src_nested_host = r#"
effect Write
effect Log
effect Ask

mut logs = []
val = handle do
    handle do
        Write "host:"
        Log "inner"
        a = Ask ()
        Write "done"
        a + 1
    end with k do
        | Ask () -> k.resume 41
    end
end with k do
    | Log msg -> do
        logs := [..logs, msg]
        k.resume ()
    end
end
(val, logs)
"#;
    let closure = compile(Source::source(src_nested_host)).unwrap();
    let mut host_out = Vec::new();
    let got = run_with_handler(closure, |mut eff| {
        kernel::handle_io(&mut eff, &mut host_out)
            .map(|r| r.map_err(|e| e.to_string()))
            .unwrap_or_else(|| Err(format!("Unhandled effect `{}`", eff.name())))
    })
    .unwrap();
    assert_eq!(
        got,
        Data::tuple(vec![
            Data::Integer(42),
            Data::list(vec![Data::String("inner".into())]),
        ])
    );
    assert_eq!(String::from_utf8(host_out).unwrap(), "host:done");

    // 3. 10,000 tail-resumptive effects run in O(1) stack space via TCO
    let src_tco_eff = r#"
effect Tick
count = n -> if n == 0 do
    0
else
    Tick ()
    count (n - 1)
end
mut ticks = 0
handle count 10000 with k do
    | Tick () -> do
        ticks := ticks + 1
        k.resume ()
    end
end
ticks
"#;
    let closure = compile(Source::source(src_tco_eff)).unwrap();
    assert!(closure.lambda.verify());
    assert_eq!(run(closure).unwrap(), Data::Integer(10000));

    // 4. Invoking a one-shot continuation twice raises a clean runtime Trace
    let src_double_resume = r#"
effect Ping
handle (Ping ()) with k do
    | Ping () -> do
        r = k.resume
        r ()
        r ()
    end
end
"#;
    let err = run(compile(Source::source(src_double_resume)).unwrap())
        .expect_err("double-resume must raise Trace");
    assert!(err.to_string().contains("already been invoked"));
}

#[test]
fn conditions_system_restarts_policies_and_introspection() {
    // Classic Common Lisp three-role log parser:
    //   - `parse-entry` detects bad entries and offers `:use-value` + `:skip-entry` restarts
    //   - `parse-all` wraps the batch and offers an outer `:abort-batch` restart
    //   - High-level callers choose completely different recovery policies without
    //     touching either low-level function.
    let src = r#"
record Entry-Err = { raw :: String }

parse-entry = raw -> restart do
    match raw do
        | "10" -> Ok 10
        | "30" -> Ok 30
        | other -> raise :malformed-entry (Entry-Err { raw = other })
    end
end with do
    | :use-value v -> Ok v
    | :skip-entry  -> Skipped
end

parse-all = items -> restart do
    loop = xs -> match xs do
        | [] -> []
        | [head, ..tail] -> [parse-entry head] ++ loop tail
    end
    loop items
end with do
    | :abort-batch reason -> [Aborted reason]
end

entries = ["10", "bad", "30"]

;; Policy 1: substitute a fallback value via parameterized keyword restart
with-fallback = handle (parse-all entries) with k do
    | raise :malformed-entry _ -> k.restart :use-value 0
end

;; Policy 2: skip malformed entries via payloadless keyword restart
with-skip = handle (parse-all entries) with k do
    | raise :malformed-entry _ -> k.restart :skip-entry ()
end

;; Policy 3: abort the entire batch via the outer `parse-all` restart
with-abort = handle (parse-all entries) with k do
    | raise :malformed-entry (Entry-Err { raw = r }) -> k.restart :abort-batch r
end

;; Policy 4: dynamically inspect active restarts (innermost first)
mut observed-restarts = []
mut has-skip = false
mut has-nope = true
with-introspect = handle (parse-all entries) with k do
    | raise :malformed-entry _ -> do
        observed-restarts := k.restarts
        has-skip := k.has-restart :skip-entry
        has-nope := k.has-restart :does-not-exist
        if k.has-restart :use-value do
            k.restart :use-value 99
        else
            k.restart :skip-entry ()
        end
    end
end

;; Policy 5: handler-case style direct abort (omit `with k` completely)
with-direct-abort = handle (parse-all entries) with do
    | raise :malformed-entry (Entry-Err { raw = r }) -> Failed r
end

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
        Data::tuple(vec![
            Data::list(vec![
                Data::label("Ok", Data::Integer(10)),
                Data::label("Ok", Data::Integer(0)),
                Data::label("Ok", Data::Integer(30)),
            ]),
            Data::list(vec![
                Data::label("Ok", Data::Integer(10)),
                Data::label("Skipped", Data::Unit),
                Data::label("Ok", Data::Integer(30)),
            ]),
            Data::list(vec![Data::label("Aborted", Data::String("bad".into()))]),
            Data::list(vec![
                Data::keyword("use-value"),
                Data::keyword("skip-entry"),
                Data::keyword("abort-batch"),
            ]),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::list(vec![
                Data::label("Ok", Data::Integer(10)),
                Data::label("Ok", Data::Integer(99)),
                Data::label("Ok", Data::Integer(30)),
            ]),
            Data::label("Failed", Data::String("bad".into())),
        ])
    );
}

#[test]
fn conditions_decline_observation_warnings_and_effect_isolation() {
    // 1. Non-unwinding observation with `decline ()` across an unrelated
    //    intermediate `effect Ask` handler preserves all live restarts.
    let src_decline = r#"
effect Ask
record Seen-Err = { seen :: Int }

mut audit-log = []
result = handle (
    handle (
        handle (
            restart do
                base = Ask ()
                val = raise :bad-input (Seen-Err { seen = base })
                base + val
            end with do
                | :use-value v -> v + 100
            end
        ) with k do
            | Ask () -> k.resume 7
        end
    ) with k do
        | raise :bad-input (Seen-Err { seen = s }) -> do
            audit-log := audit-log ++ [s]
            k.decline ()
        end
    end
) with k do
    | raise :bad-input (Seen-Err { seen = s }) -> k.restart :use-value (s * 2)
end

;; Non-tail `k.decline ()` also wraps the resumed result cleanly
wrapped = handle (
    handle (
        restart (raise :step 5) with do
            | :use-value v -> v
        end
    ) with k do
        | raise :step _ -> (k.decline ()) + 1000
    end
) with k do
    | raise :step n -> k.restart :use-value (n * 2)
end

(audit-log, result, wrapped)
"#;
    let closure = compile(Source::source(src_decline)).expect("decline program should compile");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::list(vec![Data::Integer(7)]),
            Data::Integer(114),
            Data::Integer(1010),
        ])
    );

    // 2. Advisory `warn`, `| warn w -> ...`, strict-warnings promotion,
    //    and `| raise c -> ...` catch-all isolated from lexical `effect Ask`.
    let src_warnings = r#"
effect Ask
record Dep-Info = { api :: String }

;; Unhandled warning auto-resumes with ()
unhandled-warn = do
    warn :deprecated (Dep-Info { api = "v1" })
    42
end

;; `| warn w -> ...` intercepts warnings while leaving `raise` untouched
mut seen-warnings = []
warning-filter = handle (
    handle do
        warn :deprecated (Dep-Info { api = "old-fn" })
        raise :serious 9
    end with k do
        | warn w -> do
            seen-warnings := seen-warnings ++ [w]
            k.resume ()
        end
    end
) with k do
    | raise :serious n -> k.resume (n * 2)
end

;; Strict warnings mode: promote `warn` to a serious `raise` condition
strict-warnings = handle (
    handle do
        warn :deprecated (Dep-Info { api = "strict-api" })
        999
    end with do
        | warn w -> raise w
    end
) with do
    | raise :deprecated (Dep-Info { api = name }) -> name
end

;; `| raise c -> ...` catches any condition without swallowing `effect Ask`
catch-all = handle (
    handle do
        a = Ask ()
        b = raise :custom-err a
        a + b
    end with k do
        | raise c -> match c do
            | (:custom-err, n) -> k.resume (n * 10)
            | _ -> k.decline ()
        end
    end
) with k do
    | Ask () -> k.resume 3
end

(unhandled-warn, seen-warnings, warning-filter, strict-warnings, catch-all)
"#;
    let closure = compile(Source::source(src_warnings)).expect("warnings program should compile");
    assert!(closure.lambda.verify());
    let mut dep_fields = std::collections::BTreeMap::new();
    dep_fields.insert("api".into(), Data::String("old-fn".into()));
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::Integer(42),
            Data::list(vec![Data::tuple(vec![
                Data::keyword("deprecated"),
                Data::record(dep_fields),
            ])]),
            Data::Integer(18),
            Data::String("strict-api".into()),
            Data::Integer(33),
        ])
    );
}

#[test]
fn conditions_builtin_vm_recovery_and_rust_host_restarts() {
    // 1. Built-in recoverable VM conditions: :std/zero-div (/, rem, mod), :std/missing-field, :std/match-fail
    let src_builtin = r#"
record Host = { host :: String }
div-rec = handle (10 / 0 + 5) with k do
    | raise :std/zero-div info if info.op == "/" -> k.resume info.dividend
end
rem-rec = handle (10 rem 0) with k do
    | raise :std/zero-div info if info.op == "rem" -> k.resume 0
end
fdiv-rec = handle (10.0 / 0.0) with k do
    | raise :std/zero-div _ -> k.resume 1.5
end
field-rec = handle (Host { host = "localhost" }.port) with k do
    | raise :std/missing-field info if info.field == "port" -> k.resume 8080
end
match-rec = handle (match Some 7 do | None -> 0 end) with k do
    | raise :std/match-fail info -> match info.value do
        | Some n -> k.resume (n * 100)
        | _ -> k.resume 0
    end
end
(div-rec, rem-rec, fdiv-rec, field-rec, match-rec)
"#;
    let closure = compile(Source::source(src_builtin)).expect("builtin recovery should compile");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::Integer(15),
            Data::Integer(0),
            Data::rat(Rat::new(3, 2).unwrap()),
            Data::Integer(8080),
            Data::Integer(700),
        ])
    );

    // 2. Unhandled condition inside `restart` reports descriptive message + available restarts
    let err_unhandled = run(compile(Source::source(
        r#"
restart (10 / 0) with do
    | :use-value v -> v
    | :use-zero    -> 0
end
"#,
    ))
    .unwrap())
    .expect_err("unhandled :std/zero-div must error");
    let err_msg = err_unhandled.to_string();
    assert!(
        err_msg.contains(":std/zero-div")
            && err_msg.contains(":use-value")
            && err_msg.contains(":use-zero"),
        "expected :std/zero-div with available restarts, got:\n{}",
        err_msg
    );

    // 3. Rust host interactive restart recovery across an OS thread boundary.
    let src_host = r#"
record Config-Key = { key :: String }
restart do
    restart do
        raise :config-missing (Config-Key { key = "port" })
    end with do
        | :use-value v -> v
    end
end with do
    | :use-default -> 3000
end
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
        other => panic!("expected condition, got {:?}", other),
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
handle (raise :oops 1) with k do
    | raise :oops _ -> k.restart :nope 0
end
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
handle (raise :oops 1) with k do
    | raise :oops _ -> do
        a = k.resume 10
        k.decline ()
    end
end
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
;; 1. Plain `=` inside a closure shadows locally and NEVER mutates outer bindings
pi = 2.7
try-shadow = () -> () -> do
    pi = 3.14
    pi
end
inner-pi = try-shadow () ()

;; 2. Same-scope shadowing preserves values captured by earlier closures
x = 1
read-old = () -> x
x = x + 10
read-new = () -> x

;; 3. Type-changing shadowing in the same scope
v = 10
v = "ten"
v = n -> n + 1
v-res = v 41

;; 4. Branch-scoped shadowing in `if` and `match` never leaks out
base = 100
from-if = if true do
    base = 200
    base
else
    300
end
from-match = match Some 5 do
    | Some base -> do
        base = base + 10
        base
    end
    | None -> 0
end

;; 5. Shadowed top-level module bindings export their final value cleanly
shadow-mod = module do
    @pub { val }
    val = 1
    val = val + 41
end

;; 6. Explicit `mut` + `:=` works across closures, `if` branches, and tuple swaps,
;;    while plain `=` in a nested function still shadows instead of mutating.
mut count = 0
inc = () -> do count := count + 1 end
shadow-not-mutate = () -> do
    count = 999
    count
end
inc ()
shadowed-count = shadow-not-mutate ()
if true do count := count + 1 end
mut (a, b) = (10, 20)
(a, b) := (b, a)

;; 7. Idiomatic pure zero-`mut` state via algebraic effects.
effect Get
effect Put

;; Pure state-passing handler (Rich Hickey + Isaac Clayton style, zero `mut`)
with-state = (init, thunk) -> do
    runner = handle do
        res = thunk ()
        s -> (res, s)
    end with k do
        | Get () -> s -> (k.resume s) s
        | Put s2 -> _ -> (k.resume ()) s2
    end
    runner init
end

state-result = with-state (10, () -> do
    first = Get ()
    Put (first * 2)
    second = Get ()
    Put (second + 5)
    first + second
end)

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
        Data::tuple(vec![
            Data::rat(Rat::new(157, 50).unwrap()),
            Data::rat(Rat::new(27, 10).unwrap()),
            Data::Integer(1),
            Data::Integer(11),
            Data::Integer(42),
            Data::Integer(100),
            Data::Integer(200),
            Data::Integer(15),
            Data::Integer(42),
            Data::Integer(2),
            Data::Integer(999),
            Data::tuple(vec![Data::Integer(20), Data::Integer(10)]),
            Data::tuple(vec![Data::Integer(30), Data::Integer(25)]),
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
    let err_closure = compile(Source::source("x = 1\nf = () -> do x := 2 end\nf ()"))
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
fn standard_prelude_lists_conditions_state_and_macros() {
    let src = r#"
;; Short-circuiting infix `and` / `or` & prelude macros (must NOT trigger 1 / 0)
sc-and = false and (1 / 0 == 0)
sc-or  = true or (1 / 0 == 0)
w-val  = when true do 7 end
u-val  = unless false do 8 end

;; Combinators & tail-recursive immutable list ops (Curried Data-Last)
nums = range 1 6
evens-doubled = nums |> filter (x -> x mod 2 == 0) |> map (x -> x * 2)
sum = reduce (acc x -> acc + x) 0 nums
right-diff = reduce-right (x acc -> x - acc) 0 [1, 2, 3]
flat = flat-map (x -> [x, x * 10]) [1, 2]
found = find (x -> x > 3) nums
zipped = zip (take 2 nums) (drop 3 nums)
composed = compose (x -> x + 1) (x -> x * 2) 10

;; Condition-first partial accessors & restarts
h-ok = first nums
t-ok = rest [10, 20, 30]
a-ok = nth 2 [10, 20, 30]
h-fallback = with-default 99 (() -> first [])
a-fallback = with-default (-1) (() -> nth 9 [1, 2])
u-fallback = with-default "safe" (() -> unwrap None)
err-caught = match try-condition (() -> unwrap (Err "boom")) do
    | Err (:std/unwrap-err, Unwrap-Err-Cond { error = e, .. }) -> e
    | _ -> "unexpected"
end

;; Warning combinators
(warn-res, warn-list) = collect-warnings (() -> do
    warn :deprecated "old-a"
    warn :deprecated "old-b"
    123
end)
strict-res = match try-condition (() -> strict-warnings (() -> do
    warn :old 1
    0
end)) do
    | Err (:old, n) -> n
    | _ -> -1
end

;; Pure algebraic State combinator (zero `mut`)
state-res = run-state 10 (() -> do
    a = get-state ()
    modify-state (s -> s * 3)
    b = get-state ()
    put-state (b + 1)
    a + b
end)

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
    composed,
    count nums,
    any (x -> x == 4) nums,
    all (x -> x > 0) nums,
    h-ok,
    t-ok,
    a-ok,
    h-fallback,
    a-fallback,
    u-fallback,
    err-caught,
    warn-res,
    count warn-list,
    strict-res,
    state-res,
)
"#;
    let closure = kikkoscript::compile_with_prelude(Source::source(src))
        .expect("prelude program should compile");
    assert!(closure.lambda.verify());
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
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
            Data::label("Some", Data::Integer(4)),
            Data::list(vec![
                Data::tuple(vec![Data::Integer(1), Data::Integer(4)]),
                Data::tuple(vec![Data::Integer(2), Data::Integer(5)]),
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
            Data::tuple(vec![Data::Integer(40), Data::Integer(31)]),
        ])
    );

    // User diagnostic line numbers must NOT be shifted by prelude source length.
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

    // Multi-file package with prelude: both child modules and main get prelude.
    let util = Module::from_parts(
        Source::new(
            "@pub { sum-evens }\nsum-evens = xs -> xs |> filter (x -> x mod 2 == 0) |> reduce (a b -> a + b) 0\n",
            &PathBuf::from("src/util.kk"),
        ),
        vec![],
    );
    let main_m = Module::from_parts(
        Source::new(
            "use util.{sum-evens}\nwhen true do sum-evens (range 1 7) end\n",
            &PathBuf::from("src/main.kk"),
        ),
        vec![util],
    );
    let pkg = kikkoscript::compile_module_with_prelude(&main_m).unwrap();
    assert!(pkg.lambda.verify());
    assert_eq!(run(pkg).unwrap(), Data::Integer(12));

    // Canonical deduplicated prelude vocabulary (statically typechecked + Vaporized):
    let clj_src = r#"
add = a b -> a + b
add-ten = add 10
always-seven = constantly 7
not-even = complement is-even

nums = range 1 6
odds = remove is-even nums
kept = keep (n -> if is-even n do Some (inc n) else None end) nums
flattened = concat [[1, 2], [3], [4, 5]]
spaced = interpose 0 [1, 2, 3]
branched = if-not (0 == 0) "no" "yes"

(
    add-ten 5,
    always-seven "ignored",
    not-even 3,
    compose inc dec 42,
    count odds,
    first odds,
    rest [10, 20, 30],
    nth 1 kept,
    kept,
    flattened,
    spaced,
    all is-odd odds,
    any (n -> n == 0) spaced,
    sum nums,
    product nums,
    flat-map (n -> [n, dec n]) [2, 3],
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
        Data::tuple(vec![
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
m = module do
    @pub { plus-one, double }
    macro plus-one = [e] -> Form [e, Op "+", Lit 1]
    double = x -> x * 2
end
"#,
        )
        .unwrap();
    session.eval_str("use m.{..}").unwrap();
    assert_eq!(
        session.eval_str("plus-one (double 20)").unwrap(),
        Data::Integer(41)
    );

    // 3. Explicit `mut` persists across prompts, and plain `=` rejects accidental shadowing
    //    with a `:=` hint while explicit `mut` re-declaration succeeds.
    session.eval_str("mut counter = 0").unwrap();
    session.eval_str("counter := counter + 5").unwrap();
    assert_eq!(session.eval_str("counter").unwrap(), Data::Integer(5));
    let shadow_err = session
        .eval_str("counter = 100")
        .expect_err("shadowing `mut counter` with plain `=` must fail with `:=` hint");
    assert!(
        shadow_err.to_string().contains("counter := ..."),
        "expected `:=` hint when shadowing `mut` binding, got: {}",
        shadow_err
    );
    assert_eq!(session.eval_str("counter").unwrap(), Data::Integer(5));
    session.eval_str("mut counter = 100").unwrap();
    session.eval_str("counter := 101").unwrap();
    assert_eq!(session.eval_str("counter").unwrap(), Data::Integer(101));

    // 4. Redefining a recursive function recurses into the NEW definition
    session
        .eval_str("f = n -> if n == 0 do 0 else 1 + f (n - 1) end")
        .unwrap();
    assert_eq!(session.eval_str("f 3").unwrap(), Data::Integer(3));
    session
        .eval_str("f = n -> if n == 0 do 0 else 10 + f (n - 1) end")
        .unwrap();
    assert_eq!(session.eval_str("f 3").unwrap(), Data::Integer(30));

    // 5. Failed prompt leaves session completely uncorrupted
    assert!(session.eval_str("1 + \"bad\"").is_err());
    assert_eq!(session.eval_str("cached + 1").unwrap(), Data::Integer(42));
}

#[test]
fn defer_cleanup_on_normal_return_errors_restarts_and_aborted_continuations() {
    use kikkoscript::{compile_with_prelude_checked, Host};

    // 1. LIFO order on normal function return + tail-position safety (defer runs
    //    AFTER the returned expression/callee completes, not before) + root defer
    //    + effectful `defer` emitting `Write` to the Rust Host.
    let mut out = Vec::new();
    let val: (i64, String, i64, String) = {
        let mut host = Host::new().with_stdout(&mut out);
        let src = r#"
effect Write

;; Normal return LIFO order (including tail-call expression inside function)
work = () -> do
    defer (Write "work-1,")
    defer (Write "work-2,")
    Write "work-body,"
    10
end
work-res = work ()

;; Aborting `handle` arm (never calls `k.resume`): inner `defer`s MUST still run LIFO.
aborted = handle do
    defer (Write "handle-outer,")
    inner = () -> do
        defer (Write "handle-inner,")
        raise :boom "stop"
        Write "unreachable,"
        "unreachable"
    end
    inner ()
end with do
    | raise :boom msg -> do
        Write "handler-arm,"
        if is-string msg do msg else "" end
    end
end

;; `k.restart` drops the suspended inner fiber: inner `defer` runs BEFORE
;; the restart recovery arm executes.
restarted = handle do
    restart do
        defer (Write "restart-defer,")
        raise :need-fix 1
    end with do
        | :recover v -> do
            Write "restart-arm,"
            if is-int v do v + 40 else 0 end
        end
    end
end with k do
    | raise :need-fix n -> k.restart :recover (if is-int n do n + 1 else 0 end)
end

;; Resuming an algebraic effect continuation normally runs `defer` only once at normal exit.
effect Ask-Val
resumed = handle do
    defer (Write "resumed-defer,")
    v = handle (Ask-Val ()) with k do
        | Ask-Val () -> k.resume "ok"
    end
    Write "resumed-after,"
    v
end with do
    | raise _ -> "unexpected"
end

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

    // 2. Runtime error unwind still runs registered `defer` cleanups LIFO.
    let mut err_out = Vec::new();
    let err_res = {
        let mut host = Host::new().with_stdout(&mut err_out);
        host.eval_str(
            r#"
effect Write
f = () -> do
    defer (Write "err-1,")
    defer (Write "err-2,")
    1 / 0
end
f ()
"#,
        )
    };
    assert!(err_res.is_err(), "division by zero must still fail");
    assert_eq!(String::from_utf8(err_out).unwrap(), "err-2,err-1,");

    // 3. Static effect-row tracking: effects inside `defer` are tracked on the
    //    enclosing function's effect row.
    let (_, inferred) = compile_with_prelude_checked(Source::source(
        "effect Close\nf = () -> do\n    defer (Close ())\n    1\nend\nf\n",
    ))
    .unwrap();
    assert!(
        inferred.to_string().contains("Close"),
        "expected Close effect in inferred type, got: {}",
        inferred
    );
}

#[test]
fn structured_concurrency_scope_fork_await_cancel_queue_race_deadlock_and_par_call() {
    use kikkoscript::{compile_with_prelude_checked, Host};

    let src = r#"
use std.concurrency.{..}
effect Write
record Task-Rec = { ok :: Bool, n :: Int }

;; 1. Heterogeneous typed `fork`/`await` + deterministic round-robin `yield`
;;    + outer host `Write` effect bubbling right through `scope`
mut interleave = []
hetero = scope (s -> do
    t-int = fork s (() -> do
        interleave := [..interleave, "A1"]
        yield s
        interleave := [..interleave, "A2"]
        Write "from-A,"
        40 + 2
    end)
    t-str = fork s (() -> do
        interleave := [..interleave, "B1"]
        yield s
        interleave := [..interleave, "B2"]
        Write "from-B,"
        "hello"
    end)
    t-rec = fork s (() -> Task-Rec { ok = true, n = 7 })
    (await s t-int, await s t-str, (await s t-rec).n)
end)

;; 2. Trio nursery lifetime guarantee: child finishes BEFORE `scope` exits even
;;    when the main body returns early without calling `await`
mut bg-done = false
early-ret = scope (s -> do
    _ = fork s (() -> do
        yield s
        yield s
        bg-done := true
        ()
    end)
    "parent-done"
end)

;; 3. Nested `scope` inside a `scope`
nested-val = scope (outer -> do
    t = fork outer (() -> scope (inner -> do
        a = fork inner (() -> do
            yield inner
            10
        end)
        b = fork inner (() -> do
            yield inner
            20
        end)
        await inner a + await inner b
    end))
    await outer t + 5
end)

;; 4. Structured failure cancellation + LIFO `defer` cleanup on sibling tasks.
mut cancel-log = []
fail-caught = handle (scope (s -> do
    _ = fork s (() -> do
        defer (cancel-log := [..cancel-log, "sibling-defer-1"])
        defer (cancel-log := [..cancel-log, "sibling-defer-2"])
        yield s
        yield s
        cancel-log := [..cancel-log, "sibling-UNREACHABLE"]
        ()
    end)
    _ = fork s (() -> do
        defer (cancel-log := [..cancel-log, "crasher-defer"])
        yield s
        raise :worker-crash "db-down"
    end)
    "ok"
end)) with do
    | raise :worker-crash msg -> if is-string msg do msg else "" end
end

;; 5. `race` returns faster winner and cancels slower loser (firing loser's `defer`s LIFO)
mut race-log = []
race-winner = race (s -> do
    defer (race-log := [..race-log, "slow-defer-1"])
    defer (race-log := [..race-log, "slow-defer-2"])
    yield s
    yield s
    yield s
    race-log := [..race-log, "slow-UNREACHABLE"]
    "slow"
end) (s -> do
    yield s
    "fast"
end)
;; Explicit cooperative race with yields using `scope` + `cancel-task`:
mut coop-race-log = []
coop-winner = scope (s -> do
    mut win = None
    t-slow = fork s (() -> do
        defer (coop-race-log := [..coop-race-log, "slow-1"])
        defer (coop-race-log := [..coop-race-log, "slow-2"])
        yield s
        yield s
        yield s
        coop-race-log := [..coop-race-log, "slow-UNREACHABLE"]
        "slow"
    end)
    t-fast = fork s (() -> do
        yield s
        win := Some "fast-won"
        cancel-task s t-slow
        "fast-won"
    end)
    await s t-fast
end)

;; 6. Bounded cooperative backpressure queue (`make-queue s 2`)
mut max-seen-pending = 0
mut pending = 0
queue-items = scope (s -> do
    q = make-queue s 2
    _ = fork s (() -> do
        send-all = xs -> match xs do
            | [] -> q.close ()
            | [x, ..more] -> do
                pending := pending + 1
                when (pending > max-seen-pending) do
                    max-seen-pending := pending
                end
                q.send x
                send-all more
            end
        end
        send-all [10, 20, 30, 40, 50]
    end)
    consumer = fork s (() -> do
        drain = acc -> match q.recv () do
            | None   -> acc
            | Some v -> do
                pending := pending - 1
                drain [..acc, v * 2]
            end
        end
        drain []
    end)
    await s consumer
end)

;; 7. Deadlock detection: circular `await` fires BOTH tasks' `defer`s and raises `:std/scope-deadlock`
mut dl-log = []
deadlock-caught = handle (scope (s -> do
    mut t2-box = None
    t1 = fork s (() -> do
        defer (dl-log := [..dl-log, "t1-defer"])
        yield s
        match t2-box do
            | Some t2 -> await s t2
            | None    -> 0
        end
    end)
    t2 = fork s (() -> do
        defer (dl-log := [..dl-log, "t2-defer"])
        await s t1
    end)
    t2-box := Some t2
    _ = (await s t1, await s t2)
    "unreachable"
end)) with do
    | raise :std/scope-deadlock _ -> "deadlock-detected"
end

(
    hetero,
    interleave,
    (early-ret, bg-done),
    nested-val,
    (fail-caught, cancel-log),
    (race-winner, race-log, coop-winner, coop-race-log),
    (queue-items, max-seen-pending <= 3),
    (deadlock-caught, dl-log),
)
"#;

    // Must type-check cleanly under KikkoScript's canonical Hybrid B checker.
    let (closure, _) = compile_with_prelude_checked(Source::source(src))
        .expect("structured concurrency program must type-check");
    assert!(closure.lambda.verify());

    let mut out = Vec::new();
    let val = {
        let mut host = Host::sandbox(500_000).with_stdout(&mut out);
        host.eval_str(src)
            .expect("structured concurrency program must execute cleanly")
    };

    assert_eq!(String::from_utf8(out).unwrap(), "from-A,from-B,");
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::tuple(vec![
                Data::Integer(42),
                Data::String("hello".into()),
                Data::Integer(7),
            ]),
            Data::list(vec![
                Data::String("A1".into()),
                Data::String("B1".into()),
                Data::String("A2".into()),
                Data::String("B2".into()),
            ]),
            Data::tuple(vec![Data::String("parent-done".into()), Data::Boolean(true)]),
            Data::Integer(35),
            Data::tuple(vec![
                Data::String("db-down".into()),
                Data::list(vec![
                    Data::String("crasher-defer".into()),
                    Data::String("sibling-defer-2".into()),
                    Data::String("sibling-defer-1".into()),
                ]),
            ]),
            Data::tuple(vec![
                Data::String("fast".into()),
                Data::list(vec![
                    Data::String("slow-defer-2".into()),
                    Data::String("slow-defer-1".into()),
                ]),
                Data::String("fast-won".into()),
                Data::list(vec![
                    Data::String("slow-2".into()),
                    Data::String("slow-1".into()),
                ]),
            ]),
            Data::tuple(vec![
                Data::list(vec![
                    Data::Integer(20),
                    Data::Integer(40),
                    Data::Integer(60),
                    Data::Integer(80),
                    Data::Integer(100),
                ]),
                Data::Boolean(true),
            ]),
            Data::tuple(vec![
                Data::String("deadlock-detected".into()),
                Data::list(vec![
                    Data::String("t2-defer".into()),
                    Data::String("t1-defer".into()),
                ]),
            ]),
        ])
    );

    // 8. True multi-core CPU fan-out via `Host::par_call` over `Send` fibers.
    let mut host = Host::sandbox(200_000);
    let square_fn = host.eval_str("n -> n * n + 1").unwrap();
    let results: Vec<i64> = host
        .par_call(&square_fn, vec![1_i64, 2, 3, 4, 5, 6, 7, 8])
        .expect("Host::par_call must run in parallel across OS threads");
    assert_eq!(results, vec![2, 5, 10, 17, 26, 37, 50, 65]);
}

#[test]
fn trio_concurrency_edge_cases_and_session_defer_and_type_history() {
    use kikkoscript::{Host, ResumeSignal, Session};

    // 1. Cancel-before-start -> `await` raises `:std/task-cancelled` (no hang),
    //    self-cancellation aborts immediately & fires `defer`,
    //    blocked empty `make-queue` triggers `:std/scope-deadlock` cleanly (no busy-poll),
    //    dual-cancelled `race` raises `:std/task-cancelled`,
    //    and `fork` inside `defer` during cancel does not hang `await`.
    let src = r#"
use std.concurrency.{..}

;; (a) Cancel task BEFORE its first tick, then `await` it
mut never-started = true
cancel-before-start = handle (scope (s -> do
    t = fork s (() -> do
        never-started := false
        "not-cancelled"
    end)
    cancel-task s t
    await s t
end)) with do
    | raise :std/task-cancelled () -> "cancelled-before-start"
end

;; (b) Self-cancellation (`cancel-task s self`) aborts immediately and fires `defer`
mut self-log = []
self-cancel = handle (scope (s -> do
    mut self-box = None
    t = fork s (() -> do
        defer (self-log := [..self-log, "self-defer"])
        yield s
        match self-box do
            | Some me -> cancel-task s me
            | None    -> ()
        end
        self-log := [..self-log, "UNREACHABLE"]
        "not-cancelled"
    end)
    self-box := Some t
    await s t
end)) with do
    | raise :std/task-cancelled () -> "self-cancelled"
end

;; (c) Blocked empty `make-queue` with zero producers parks & detects `:std/scope-deadlock`
queue-deadlock = handle (scope (s -> do
    q = make-queue s 2
    t = fork s (() -> q.recv ())
    await s t
    "unreachable"
end)) with do
    | raise :std/scope-deadlock _ -> "queue-deadlock"
end

;; (d) Dual-cancelled `race` raises `:std/task-cancelled` cleanly
dual-cancel-race = handle (race (s -> do
    raise :std/task-cancelled
    "a"
end) (s -> do
    raise :std/task-cancelled
    "b"
end)) with do
    | raise :std/task-cancelled () -> "both-cancelled"
end

;; (e) `fork` inside `defer` during sibling crash cancellation cleans up cleanly
mut cleanup-ran = false
defer-fork = handle (scope (s -> do
    _ = fork s (() -> do
        defer do
            cleanup-ran := true
            _ = fork s (() -> 1)
            ()
        end
        yield s
        yield s
        ()
    end)
    _ = fork s (() -> do
        yield s
        raise :boom "err"
    end)
    "ok"
end)) with do
    | raise :boom m -> if is-string m do m else "" end
end

(
    cancel-before-start,
    never-started,
    self-cancel,
    self-log,
    queue-deadlock,
    dual-cancel-race,
    defer-fork,
    cleanup-ran,
)
"#;

    let mut host = Host::sandbox(200_000);
    let val = host
        .eval_str(src)
        .expect("all 5 Trio concurrency edge cases must pass cleanly");
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::string("cancelled-before-start"),
            Data::Boolean(true),
            Data::string("self-cancelled"),
            Data::list(vec![Data::string("self-defer")]),
            Data::string("queue-deadlock"),
            Data::string("both-cancelled"),
            Data::string("err"),
            Data::Boolean(true),
        ])
    );

    // 2. `Session::eval_source` drains `defer` cleanups when `on_effect` errors,
    //    AND `Session::type_of` resolves REPL-defined `type` ADTs.
    let mut session = Session::with_prelude().unwrap();
    session.eval_str("effect Fail\neffect Log").unwrap();
    let mut log_events: Vec<String> = Vec::new();
    let err = session
        .eval_source(
            Source::source(
                r#"
work = () -> do
    defer (Log "cleaned-up")
    Fail "boom"
end
work ()
"#,
            ),
            |eff, _| {
                if eff.name() == "Log" {
                    if let Data::String(s) = eff.data().cloned().unwrap_or(Data::Unit) {
                        log_events.push(s.as_str().to_string());
                    }
                    Ok(ResumeSignal::Value(Data::Unit))
                } else {
                    Err("host failed".to_string())
                }
            },
        )
        .expect_err("failing effect handler must return Err");
    assert!(err.to_string().contains("host failed"));
    assert_eq!(
        log_events,
        vec!["cleaned-up".to_string()],
        "Session::eval_source must drain `defer` cleanups when effect handler fails"
    );

    session
        .eval_str("type Color = | Red | Rgb (Int, Int, Int)")
        .unwrap();
    let ty = session
        .type_of("Rgb (255, 0, 128)")
        .expect(":type must know about REPL-defined `type` ADTs");
    assert_eq!(ty.to_string(), "Color");
}

#[test]
fn experiment_10_nonblocking_tcp_health_checker_with_std_concurrency() {
    use std::{
        io::{Read, Write},
        net::TcpListener,
        thread,
    };

    // Spawn two real local ephemeral TCP listeners replying with distinct health payloads.
    let listener_a = TcpListener::bind("127.0.0.1:0").expect("bind listener A");
    let port_a = listener_a.local_addr().unwrap().port() as i64;
    let listener_b = TcpListener::bind("127.0.0.1:0").expect("bind listener B");
    let port_b = listener_b.local_addr().unwrap().port() as i64;

    let server_a = thread::spawn(move || {
        if let Ok((mut stream, _)) = listener_a.accept() {
            let mut req = [0u8; 64];
            let _ = stream.read(&mut req);
            let _ = stream.write_all(b"OK:api-v1");
            let _ = stream.flush();
        }
    });
    let server_b = thread::spawn(move || {
        if let Ok((mut stream, _)) = listener_b.accept() {
            let mut req = [0u8; 64];
            let _ = stream.read(&mut req);
            let _ = stream.write_all(b"OK:db-primary");
            let _ = stream.flush();
        }
    });

    let src = format!(
        r#"
use std.concurrency.{{ scope, fork, await, yield }}
use std.net.{{ Tcp-Open, Tcp-Close, tcp-write-str, tcp-try-read-str }}

probe = (s, host, port) -> match (Tcp-Open (Tcp-Target {{ host = host, port = port }})) do
    | Err reason -> Err reason
    | Ok fd -> do
        defer (Tcp-Close fd)
        _ = tcp-write-str fd "PING\n"
        mut acc = ""
        read-loop = () -> match (tcp-try-read-str fd 256) do
            | Tcp-Str-Would-Block () -> do
                yield s
                read-loop ()
            end
            | Tcp-Str-Data chunk -> do
                acc := acc ~ chunk
                read-loop ()
            end
            | Tcp-Str-Eof () -> Ok acc
            | Tcp-Str-Err msg -> Err msg
        end
        read-loop ()
    end
end

scope (s -> do
    t-a = fork s (() -> probe (s, "127.0.0.1", {port_a}))
    t-b = fork s (() -> probe (s, "127.0.0.1", {port_b}))
    t-denied = fork s (() -> probe (s, "example.com", 80))
    (await s t-a, await s t-b, await s t-denied)
end)
"#
    );

    let mut host = Host::sandbox(2_000_000).with_tcp_allowlist(["127.0.0.1"]);
    let (res_a, res_b, res_denied): (
        Result<String, String>,
        Result<String, String>,
        Result<String, String>,
    ) = host
        .eval_str_as(&src)
        .expect("concurrent non-blocking TCP probes should succeed");

    server_a.join().unwrap();
    server_b.join().unwrap();

    assert_eq!(res_a, Ok("OK:api-v1".to_string()));
    assert_eq!(res_b, Ok("OK:db-primary".to_string()));
    assert!(
        res_denied
            .unwrap_err()
            .contains("not in allowlist"),
        "disallowed host must be rejected by TCP allowlist"
    );
}

#[test]
fn tcp_allowlist_drops_sockets_immediately_on_budget_abort_across_reused_host() {
    use kikkoscript::{Host, HostError};
    use std::io::Read;
    use std::net::TcpListener;
    use std::sync::{
        atomic::{AtomicUsize, Ordering},
        Arc,
    };
    use std::thread;

    const RUNS: usize = 70; // strictly exceeds MAX_SOCKETS (64)
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback TCP listener");
    let port = listener.local_addr().unwrap().port();
    let eof_observed = Arc::new(AtomicUsize::new(0));
    let eof_server = Arc::clone(&eof_observed);

    let server = thread::spawn(move || {
        for _ in 0..RUNS {
            let (mut stream, _) = listener.accept().expect("accept guest connection");
            let mut buf = [0u8; 16];
            // Peer must observe EOF promptly when the aborted fiber drops its handle.
            let n = stream.read(&mut buf).expect("read until EOF");
            assert_eq!(n, 0, "expected clean EOF after fiber RAII drop");
            eof_server.fetch_add(1, Ordering::SeqCst);
        }
    });

    // Single long-lived Host reused across 70 hostile runs that exhaust budget
    // (skipping untrusted guest `defer`) without ever calling `Tcp-Close`.
    let mut host = Host::sandbox(2_000)
        .with_tcp_allowlist(["127.0.0.1"])
        .with_user_data("not-a-socket", 42_u64);

    let hostile_src = format!(
        r#"
use std.net.{{ Tcp-Open, Tcp-Close }}

match (Tcp-Open (Tcp-Target {{ host = "127.0.0.1", port = {port} }})) do
    | Err reason -> raise :open-failed reason
    | Ok fd -> do
        defer (Tcp-Close fd)
        spin = n -> spin (n + 1)
        spin 0
    end
end
"#
    );
    let bc = host
        .compile_bytecode(kikkoscript::Source::source(&hostile_src))
        .expect("hostile script compiles");

    for run_idx in 0..RUNS {
        let err = host
            .run_bytecode(bc.clone())
            .expect_err("hostile loop must abort on step budget");
        match err {
            HostError::Runtime(trace) => {
                assert_eq!(
                    trace.kind(),
                    "Budget",
                    "run {} must hit Budget (skipping untrusted defer), got: {}",
                    run_idx,
                    trace
                );
            }
            other => panic!("run {} expected Runtime Budget error, got {:?}", run_idx, other),
        }
    }

    // Wait for the server thread WHILE `host` is still alive: all 70 OS sockets
    // must already have closed via per-Fiber Rust RAII without dropping `host`.
    server.join().unwrap();
    assert_eq!(eof_observed.load(Ordering::SeqCst), RUNS);

    // Forged / wrong-type UserDataHandle must be rejected cleanly by Tcp-Write and Tcp-Try-Read.
    let forged_src = r#"
use std.net.{ Tcp-Write, Tcp-Try-Read }

w = Tcp-Write (Tcp-Write-Req { handle = not-a-socket, data = Tcp-Bytes (bytes-from-str "hi") })
r = Tcp-Try-Read (Tcp-Read-Req { handle = not-a-socket, max-bytes = 16 })
(w, r)
"#;
    let (write_res, read_res): (Result<i64, String>, kikkoscript::Data) = host
        .eval_str_as(forged_src)
        .expect("forged handle checks should return clean errors");
    assert!(write_res.unwrap_err().contains("Invalid TCP handle"));
    assert_eq!(
        read_res,
        kikkoscript::Data::label(
            "Tcp-Err",
            kikkoscript::Data::string("Invalid TCP handle")
        )
    );
}

#[test]
fn rounds_1_and_2_tail_resumptive_prompt_defer_and_warning_isolation() {
    use kikkoscript::{compile_with_prelude_checked, Host};

    // 1. Round 1 (Finding #1): tail-resumptive `resume` wrapped directly inside
    //    another `handle` must NOT collide prompts on `cur_frame - 1` or orphan prompts.
    let nested_tail_resume = r#"
effect Inner
effect Outer

res = handle do
    a = Inner ()
    b = Outer ()
    a + b
end with k do
    | Inner () -> handle (k.resume 40) with k2 do
        | Outer () -> k2.resume 2
    end
end
res
"#;
    let mut host = Host::new();
    assert_eq!(host.eval_str(nested_tail_resume).unwrap(), Data::Integer(42));

    // 2. Round 1 (Finding #2): runtime error inside a handler arm MUST still run
    //    `defer` cleanups registered inside the suspended continuation segment.
    let mut log = Vec::new();
    let err = {
        let mut io_host = Host::new().with_stdout(&mut log);
        io_host.eval_str(
            r#"
effect Write
effect Ask

handle do
    defer (Write "inner-defer,")
    Ask ()
end with do
    | Ask () -> do
        Write "handler-boom,"
        1 / 0
    end
end
"#,
        )
    };
    assert!(err.is_err());
    assert_eq!(
        String::from_utf8(log).unwrap(),
        "handler-boom,inner-defer,"
    );

    // 3. Round 2 (Finding #4): advisory `warn` MUST NOT match `| raise _ ->`,
    //    so `try-condition`, `with-default`, and `std.concurrency.scope` let
    //    warnings pass through cleanly without aborting tasks or returning Err.
    let warn_isolation = r#"
use std.concurrency.{..}

r1 = try-condition (-> do
    warn :deprecated "old-flag"
    42
end)
r2 = with-default 0 (-> do
    warn :deprecated "still-ok"
    7
end)
r3 = scope (s -> do
    t = fork s (-> do
        warn :deprecated "in-task"
        10
    end)
    await s t + 1
end)
(r1, r2, r3)
"#;
    let (_, inferred_pure) = compile_with_prelude_checked(Source::source(
        r#"
r1 = try-condition (-> do
    warn :deprecated "old-flag"
    42
end)
r2 = with-default 0 (-> do
    warn :deprecated "still-ok"
    7
end)
(r1, r2)
"#,
    ))
    .expect("try-condition and with-default with warn must type-check");
    assert!(
        inferred_pure.effects.iter().any(|e| e.is_warning()),
        "unhandled advisory warnings must remain in residual effect row, got: {:?}",
        inferred_pure.effects
    );
    assert!(
        !inferred_pure.effects.iter().any(|e| e.is_condition()),
        "try-condition / with-default handle conditions without leaking them, got: {:?}",
        inferred_pure.effects
    );
    let mut host = Host::new();
    assert_eq!(
        host.eval_str(warn_isolation).unwrap(),
        Data::tuple(vec![
            Data::label("Ok", Data::Integer(42)),
            Data::Integer(7),
            Data::Integer(11),
        ])
    );
}

#[test]
fn round_15_concurrency_race_suppression_root_self_cancel_and_two_slice_queues() {
    use kikkoscript::Host;

    // 1. `race` post-win loser suppression: when the fast branch wins, the slower
    //    branch is cancelled immediately (running its `defer` LIFO) and cannot
    //    poison the race result with a late condition.
    let mut race_log = Vec::new();
    let race_val = {
        let mut host = Host::new().with_stdout(&mut race_log);
        host.eval_str(
            r#"
effect Write
use std.concurrency.{..}

winner = race (s -> do
    yield s
    "fast-wins"
end) (s -> do
    defer (Write "loser-defer,")
    yield s
    raise :late-failure "should-never-poison-winner"
end)
winner
"#,
        )
        .expect("won race must not be poisoned by losing sibling")
    };
    assert_eq!(race_val, Data::string("fast-wins"));
    assert_eq!(String::from_utf8(race_log).unwrap(), "loser-defer,");

    // 2. Root self-cancel (`s.cancel 0`): cancels all forked child tasks, fires
    //    both root and child `defer`s LIFO, and raises `:std/task-cancelled`
    //    rather than `:std/scope-aborted`.
    let mut cancel_log = Vec::new();
    let cancel_outcome = {
        let mut host = Host::new().with_stdout(&mut cancel_log);
        host.eval_str(
            r#"
effect Write
use std.concurrency.{..}

handle (scope (s -> do
    defer (Write "root-defer,")
    _ = fork s (() -> do
        defer (Write "child-defer,")
        yield s
        Write "child-unreachable,"
    end)
    yield s
    s.cancel 0
    "never"
end)) with do
    | raise :std/task-cancelled () -> "cancelled-cleanly"
    | raise _                      -> "unexpected-err"
end
"#,
        )
        .expect("root self-cancel should be caught as :std/task-cancelled")
    };
    assert_eq!(cancel_outcome, Data::string("cancelled-cleanly"));
    assert_eq!(
        String::from_utf8(cancel_log).unwrap(),
        "root-defer,child-defer,"
    );

    // 3. Two-slice Perceus FIFO `ready` and `make-queue`: verify exact FIFO
    //    ordering across 150 items and tight memory budget without O(N^2) copies.
    let queue_src = r#"
use std.concurrency.{..}

scope (s -> do
    q = make-queue s 16
    producer = fork s (() -> do
        send-n = i -> if i < 150 do
            q.send i
            send-n (i + 1)
        else
            q.close ()
        end
        send-n 0
    end)
    consumer = fork s (() -> do
        recv-all = (expected, acc) -> match q.recv () do
            | None -> (expected, acc)
            | Some v -> if v == expected do
                recv-all (expected + 1, acc + v)
            else
                raise :out-of-order (expected, v)
            end
        end
        recv-all (0, 0)
    end)
    await s producer
    await s consumer
end)
"#;
    let mut sandbox = Host::sandbox(2_000_000).with_memory_budget(640 * 1024);
    let res = sandbox
        .eval_str(queue_src)
        .expect("two-slice FIFO queue should pass cleanly within tight memory budget");
    // sum(0..150) = 149 * 150 / 2 = 11175
    assert_eq!(
        res,
        Data::tuple(vec![Data::Integer(150), Data::Integer(11175)])
    );
}

#[test]
fn round_16_prelude_and_then_sort_and_map_map() {
    use kikkoscript::{compile_with_prelude_checked, run, Source};

    let src = r#"
opt-ok = Some 21 |> option-and-then (x -> Some (x * 2))
opt-none = None |> option-and-then (x -> Some (x * 2))
res-ok = Ok 41 |> result-and-then (x -> Ok (x + 1))
res-err = Err "bad" |> result-and-then (x -> Ok (x + 1))
sorted = list-sort [5, 1, 4, 1, 5, 9, 2, 6]
;; Verify merge sort stability on equal keys:
pairs = [(2, "a"), (1, "b"), (2, "c"), (1, "d")]
stable = pairs |> list-sort-by (p q -> do
    (k1, _) = p
    (k2, _) = q
    k1 <= k2
end)
mapped = map-from [("a", 1), ("b", 2)] |> update-vals (v -> v * 10)
(opt-ok, opt-none, res-ok, res-err, sorted, stable, map-get "b" mapped)
"#;
    let (closure, _ty) =
        compile_with_prelude_checked(Source::source(src)).expect("round 16 prelude combinators type-check");
    let val = run(closure).expect("round 16 prelude combinators run");
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::label("Some", Data::Integer(42)),
            Data::label("None", Data::Unit),
            Data::label("Ok", Data::Integer(42)),
            Data::label("Err", Data::string("bad")),
            Data::list(vec![
                Data::Integer(1),
                Data::Integer(1),
                Data::Integer(2),
                Data::Integer(4),
                Data::Integer(5),
                Data::Integer(5),
                Data::Integer(6),
                Data::Integer(9),
            ]),
            Data::list(vec![
                Data::tuple(vec![Data::Integer(1), Data::string("b")]),
                Data::tuple(vec![Data::Integer(1), Data::string("d")]),
                Data::tuple(vec![Data::Integer(2), Data::string("a")]),
                Data::tuple(vec![Data::Integer(2), Data::string("c")]),
            ]),
            Data::label("Some", Data::Integer(20)),
        ])
    );
}

#[test]
fn canonical_prelude_dedup_and_curried_data_last_pipelines() {
    use kikkoscript::{compile_with_prelude_checked, run, typecheck_with_prelude, Source};

    // 1. All removed duplicate aliases / retired compat shims must no longer be bound in prelude.
    //    (Note: Wave 3 defines `some :: (a -> Option b) -> [a] -> Option b`, distinct from `any`/`find`.)
    for removed in [
        "head",
        "tail",
        "length",
        "fold",
        "fold-right",
        "mapcat",
        "every",
        "at",
        "comp",
        "const",
        "partial",
        "map-map",
        "map-select-keys",
        "str-grapheme-len",
        "str-grapheme-slice",
    ] {
        let err = typecheck_with_prelude(Source::source(removed))
            .expect_err(&format!("removed alias `{}` must not be bound in prelude", removed));
        let msg = err.to_string();
        assert!(
            msg.contains("referenced before assignment"),
            "expected unbound error for removed alias `{}`, got:\n{}",
            removed,
            msg
        );
    }

    // 2. Curried Data-Last pipelines (zero `_` noise across lists, maps, options,
    //    results, strings, and dense F64Arrays, plus `flip`).
    let src = r#"
seq-res = [1, 2, 3, 4, 5, 6]
    |> remove is-odd
    |> flat-map (n -> [n, n + 10])
    |> take 5
    |> drop 1
    |> interpose 0
    |> reduce (acc n -> acc + n) 0

right-res = [10, 4, 1] |> reduce-right (x acc -> x - acc) 0
pred-res = (
    [2, 4, 6] |> all is-even,
    [1, 3, 4] |> any is-even,
    [1, 3, 4] |> find is-even,
    [10, 20, 30] |> nth 2,
)

opt-res = Some 20
    |> map-option inc
    |> option-and-then (n -> Some (n * 2))
    |> option-or 0

res-res = Ok 10
    |> map-ok (n -> n + 5)
    |> result-and-then (n -> Ok (n * 3))
    |> result-or (-1)

or-res = (
    None |> unwrap-or 7,
    Ok 9 |> unwrap-or 7,
)

use std.map.{ select, select-all }
schema = Map-Select-Spec {
    required = ["host"],
    defaults = map-from [("port", "443")],
}
map-res = map-from [("host", "kikko.local"), ("drop", "no")]
    |> map-filter (k _ -> k != "drop")
    |> update-vals str-upper
    |> select schema
    |> (r -> r.selected)
    |> map-get "host"
    |> unwrap-or ""

all-map-res = map-from [("host", "a"), ("extra", "b")]
    |> select-all schema
    |> (r -> r.selected)
    |> map-count

str-res = "a,b,c"
    |> str-split ","
    |> map str-upper
    |> str-join "-"

vec-res = f64-from-list [1.0, 2.0, 3.0]
    |> f64-scale 2.0
    |> f64-sum

flipped = flip (a b -> a - b) 3 10

(seq-res, right-res, pred-res, opt-res, res-res, or-res, map-res, all-map-res, str-res, vec-res, flipped)
"#;
    let (closure, _) = compile_with_prelude_checked(Source::source(src))
        .expect("Curried Data-Last pipeline program must typecheck");
    assert!(closure.lambda.verify_detailed().is_ok());
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            // remove is-odd -> [2, 4, 6]
            // flat-map -> [2, 12, 4, 14, 6, 16]
            // take 5 -> [2, 12, 4, 14, 6]
            // drop 1 -> [12, 4, 14, 6]
            // interpose 0 -> [12, 0, 4, 0, 14, 0, 6], sum = 36
            Data::Integer(36),
            // 10 - (4 - (1 - 0)) = 7
            Data::Integer(7),
            Data::tuple(vec![
                Data::Boolean(true),
                Data::Boolean(true),
                Data::label("Some", Data::Integer(4)),
                Data::Integer(30),
            ]),
            Data::Integer(42),
            Data::Integer(45),
            Data::tuple(vec![Data::Integer(7), Data::Integer(9)]),
            Data::string("KIKKO.LOCAL"),
            Data::Integer(3),
            Data::string("A-B-C"),
            Data::Float(12.0),
            Data::Integer(7),
        ])
    );

    // 3. Exhaustiveness soundness: `map-get` open variant tail allows `unwrap-or`
    //    while STILL rejecting non-exhaustive matches that omit `None`.
    assert!(
        typecheck_with_prelude(Source::source(
            "match map-get \"a\" (map-from [(\"a\", 1)]) do | Some v -> v end"
        ))
        .is_err(),
        "omitting None when matching map-get must still fail exhaustiveness"
    );
}

#[test]
fn unified_symmetry_thunks_first_class_handlers_explicit_caps_nominal_restarts_and_row_typed_conditions() {
    use kikkoscript::{compile_with_prelude_checked, format_source, run, typecheck_with_prelude, Source};

    // 1. End-to-end showcase: `-> do ... end` thunks, first-class composable `handler`,
    //    explicit capability record `k` passed to row-polymorphic helpers, `if` guards
    //    on `handle`/`handler` arms, zero magic shadowing when `k` is omitted,
    //    `:keyword` restarts, and row-typed `raise :tag` / `warn :tag`.
    let src = r#"
effect Ask
record Port-Err = { raw :: String }
record Dep-Flag = { flag :: String }
record Kw-Rec = { do :: Int, with :: Int }

;; First-class row-polymorphic helper operating directly on capability record `k`
try-use = (k, fallback) ->
    if k.has-restart :use-value do k.restart :use-value fallback else fallback end

;; First-class polymorphic handlers composed via `|>` and `compose`
with-ask = v -> handler k do
    | Ask n if n > 10 -> k.resume (n + v)
    | Ask _           -> k.resume v
end

recover-port = fallback -> handler k do
    | raise :invalid-port info if is-record info ->
        match map-get "raw" (record-to-map info) do
            | Some "http" -> try-use (k, 80)
            | _           -> try-use (k, fallback)
        end
    | raise :invalid-port _ -> try-use (k, fallback)
end

silence-dep = handler k do
    | warn :deprecated _ -> k.resume ()
end

parse-port :: (String -> Int can (raise :invalid-port, warn :deprecated)) = raw -> restart do
    if raw == "8080" do
        warn :deprecated (Dep-Flag { flag = "plain-8080" })
        8080
    else
        raise :invalid-port (Port-Err { raw = raw })
    end
end with do
    | :use-value p -> if is-int p do p else -1 end
    | :skip        -> -1
end

;; Composed handler pipeline using `then-handle` and `-> do ... end` thunks
run-stack = with-ask 5
    |> then-handle (recover-port 443)
    |> then-handle silence-dep

r1 = (-> do
    base = Ask 20
    p = parse-port "http"
    base + p
end) |> run-stack

;; Reusable composed handler value applied to a second computation
run-prod = with-ask 10
    |> then-handle (recover-port 443)
    |> then-handle silence-dep

r2 = run-prod (-> do
    Ask 3 + parse-port "bad"
end)

;; Polymorphic reuse of a single `handler` value at TWO different return types (`Int` and `String`)
r3 = (-> Ask 1 + 41) |> with-ask 0
r4 = (-> to-string (Ask 1) ~ "-ok") |> with-ask 7

;; Zero magic shadowing: omitting `k` leaves local `resume` and `decline` untouched
resume = "local-resume"
decline = "local-decline"
r5 = handle (raise :oops 1) with do
    | raise :oops -> resume ~ ":" ~ decline
end

;; Context-sensitive `do` and `with` remain valid record keys and variable names
rec = Kw-Rec { do = 10, with = 32 }
r6 = rec.do + rec.with

;; Destructuring capability record `k` (aliasing keyword field `restart`) and
;; checking payloadless + payloaded `:keyword` restarts
r7 = handle (restart do
    raise :need-fix 1
end with do
    | :use-value n -> if is-int n do n else 0 end
    | :skip        -> 99
end) with k do
    | raise :need-fix n if is-int n and n == 0 -> k.restart :use-value 0
    | raise :need-fix _ -> do
        use k.{ restart as invoke, has-restart, restarts }
        if has-restart :skip and count restarts == 2 do
            invoke :skip ()
        else
            0
        end
    end
end

;; Multi-line `handle ... with do ... end` continuation and bare `| raise :tag -> ...`
r8 = handle (first [])
    with do
        | raise :std/empty-list -> 77
    end

(r1, r2, r3, r4, r5, r6, r7, r8)
"#;

    let (closure, inferred) = compile_with_prelude_checked(Source::source(src))
        .expect("unified symmetry program must typecheck cleanly");
    assert!(
        inferred.effects.is_empty(),
        "all effects, conditions, and warnings were discharged; residual: {:?}",
        inferred.effects
    );
    assert_eq!(
        run(closure).unwrap(),
        Data::tuple(vec![
            Data::Integer(105),                     // (20 + 5) + 80
            Data::Integer(453),                     // 10 + 443
            Data::Integer(41),                      // 0 + 41
            Data::string("7-ok"),                   // "7-ok"
            Data::string("local-resume:local-decline"),
            Data::Integer(42),                      // 10 + 32
            Data::Integer(99),                      // :skip restart
            Data::Integer(77),                      // :std/empty-list bare arm
        ])
    );

    // 2. Row-typed condition & warning precision, selective discharge, and subsumption.
    let two_conds = r#"
both = flag -> if flag do raise :invalid-port "x" else first [] end
only-port-handled = flag -> handle (both flag) with do
    | raise :invalid-port -> 80
end
only-port-handled
"#;
    let partial_ty = typecheck_with_prelude(Source::source(two_conds))
        .expect("selective condition discharge must typecheck");
    assert_eq!(
        partial_ty.to_string(),
        "Bool -> Int can raise :std/empty-list",
        "handling :invalid-port must discharge ONLY :invalid-port, leaving :std/empty-list"
    );

    let both_handled = r#"
both = flag -> if flag do raise :invalid-port "x" else first [] end
handle (both true) with do
    | raise :invalid-port   -> 80
    | raise :std/empty-list -> 0
end
"#;
    let pure_ty = typecheck_with_prelude(Source::source(both_handled))
        .expect("handling both named conditions must yield pure Int");
    assert_eq!(pure_ty.to_string(), "Int");
    assert!(pure_ty.effects.is_empty());

    // Guarded arm must NOT discharge `raise :std/empty-list`.
    let guarded_undischarged = r#"
f = flag -> handle (first []) with do
    | raise :std/empty-list if flag -> 0
end
f
"#;
    let guarded_ty = typecheck_with_prelude(Source::source(guarded_undischarged)).unwrap();
    assert_eq!(guarded_ty.to_string(), "Bool -> Int can raise :std/empty-list");

    // Subsumption: `can raise :invalid-port <: can Condition` and `can warn :deprecated <: can Warning` succeed.
    let subsumption_ok = r#"
f :: (Int -> Int can Condition) = n -> if n == 0 do raise :invalid-port n else n end
g :: (Int -> Int can Warning) = n -> do
    warn :deprecated n
    n
end
(f, g)
"#;
    assert!(typecheck_with_prelude(Source::source(subsumption_ok)).is_ok());

    // Reverse subsumption must be rejected statically: `can Condition` cannot satisfy `can raise :invalid-port`,
    // and raising an undeclared `:other-err` cannot satisfy `can raise :invalid-port`.
    let narrow_rejects_broad = r#"
broad :: (Int -> Int can Condition) = n -> raise n
narrow :: (Int -> Int can raise :invalid-port) = n -> broad n
narrow
"#;
    assert!(
        typecheck_with_prelude(Source::source(narrow_rejects_broad)).is_err(),
        "broad `can Condition` must NOT satisfy narrow `can raise :invalid-port`"
    );

    let wrong_cond_rejected = r#"
only-port :: (Int -> Int can raise :invalid-port) = n -> raise :other-err n
only-port
"#;
    assert!(
        typecheck_with_prelude(Source::source(wrong_cond_rejected)).is_err(),
        "raising `:other-err` must be rejected by `can raise :invalid-port`"
    );

    let wrong_warn_rejected = r#"
only-dep :: (Int -> () can warn :deprecated) = n -> warn :other-warn n
only-dep
"#;
    assert!(
        typecheck_with_prelude(Source::source(wrong_warn_rejected)).is_err(),
        "warning `:other-warn` must be rejected by `can warn :deprecated`"
    );

    // 3. Static & syntax rejection of removed/invalid legacy patterns.
    for (desc, bad_src) in [
        ("missing `with` in `handle`", "handle (first []) do | raise _ -> 0 end"),
        ("missing `with` in `restart`", "restart 1 do | :use-value v -> v end"),
        ("Title-Kebab restart arm name", "restart 1 with do | Use-Value v -> v end"),
        ("lowercase restart arm name", "restart 1 with do | use-value v -> v end"),
        ("bare magic `resume` without `with k`", "effect Ask\nhandle (Ask ()) with do | Ask () -> resume 1 end"),
        ("stringly-typed `k.restart`", "handle (raise :bad 1) with k do | raise :bad _ -> k.restart \"use-value\" () end"),
        ("stringly-typed `k.has-restart`", "handle (raise :bad 1) with k do | raise :bad _ -> if k.has-restart \"use-value\" do 1 else 0 end end"),
        ("bare condition keyword without `raise`", "handle (raise :bad 1) with do | :bad _ -> 0 end"),
        ("undeclared open Title-Kebab constructor", "Unknown-Tag 1"),
        ("legacy Title-Kebab raise annotation", "f :: Int -> Int can raise Invalid-Port = n -> n\nf"),
    ] {
        assert!(
            typecheck_with_prelude(Source::source(bad_src)).is_err(),
            "expected compile/type error for {}: {}",
            desc,
            bad_src
        );
    }

    // 4. Formatter idempotency on unified syntax.
    let fmt_once = format_source(src).expect("format_source must format unified symmetry syntax");
    let fmt_twice = format_source(&fmt_once).expect("second format_source must succeed");
    assert_eq!(fmt_once, fmt_twice, "formatter must be idempotent on unified syntax");
}

#[test]
fn option_3_top_only_phasers_config_loader_try_restart_and_errors() {
    // 1. Full 3-layer config loader demonstrating `on-restart`, `on-raise`,
    //    `on-warn`, `on-effect`, `err.try-restart`, record/list matching,
    //    `if` guards, multiple active restarts on the live stack, and stacked
    //    top-only phasers inside a single block.
    let src = r#"
record Port-Err = { service :: String, raw :: String, env :: String }
record Line-Err = { line-no :: Int, raw :: String }
record Config-Entry = { name :: String, port :: Int, env :: String }
record Phaser-Rec = { on-raise :: Int, on-restart :: Int }

parse-port = (service, raw-port, env) -> do
    on-restart do
        | :use-port replacement -> if is-int replacement do replacement else 0 end
    end
    match parse-int raw-port do
        | Ok n if n >= 1 and n <= 65535 -> n
        | _ -> raise :invalid-port (Port-Err { service, raw = raw-port, env })
    end
end

parse-line = (line-no, raw) -> do
    on-restart do
        | :skip-row -> None
    end
    match str-split ":" raw do
        | [name, raw-port, env] if env == "dev" or env == "prod" -> do
            port = parse-port (name, raw-port, env)
            Some (Config-Entry { name = name, port = port, env = env })
        end
        | _ -> do
            raise :malformed-line (Line-Err { line-no = line-no, raw = raw })
            None
        end
    end
end

load-config = lines -> do
    go = (idx, remaining, acc) -> match remaining do
        | [] -> acc
        | [line, ..rest] -> match parse-line (idx, line) do
            | Some entry -> go (idx + 1, rest, acc ++ [entry])
            | None       -> go (idx + 1, rest, acc)
        end
    end
    go (1, lines, [])
end

sample-lines = [
    "api:8080:prod",
    "worker:99999:dev",
    "corrupted-garbage",
    "billing:bad:prod",
    "metrics:9090:prod",
]

dev-result = do
    on-raise err do
        | :invalid-port info if is-record info -> match map-get "env" (record-to-map info) do
            | Some "dev"  -> err.restart :use-port 3000
            | Some "prod" -> err.restart :skip-row ()
            | _           -> Err "invalid port"
        end
        | :malformed-line info if is-record info -> do
            m = record-to-map info
            match (map-get "line-no" m, map-get "raw" m) do
                | (Some line-no, _) if is-int line-no and line-no > 1 -> err.restart :skip-row ()
                | (Some line-no, Some raw) if is-int line-no and is-string raw -> Err "invalid header on line ${line-no}: ${raw}"
                | _ -> Err "invalid header"
            end
        end
        | :malformed-line _ -> Err "invalid header"
    end
    Ok (load-config sample-lines)
end

strict-result = do
    on-raise do
        | :invalid-port info if is-record info -> do
            m = record-to-map info
            match (map-get "service" m, map-get "raw" m, map-get "env" m) do
                | (Some service, Some raw, Some env) if is-string service and is-string raw and is-string env ->
                    Err "strict mode: ${env} service '${service}' has invalid port '${raw}'"
                | _ -> Err "strict mode: unknown error"
            end
        end
        | :malformed-line info if is-record info -> do
            m = record-to-map info
            match (map-get "line-no" m, map-get "raw" m) do
                | (Some line-no, Some raw) if is-int line-no and is-string raw ->
                    Err "strict mode: malformed syntax on line ${line-no}: '${raw}'"
                | _ -> Err "strict mode: unknown error"
            end
        end
        | _ -> Err "strict mode: unknown error"
    end
    Ok (load-config sample-lines)
end

;; `err.try-restart` returns fallback cleanly when the requested restart
;; (`:fubar`) is not offered anywhere on the live stack.
fubar-fallback = do
    on-raise err do
        | _ -> err.try-restart :fubar () 777
    end
    parse-port ("svc", "nope", "dev")
end

;; Stacked top-only phasers in one block (`on-warn` + `on-raise` + `on-restart`).
stacked = do
    on-warn w do
        | _ -> w.resume ()
    end
    on-raise err do
        | :bad-input _ -> err.try-restart :use-value 42 0
    end
    on-restart do
        | :use-value v -> if is-int v do v else 0 end
    end
    warn :deprecated "old"
    raise :bad-input "x"
end

;; `on-effect` for custom algebraic effects.
effect Ask-Config
eff-val = do
    on-effect k do
        | Ask-Config key -> k.resume (key ~ ":ok")
    end
    Ask-Config "db"
end

;; Hygienic macro expanding to `on-raise err do ... end` must not capture caller `err`.
macro safe-or = [fallback, body] -> quote do
    do
        on-raise err do
            | _ -> err.try-restart :use-value $fallback $fallback
        end
        $body
    end
end
err = 123
hygienic-val = safe-or err (first [])

;; Context-sensitive keywords remain valid as record field names.
rec = Phaser-Rec { on-raise = 1, on-restart = 2 }

dev-ports = match dev-result do
    | Ok entries -> map (e -> e.port) entries
    | Err _      -> []
end
strict-msg = match strict-result do
    | Ok _    -> ""
    | Err msg -> msg
end

(dev-ports, strict-msg, fubar-fallback, stacked, eff-val, hygienic-val, rec.on-raise + rec.on-restart)
"#;

    let (closure, _ty) =
        compile_with_prelude_checked(Source::source(src)).expect("Option 3 program must typecheck");
    let out = run(closure).expect("Option 3 program must evaluate cleanly");
    assert_eq!(
        out,
        Data::tuple(vec![
            Data::list(vec![
                Data::Integer(8080),
                Data::Integer(3000),
                Data::Integer(9090),
            ]),
            Data::string("strict mode: dev service 'worker' has invalid port '99999'"),
            Data::Integer(777),
            Data::Integer(42),
            Data::string("db:ok"),
            Data::Integer(123),
            Data::Integer(3),
        ])
    );

    // 2. Invoking an unhandled restart (`:fubar`) via `err.restart` fails cleanly
    //    with a descriptive `Restart` trace naming `fubar`.
    let unhandled_fubar = r#"
do
    on-raise err do
        | _ -> err.restart :fubar ()
    end
    on-restart do
        | :use-port replacement -> replacement
    end
    raise :bad-port 0
end
"#;
    let (cl_fubar, _) = compile_with_prelude_checked(Source::source(unhandled_fubar))
        .expect("unhandled restart call still typechecks");
    let trace_err = run(cl_fubar).expect_err("invoking unregistered restart :fubar must fail");
    assert!(
        trace_err.to_string().contains("No active restart named `fubar`"),
        "unexpected fubar error:\n{}",
        trace_err
    );

    // 3. Strict top-only placement and invalid usage diagnostics.
    for (desc, bad_src, expected_substr) in [
        (
            "mid-block on-raise",
            "do\n    x = 1\n    on-raise do | _ -> 0 end\n    x\nend",
            "must appear at the top of its enclosing",
        ),
        (
            "mid-block on-restart",
            "do\n    x = 1\n    on-restart do | :use-value v -> v end\n    x\nend",
            "must appear at the top of its enclosing",
        ),
        (
            "mid-block on-warn",
            "do\n    x = 1\n    on-warn w do | _ -> w.resume () end\n    x\nend",
            "must appear at the top of its enclosing",
        ),
        (
            "mid-block on-effect",
            "effect Ask\ndo\n    x = 1\n    on-effect k do | Ask () -> k.resume 1 end\n    x\nend",
            "must appear at the top of its enclosing",
        ),
        (
            "empty body after on-raise",
            "do\n    on-raise do | _ -> 0 end\nend",
            "Expected at least one body expression",
        ),
        (
            "redundant `raise` inside `on-raise`",
            "do\n    on-raise do | raise :std/empty-list -> 0 end\n    first []\nend",
            "without repeating `raise`",
        ),
        (
            "redundant `warn` inside `on-warn`",
            "do\n    on-warn w do | warn _ -> w.resume () end\n    warn :old 1\nend",
            "without repeating `warn`",
        ),
        (
            "on-raise in RHS expression position",
            "x = on-raise do | _ -> 0 end",
            "must appear at the top of an enclosing",
        ),
    ] {
        let err = typecheck_with_prelude(Source::source(bad_src))
            .expect_err(&format!("expected syntax error for {}", desc));
        let rendered = err.to_string();
        assert!(
            rendered.contains(expected_substr),
            "unexpected diagnostic for {}:\n{}",
            desc,
            rendered
        );
    }

    // 4. Formatter idempotency on Option 3 source.
    let fmt1 = format_source(src).expect("format_source must handle Option 3 phasers");
    let fmt2 = format_source(&fmt1).expect("second format pass must succeed");
    assert_eq!(fmt1, fmt2, "formatter must be idempotent on Option 3 phasers");
}

#[test]
fn mut_concurrency_parallelism_contracts_and_reassignment_matrix() {
    // 1. Local `mut` across cooperative `std.concurrency` (`scope`, `fork`, `yield`,
    //    `await`, `cancel-task`, `race`, `make-queue`), destructuring swaps,
    //    `on-restart` / `on-raise`, `defer`, and compound `where` contracts.
    let src = r#"
use std.concurrency.{ scope, fork, await, yield, cancel-task, race, make-queue }

;; (a) Shared outer `mut` interleaved across `fork` + `yield` (deterministic round-robin)
mut shared-total = 0
mut (lo, hi) = (1, 100)
(t1-local, t2-local) = scope (s -> do
    t1 = fork s (-> do
        mut local-a = 10
        shared-total := shared-total + 1
        (lo, hi) := (hi, lo)
        yield s
        local-a := local-a + 5
        shared-total := shared-total + 2
        yield s
        local-a
    end)
    t2 = fork s (-> do
        mut local-b = 20
        shared-total := shared-total + 10
        yield s
        local-b := local-b * 2
        (lo, hi) := (hi, lo)
        shared-total := shared-total + 20
        local-b
    end)
    (await s t1, await s t2)
end)

;; (b) Nested `scope` + cancellation fires `defer` updating outer `mut` log cleanly
mut cancel-events = []
mut final-inner-count = 0
nested-res = scope (outer -> do
    mut inner-count = 0
    bg = fork outer (-> do
        inner-count := inner-count + 1
        yield outer
        inner-count := inner-count + 1
        final-inner-count := inner-count
    end)
    w = fork outer (-> do
        defer (cancel-events := [..cancel-events, "worker-defer"])
        yield outer
        yield outer
        yield outer
        999
    end)
    yield outer
    cancel-task outer w
    inner-val = scope (inner -> do
        q = make-queue inner 2
        _ = fork inner (-> do
            mut i = 1
            q.send i
            i := i + 1
            q.send i
            q.close ()
        end)
        r = fork inner (-> do
            mut acc = 0
            loop = () -> match q.recv () do
                | Some v -> do
                    acc := acc + v
                    loop ()
                end
                | None -> acc
            end
            loop ()
        end)
        await inner r + inner-count
    end)
    _ = await outer bg
    (inner-val, inner-count)
end)

;; (c) `mut` + `on-restart` / `on-raise` / `defer`: pre-raise mutations stick and `:use-value` recovers
mut steps = []
restart-res = do
    on-raise err do
        | :bad-step n -> do
            steps := [..steps, "handler"]
            err.try-restart :use-value (if is-int n do n * 10 else -1 end) (-1)
        end
    end
    run-step = x -> do
        on-restart do
            | :use-value v -> do
                steps := [..steps, "restarted"]
                if is-int v do v else -1 end
            end
        end
        steps := [..steps, "before-raise"]
        if x < 0 do raise :bad-step x else x end
    end
    run-step (-4)
end

;; (d) Compound `mut` destructuring with `where` boundary contracts (both single-declared
;;     reassigned via tuple AND tuple-declared reassigned via scalar).
type Port = Int where p -> p >= 1 and p <= 65535
mut p-single :: Port = 80
mut tag = "http"
tuple-contract-res = do
    on-raise err do
        | :std/contract-failed info if is-record info ->
            err.try-restart :use-value (match map-get "contract" (record-to-map info) do
                | Some "Port" -> 443
                | _           -> 1
            end) (0, "")
    end
    (p-single, tag) := (99999, "https")
    (p-single, tag)
end

mut (p-a :: Port, p-b :: Port) = (80, 443)
scalar-contract-res = do
    on-raise err do
        | :std/contract-failed _ -> err.try-restart :use-value 8080 (0, 0)
    end
    p-a := 0
    (p-a, p-b)
end

;; (e) Nominal record `mut` destructuring (`Name { field, .. } as whole`) & reassignment
record Rest-Entry = { head-key :: Int, x :: Int, y :: Int }
mut Rest-Entry { head-key, .. } as rest-rec = Rest-Entry { head-key = 1, x = 2, y = 3 }
Rest-Entry { head-key, .. } as rest-rec := Rest-Entry { head-key = 10, x = 20, y = 30 }

(
    shared-total,
    (lo, hi),
    (t1-local, t2-local),
    nested-res,
    cancel-events,
    restart-res,
    steps,
    tuple-contract-res,
    scalar-contract-res,
    head-key,
    rest-rec.x + rest-rec.y,
)
"#;
    let mut host = Host::sandbox(500_000);
    let val = host
        .eval_str(src)
        .expect("mut + concurrency + contracts matrix must pass");
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::Integer(33),
            Data::tuple(vec![Data::Integer(1), Data::Integer(100)]),
            Data::tuple(vec![Data::Integer(15), Data::Integer(40)]),
            Data::tuple(vec![Data::Integer(4), Data::Integer(2)]),
            Data::list(vec![Data::string("worker-defer")]),
            Data::Integer(-40),
            Data::list(vec![
                Data::string("before-raise"),
                Data::string("handler"),
                Data::string("restarted"),
            ]),
            Data::tuple(vec![Data::Integer(443), Data::string("https")]),
            Data::tuple(vec![Data::Integer(8080), Data::Integer(443)]),
            Data::Integer(10),
            Data::Integer(50),
        ])
    );

    // 2. Pure `can ()` function mutating a tuple-declared `where` contract variable
    //    MUST be rejected statically (contract re-check carries `Condition`).
    let pure_bypass = typecheck_with_prelude(Source::source(
        r#"
type Port = Int where p -> p >= 1 and p <= 65535
mut (p :: Port, q :: Port) = (80, 443)
bad :: () -> () can () = -> do p := 0 end
bad
"#,
    ));
    assert!(
        pure_bypass.is_err(),
        "pure function reassigning contract-bound mut tuple variable must be rejected statically"
    );

    let pure_tuple_bypass = typecheck_with_prelude(Source::source(
        r#"
type Port = Int where p -> p >= 1 and p <= 65535
mut p :: Port = 80
mut q = 1
bad :: () -> () can () = -> do (p, q) := (0, 2) end
bad
"#,
    ));
    assert!(
        pure_tuple_bypass.is_err(),
        "pure function reassigning contract-bound mut via tuple destructuring must be rejected statically"
    );

    // 3. Multi-threaded `Host::par_call` isolation:
    //    - Rejects direct, transitive, record-nested, and PartialBuiltin shared outer `mut` captures
    //      so OS worker threads can NEVER race on shared `Upvalue` cells.
    //    - Permits immutable outer captures AND call-local `mut` variables (including inner closures
    //      capturing call-local `mut`), verifying deterministic parallel execution across 128 items.
    let mut par_host = Host::sandbox(200_000);
    let inputs: Vec<i64> = (1..=128).collect();

    for (label, fn_src) in [
        (
            "direct outer mut capture",
            "mut hits = 0\nx -> do\n    hits := hits + 1\n    x + hits\nend",
        ),
        (
            "transitive helper closure capturing outer mut",
            "mut hits = 0\nbump = -> do hits := hits + 1 end\nx -> do\n    bump ()\n    x\nend",
        ),
        (
            "record-nested closure capturing outer mut",
            "record Ops = { inc :: () -> () }\nmut hits = 0\nops = Ops { inc = -> do hits := hits + 1 end }\nx -> do\n    ops.inc ()\n    x\nend",
        ),
        (
            "nested lambda mutating outer mut via nonlocal chain",
            "mut hits = 0\nx -> do\n    step = -> do hits := hits + 1 end\n    step ()\n    x\nend",
        ),
        (
            "PartialBuiltin holding mutable closure",
            "mut hits = 0\nf = x -> do\n    hits := hits + 1\n    x + hits\nend\nmap f",
        ),
    ] {
        let closure = par_host
            .eval_str(fn_src)
            .expect("mutable closure must compile and evaluate");
        let err = par_host
            .par_call::<i64, i64>(&closure, vec![1, 2, 3, 4])
            .expect_err(&format!("par_call must reject {}", label))
            .to_string();
        assert!(
            err.contains("Concurrency") && err.contains("mut"),
            "expected clear Concurrency diagnostic for {}, got: {}",
            label,
            err
        );
    }

    // Allowed: immutable outer capture + call-local `mut` (even captured by a call-local closure).
    let safe_worker = par_host
        .eval_str(
            r#"
factor = 3
x -> do
    mut acc = 0
    bump = d -> do acc := acc + d end
    bump x
    bump (x * factor)
    mut (a, b) = (acc, 1)
    (a, b) := (b, a)
    b + a
end
"#,
        )
        .expect("safe parallel worker with call-local mut must compile");
    let par_out: Vec<i64> = par_host
        .par_call(&safe_worker, inputs.clone())
        .expect("par_call must allow immutable outer capture + thread-local mut");
    let expected: Vec<i64> = inputs.iter().map(|&x| x * 4 + 1).collect();
    assert_eq!(par_out, expected);
}

#[test]
fn par_call_pure_closure_stress_shared_collections_and_mut_escape_matrix() {
    let mut par_host = Host::sandbox(400_000);

    // 1. Additional adversarial outer-`mut` escape vectors must all be rejected.
    for (label, fn_src) in [
        (
            "record-embedded mutable closure",
            "record Box-Fn = { bump :: Int -> Int }\nmut n = 0\nbox = Box-Fn { bump = x -> do\n    n := n + 1\n    x + n\nend }\nx -> box.bump x",
        ),
        (
            "list-embedded mutable closure",
            "mut n = 0\nfns = [x -> do\n    n := n + 1\n    x + n\nend]\nx -> (first fns) x",
        ),
        (
            "tuple-embedded mutable closure",
            "mut n = 0\npair = (1, x -> do\n    n := n + 1\n    x + n\nend)\nx -> match pair do | (_, f) -> f x end",
        ),
        (
            "closure-returning-closure capturing outer mut",
            "mut n = 0\nmake = () -> (x -> do\n    n := n + 1\n    x + n\nend)\nmake ()",
        ),
    ] {
        let closure = par_host
            .eval_str(fn_src)
            .expect("mutable escape test program must evaluate");
        let err = par_host
            .par_call::<i64, i64>(&closure, vec![1, 2, 3, 4])
            .expect_err(&format!("par_call must reject {}", label))
            .to_string();
        assert!(
            err.contains("Concurrency") && err.contains("mut"),
            "expected Concurrency mut diagnostic for {}, got: {}",
            label,
            err
        );
    }

    // 2. Stress-test pure closures sharing immutable Map, Set, Record, Bytes,
    //    F64Array, nested closures, and call-local `std.concurrency.scope` across
    //    64 inputs and repeated multi-threaded waves for bit-for-bit determinism.
    let pure_worker = par_host
        .eval_str(
            r#"
use std.concurrency.{ scope, fork, await }
record Table-Cfg = { base :: Int, scale :: Int }

weights = map-from [("lo", 2), ("hi", 5)]
special = set-from [0, 7, 15, 31, 63]
table   = Table-Cfg { base = 10, scale = 3 }
raw-buf = bytes-from-list [1, 2, 3, 4]
dense   = f64-from-list [1.0, 2.0, 3.0]
helper  = a b -> a * table.scale + b

x -> do
    tag = if x mod 2 == 0 do "lo" else "hi" end
    w   = weights |> map-get tag |> unwrap-or 1
    bonus = if set-has x special do 100 else 0 end
    sub = scope (s -> do
        t1 = fork s (-> helper x w + bytes-len raw-buf)
        t2 = fork s (-> floor (f64-sum dense) + table.base)
        await s t1 + await s t2
    end)
    sub + bonus
end
"#,
        )
        .expect("pure parallel worker must compile");

    let inputs: Vec<i64> = (0..64_i64).collect();
    let expected: Vec<i64> = inputs
        .iter()
        .map(|&x| {
            let w = if x % 2 == 0 { 2 } else { 5 };
            let bonus = if matches!(x, 0 | 7 | 15 | 31 | 63) {
                100
            } else {
                0
            };
            (x * 3 + w + 4) + (6 + 10) + bonus
        })
        .collect();

    for wave in 0..4 {
        let got: Vec<i64> = par_host
            .par_call(&pure_worker, inputs.clone())
            .expect("pure parallel stress wave must succeed");
        assert_eq!(got, expected, "wave {} diverged", wave);
    }
}

#[test]
fn design_3_can_effect_rows_structural_aliases_local_escape_and_strict_host() {
    use kikkoscript::{
        format_source, inspect::analyze_document, typecheck, typecheck_with_prelude, Host,
    };

    // 1. Canonical Design 3 signatures (pure by default, paren-free, `can ...`)
    let design3_src = r#"
effect Ask-Config
effect Tcp-Open
effect Tcp-Write
effect Tcp-Close
effect Clock-Now

effect Net-IO = (Tcp-Open, Tcp-Write, Tcp-Close)
effect App-IO = (Net-IO, Clock-Now, raise :invalid-port)

record Port-Raw = { raw :: String }

net = module do
    @pub { Port, make, raw }
    opaque record Port = { value :: Int } where p -> p.value >= 1 and p.value <= 65535
    make :: Int -> Port can Condition = n -> Port { value = n }
    raw :: Port -> Int = p -> p.value
end
use net.{ Port, make, raw }

parse-port :: String -> Int can raise :invalid-port = raw-str -> do
    on-restart do
        | :use-value fallback -> if is-int fallback do fallback else -1 end
        | :skip               -> -1
    end
    match parse-int raw-str do
        | Ok n  -> n
        | Err _ -> raise :invalid-port (Port-Raw { raw = raw-str })
    end
end

parse-strict :: String -> Int can raise (:empty-input, :invalid-port) = raw-str ->
    if raw-str == '' do raise :empty-input else parse-port raw-str end

fetch-port :: String -> Port can (Ask-Config, raise :invalid-port, Condition, ..e) = key -> do
    raw-str = Ask-Config key
    n = parse-port raw-str
    make n
end

my-map :: (a -> b can e) -> List[a] -> List[b] can e = f xs -> do
    go = (acc, remaining) -> match remaining do
        | []        -> acc
        | [x, ..ts] -> go ([..acc, f x], ts)
    end
    go ([], xs)
end

open-any :: Int -> Int can (Ask-Config, ..e) = x -> do
    _ = Ask-Config 'ping'
    x + 1
end

explicit-pure :: Int -> Int can () = x -> x * 2

probe :: String -> Int can App-IO = host -> do
    _ = Clock-Now ()
    sock = Tcp-Open host
    _ = Tcp-Write sock
    _ = Tcp-Close sock
    if host == '' do raise :invalid-port host else 200 end
end

;; Partial discharge on an alias: handling Clock-Now and :invalid-port leaves ONLY Net-IO tags.
net-only = host -> do
    on-effect k do | Clock-Now () -> k.resume 0 end
    on-raise do | :invalid-port _ -> 400 end
    probe host
end

val = do
    on-effect k do | Ask-Config _ -> k.resume '8080' end
    p = fetch-port 'http'
    (raw p, my-map (x -> x + 1) [1, 2], explicit-pure 21, open-any 4)
end

assert-eq val (8080, [2, 3], 42, 5)
net-only
"#;
    let inferred = typecheck_with_prelude(Source::source(design3_src))
        .expect("Design 3 syntax and structural effect aliases must typecheck");
    let rendered = inferred.to_string();
    assert!(
        rendered.starts_with("String -> Int can (")
            && rendered.contains("Tcp-Close")
            && rendered.contains("Tcp-Open")
            && rendered.contains("Tcp-Write")
            && !rendered.contains("Clock-Now")
            && !rendered.contains(":invalid-port"),
        "expected partial discharge of App-IO to leave only Net-IO tags, got: {}",
        rendered
    );

    // Formatter must handle Design 3 and effect aliases idempotently.
    let fmt1 = format_source(design3_src).expect("formatter must accept Design 3 syntax");
    let fmt2 = format_source(&fmt1).expect("second format pass must succeed");
    assert_eq!(fmt1, fmt2, "Design 3 formatting must be idempotent");

    // Document inspector / LSP must index `effect Net-IO = (...)`.
    let analysis = analyze_document(Source::source(design3_src));
    assert!(
        analysis.symbols.iter().any(|s| {
            s.name == "Net-IO"
                && s.detail
                    .as_deref()
                    .is_some_and(|d| d.contains("effect Net-IO"))
        }),
        "expected Net-IO effect alias in document symbols: {:?}",
        analysis.symbols
    );

    // 2. Purity-by-default rejection: unannotated arrow `Int -> Int` rejects effects.
    assert!(
        typecheck(Source::source(
            "effect Ask\nbad :: Int -> Int = x -> do\n    _ = Ask x\n    x\nend\nbad"
        ))
        .is_err(),
        "annotated pure arrow Int -> Int must reject effectful body"
    );

    // 3. Higher-order effect soundness:
    //    (a) Dropping a callback's concrete effect into a pure return is rejected statically.
    assert!(
        typecheck_with_prelude(Source::source(
            "effect Ask-Config\nbad-drop :: (a -> b can Ask-Config) -> List[a] -> List[b] = f xs -> map f xs\nbad-drop"
        ))
        .is_err(),
        "higher-order map claiming pure return for Ask-Config callback must be rejected"
    );
    //    (b) Anonymous `can _` and anonymous `can ..` / `can (Io, ..)` are
    //        explicitly forbidden so effect propagation across arrows is always explicit.
    for (desc, bad_sig) in [
        (
            "can _",
            "effect Ask-Config\nw-map :: (a -> b can _) -> List[a] -> List[b] can e = f xs -> map f xs\nw-map",
        ),
        (
            "can (_)",
            "f :: Int -> Int can (_) = x -> x\nf",
        ),
        (
            "can .._",
            "effect Ask-Config\nf :: Int -> Int can (Ask-Config, .._) = x -> do\n    _ = Ask-Config 'a'\n    x\nend\nf",
        ),
        (
            "can ..",
            "effect Ask-Config\nf :: Int -> Int can .. = x -> do\n    _ = Ask-Config 'a'\n    x\nend\nf",
        ),
        (
            "can (Ask-Config, ..)",
            "effect Ask-Config\nf :: Int -> Int can (Ask-Config, ..) = x -> do\n    _ = Ask-Config 'a'\n    x\nend\nf",
        ),
    ] {
        let err = typecheck_with_prelude(Source::source(bad_sig))
            .expect_err(&format!("{} must be rejected", desc));
        assert!(
            err.to_string().contains("not permitted in"),
            "expected explicit anonymous effect rejection for {}, got: {}",
            desc,
            err
        );
    }

    // 4. Cyclic effect alias must be rejected statically.
    assert!(
        typecheck(Source::source("effect Tcp-Open\neffect Loop = (Loop, Tcp-Open)\n()")).is_err(),
        "cyclic effect alias must be rejected"
    );

    // 5. Closure-private generative effect escape rejection (closing uncatchable abort loophole).
    assert!(
        typecheck(Source::source(
            "boom = do effect Secret-Abort\n () -> Secret-Abort () end\nboom"
        ))
        .is_err(),
        "escaping closure carrying local generative effect without its handle must be rejected"
    );
    assert!(
        typecheck(Source::source(
            "boom = () -> do effect Secret-Abort\n Secret-Abort () end\nboom"
        ))
        .is_err(),
        "direct unhandled local generative effect escaping block must be rejected"
    );
    assert!(
        typecheck(Source::source(
            "mut f = () -> 0\ndo effect Secret-Abort\n f := () -> Secret-Abort () end\nf"
        ))
        .is_err(),
        "local generative effect smuggled out via outer mut binding must be rejected"
    );
    assert!(
        typecheck(Source::source(
            "boom = do m = module do effect Secret\n fire = () -> Secret () end\n m.fire end\nboom"
        ))
        .is_err(),
        "local generative effect dropped from local module export must be rejected"
    );
    // Permitted: handle escapes alongside closure, or effect is handled locally.
    assert!(
        typecheck(Source::source(
            "make-eff = () -> do effect E\n (E, () -> E ()) end\nmake-eff"
        ))
        .is_ok(),
        "returning local effect handle alongside closure must be allowed"
    );
    assert!(
        typecheck(Source::source(
            "ok = do effect E\n handle (E ()) with k do | E () -> k.resume 42 end end\nok"
        ))
        .is_ok(),
        "locally handled generative effect must be allowed"
    );

    // 6. Strict scoped effects on `Host::with_strict_effects(true)`.
    let strict_sandbox = Host::sandbox(100_000).with_strict_effects(true);
    assert!(
        strict_sandbox.check_str("1 + 2").is_ok(),
        "pure script must pass strict effects check"
    );
    assert!(
        strict_sandbox
            .check_str("effect Ask\nAsk 1")
            .is_err(),
        "unregistered top-level effect must fail strict effects check before running"
    );
    assert!(
        strict_sandbox
            .check_str("effect Ask\nhandle (Ask 1) with k do | Ask n -> k.resume (n + 1) end")
            .is_ok(),
        "locally handled effect must pass strict effects check"
    );
    assert!(
        strict_sandbox
            .check_str("warn :audit-note 'ok'\n42")
            .is_ok(),
        "advisory warning must pass strict effects check"
    );
    let mut strict_clock = Host::sandbox(100_000)
        .with_fixed_clock(1000, 2000)
        .with_strict_effects(true);
    let checked = strict_clock
        .check_str("use std.os.{ clock-monotonic }\nclock-monotonic ()")
        .expect("registered Clock-Monotonic must pass strict effects check");
    assert!(checked.effects.iter().any(|t| t.name == "Clock-Monotonic"));
    assert_eq!(
        strict_clock
            .eval_str("use std.os.{ clock-monotonic }\nclock-monotonic ()")
            .unwrap(),
        Data::Integer(2000)
    );
}

#[test]
fn bounded_par_call_thread_caps_and_std_par_host_capability() {
    use kikkoscript::{typecheck_with_prelude, Host};
    use std::collections::HashSet;
    use std::sync::{Arc, Mutex};

    // 1. `Host::with_max_parallel_threads` and `par_call_with_threads` strictly cap OS threads.
    let seen_threads = Arc::new(Mutex::new(HashSet::new()));
    let seen_clone = Arc::clone(&seen_threads);
    let mut cap_host = Host::sandbox(200_000)
        .with_max_parallel_threads(2)
        .with_fn("record-tid", move |x: i64| {
            seen_clone
                .lock()
                .unwrap()
                .insert(std::thread::current().id());
            Ok(x * 3)
        });
    let worker = cap_host
        .eval_str("x -> record-tid x")
        .expect("worker must compile");
    let inputs: Vec<i64> = (0..128).collect();
    let out: Vec<i64> = cap_host
        .par_call(&worker, inputs.clone())
        .expect("bounded par_call must succeed");
    assert_eq!(out, inputs.iter().map(|&x| x * 3).collect::<Vec<_>>());
    assert!(
        seen_threads.lock().unwrap().len() <= 2,
        "with_max_parallel_threads(2) must spawn at most 2 OS threads, saw {}",
        seen_threads.lock().unwrap().len()
    );

    // Per-call override `par_call_with_threads(..., 1)` runs on at most 1 worker thread.
    seen_threads.lock().unwrap().clear();
    let out_one: Vec<i64> = cap_host
        .par_call_with_threads(&worker, (0..32).collect(), 1)
        .expect("par_call_with_threads(1) must succeed");
    assert_eq!(out_one.len(), 32);
    assert_eq!(seen_threads.lock().unwrap().len(), 1);

    // 2. `std.par` is sealed by default in `Host::sandbox`.
    let mut sealed = Host::sandbox(200_000);
    assert!(
        sealed
            .eval_str("use std.par.{ map as pmap }\npmap (x -> x + 1) [1, 2, 3]")
            .is_err(),
        "std.par must remain sealed in Host::sandbox without .with_par()"
    );

    // 3. `Host::with_par()` + `with_max_parallel_threads(2)` works across multiple
    //    polymorphic types (`Int -> Int`, `String -> Int`, `filter`, `flat-map`)
    //    in the SAME script, regardless of builder order.
    let mut par_host = Host::sandbox(200_000)
        .with_par()
        .with_max_parallel_threads(2)
        .with_strict_effects(true);
    let script = r#"
use std.par as par

nums  = par.map (x -> x * x) (range 1 9)
lens  = par.map str-len ['a', 'bb', 'ccc', 'dddd']
evens = par.filter is-even (range 1 11)
dups  = par.flat-map (n -> [n, n * 10]) [1, 2, 3]
(nums, lens, evens, dups)
"#;
    let res = par_host
        .eval_str(script)
        .expect("std.par must succeed when Host::with_par() is enabled");
    assert_eq!(
        res,
        Data::tuple(vec![
            Data::list((1..9).map(|x| Data::Integer(x * x)).collect()),
            Data::list(vec![
                Data::Integer(1),
                Data::Integer(2),
                Data::Integer(3),
                Data::Integer(4),
            ]),
            Data::list(vec![
                Data::Integer(2),
                Data::Integer(4),
                Data::Integer(6),
                Data::Integer(8),
                Data::Integer(10),
            ]),
            Data::list(vec![
                Data::Integer(1),
                Data::Integer(10),
                Data::Integer(2),
                Data::Integer(20),
                Data::Integer(3),
                Data::Integer(30),
            ]),
        ])
    );

    // 4. Static purity enforcement: passing an effectful callback to `std.par.map`
    //    is rejected at compile time (Design 3 pure arrow `a -> b`).
    assert!(
        typecheck_with_prelude(Source::source(
            "use std.par as par\neffect Ask\npar.map (x -> Ask x) [1, 2]"
        ))
        .is_err(),
        "std.par.map must statically reject effectful callbacks"
    );

    // 5. Dynamic defense-in-depth: capturing an outer `mut` variable in `std.par.map`
    //    is rejected cleanly at runtime.
    let mut par_host2 = Host::sandbox(200_000).with_par();
    assert!(
        par_host2
            .eval_str(
                "use std.par as par\nmut acc = 0\npar.map (x -> do acc := acc + x\n x end) [1, 2, 3]"
            )
            .is_err(),
        "std.par.map must reject closures mutating captured outer mut bindings"
    );

    // 6. Local in-language mocking of `Par-Map` via `on-effect` works deterministically
    //    inside a sealed sandbox without `.with_par()` AND enforces Skolem soundness.
    let mocked = Host::sandbox(200_000)
        .eval_str(
            r#"
use std.par as par
do
    on-effect k do | Par-Map (f, xs) -> k.resume (map f xs) end
    par.map (x -> x + 10) [1, 2, 3]
end
"#,
        )
        .expect("in-language on-effect handler for Par-Map must succeed in sealed sandbox");
    assert_eq!(
        mocked,
        Data::list(vec![Data::Integer(11), Data::Integer(12), Data::Integer(13)])
    );
    assert!(
        typecheck_with_prelude(Source::source(
            r#"
use std.par as par
do
    on-effect k do | Par-Map (f, xs) -> k.resume [f 'wrong'] end
    par.map (x -> x + 1) [1, 2]
end
"#
        ))
        .is_err(),
        "Skolem-rigid polymorphic Par-Map handler must reject type-violating mock"
    );
}





