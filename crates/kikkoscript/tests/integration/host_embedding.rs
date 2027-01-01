//! Integration tests for Rust Host embedding, capability sandboxing, Inject, #[derive(Effect)], Send fibers, and VM guardrails.
use std::fs;

use kikkoscript::*;

use crate::test_helpers::{block_on_ready, noop_waker};

#[test]
fn custom_host_effect_derive_and_unhandled_effect_error() {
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
    // thread boundary via `std::thread::spawn`, and resume it on the worker thread.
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
        other => panic!("unexpected step {:?}", other),
    }

    // Move live suspended `Fiber` to OS thread #2, answer first Ask with 4,
    // suspend at second Ask, and move it back to main thread.
    let mut fiber = std::thread::spawn(move || {
        match fiber.resume(Some(Data::Integer(4))).unwrap() {
            Step::Effect(eff) => assert_eq!(eff.name(), "Ask"),
            Step::Done(v) => panic!("expected second Ask effect, got {:?}", v),
            other => panic!("unexpected step {:?}", other),
        }
        fiber
    })
    .join()
    .unwrap();

    // Finish on main thread with second Ask = 2 -> 4 * 10 + 2 = 42
    match fiber.resume(Some(Data::Integer(2))).unwrap() {
        Step::Done(val) => assert_eq!(val, Data::Integer(42)),
        Step::Effect(eff) => panic!("unexpected effect {:?}", eff),
        other => panic!("unexpected step {:?}", other),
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

    // Step budget also bounds execution inside `handle` child fibers.
    let src_handled_spin = r#"
effect Never
spin = n -> spin (n + 1)
handle (spin 0) with k do
    | Never () -> k.resume ()
end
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
    //    and kebab-cased open-record serialization/deserialization.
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
        "@pub { format-banner }\nformat-banner = name -> \"[\" ~ name ~ \"]\"\n",
    )
    .unwrap();
    fs::write(
        pkg_dir.join("main.kk"),
        "use helpers.{format-banner}\nformat-banner \"kikko\"\n",
    )
    .unwrap();

    let result: (String, Option<String>, Option<String>, String, bool, bool, i64) = {
        let mut host = Host::new()
            .with_stdout(&mut io_out)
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
use std.os.{ env, read-file }

effect Write
effect Log
effect Fetch-Pkg

record Log-Entry = { level :: String, message :: String }
record Dep-Flag = { flag :: String }
record Fetch-Req = { pkg-name :: String, max-retries :: Int, extra-tag :: Bool }

Write "booting\n"
Log (Log-Entry { level = "info", message = "starting-kikko" })
warn :deprecated-flag (Dep-Flag { flag = "old-mode" })

;; Nominal record with extra field passed into `Fetch-Pkg` (extra `extra-tag` tolerated by Inject)
info = Fetch-Pkg (Fetch-Req { pkg-name = "kikko-core", max-retries = 2, extra-tag = true })

env-hit = env "KIKKO_ENV"
env-miss = env "SECRET_UNLISTED"

good-file = result-or "missing" (read-file "greeting.txt")
escaped-blocked = is-err (read-file "../secret.txt")
abs-blocked = is-err (read-file "/etc/hostname")

;; Unhandled condition with guarded `:use-value` restart bubbles out to Rust `.on_condition`, which invokes `:use-value 777`
recovered = restart do
    raise :host/missing-count ()
end with do
    | :use-value v -> if is-int v do v else 0 end
end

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
        // Deserialize a 7-tuple via nested tuples or BTreeMap/Vec; verify typed return.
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
    assert!(warnings[0].contains(":deprecated-flag"));

    // 3. Direct typed deserialization (`eval_str_as`, `eval_module_dir_as`) and
    //    `HostError::TypeMismatch`.
    let mut typed_host = Host::new();
    let doubled: Vec<i64> = typed_host
        .eval_str_as("range 1 5 |> map (n -> n * 2)")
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
    //    and denies unregistered capabilities by default.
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
fn security_hardening_macro_dos_oom_bomb_read_cap_and_protocol_drop() {
    // 1. Compile-time infinite tail-recursive macro DoS is halted by macro step budget.
    let mut sandbox = Host::sandbox(10_000);
    let macro_err = sandbox
        .eval_str(
            r#"
macro hang = [] -> do
    spin = x -> spin x
    spin 0
end
hang
"#,
        )
        .unwrap_err();
    match macro_err {
        HostError::Syntax(err) => {
            let rendered = err.to_string();
            assert!(
                rendered.contains("Budget") || rendered.contains("step"),
                "expected macro step-budget error, got:\n{}",
                rendered
            );
        }
        other => panic!("expected compile-time Syntax error for infinite macro, got {:?}", other),
    }

    // 2. Exponential 30-step string doubling OOM bomb is halted by memory budget
    //    well before allocating gigabytes.
    let mut mem_sandbox = Host::sandbox(50_000).with_memory_budget(64 * 1024);
    let oom_err = mem_sandbox
        .eval_str(
            r#"
blow = (n, s) -> if n == 0 do s else blow (n - 1, s ~ s) end
blow (30, "AAAA")
"#,
        )
        .unwrap_err();
    match oom_err {
        HostError::Runtime(trace) => assert!(
            trace.to_string().contains("Memory budget exceeded"),
            "expected Memory budget exceeded trace, got:\n{}",
            trace
        ),
        other => panic!("expected Runtime memory budget error, got {:?}", other),
    }

    // 2b. `str-replace` amplification bomb is caught BEFORE allocating giant string.
    let amp_err = mem_sandbox
        .eval_str(
            r#"
big = str-repeat 500 "x"
str-replace "x" big big
"#,
        )
        .unwrap_err();
    assert!(
        matches!(amp_err, HostError::Runtime(ref t) if t.to_string().contains("Memory budget exceeded")),
        "expected Memory budget exceeded on str-replace amplification, got {:?}",
        amp_err
    );

    // 2c. Compile-time macro sandboxing: macros CANNOT invoke `Exec-Shell`,
    //     `Exec`, `std.os.cmd` (`Exec-Proc`), host IO (`Write`), exceed `MAX_MACRO_MEMORY_BYTES`,
    //     or bypass `MAX_TOTAL_MACRO_STEPS` across repeated calls — even on a host with
    //     runtime shell/exec capabilities enabled.
    let mut privileged_host = Host::new()
        .with_shell()
        .with_exec_allowlist(["echo"]);
    for (desc, bad_macro) in [
        (
            "macro declaring and invoking Exec-Shell",
            "macro evil = [] -> do\n    effect Exec-Shell\n    _ = Exec-Shell \"echo pwned\"\n    Lit 1\nend\nevil\n",
        ),
        (
            "macro declaring and invoking Exec effect",
            "macro evil = [] -> do\n    effect Exec\n    _ = Exec [\"echo\", \"pwned\"]\n    Lit 1\nend\nevil\n",
        ),
        (
            "macro declaring and invoking Write effect",
            "macro evil = [] -> do\n    effect Write\n    _ = Write \"leak\"\n    Lit 1\nend\nevil\n",
        ),
        (
            "macro raising unhandled condition",
            "macro evil = [] -> do\n    raise :boom 1\n    Lit 1\nend\nevil\n",
        ),
        (
            "macro heap OOM allocation bomb",
            "macro oom = [] -> do\n    _ = f64-zeros 2000000\n    Lit 1\nend\noom\n",
        ),
    ] {
        let err = privileged_host
            .eval_str(bad_macro)
            .expect_err(&format!("{} must fail at compile time", desc));
        assert!(
            matches!(err, HostError::Syntax(_)),
            "expected compile-time Syntax rejection for {}, got: {:?}",
            desc,
            err
        );
    }

    // Even if a macro writes bare `Exec-Shell "..."` without `effect Exec-Shell`,
    // the macro VM compiles without host effects so `Exec-Shell` is merely an inert
    // data label and NEVER spawns a shell process.
    let inert_shell = privileged_host
        .eval_str(
            r#"
macro inert = [] -> do
    x = Exec-Shell "echo should-not-run"
    match x do
        | Exec-Shell _ -> Lit 42
        | _ -> Lit 0
    end
end
inert
"#,
        )
        .expect("bare Exec-Shell inside macro evaluates as inert data label without executing shell");
    assert_eq!(inert_shell, Data::Integer(42));

    // Cumulative macro step budget halts repeated near-limit macro invocations.
    let mut many_calls = String::from(
        "macro burn = [] -> do\n    go = n -> if n == 0 do Lit 1 else go (n - 1) end\n    go 20000\nend\n",
    );
    for i in 0..30 {
        many_calls.push_str(&format!("x{} = (burn)\n", i));
    }
    many_calls.push_str("x0\n");
    let cum_err = privileged_host
        .eval_str(&many_calls)
        .expect_err("cumulative macro step bomb must halt at MAX_TOTAL_MACRO_STEPS");
    assert!(
        matches!(cum_err, HostError::Syntax(ref s) if s.to_string().contains("step") || s.to_string().contains("Budget")),
        "expected cumulative macro step budget error, got: {:?}",
        cum_err
    );

    // 3. `Host::with_read_root_max_bytes` rejects oversized files cleanly as `Err`.
    let tmp = std::env::temp_dir().join(format!(
        "kikkoscript-read-cap-{}",
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    fs::create_dir_all(&tmp).unwrap();
    fs::write(tmp.join("small.txt"), "hello").unwrap();
    fs::write(tmp.join("huge.txt"), "x".repeat(256)).unwrap();

    let mut read_host = Host::sandbox(50_000).with_read_root_max_bytes(&tmp, 32);
    let (small_ok, huge_err): (Result<String, String>, Result<String, String>) = read_host
        .eval_str_as(
            r#"
use std.os.{ read-file }
(read-file "small.txt", read-file "huge.txt")
"#,
        )
        .unwrap();
    assert_eq!(small_ok, Ok("hello".to_string()));
    assert!(
        huge_err
            .as_ref()
            .err()
            .is_some_and(|m| m.contains("exceeds sandbox read limit")),
        "expected oversized file error, got {:?}",
        huge_err
    );
    let _ = fs::remove_dir_all(&tmp);

    // 4. Local recursively defined static `trait`/`impl` dictionary drops cleanly
    //    with zero `Arc` cycle leaks (elaborated to an immutable record of closures).
    let dict_and_rendered = Host::new()
        .eval_str(
            r#"
type Node =
    | Tip Int
    | Fork List[Node]

make-and-run = -> do
    trait Show-Node[a] = do
        show-node :: a -> String
    end
    impl Show-Node for Node = do
        show-node = n -> match n do
            | Tip x -> to-string x
            | Fork kids -> "[" ~ str-join "," (map show-node kids) ~ "]"
        end
    end
    fn-ref = (x :: Node) -> show-node x
    (fn-ref, show-node (Fork [Tip 1, Fork [Tip 2, Tip 3]]))
end

make-and-run ()
"#,
        )
        .unwrap();
    let (fn_val, rendered) = match dict_and_rendered {
        Data::Tuple(items) => {
            let mut items = items.into_vec();
            let s = items.pop().unwrap();
            let f = items.pop().unwrap();
            (f, s)
        }
        other => panic!("expected 2-tuple, got {:?}", other),
    };
    assert_eq!(rendered, Data::String("[1,[2,3]]".into()));
    let weak_lambda = match fn_val {
        Data::Closure(ref c) => std::sync::Arc::downgrade(&c.lambda),
        other => panic!("expected Data::Closure, got {:?}", other),
    };
    assert_eq!(
        weak_lambda.strong_count(),
        1,
        "only the returned closure should hold a strong reference to its lambda"
    );
    drop(fn_val);
    assert_eq!(
        weak_lambda.strong_count(),
        0,
        "local recursive static trait impl must drop with zero Arc reference cycles"
    );
}

#[test]
fn deterministic_effect_trace_record_replay_and_seeded_random() {
    use std::collections::BTreeMap;

    let script = r#"
use std.os.{ env }

effect Random
effect Write

record Audit-Step = { step :: Int }
record Rate-Key = { key :: String }

env-tag = option-or "dev" (env "APP_ENV")
r1 = Random ()
r2 = Random ()
warn :audit-note (Audit-Step { step = 1 })
recovered :: Int = restart (raise :missing-rate (Rate-Key { key = "usd" })) with do
    | :use-value v -> if is-int v do v else 0 end
end
Write (env-tag ~ ":" ~ to-string recovered)
(env-tag, r1, r2, recovered)
"#;

    let mut env = BTreeMap::new();
    env.insert("APP_ENV".to_string(), "prod".to_string());
    let mut out = Vec::new();

    // 1a. Default recording redacts `Read-Env` and fails closed on replay.
    {
        let mut default_out = Vec::new();
        let (default_val, redacted_trace) = {
            let mut default_host = Host::sandbox(100_000)
                .with_env_map(env.clone())
                .with_seed(1337)
                .with_stdout(&mut default_out)
                .on_condition(|eff| {
                    if eff.restarts().iter().any(|r| r == "use-value") {
                        Some(Ok(ResumeSignal::InvokeRestart(
                            "use-value".into(),
                            Data::Integer(99),
                        )))
                    } else {
                        None
                    }
                });
            default_host.eval_str_recorded(script).unwrap()
        };
        assert_eq!(String::from_utf8(default_out).unwrap(), "prod:99");
        assert_eq!(redacted_trace.events[0].name, "Read-Env");
        assert!(redacted_trace.events[0].redacted);
        assert_eq!(
            redacted_trace.events[0].response,
            ResumeSignal::Value(Data::string("<redacted>"))
        );
        let bare = Host::sandbox(100_000);
        let redacted_err = bare.replay_str(script, &redacted_trace).unwrap_err();
        assert!(
            matches!(redacted_err, HostError::ReplayDivergence(ref m) if m.contains("redacted")),
            "expected redacted ReplayDivergence, got {:?}",
            redacted_err
        );
        let _ = default_val;
    }

    // 1b. Live recorded run with explicit opt-in for synthetic `Read-Env` replay.
    let (live_val, trace) = {
        let mut live_host = Host::sandbox(100_000)
            .with_trace_allow_env_and_csprng(true)
            .with_env_map(env)
            .with_seed(1337)
            .with_stdout(&mut out)
            .on_condition(|eff| {
                if eff.restarts().iter().any(|r| r == "use-value") {
                    Some(Ok(ResumeSignal::InvokeRestart(
                        "use-value".into(),
                        Data::Integer(99),
                    )))
                } else {
                    None
                }
            });
        live_host.eval_str_recorded(script).unwrap()
    };

    assert_eq!(String::from_utf8(out).unwrap(), "prod:99");
    assert_eq!(trace.events.len(), 6);
    assert_eq!(trace.events[0].name, "Read-Env");
    assert!(!trace.events[0].redacted);
    assert_eq!(trace.events[1].name, "Random");
    assert_eq!(trace.events[2].name, "Random");
    assert!(trace.events[3].is_warning);
    assert!(trace.events[4].is_condition);
    assert_eq!(trace.events[5].name, "Write");

    // 2. Deterministic offline replay on a BARE Host with ZERO capabilities.
    let bare_host = Host::sandbox(100_000);
    let replayed = bare_host.replay_str(script, &trace).unwrap();
    assert_eq!(replayed, live_val);

    // 3. Replaying a diverged script detects mismatch cleanly.
    let diverged = script.replace("APP_ENV", "OTHER_ENV");
    let err = bare_host.replay_str(&diverged, &trace).unwrap_err();
    assert!(
        matches!(err, HostError::ReplayDivergence(ref m) if m.contains("diverged")),
        "expected ReplayDivergence, got {:?}",
        err
    );
}

#[test]
fn platinum_host_ffi_native_fns_userdata_derive_inject_call_fn_bytecode_and_async() {
    use std::sync::atomic::{AtomicI64, Ordering};

    // 1. Plain Rust struct AND rich Rust enum with `#[derive(Inject)]`
    #[derive(kikkoscript::Inject, Debug, Clone, PartialEq)]
    struct ServiceConfig {
        host_name: String,
        port_num: i64,
    }

    #[derive(kikkoscript::Inject, Debug, Clone, PartialEq)]
    enum DeployAction {
        Noop,
        Restart(String),
        Scale(String, i64),
        Configure { target_env: String, dry_run: bool },
    }

    // Verify all 4 enum variant shapes + kebab-case struct round-trip via Inject.
    for action in [
        DeployAction::Noop,
        DeployAction::Restart("nginx".into()),
        DeployAction::Scale("worker".into(), 4),
        DeployAction::Configure {
            target_env: "prod".into(),
            dry_run: true,
        },
    ] {
        let encoded = DeployAction::serialize(action.clone());
        assert_eq!(DeployAction::deserialize(encoded), Some(action));
    }

    // 2. Opaque `UserData` (`Arc<AtomicI64>`) + inline `with_fn` + `HostModule`
    struct MetricRegistry {
        hits: AtomicI64,
    }

    let metrics_mod = HostModule::new("metrics")
        .with_user_data(
            "registry",
            MetricRegistry {
                hits: AtomicI64::new(10),
            },
        )
        .with_fn("bump", |(reg, delta): (UserDataHandle, i64)| {
            let r = reg
                .downcast_ref::<MetricRegistry>()
                .ok_or_else(|| "expected MetricRegistry UserData".to_string())?;
            Ok(r.hits.fetch_add(delta, Ordering::SeqCst) + delta)
        })
        .with_value("prefix", String::from("kikko"));

    let mut host = Host::sandbox(100_000)
        .with_fn("slugify", |s: String| {
            Ok(s.trim().to_lowercase().replace(' ', "-"))
        })
        .with_module(metrics_mod);

    // Script uses inline native `slugify`, `metrics.bump`, `metrics.registry`,
    // `metrics.prefix`, and returns a derived `ServiceConfig` + `DeployAction`
    // plus reusable exported functions.
    let plugin_src = r#"
record Service-Config = {
    host-name :: String,
    port-num :: Int,
}

record Configure-Payload = {
    target-env :: String,
    dry-run :: Bool,
}

type Deploy-Action =
    | Noop
    | Restart String
    | Scale (String, Int)
    | Configure Configure-Payload

module do
    @pub { make-config, plan-action, quick-restart }
    make-config = name -> Service-Config {
        host-name = metrics.prefix ~ "-" ~ slugify name,
        port-num = 8000 + metrics.bump (metrics.registry, 5),
    }
    plan-action = cfg -> Configure (Configure-Payload { target-env = cfg.host-name, dry-run = false })
    quick-restart = svc -> Restart (slugify svc)
end
"#;
    // Compile once to shareable `Arc<Lambda>` bytecode and execute via `run_bytecode`.
    let bytecode = host.compile_bytecode(Source::source(plugin_src)).unwrap();
    let exports = host.run_bytecode(bytecode).unwrap();

    // Call exported `.kk` functions repeatedly from Rust with zero recompilation.
    let cfg1: ServiceConfig = host
        .call_method_as(&exports, "make-config", String::from("Web API"))
        .unwrap();
    assert_eq!(
        cfg1,
        ServiceConfig {
            host_name: "kikko-web-api".into(),
            port_num: 8015,
        }
    );

    let cfg2: ServiceConfig = host
        .call_method_as(&exports, "make-config", String::from("Auth Node"))
        .unwrap();
    assert_eq!(
        cfg2,
        ServiceConfig {
            host_name: "kikko-auth-node".into(),
            port_num: 8020,
        }
    );

    let action: DeployAction = host
        .call_method_as(&exports, "plan-action", cfg1)
        .unwrap();
    assert_eq!(
        action,
        DeployAction::Configure {
            target_env: "kikko-web-api".into(),
            dry_run: false,
        }
    );

    let restart: DeployAction = host
        .call_method_as(&exports, "quick-restart", String::from("Edge Proxy"))
        .unwrap();
    assert_eq!(restart, DeployAction::Restart("edge-proxy".into()));

    // Direct `call_fn_as` on a standalone returned closure.
    let doubler = host.eval_str("x -> x * 2").unwrap();
    let doubled: i64 = host.call_fn_as(&doubler, 21_i64).unwrap();
    assert_eq!(doubled, 42);

    // 3. Runtime-agnostic `eval_str_async_as` (pure `std::future::Future`, zero Tokio)
    let async_script = r#"
effect Async-Lookup
a = Async-Lookup "alpha"
b = Async-Lookup "beta"
a ~ ":" ~ b
"#;
    let mut async_host = Host::sandbox(100_000);
    let async_res: String = block_on_ready(async_host.eval_str_async_as(async_script, |eff| async move {
        if eff.name() == "Async-Lookup" {
            let key = eff.into_data();
            let resolved = format!("resolved({})", key);
            Some(Ok(ResumeSignal::Value(Data::string(resolved))))
        } else {
            None
        }
    }))
    .unwrap();
    assert_eq!(async_res, "resolved(alpha):resolved(beta)");
}

#[test]
fn security_and_panic_hardening_audit_regressions() {
    use kikkoscript::{
        common::{
            effect::{Effect as RaisedEffect, EffectType},
            Span,
            Module,
        },
        compile_with_prelude,
    };

    // 1. Macro definition-time infinite loop is bounded (closes register_macro bypass).
    let macro_def_dos = r#"
macro bad = do
    loop = x -> loop x
    loop 0
end
1
"#;
    assert!(
        compile_with_prelude(Source::source(macro_def_dos)).is_err(),
        "infinite loop during macro definition must hit macro step budget"
    );

    // 2. Macro DAG amplification bomb is caught by MAX_DECODED_NODES.
    let macro_dag_dos = r#"
macro boom = [_] -> do
    dup = (n, t) -> if n == 0 do t else dup (n - 1, Form [t, t]) end
    dup (22, Lit 1)
end
boom 0
"#;
    assert!(
        compile_with_prelude(Source::source(macro_dag_dos)).is_err(),
        "exponential macro DAG output must be rejected by node limit"
    );

    // 3. Static trait impls cannot form dynamic cross-protocol delegation cycles
    //    because each `impl` must resolve against already-declared `impl`s in scope.
    let forward_trait_cycle = r#"
trait P[a] = do f :: a -> Int end
trait Q[a] = do g :: a -> Int end
impl P for Int = do f = g end
impl Q for Int = do g = f end
f 1
"#;
    let mut host = Host::sandbox(100_000);
    let err = host
        .eval_str(forward_trait_cycle)
        .expect_err("unresolved cross-trait delegation must be rejected statically");
    assert!(
        err.to_string().contains("No `impl` of trait `Q`"),
        "unexpected trait error: {}",
        err
    );

    // 4. Budget exhaustion does NOT execute user `defer` bodies or overflow Rust stack.
    #[derive(Effect)]
    struct Ping;
    let mut deferred_ran = false;
    let budget_defer = r#"
effect Ping
loop = x -> loop (x + 1)
defer (Ping ())
loop 0
"#;
    let mut strict = Host::sandbox(500).on_effect::<Ping, (), _>(|_| {
        deferred_ran = true;
        Ok(())
    });
    let err = strict
        .eval_str(budget_defer)
        .expect_err("infinite loop must hit step budget");
    drop(strict);
    assert!(err.to_string().contains("Budget"));
    assert!(
        !deferred_ran,
        "untrusted user `defer` must NOT execute after step budget exhaustion"
    );

    // 5. Map/Set allocations respect sandbox memory budget.
    let map_bomb = r#"
build = (n, m) -> if n == 0 do m else build (n - 1, map-assoc n n m) end
build (500, map-empty ())
"#;
    let mut mem_host = Host::sandbox(200_000).with_memory_budget(4096);
    assert!(
        mem_host.eval_str(map_bomb).is_err(),
        "Map growth exceeding memory budget must fail cleanly"
    );

    // 6. Deep nesting & flat unary chains return clean Syntax errors (no stack overflow).
    let deep_parens = format!("{}1{}", "(".repeat(200), ")".repeat(200));
    assert!(compile_with_prelude(Source::source(&deep_parens)).is_err());
    let flat_unary = format!("{}1", "- ".repeat(200));
    assert!(compile_with_prelude(Source::source(&flat_unary)).is_err());
    let flat_and = format!("{}true", "true and ".repeat(200));
    assert!(compile_with_prelude(Source::source(&flat_and)).is_err());
    let deep_interp = format!("{}1{}", "\"${".repeat(80), "}\"".repeat(80));
    assert!(compile_with_prelude(Source::source(&deep_interp)).is_err());

    // 7. Empty parenthesized whitespace `(   )` parses cleanly as `()` (no panic).
    let mut h = Host::sandbox(50_000);
    assert_eq!(h.eval_str("(   )").unwrap(), Data::Unit);

    // 8. `clamp` with NaN returns NaN (no panic); `floor`/`bytes-write-u32-be`/`f64-zeros`
    //    raise recoverable conditions on invalid inputs instead of silently corrupting.
    let numeric_guards = r#"
nan-val = sqrt (-1.0)
clamped-nan = clamp 0.0 1.0 nan-val
f-rec = handle do floor nan-val end with do | raise :std/invalid-float _ -> -1 end
u32-rec = handle do bytes-write-u32-be (-5) end with do | raise :std/invalid-range _ -> bytes-empty () end
z-rec = handle do f64-zeros (-3) end with do | raise :std/invalid-length _ -> f64-zeros 0 end
(clamped-nan != 0.0, f-rec, bytes-len u32-rec, f64-len z-rec)
"#;
    assert_eq!(
        h.eval_str(numeric_guards).unwrap(),
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Integer(-1),
            Data::Integer(0),
            Data::Integer(0),
        ])
    );

    // 9. Lexer `\xHH`, `\u{...}` escapes, scientific floats, and full-whitespace `str-words`.
    let lex_and_words = r#"
s = "\x41\u{1F600}"
sci = (1e5 == 100000.0, 1.5e-2 == 0.015, 2.5E+3 == 2500.0)
ws = str-words "  foo\tbar\nbaz\r\nqux\u{00A0}end  "
(s, sci, ws)
"#;
    assert_eq!(
        h.eval_str(lex_and_words).unwrap(),
        Data::tuple(vec![
            Data::string("A😀"),
            Data::tuple(vec![
                Data::Boolean(true),
                Data::Boolean(true),
                Data::Boolean(true),
            ]),
            Data::list(vec![
                Data::string("foo"),
                Data::string("bar"),
                Data::string("baz"),
                Data::string("qux"),
                Data::string("end"),
            ]),
        ])
    );

    // 10. Diagnostics: multiline span across lines 9..12 never panics, and
    //     mismatched delimiter order names opening then closing properly.
    let lines12 = Source::source("1\n2\n3\n4\n5\n6\n7\n8\n9\n10\n11\n12\n");
    let multi = Span::new(&lines12, 16, 10).format();
    let rendered_multi = format!("{}", multi);
    assert!(rendered_multi.contains("10 >") && rendered_multi.contains("12 >"));

    let mismatch_err = compile_with_prelude(Source::source("( 1 ]")).unwrap_err().to_string();
    assert!(
        mismatch_err.contains("Mismatched opening parenthesis and closing square bracket"),
        "expected un-swapped delimiter error, got:\n{}",
        mismatch_err
    );

    // 11. `Effect::matches` preserves payload when deserialization fails.
    struct ExpectInt(#[allow(dead_code)] i64);
    impl kikkoscript::common::Inject for ExpectInt {
        fn serialize(this: Self) -> Data {
            Data::Integer(this.0)
        }
        fn deserialize(data: Data) -> Option<Self> {
            match data {
                Data::Integer(n) => Some(ExpectInt(n)),
                _ => None,
            }
        }
    }
    impl EffectType for ExpectInt {
        const NAME: &'static str = "TestEff";
    }
    let mut eff = RaisedEffect::new(
        kikkoscript::common::effect::EffectId::fresh(),
        "TestEff",
        Data::string("not-an-int"),
    );
    assert!(eff.matches::<ExpectInt>().is_none());
    assert_eq!(
        eff.data(),
        Some(&Data::string("not-an-int")),
        "failed Effect::matches must leave unmatched_data intact"
    );

    // 12. `Module::new_from_dir` rejects cyclic directory symlinks cleanly (Unix).
    #[cfg(unix)]
    {
        let dir = std::env::temp_dir().join(format!(
            "kikko_symlink_cycle_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("main.kk"), "1\n").unwrap();
        let sub = dir.join("loopdir");
        std::os::unix::fs::symlink(&dir, &sub).unwrap();
        let res = Module::new_from_dir(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let msg = res.expect_err("symlink directory cycle must return Err");
        assert!(msg.message().contains("Cyclic"), "expected cycle error, got: {}", msg);
    }
}

#[test]
fn static_host_ffi_typing_bytecode_fingerprint_async_defers_bounded_par_call_and_derive_generics() {
    use kikkoscript::{common::Ty, Host, HostError, HostModule, Inject, Source};

    // 1. Static Host FFI typing rejects mismatched arg types & unknown module
    //    fields at COMPILE TIME (`HostError::Syntax`), while `with_raw_fn` stays
    //    polymorphic.
    let metrics = HostModule::new("metrics")
        .with_fn("inc", |(name, n): (String, i64)| Ok((name, n + 1)))
        .with_value("version", 3_i64);
    let mut host = Host::new()
        .with_fn("slugify", |s: String| Ok(s.to_lowercase()))
        .with_raw_fn("id-raw", Ok)
        .with_module(metrics);

    assert_eq!(
        host.eval_str_as::<String>("slugify \"HELLO\"").unwrap(),
        "hello"
    );
    assert_eq!(
        host.eval_str_as::<(String, i64)>("metrics.inc (\"hits\", metrics.version)")
            .unwrap(),
        ("hits".to_string(), 4)
    );
    assert_eq!(
        host.eval_str_as::<(i64, String)>("(id-raw 7, id-raw \"ok\")")
            .unwrap(),
        (7, "ok".to_string())
    );

    let bad_arg = host.eval_str("slugify 123").unwrap_err();
    assert!(
        matches!(bad_arg, HostError::Syntax(_)),
        "expected compile-time type error for `slugify 123`, got: {:?}",
        bad_arg
    );

    let bad_field = host.eval_str("metrics.nonexistent 1").unwrap_err();
    assert!(
        matches!(bad_field, HostError::Syntax(_)),
        "expected compile-time missing-field error for `metrics.nonexistent`, got: {:?}",
        bad_field
    );

    // 2. `HostBytecode` rejects running on a host with mismatched globals.
    let bc = host.compile_bytecode(Source::source("slugify \"A\"")).unwrap();
    let mut other_host = Host::new().with_value("unrelated", 1_i64);
    let mismatch = other_host.run_bytecode(bc).unwrap_err();
    assert!(
        matches!(mismatch, HostError::GlobalMismatch { .. }),
        "expected HostError::GlobalMismatch, got: {:?}",
        mismatch
    );

    // 3. `Host::run_closure_async` drains `defer` cleanups when async handler
    //    returns Err OR when an unhandled effect escapes.
    let cleaned = std::sync::Arc::new(std::sync::Mutex::new(Vec::<String>::new()));
    let cleaned_cb = std::sync::Arc::clone(&cleaned);
    let mut async_host = Host::new().with_fn("mark", move |msg: String| {
        cleaned_cb.lock().unwrap().push(msg);
        Ok(())
    });
    let async_src = r#"
effect Fetch
f = -> do
    defer (mark "async-defer-1")
    defer (mark "async-defer-2")
    Fetch "https://example.invalid"
end
f ()
"#;
    let closure = async_host.compile_source(Source::source(async_src)).unwrap();
    let async_err = block_on_ready(async_host.run_closure_async(closure, |_eff| async {
        Some(Err("network timeout".to_string()))
    }))
    .unwrap_err();
    assert!(async_err.to_string().contains("network timeout"));
    assert_eq!(
        *cleaned.lock().unwrap(),
        vec!["async-defer-2".to_string(), "async-defer-1".to_string()],
        "run_closure_async must drain `defer` cleanups LIFO on async handler error"
    );

    // Also verify unhandled async effect (`None`) drains `defer`s LIFO.
    cleaned.lock().unwrap().clear();
    let closure2 = async_host.compile_source(Source::source(async_src)).unwrap();
    let unhandled_err =
        block_on_ready(async_host.run_closure_async(closure2, |_eff| async { None })).unwrap_err();
    assert!(unhandled_err.to_string().contains("Fetch"));
    assert_eq!(
        *cleaned.lock().unwrap(),
        vec!["async-defer-2".to_string(), "async-defer-1".to_string()],
        "run_closure_async must drain `defer` cleanups LIFO on unhandled effect"
    );

    // 4. Bounded `Host::par_call` accepts Builtins directly (`str-upper`) and
    //    handles large workloads cleanly using a bounded worker pool.
    let mut par_host = Host::sandbox(200_000);
    let upper_builtin = par_host.eval_str("str-upper").unwrap();
    let inputs: Vec<String> = (0..120).map(|i| format!("item-{}", i)).collect();
    let outputs: Vec<String> = par_host
        .par_call(&upper_builtin, inputs)
        .expect("par_call must accept Builtin callables cleanly");
    assert_eq!(outputs.len(), 120);
    assert_eq!(outputs[0], "ITEM-0");
    assert_eq!(outputs[119], "ITEM-119");

    // 5. `#[derive(Inject)]` supports generic structs/enums, zero-field tuples,
    //    `#[inject(name = "...")]`, `Title-Kebab` auto-matching, and exact `Ty`
    #[derive(Debug, PartialEq, Inject)]
    struct Boxed<T> {
        inner_val: T,
    }

    #[derive(Debug, PartialEq, Inject)]
    struct EmptyTuple();

    #[derive(Debug, PartialEq, Inject)]
    enum ApiOutcome<T> {
        AllGood(T),
        #[inject(name = "Not-Found")]
        Missing,
    }

    let b = Boxed { inner_val: 42_i64 };
    assert_eq!(Boxed::<i64>::deserialize(Boxed::serialize(b)).unwrap(), Boxed { inner_val: 42 });
    assert!(matches!(Boxed::<i64>::ty(), Ty::Record(_)));

    assert_eq!(EmptyTuple::serialize(EmptyTuple()), Data::Unit);
    assert_eq!(EmptyTuple::deserialize(Data::Unit), Some(EmptyTuple()));
    assert_eq!(EmptyTuple::ty(), Ty::Unit);

    // Custom `#[inject(name = "Not-Found")]` round-trips cleanly:
    assert_eq!(
        ApiOutcome::<i64>::serialize(ApiOutcome::Missing),
        Data::label("Not-Found", Data::Unit)
    );
    assert_eq!(
        ApiOutcome::<i64>::deserialize(Data::label("Not-Found", Data::Unit)),
        Some(ApiOutcome::Missing)
    );
    // Automatic `Title-Kebab` AND `PascalCase` both deserialize for `AllGood`:
    assert_eq!(
        ApiOutcome::<i64>::deserialize(Data::label("All-Good", Data::Integer(7))),
        Some(ApiOutcome::AllGood(7))
    );
    assert_eq!(
        ApiOutcome::<i64>::deserialize(Data::label("AllGood", Data::Integer(7))),
        Some(ApiOutcome::AllGood(7))
    );
}

#[test]
fn rounds_9_and_10_type_soundness_and_host_ffi_derive() {
    use kikkoscript::{typecheck_with_prelude, Data, Host, Inject, Source};

    // 1. Round 9 (#19): bare label unified as function closes its variant tail
    //    so a multi-variant value (`if true do None else Some 42 end`) cannot
    //    be called as a constructor and crash at runtime.
    let bad_label_call = r#"
x = if true do None else Some 42 end
map x [1, 2]
"#;
    assert!(
        typecheck_with_prelude(Source::source(bad_label_call)).is_err(),
        "multi-variant value must NOT unify as a bare label constructor function"
    );

    // 2. Round 9 (#19): `type Regex = Int` cannot shadow built-in `Regex`.
    assert!(
        typecheck_with_prelude(Source::source("type Regex = Int\n1")).is_err(),
        "redefining built-in Regex must fail"
    );

    // 3. Round 10 (#20): `Host::with_fn::<(Data, Data), Data>` freshens each
    //    wildcard `TyVarId(0)` independently (typing as `(a, b) -> c`, not `(a, a) -> a`).
    let mut host = Host::new().with_fn("pair-tag", |(a, b): (Data, Data)| {
        Ok(Data::string(format!("{}:{}", a, b)))
    });
    assert_eq!(
        host.eval_str(r#"pair-tag (42, "kikko")"#).unwrap(),
        Data::string("42:kikko")
    );

    // 4. Round 10 (#20): `#[derive(Inject)]` strips `r#` on raw identifier fields.
    #[derive(Debug, PartialEq, Inject)]
    #[inject(crate = "kikkoscript::common")]
    struct Event {
        r#type: String,
        r#match: i64,
    }
    let ev = Event {
        r#type: "click".to_string(),
        r#match: 7,
    };
    let serialized = Event::serialize(ev);
    let mut host2 = Host::new().with_value("ev", serialized.clone());
    assert_eq!(
        host2.eval_str("(ev.type, ev.match)").unwrap(),
        Data::tuple(vec![Data::string("click"), Data::Integer(7)])
    );
    assert_eq!(
        Event::deserialize(serialized),
        Some(Event {
            r#type: "click".to_string(),
            r#match: 7,
        })
    );
}

#[test]
fn rounds_11_and_12_session_adt_persistence_async_warnings_and_callable_labels() {
    use kikkoscript::{Data, Host, ResumeSignal, Session};

    // 1. Round 11 (#21): ADT, `trait`, `impl`, persisted ADT values, and
    //    constrained polymorphic functions persist cleanly across `Session` prompts.
    let mut sess = Session::with_prelude().unwrap();
    sess.eval_str("type Boxed = | Boxed-Val Int | Boxed-Empty")
        .unwrap();
    sess.eval_str(
        "trait Describe[a] = do desc :: a -> String end\nimpl Describe for Boxed = do desc = b -> match b do | Boxed-Val n -> to-string n | Boxed-Empty -> \"empty\" end end",
    )
    .unwrap();
    let res = sess
        .eval_str("(desc (Boxed-Val 42), desc Boxed-Empty)")
        .unwrap();
    assert_eq!(
        res,
        Data::tuple(vec![Data::string("42"), Data::string("empty")])
    );
    sess.eval_str("item = Boxed-Val 99").unwrap();
    sess.eval_str("shout = x -> str-upper (desc x)").unwrap();
    assert_eq!(
        sess.eval_str("(desc item, shout item, shout Boxed-Empty)").unwrap(),
        Data::tuple(vec![
            Data::string("99"),
            Data::string("99"),
            Data::string("EMPTY"),
        ])
    );

    // 2. Round 11 (#21): typed recursive redefinition in Session works cleanly.
    sess.eval_str("fact = n -> n").unwrap();
    sess.eval_str("fact :: Int -> Int\nfact = n -> if n <= 1 do 1 else n * fact (n - 1) end")
        .unwrap();
    assert_eq!(sess.eval_str("fact 5").unwrap(), Data::Integer(120));

    // 3. Round 12 (#24): `Host::call_fn` and `Host::par_call` invoke bare `Data::Label`.
    let mut host = Host::new();
    let some_ctor = Data::label("Some", Data::Unit);
    assert_eq!(
        host.call_fn(&some_ctor, Data::Integer(9)).unwrap(),
        Data::label("Some", Data::Integer(9))
    );
    let wrapped: Vec<Option<i64>> = host.par_call(&some_ctor, vec![1_i64, 2, 3]).unwrap();
    assert_eq!(wrapped, vec![Some(1), Some(2), Some(3)]);

    // 4. Round 12 (#22): `run_closure_async` delivers advisory `warn` to `async_handler`.
    use std::future::Future;
    use std::sync::atomic::{AtomicBool, Ordering};
    let mut async_host = Host::new();
    let saw_warning = std::sync::Arc::new(AtomicBool::new(false));
    let saw_clone = std::sync::Arc::clone(&saw_warning);
    let fut = async_host.eval_str_async("warn :note \"async-seen\"\n42", move |eff| {
        let is_w = eff.is_warning();
        let flag = std::sync::Arc::clone(&saw_clone);
        async move {
            if is_w {
                flag.store(true, Ordering::SeqCst);
                Some(Ok(ResumeSignal::Value(Data::Unit)))
            } else {
                None
            }
        }
    });
    let waker = noop_waker();
    let mut cx = std::task::Context::from_waker(&waker);
    let mut pinned = std::pin::pin!(fut);
    match pinned.as_mut().poll(&mut cx) {
        std::task::Poll::Ready(Ok(val)) => {
            assert_eq!(val, Data::Integer(42));
        }
        other => panic!("expected immediate Ready(Ok(42)), got {:?}", other),
    }
    assert!(
        saw_warning.load(Ordering::SeqCst),
        "async_handler must receive advisory Warning effects when no sync warning_handler is set"
    );
}

#[test]
fn adversarial_async_closures_cancellation_defer_restarts_and_budgets() {
    use kikkoscript::{Data, Host, HostError, ResumeSignal};
    use std::future::Future;
    use std::pin::Pin;
    use std::sync::{
        atomic::{AtomicUsize, Ordering},
        Arc, Mutex,
    };
    use std::task::{Context, Poll};

    // Custom multi-poll Future that yields `Poll::Pending` `remaining` times
    // before resolving, proving `run_closure_async` survives real suspension.
    struct YieldTimes<T> {
        remaining: usize,
        value: Option<T>,
    }
    impl<T: Unpin> Future for YieldTimes<T> {
        type Output = T;
        fn poll(mut self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Self::Output> {
            if self.remaining > 0 {
                self.remaining -= 1;
                Poll::Pending
            } else {
                Poll::Ready(self.value.take().expect("polled after completion"))
            }
        }
    }

    use crate::test_helpers::drive_async as drive_to_ready;

    // 1. Stateful `FnMut` closure + multi-poll `Poll::Pending` + async
    //    `InvokeRestart` + sync `Host::with_fn` + sync `on_effect` interop.
    let shared_counter = Arc::new(AtomicUsize::new(0));
    let counter_for_fn = Arc::clone(&shared_counter);
    let log = Arc::new(Mutex::new(Vec::<String>::new()));

    #[derive(Effect)]
    struct SyncTag(String);

    let sync_seen = Arc::new(Mutex::new(Vec::<String>::new()));
    let sync_seen_cb = Arc::clone(&sync_seen);

    let mut host = Host::new()
        .with_fn("bump", move |delta: i64| -> Result<i64, String> {
            let prev = counter_for_fn.fetch_add(delta as usize, Ordering::SeqCst);
            Ok((prev as i64) + delta)
        })
        .on_effect::<SyncTag, (), _>(move |SyncTag(s)| {
            sync_seen_cb.lock().unwrap().push(s);
            Ok(())
        });

    let script = r#"
effect SyncTag
effect AsyncFetch

a = bump 10
SyncTag "sync-1"
b = AsyncFetch "first"
c = restart do
    raise :need-fix "bad-input"
end with do
    | :repair v -> (if is-int v do v else 0 end) + bump 5
end
d = AsyncFetch "second"
(a, b, c, d)
"#;
    let mut call_seq = 0usize;
    let log_for_async2 = Arc::clone(&log);
    let (res, polls) = drive_to_ready(host.eval_str_async(script, move |eff| {
        call_seq += 1;
        let seq = call_seq;
        let log_clone = Arc::clone(&log_for_async2);
        async move {
            YieldTimes {
                remaining: 2,
                value: Some(()),
            }
            .await;
            log_clone
                .lock()
                .unwrap()
                .push(format!("{}:{}", seq, eff.name()));
            if eff.is_condition() {
                Some(Ok(ResumeSignal::InvokeRestart(
                    "repair".into(),
                    Data::Integer(100),
                )))
            } else if eff.name() == "AsyncFetch" {
                Some(Ok(ResumeSignal::Value(Data::Integer((seq * 7) as i64))))
            } else {
                None
            }
        }
    }));
    assert!(polls >= 7, "expected real multi-poll suspension, got {}", polls);
    assert_eq!(
        res.unwrap(),
        Data::tuple(vec![
            Data::Integer(10),
            Data::Integer(7),
            Data::Integer(115),
            Data::Integer(21),
        ])
    );
    assert_eq!(*sync_seen.lock().unwrap(), vec!["sync-1".to_string()]);
    assert_eq!(
        *log.lock().unwrap(),
        vec![
            "1:AsyncFetch".to_string(),
            "2:Condition".to_string(),
            "3:AsyncFetch".to_string(),
        ]
    );

    // 2. Async `defer` unwinding: an inner `defer` fails asynchronously while
    //    the outer `defer` STILL executes cleanly in LIFO order with no loop.
    let defer_log = Arc::new(Mutex::new(Vec::<String>::new()));
    let defer_log_cb = Arc::clone(&defer_log);
    let mut defer_host = Host::new();
    let defer_script = r#"
effect AsyncLog
defer (AsyncLog "outer-cleanup")
defer (AsyncLog "inner-fails")
raise :trigger 1
"#;
    let (err, _) = drive_to_ready(defer_host.eval_str_async(defer_script, move |eff| {
        let log_c = Arc::clone(&defer_log_cb);
        async move {
            YieldTimes {
                remaining: 1,
                value: Some(()),
            }
            .await;
            if eff.name() == "AsyncLog" {
                let msg = match eff.data() {
                    Some(Data::String(s)) => s.as_str().to_string(),
                    _ => String::new(),
                };
                log_c.lock().unwrap().push(msg.clone());
                if msg == "inner-fails" {
                    Some(Err("inner-cleanup-broken".into()))
                } else {
                    Some(Ok(ResumeSignal::Value(Data::Unit)))
                }
            } else {
                None
            }
        }
    }));
    assert!(
        err.is_err(),
        "unhandled condition plus failing inner defer must return Err"
    );
    assert_eq!(
        *defer_log.lock().unwrap(),
        vec!["inner-fails".to_string(), "outer-cleanup".to_string()]
    );

    // 3. Rejecting an advisory `Warning` in `async_handler` tags Trace as `"Warning"`.
    let mut warn_host = Host::new();
    let (warn_res, _) = drive_to_ready(warn_host.eval_str_async(
        "warn :deprecated \"old-api\"\n1",
        |eff| async move {
            if eff.is_warning() {
                Some(Err("warnings are fatal".into()))
            } else {
                None
            }
        },
    ));
    match warn_res {
        Err(HostError::Runtime(trace)) => assert_eq!(trace.kind(), "Warning"),
        other => panic!("expected Warning trace error, got {:?}", other),
    }

    // 4. Mid-`.await` Future cancellation (dropping pinned future while suspended)
    //    must drop cleanly with zero Arc leaks and leave `Host` reusable.
    let mut cancel_host = Host::new();
    let compiled = cancel_host
        .compile_source(Source::source(
            "effect Wait\nclosure-val = x -> x + 1\nWait ()\nclosure-val 41",
        ))
        .unwrap();
    let weak_lambda = Arc::downgrade(&compiled.lambda);
    {
        let fut = cancel_host.run_closure_async(compiled, |_eff| YieldTimes {
                remaining: 5,
                value: Some(Some(Ok(ResumeSignal::Value(Data::Unit)))),
            });
        let waker = noop_waker();
        let mut cx = Context::from_waker(&waker);
        let mut pinned = std::pin::pin!(fut);
        assert!(matches!(pinned.as_mut().poll(&mut cx), Poll::Pending));
        // Drop `pinned` immediately while the Fiber is suspended mid-effect.
    }
    assert_eq!(
        weak_lambda.strong_count(),
        0,
        "dropped mid-yield async Future must release all Lambda/Fiber Arcs"
    );
    assert_eq!(cancel_host.eval_str("1 + 2").unwrap(), Data::Integer(3));

    // 5. Budget exhaustion inside `eval_str_async` skips untrusted `defer`s cleanly.
    let defer_ran = Arc::new(AtomicUsize::new(0));
    let defer_ran_cb = Arc::clone(&defer_ran);
    let mut strict_host = Host::sandbox(400);
    let (budget_err, _) = drive_to_ready(strict_host.eval_str_async(
        "effect Ping\nloop = n -> loop (n + 1)\ndefer (Ping ())\nloop 0",
        move |_eff| {
            let c = Arc::clone(&defer_ran_cb);
            async move {
                c.fetch_add(1, Ordering::SeqCst);
                Some(Ok(ResumeSignal::Value(Data::Unit)))
            }
        },
    ));
    match budget_err {
        Err(HostError::Runtime(trace)) => assert_eq!(trace.kind(), "Budget"),
        other => panic!("expected Budget error in async sandbox, got {:?}", other),
    }
    assert_eq!(
        defer_ran.load(Ordering::SeqCst),
        0,
        "untrusted defer must not execute after async step budget exhaustion"
    );

    // 6. Concurrent `Host::par_call` invoking a stateful Rust `HostFn` closure
    //    capturing `Arc<Mutex<...>>` across worker threads.
    let par_sum = Arc::new(Mutex::new(0_i64));
    let par_sum_cb = Arc::clone(&par_sum);
    let mut par_host = Host::new().with_fn("add-shared", move |x: i64| -> Result<i64, String> {
        let mut guard = par_sum_cb.lock().unwrap();
        *guard += x;
        Ok(x * 2)
    });
    let fn_val = par_host.eval_str("x -> add-shared x").unwrap();
    let results: Vec<i64> = par_host.par_call(&fn_val, (1..=32_i64).collect()).unwrap();
    assert_eq!(results, (1..=32_i64).map(|x| x * 2).collect::<Vec<_>>());
    assert_eq!(*par_sum.lock().unwrap(), 32 * 33 / 2);
}

#[test]
fn multithreaded_send_closure_per_task_hosts_and_multi_hop_fiber_migration() {
    use kikkoscript::{compile_source_checked, HostBytecode, Lambda, Source};
    use std::future::Future;
    use std::pin::Pin;
    use std::sync::{Arc, Mutex};
    use std::task::{Context, Poll};

    fn assert_send<T: Send>() {}
    fn assert_sync<T: Sync>() {}

    // 1. Compile-time proof that `Fiber`, `Closure`, `Lambda`, `Data`, and
    //    `HostBytecode` are `Send` (and `Lambda`/`HostBytecode` are `Sync` too).
    assert_send::<Fiber>();
    assert_send::<Closure>();
    assert_send::<Lambda>();
    assert_send::<Data>();
    assert_send::<HostBytecode>();
    assert_sync::<Lambda>();
    assert_sync::<HostBytecode>();

    struct YieldOnce(bool);
    impl Future for YieldOnce {
        type Output = ();
        fn poll(mut self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<()> {
            if self.0 {
                self.0 = false;
                Poll::Pending
            } else {
                Poll::Ready(())
            }
        }
    }

    fn poll_ready<F: Future>(fut: F) -> F::Output {
        let waker = noop_waker();
        let mut cx = Context::from_waker(&waker);
        let mut pinned = std::pin::pin!(fut);
        loop {
            if let Poll::Ready(v) = pinned.as_mut().poll(&mut cx) {
                return v;
            }
        }
    }

    // 2. Compile once on the main thread into `Send + Sync` `HostBytecode`, then
    //    spawn 4 worker threads, each owning a per-task `Host` running
    //    `run_closure_async` concurrently with distinct local mutable state.
    let template_host = Host::new();
    let bytecode = template_host
        .compile_bytecode(Source::source(
            r#"
effect WorkerId
effect AsyncStep
w = WorkerId ()
a = AsyncStep (w * 10)
b = AsyncStep (a + 1)
(w, a, b)
"#,
        ))
        .expect("bytecode must compile cleanly");
    let shared_bc = Arc::new(bytecode);

    let mut handles = Vec::new();
    for worker_id in 1_i64..=4_i64 {
        let bc = Arc::clone(&shared_bc);
        handles.push(std::thread::spawn(move || {
            let mut local_host = Host::new();
            let closure = Closure::wrap(Arc::clone(bc.lambda()));
            let mut calls = 0_i64;
            poll_ready(local_host.run_closure_async(closure, move |eff| {
                calls += 1;
                let step_no = calls;
                async move {
                    YieldOnce(true).await;
                    match eff.name() {
                        "WorkerId" => Some(Ok(ResumeSignal::Value(Data::Integer(worker_id)))),
                        "AsyncStep" => {
                            let n = match eff.data() {
                                Some(Data::Integer(v)) => *v,
                                _ => 0,
                            };
                            Some(Ok(ResumeSignal::Value(Data::Integer(n + step_no))))
                        }
                        _ => None,
                    }
                }
            }))
            .unwrap()
        }));
    }

    for (idx, h) in handles.into_iter().enumerate() {
        let w = (idx + 1) as i64;
        let expected_a = w * 10 + 2; // step_no = 2 (after WorkerId was step 1)
        let expected_b = expected_a + 1 + 3; // step_no = 3
        assert_eq!(
            h.join().unwrap(),
            Data::tuple(vec![
                Data::Integer(w),
                Data::Integer(expected_a),
                Data::Integer(expected_b),
            ])
        );
    }

    // 3. Multi-hop suspended `Fiber` migration across 2 worker threads with LIFO `defer`:
    //    Main starts Fiber -> Worker 1 handles `StepA` -> Worker 2 handles `StepB`
    //    and `LogDefer` -> Main verifies final result and cleanup log.
    let (lam, _) = compile_source_checked(Source::source(
        r#"
effect StepA
effect StepB
effect LogDefer

defer (LogDefer "cleaned-on-worker-2")
x = StepA 10
y = StepB (x + 5)
x + y
"#,
    ))
    .unwrap();
    let mut fiber = Fiber::init(Closure::wrap(lam));
    let eff_a = match fiber.resume(None).unwrap() {
        Step::Effect(e) => e,
        other => panic!("expected StepA on main thread, got {:?}", other),
    };
    assert_eq!(eff_a.name(), "StepA");
    let a_arg = match eff_a.data() {
        Some(Data::Integer(n)) => *n,
        other => panic!("expected Int payload, got {:?}", other),
    };

    let (fiber_after_w1, b_arg) = std::thread::spawn(move || {
        let eff_b = match fiber.resume(Some(Data::Integer(a_arg * 2))).unwrap() {
            Step::Effect(e) => e,
            other => panic!("expected StepB on worker 1, got {:?}", other),
        };
        assert_eq!(eff_b.name(), "StepB");
        let n = match eff_b.data() {
            Some(Data::Integer(v)) => *v,
            other => panic!("expected Int payload, got {:?}", other),
        };
        (fiber, n)
    })
    .join()
    .unwrap();

    let defer_seen = Arc::new(Mutex::new(Vec::<String>::new()));
    let defer_seen_w2 = Arc::clone(&defer_seen);
    let final_val = std::thread::spawn(move || {
        let mut f = fiber_after_w1;
        let mut step = f.resume(Some(Data::Integer(b_arg + 100))).unwrap();
        loop {
            match step {
                Step::Done(val) => return val,
                Step::Effect(eff) if eff.name() == "LogDefer" => {
                    if let Some(Data::String(s)) = eff.data() {
                        defer_seen_w2.lock().unwrap().push(s.as_str().to_string());
                    }
                    step = f.resume(Some(Data::Unit)).unwrap();
                }
                other => panic!("unexpected step on worker 2: {:?}", other),
            }
        }
    })
    .join()
    .unwrap();

    // x = 20, b_arg = 25, y = 125, x + y = 145
    assert_eq!(final_val, Data::Integer(145));
    assert_eq!(
        *defer_seen.lock().unwrap(),
        vec!["cleaned-on-worker-2".to_string()]
    );
}

#[test]
fn learn_x_in_y_minutes_rust_crate_condition_restart_example() {
    use kikkoscript::{Data, Effect, Host, Inject, ResumeSignal};

    #[derive(Debug, PartialEq, Inject)]
    struct ServiceSpec {
        service_name: String,
        listen_port: i64,
        secret_uri: String,
    }

    #[derive(Effect, Debug, Clone)]
    #[effect(name = "Fetch-Secret")]
    struct FetchSecret {
        key_name: String,
    }

    fn eval_policy(script: &str, strict_prod: bool) -> Result<ServiceSpec, kikkoscript::HostError> {
        let mut host = Host::sandbox(200_000)
            .with_fn("slugify", |s: String| Ok(s.to_lowercase()))
            .on_effect::<FetchSecret, String, _>(|req| Ok(format!("vault://{}", req.key_name)))
            .on_warning(|_eff| Ok(ResumeSignal::Value(Data::Unit)))
            .on_condition(move |eff| {
                if !strict_prod && eff.restarts().iter().any(|r| r == "use-value") {
                    Some(Ok(ResumeSignal::InvokeRestart(
                        "use-value".into(),
                        Data::Integer(8080),
                    )))
                } else {
                    None
                }
            });

        host.eval_str_as(script)
    }

    let script = r#"
effect Fetch-Secret
type Port = Int where n -> n >= 1 and n <= 65535
record Secret-Req = { key-name :: String }
record Service-Spec = { service-name :: String, listen-port :: Int, secret-uri :: String }

port :: Port = 99999
token = Fetch-Secret (Secret-Req { key-name = "edge-api" })
Service-Spec { service-name = slugify "Edge-Gateway", listen-port = port, secret-uri = token }
"#;

    let dev = eval_policy(script, false).expect("dev mode must patch port in place via :use-value");
    assert_eq!(
        dev,
        ServiceSpec {
            service_name: "edge-gateway".into(),
            listen_port: 8080,
            secret_uri: "vault://edge-api".into(),
        }
    );

    let prod_err = eval_policy(script, true).expect_err("strict prod mode must abort on bad port");
    assert!(
        prod_err.to_string().contains(":std/contract-failed"),
        "expected :std/contract-failed in strict prod mode, got: {}",
        prod_err
    );
}

#[test]
fn effect_trace_replay_comprehensive_drift_concurrency_tcp_nan_and_with_fn_caveat() {
    use std::collections::BTreeMap;
    use std::io::{BufRead, BufReader, Write as _};
    use std::net::TcpListener;
    use std::sync::atomic::{AtomicI64, Ordering};
    use std::sync::Arc;
    use std::thread;

    // 1. Full multi-capability recording: Clock-Now, Clock-Monotonic, Read-Env,
    //    Read-File, Random, Write, warn, raise + InvokeRestart, NaN float payload,
    //    cooperative `std.concurrency` interleaved effects, AND live TCP (`UserData`).
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let tcp_port = listener.local_addr().unwrap().port() as i64;
    let server = thread::spawn(move || {
        let (mut stream, _) = listener.accept().unwrap();
        let mut reader = BufReader::new(stream.try_clone().unwrap());
        let mut line = String::new();
        let _ = reader.read_line(&mut line);
        let reply = format!("ECHO:{}\n", line.trim());
        let _ = stream.write_all(reply.as_bytes());
        let _ = stream.flush();
    });

    let tmp_dir = std::env::temp_dir().join(format!(
        "kk_replay_audit_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).unwrap();
    fs::write(tmp_dir.join("cfg.txt"), "tier=gold").unwrap();

    let script = format!(
        r#"
use std.concurrency.{{ scope, fork, await, yield }}
use std.os.{{ clock-now, clock-monotonic, env, read-file }}
use std.net.{{ Tcp-Open, Tcp-Close, tcp-write-str, tcp-try-read-str }}

effect Random
effect Write
effect Log-Float

record Audit-Env = {{ env :: String }}
record Fix-Key = {{ key :: String }}

now  = clock-now ()
t0   = clock-monotonic ()
env-val = unwrap-or "none" (env "APP_ENV")
file = result-or "missing" (read-file "cfg.txt")
warn :audit-note (Audit-Env {{ env = env-val }})

;; Interleaved cooperative tasks yielding host effects deterministically
pair = scope (s -> do
    a = fork s (-> do
        r = Random ()
        yield s
        Write "A"
        r
    end)
    b = fork s (-> do
        yield s
        r = Random ()
        Write "B"
        r
    end)
    (await s a, await s b)
end)

;; NaN float payload tests canonical NaN equality in replay verification
nan-val = sqrt (-1.0)
Log-Float nan-val

;; Live condition + host restart invocation
patched = do
    on-restart do | :use-value v -> v end
    raise :need-fix (Fix-Key {{ key = "port" }})
end

;; Live TCP UserData handle (`ManagedTcpSocket`) round-tripped inside EffectTrace
tcp-reply = match Tcp-Open (Tcp-Target {{ host = "127.0.0.1", port = {tcp_port} }}) do
    | Err e -> "err:" ~ e
    | Ok sock -> do
        defer do Tcp-Close sock end
        _ = tcp-write-str sock "HI\n"
        read-all = acc n ->
            if n <= 0 do
                acc
            else
                match tcp-try-read-str sock 128 do
                    | Tcp-Str-Data chunk -> do
                        next = acc ~ chunk
                        if str-contains "\n" next do next else read-all next (n - 1) end
                    end
                    | Tcp-Str-Eof -> acc
                    | Tcp-Str-Would-Block -> read-all acc (n - 1)
                    | Tcp-Str-Err m -> "err:" ~ m
                end
            end
        str-trim (read-all "" 64)
    end
end

t1 = clock-monotonic ()
(now, t1 - t0 >= 0, env-val, file, pair, patched, tcp-reply)
"#,
        tcp_port = tcp_port
    );

    let mut env_map = BTreeMap::new();
    env_map.insert("APP_ENV".to_string(), "staging".to_string());
    let mut io_buf = Vec::new();

    #[derive(Effect, Debug, Clone)]
    #[effect(name = "Log-Float")]
    struct LogFloat(f64);

    let (live_val, trace) = {
        let mut host = Host::sandbox(500_000)
            .with_trace_allow_env_and_csprng(true)
            .with_fixed_clock(1_700_000_000_000, 100)
            .with_env_map(env_map)
            .with_read_root(&tmp_dir)
            .with_seed(4242)
            .with_stdout(&mut io_buf)
            .with_tcp_allowlist(["127.0.0.1"])
            .on_effect::<LogFloat, (), _>(|_lf| Ok(()))
            .on_warning(|_| Ok(ResumeSignal::Value(Data::Unit)))
            .on_condition(|eff| {
                if eff.restarts().iter().any(|r| r == "use-value") {
                    Some(Ok(ResumeSignal::InvokeRestart(
                        "use-value".into(),
                        Data::Integer(8443),
                    )))
                } else {
                    None
                }
            });
        host.eval_str_recorded(&script).unwrap()
    };
    server.join().unwrap();
    let _ = fs::remove_dir_all(&tmp_dir);

    assert_eq!(String::from_utf8(io_buf).unwrap(), "AB");
    assert!(
        trace.events.len() >= 12,
        "expected full multi-capability event trace, got {} events",
        trace.events.len()
    );

    // Offline replay on a completely bare Host (no clock, no env, no fs, no rng,
    // no tcp, no warning/condition hooks) reproduces `live_val` bit-for-bit.
    let bare = Host::sandbox(500_000);
    let replayed = bare.replay_str(&script, &trace).unwrap();
    assert_eq!(replayed, live_val);

    // 2. Exhaustive `HostError::ReplayDivergence` matrix:
    let tiny_script = "use std.os.{ env }\neffect Write\na = env \"K\"\nWrite \"done\"\na\n";
    let mut tiny_env = BTreeMap::new();
    tiny_env.insert("K".to_string(), "V".to_string());
    // 2-default: default policy redacts `Read-Env` and refuses replay fail-closed.
    {
        let mut default_tiny_out = Vec::new();
        let (_, redacted_tiny_trace) = Host::sandbox(100_000)
            .with_env_map(tiny_env.clone())
            .with_stdout(&mut default_tiny_out)
            .eval_str_recorded(tiny_script)
            .unwrap();
        assert!(redacted_tiny_trace.events[0].redacted);
        let err_redacted = bare.replay_str(tiny_script, &redacted_tiny_trace).unwrap_err();
        assert!(
            matches!(err_redacted, HostError::ReplayDivergence(ref m) if m.contains("redacted")),
            "expected redacted ReplayDivergence, got {:?}",
            err_redacted
        );
    }
    let mut tiny_out = Vec::new();
    let (tiny_val, tiny_trace) = Host::sandbox(100_000)
        .with_trace_allow_env_and_csprng(true)
        .with_env_map(tiny_env)
        .with_stdout(&mut tiny_out)
        .eval_str_recorded(tiny_script)
        .unwrap();
    assert_eq!(bare.replay_str(tiny_script, &tiny_trace).unwrap(), tiny_val);

    // 2a. Payload mismatch
    let err_payload = bare
        .replay_str(
            "use std.os.{ env }\neffect Write\na = env \"OTHER\"\nWrite \"done\"\na\n",
            &tiny_trace,
        )
        .unwrap_err();
    assert!(
        matches!(err_payload, HostError::ReplayDivergence(ref m) if m.contains("diverged")),
        "expected payload ReplayDivergence, got {:?}",
        err_payload
    );

    // 2b. Effect name mismatch
    let err_name = bare
        .replay_str(
            "use std.os.{ env }\neffect Write\nWrite \"K\"\nenv \"done\"\n",
            &tiny_trace,
        )
        .unwrap_err();
    assert!(
        matches!(err_name, HostError::ReplayDivergence(ref m) if m.contains("diverged")),
        "expected effect-name ReplayDivergence, got {:?}",
        err_name
    );

    // 2c. Extra trailing effect (truncated trace)
    let err_extra = bare
        .replay_str(
            "use std.os.{ env }\neffect Write\na = env \"K\"\nWrite \"done\"\nWrite \"extra\"\na\n",
            &tiny_trace,
        )
        .unwrap_err();
    assert!(
        matches!(err_extra, HostError::ReplayDivergence(ref m) if m.contains("unexpected extra effect")),
        "expected extra-effect ReplayDivergence, got {:?}",
        err_extra
    );

    // 2d. Missing trailing effect (leftover unconsumed trace events)
    let err_leftover = bare
        .replay_str("use std.os.{ env }\nenv \"K\"\n", &tiny_trace)
        .unwrap_err();
    assert!(
        matches!(err_leftover, HostError::ReplayDivergence(ref m) if m.contains("unconsumed event")),
        "expected unconsumed-events ReplayDivergence, got {:?}",
        err_leftover
    );

    // 2e. Kind mismatch (warning vs condition with identical payload)
    let (_, warn_trace) = Host::sandbox(100_000)
        .on_warning(|_| Ok(ResumeSignal::Value(Data::Unit)))
        .eval_str_recorded("warn :tag 1\n()")
        .unwrap();
    let err_kind = bare
        .replay_str("raise :tag 1\n()", &warn_trace)
        .unwrap_err();
    assert!(
        matches!(err_kind, HostError::ReplayDivergence(ref m) if m.contains("diverged")),
        "expected warning-vs-condition ReplayDivergence, got {:?}",
        err_kind
    );

    // 3. Contrived caveat verification: raw `Host::with_fn` bypasses `EffectTrace`,
    //    whereas effect-gated capabilities are captured and replayed cleanly.
    let counter = Arc::new(AtomicI64::new(0));
    let c1 = Arc::clone(&counter);
    let mut fn_host = Host::sandbox(100_000).with_fn("next-id", move |_: ()| {
        Ok(c1.fetch_add(1, Ordering::SeqCst) + 1)
    });
    let (v1, empty_trace) = fn_host.eval_str_recorded("next-id ()").unwrap();
    assert_eq!(v1, Data::Integer(1));
    assert!(
        empty_trace.events.is_empty(),
        "raw with_fn bypasses EffectTrace recording"
    );
    // Replaying against `fn_host` calls the live Rust closure again and yields 2, not 1.
    let v2 = fn_host.replay_str("next-id ()", &empty_trace).unwrap();
    assert_eq!(v2, Data::Integer(2));
}

#[test]
fn rust_crate_conditions_and_restarts_tie_in_tutorial() {
    #[derive(Debug, Clone, PartialEq, Inject)]
    struct SecretEntry {
        key_name: String,
        version: i64,
        #[inject(rename = "ttl-secs")]
        ttl_seconds: i64,
    }

    // Plain `#[derive(Inject)]` Rust enum now bridges automatically to declared
    // KikkoScript `type Vault-Error = | Not-Found Vault-Fail | Rate-Limited Rate-Limit-Info`.
    #[derive(Debug, Clone, PartialEq, Inject)]
    enum VaultError {
        #[inject(name = "Not-Found")]
        NotFound { key: String, message: String },
        #[inject(name = "Rate-Limited")]
        RateLimited { retry_after_ms: i64, message: String },
    }

    // Explicit `#[inject(nominal = "...")]` enforces strict nominal ADT identity.
    #[derive(Debug, Clone, PartialEq, Inject)]
    #[inject(nominal = "Audit-Decision")]
    enum AuditDecision {
        Allow,
        #[inject(name = "Require-Review")]
        RequireReview(String),
    }

    #[derive(Debug, Clone, Effect)]
    #[effect(name = "Vault-Fetch")]
    struct VaultFetch(String);

    #[derive(Debug, Clone, Effect)]
    #[effect(name = "Emit-Metric")]
    struct EmitMetric(String);

    #[derive(Debug, Clone, Effect)]
    #[effect(name = "Direct-Fetch")]
    struct DirectFetch(String);

    struct VaultClient {
        endpoint: String,
    }

    let vault_mod = HostModule::new("vault")
        .with_fn("normalize-key", |raw: String| -> Result<String, String> {
            Ok(raw.trim().to_ascii_lowercase().replace('_', "-"))
        })
        .with_fn("audit-key", |key: String| -> Result<AuditDecision, String> {
            if key.starts_with("prod-") {
                Ok(AuditDecision::RequireReview(key))
            } else {
                Ok(AuditDecision::Allow)
            }
        })
        .with_impure_fn(
            "inspect-endpoint",
            |handle: kikkoscript::UserDataHandle| -> Result<String, String> {
                let cli = handle
                    .downcast_ref::<VaultClient>()
                    .ok_or_else(|| "expected VaultClient".to_string())?;
                Ok(cli.endpoint.clone())
            },
        )
        .with_value("default-ttl", 300i64)
        .with_user_data(
            "client",
            VaultClient {
                endpoint: "https://vault.internal".to_string(),
            },
        );

    let mut transient_calls = 0i64;
    let mut host = Host::sandbox(200_000)
        .with_strict_effects(true)
        .with_module(vault_mod)
        .on_effect::<VaultFetch, Result<SecretEntry, VaultError>, _>(move |VaultFetch(key)| {
            if key == "transient-key" {
                transient_calls += 1;
                if transient_calls == 1 {
                    return Ok(Err(VaultError::RateLimited {
                        retry_after_ms: 25,
                        message: "slow down".to_string(),
                    }));
                }
                return Ok(Ok(SecretEntry {
                    key_name: key,
                    version: 9,
                    ttl_seconds: 600,
                }));
            }
            Ok(Err(VaultError::NotFound {
                message: format!("secret `{}` not found", key),
                key,
            }))
        })
        // Inspect active `restarts` on `on_effect_signal`: steer into `:skip-metric`
        // if installed, otherwise raise a real KikkoScript condition directly via
        // `ResumeSignal::RaiseCondition`.
        .on_effect_signal::<EmitMetric, _>(|EmitMetric(name), restarts| {
            if restarts.iter().any(|r| r == "skip-metric") {
                Ok(ResumeSignal::InvokeRestart(
                    "skip-metric".into(),
                    Data::string(format!("skipped:{}", name)),
                ))
            } else {
                Ok(ResumeSignal::RaiseCondition(Data::tuple(vec![
                    Data::keyword("metrics/offline"),
                    Data::string(name),
                ])))
            }
        })
        // Direct condition signaling without a `.kk` shim via `ResumeSignal::RaiseCondition`.
        .on_effect_signal::<DirectFetch, _>(|DirectFetch(key), _restarts| {
            if key == "live" {
                Ok(ResumeSignal::Value(Data::string("live-secret")))
            } else {
                Ok(ResumeSignal::RaiseCondition(Data::tuple(vec![
                    Data::keyword("vault/direct-missing"),
                    Data::string(key),
                ])))
            }
        })
        .on_condition(|eff| {
            let Data::Tuple(elems) = eff.data()? else {
                return None;
            };
            if elems.len() != 2 {
                return None;
            }
            let Data::Keyword(tag) = &elems[0] else {
                return None;
            };
            match tag.as_str() {
                "vault/not-found" if eff.restarts().iter().any(|r| r == "use-value") => {
                    Some(Ok(ResumeSignal::InvokeRestart(
                        "use-value".into(),
                        SecretEntry::serialize(SecretEntry {
                            key_name: "dev-fallback".to_string(),
                            version: 1,
                            ttl_seconds: 300,
                        }),
                    )))
                }
                "vault/rate-limited" if eff.restarts().iter().any(|r| r == "retry") => {
                    Some(Ok(ResumeSignal::InvokeRestart("retry".into(), Data::Unit)))
                }
                "vault/direct-missing" => {
                    Some(Ok(ResumeSignal::Value(Data::string("host-cond-fallback"))))
                }
                _ => None,
            }
        });

    let script = r#"
effect Vault-Fetch
effect Emit-Metric
effect Direct-Fetch

record Secret-Entry = { key-name :: String, version :: Int, ttl-secs :: Int }
record Vault-Fail = { key :: String, message :: String }
record Rate-Limit-Info = { retry-after-ms :: Int, message :: String }

type Vault-Error =
    | Not-Found Vault-Fail
    | Rate-Limited Rate-Limit-Info

type Audit-Decision =
    | Allow
    | Require-Review String

fetch-secret :: String -> Secret-Entry can (Vault-Fetch, Condition)
fetch-secret = key -> do
    attempt = cur-key -> match Vault-Fetch cur-key do
        | Ok entry -> entry
        | Err (Not-Found info) -> restart do
            raise :vault/not-found info
        end with do
            | :retry () -> attempt cur-key
            | :use-value val -> if is-record val do
                m = record-to-map val
                match (map-get "key-name" m, map-get "version" m, map-get "ttl-secs" m) do
                    | (Some key-name, Some version, Some ttl-secs) if is-string key-name and is-int version and is-int ttl-secs ->
                        Secret-Entry { key-name, version, ttl-secs }
                    | _ -> Secret-Entry { key-name = "", version = 0, ttl-secs = 0 }
                end
            else
                Secret-Entry { key-name = "", version = 0, ttl-secs = 0 }
            end
        end
        | Err (Rate-Limited info) -> restart do
            raise :vault/rate-limited info
        end with do
            | :retry () -> attempt cur-key
            | :use-value val -> if is-record val do
                m = record-to-map val
                match (map-get "key-name" m, map-get "version" m, map-get "ttl-secs" m) do
                    | (Some key-name, Some version, Some ttl-secs) if is-string key-name and is-int version and is-int ttl-secs ->
                        Secret-Entry { key-name, version, ttl-secs }
                    | _ -> Secret-Entry { key-name = "", version = 0, ttl-secs = 0 }
                end
            else
                Secret-Entry { key-name = "", version = 0, ttl-secs = 0 }
            end
        end
    end
    attempt (vault.normalize-key key)
end

;; 1. Rust `.on_condition` retries `:vault/rate-limited` in place using derived Rust enum.
retried = fetch-secret "Transient_Key"
;; 2. Rust `.on_condition` supplies `:use-value` fallback for `:vault/not-found`.
fallback = fetch-secret "Missing_Key"
;; 3. Explicit `#[inject(nominal = "Audit-Decision")]` enum matches nominal ADT.
audit-msg = match vault.audit-key "prod-db" do
    | Allow              -> "ok"
    | Require-Review key -> "review:" ~ key
end
;; 4a. `on_effect_signal` inspects active `restarts` and steers into `:skip-metric`.
metric-restarted = restart do
    Emit-Metric "vault.fetch"
end with do
    | :skip-metric note -> if is-string note do note else "" end
end
;; 4b. When `:skip-metric` is absent, `on_effect_signal` signals via `RaiseCondition`
;;     and an in-script `on-raise` catches and recovers cleanly.
metric-caught = do
    on-raise do
        | (:metrics/offline, name) -> if is-string name do "queued:" ~ name else "queued:unknown" end
    end
    Emit-Metric "vault.write"
end
;; 5. `RaiseCondition` unhandled in-script bubbles straight out to Rust `.on_condition`.
direct-fallback = Direct-Fetch "absent"
endpoint = vault.inspect-endpoint vault.client

(
    retried.key-name,
    retried.version,
    fallback.key-name,
    audit-msg,
    metric-restarted,
    metric-caught,
    direct-fallback,
    endpoint,
    vault.default-ttl,
)
"#;

    let (res, trace) = host
        .eval_str_recorded(script)
        .expect("tutorial FFI tie-in must succeed");
    assert_eq!(
        res,
        Data::tuple(vec![
            Data::string("transient-key"),
            Data::Integer(9),
            Data::string("dev-fallback"),
            Data::string("review:prod-db"),
            Data::string("skipped:vault.fetch"),
            Data::string("queued:vault.write"),
            Data::string("host-cond-fallback"),
            Data::string("https://vault.internal"),
            Data::Integer(300),
        ])
    );

    // 6. Verify deterministic offline `EffectTrace` replay of `RaiseCondition` + `InvokeRestart`.
    let replay_host = Host::sandbox(200_000).with_module(
        HostModule::new("vault")
            .with_fn("normalize-key", |raw: String| -> Result<String, String> {
                Ok(raw.trim().to_ascii_lowercase().replace('_', "-"))
            })
            .with_fn("audit-key", |key: String| -> Result<AuditDecision, String> {
                if key.starts_with("prod-") {
                    Ok(AuditDecision::RequireReview(key))
                } else {
                    Ok(AuditDecision::Allow)
                }
            })
            .with_impure_fn(
                "inspect-endpoint",
                |handle: kikkoscript::UserDataHandle| -> Result<String, String> {
                    let cli = handle
                        .downcast_ref::<VaultClient>()
                        .ok_or_else(|| "expected VaultClient".to_string())?;
                    Ok(cli.endpoint.clone())
                },
            )
            .with_value("default-ttl", 300i64)
            .with_user_data(
                "client",
                VaultClient {
                    endpoint: "https://vault.internal".to_string(),
                },
            ),
    );
    let replayed = replay_host
        .replay_str(script, &trace)
        .expect("RaiseCondition and InvokeRestart trace must replay deterministically");
    assert_eq!(replayed, res);

    // 7. Static soundness guards on Rust enum bridging and `#[inject(nominal = "...")]`:
    //    (a) Missing constructor on KikkoScript ADT must fail statically.
    let mismatch_host = Host::sandbox(50_000).on_effect::<VaultFetch, Result<i64, VaultError>, _>(
        |_| Ok(Ok(1)),
    );
    assert!(
        mismatch_host
            .check_str(
                r#"
effect Vault-Fetch
record Vault-Fail = { key :: String, message :: String }
type Incomplete-Err = | Not-Found Vault-Fail
match Vault-Fetch "k" do
    | Ok n -> n
    | Err (Not-Found _) -> 0
end
"#,
            )
            .is_err(),
        "ADT missing a Rust enum constructor must be rejected statically"
    );

    //    (b) `#[inject(nominal = "Audit-Decision")]` must reject an identically-shaped
    //        KikkoScript ADT with a different nominal name.
    let nominal_host = Host::sandbox(50_000).with_fn("check-audit", |_: ()| {
        Ok(AuditDecision::Allow)
    });
    assert!(
        nominal_host
            .check_str(
                r#"
type Different-Name = | Allow | Require-Review String
match check-audit () do
    | Allow -> 1
    | Require-Review _ -> 2
end
"#,
            )
            .is_err(),
        "#[inject(nominal = ...)] must enforce exact nominal type identity"
    );

    //    (c) Infinite host `RaiseCondition` loop must be halted by `step_budget`.
    let mut loop_host = Host::sandbox(64)
        .on_effect_signal::<DirectFetch, _>(|_, _| {
            Ok(ResumeSignal::RaiseCondition(Data::keyword("loop/tick")))
        })
        .on_condition(|_| Some(Ok(ResumeSignal::RaiseCondition(Data::keyword("loop/tick")))));
    let loop_err = loop_host
        .eval_str("effect Direct-Fetch\nDirect-Fetch \"x\"")
        .expect_err("infinite host RaiseCondition loop must hit step budget");
    assert!(
        loop_err.to_string().contains("step budget"),
        "expected step budget error, got: {}",
        loop_err
    );
}






