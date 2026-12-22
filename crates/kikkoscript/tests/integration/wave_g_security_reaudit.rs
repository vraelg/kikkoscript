use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    sync::{
        atomic::{AtomicUsize, Ordering},
        Arc,
    },
    time::Duration,
};

use kikkoscript::{
    common::{
        Builtin,
        bytecode::{decode_host_bytecode, encode_host_bytecode},
        Data, KkStr, PartialBuiltin,
        effect::{EffectId, READ_FILE_EFFECT_ID},
        lambda::Lambda,
        opcode::Opcode,
    },
    format_source,
    host_term::{MockTermDriver, PosixTermDriver, TermDriver},
    typecheck_with_prelude, Host, HostBytecode, HostError, Source,
};

static TMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn unique_temp_dir(label: &str) -> PathBuf {
    let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "kk_wave_g_{}_{}_{}",
        label,
        std::process::id(),
        id
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

#[cfg(unix)]
fn find_program(names: &[&str]) -> Option<String> {
    for candidate in names {
        if Path::new(candidate).exists() {
            return Some((*candidate).to_string());
        }
    }
    if let Ok(path_var) = std::env::var("PATH") {
        for dir in std::env::split_paths(&path_var) {
            for candidate in names {
                let p = dir.join(candidate);
                if p.is_file() {
                    return Some(p.to_string_lossy().into_owned());
                }
            }
        }
    }
    None
}

fn emit_con(lam: &mut Lambda, data: Data) {
    let idx = lam.index_data(data) as u16;
    lam.emit(Opcode::Con);
    lam.emit_u16(idx);
}

fn emit_closure(lam: &mut Lambda, inner: Arc<Lambda>) {
    let idx = lam.index_data(Data::Lambda(inner)) as u16;
    lam.emit(Opcode::Closure);
    lam.emit_u16(idx);
}

fn emit_return(lam: &mut Lambda) {
    lam.emit(Opcode::Return);
    lam.emit_u16(lam.decls as u16);
}

#[test]
fn sec_01_over_applied_restart_handles_extra_args_tail_and_non_tail() {
    let src = r#"
tail-invoke = () -> do
    on-raise err do
        | _ -> err.restart :adder 10 20 30
    end
    do
        on-restart do
            | :adder x -> y -> z -> x + y + z
        end
        raise :boom ()
    end
end

non-tail-invoke = () -> do
    r = do
        on-raise err do
            | _ -> err.restart :mul 6 7
        end
        do
            on-restart do
                | :mul x -> y -> x * y
            end
            raise :boom ()
        end
    end
    r + 1
end

try-over = () -> do
    on-raise err do
        | _ -> err.try-restart :pair 3 0 4
    end
    do
        on-restart do
            | :pair a -> b -> (a, b)
        end
        raise :boom ()
    end
end

(tail-invoke (), non-tail-invoke (), try-over ())
"#;
    let res: (i64, i64, (i64, i64)) = Host::sandbox(500_000)
        .with_typecheck(false)
        .eval_str_as(src)
        .expect("over-applied restarts must work in tail, non-tail, and try-restart forms");
    assert_eq!(res, (60, 43, (3, 4)));
}

#[test]
fn sec_02_crafted_unary_handler_restart_defer_arity_mismatch_rejected() {
    let mut bad_cb = Lambda::empty();
    bad_cb.arity = 2;
    bad_cb.decls = 2;
    bad_cb.emit(Opcode::Del);
    bad_cb.emit(Opcode::Del);
    emit_con(&mut bad_cb, Data::Unit);
    emit_return(&mut bad_cb);
    let bad_cb = Arc::new(bad_cb);

    let mut body_fn = Lambda::empty();
    body_fn.arity = 1;
    body_fn.decls = 1;
    body_fn.emit(Opcode::Del);
    emit_con(&mut body_fn, Data::Unit);
    emit_return(&mut body_fn);
    let body_fn = Arc::new(body_fn);

    // 1. Defer with 2-arg closure (expects unary).
    let mut defer_root = Lambda::empty();
    defer_root.arity = 0;
    defer_root.decls = 0;
    emit_closure(&mut defer_root, Arc::clone(&bad_cb));
    defer_root.emit(Opcode::Defer);
    emit_con(&mut defer_root, Data::Unit);
    let defer_bc =
        HostBytecode::from_bytes(&encode_host_bytecode(&defer_root, &[]).unwrap()).unwrap();
    let defer_err = Host::sandbox(50_000)
        .with_prelude(false)
        .run_bytecode(defer_bc)
        .expect_err("2-arg defer closure must be rejected");
    assert!(
        defer_err.to_string().contains("expected 1 remaining argument"),
        "expected unary closure error, got: {}",
        defer_err
    );

    // 2. Restart with 2-arg handler closure (expects unary).
    let mut restart_root = Lambda::empty();
    restart_root.arity = 0;
    restart_root.decls = 0;
    emit_closure(&mut restart_root, Arc::clone(&body_fn));
    emit_con(&mut restart_root, Data::list(vec![Data::string("r")]));
    emit_closure(&mut restart_root, Arc::clone(&bad_cb));
    restart_root.emit(Opcode::Restart);
    let restart_bc =
        HostBytecode::from_bytes(&encode_host_bytecode(&restart_root, &[]).unwrap()).unwrap();
    let restart_err = Host::sandbox(50_000)
        .with_prelude(false)
        .run_bytecode(restart_bc)
        .expect_err("2-arg restart closure must be rejected");
    assert!(
        restart_err.to_string().contains("expected 1 remaining argument"),
        "expected unary closure error, got: {}",
        restart_err
    );
}

#[test]
fn sec_03_map_key_scan_dag_key_bomb_and_early_mismatch_eq() {
    // 1. Large string key lookup under small step budget must hit Budget.
    let big_key_src = r#"
s1 = "a"
s2 = s1 ~ s1
s3 = s2 ~ s2
s4 = s3 ~ s3
s5 = s4 ~ s4
s6 = s5 ~ s5
s7 = s6 ~ s6
s8 = s7 ~ s7
s9 = s8 ~ s8
s10 = s9 ~ s9
s11 = s10 ~ s10
s12 = s11 ~ s11
s13 = s12 ~ s12
s14 = s13 ~ s13
s15 = s14 ~ s14
s16 = s15 ~ s15
s17 = s16 ~ s16
s18 = s17 ~ s17
k1 = s18 ~ "1"
k2 = s18 ~ "2"
m = { k1 1 }
loop = n -> if n <= 0 do
    0
else
    _ = map-get k2 m
    loop (n - 1)
end
loop 500
"#;
    let err = Host::sandbox(20_000)
        .with_memory_budget(64 * 1024 * 1024)
        .eval_str(big_key_src)
        .expect_err("repeated 256 KiB map key scans must hit step budget");
    assert!(
        err.to_string().contains("Budget"),
        "expected Budget error, got: {}",
        err
    );

    // 2. Deep shift-DAG key (> 256 shared compound nodes) inserted into a Map
    //    must fail Budget cleanly without overflowing `seen_pairs` or hanging.
    let dag_map_src = r#"
mk = n acc -> if n <= 0 do acc else mk (n - 1) [acc, acc] end
p = mk 270 [1, 2]
map-assoc p 1 {}
"#;
    let dag_err = Host::sandbox(200_000)
        .with_typecheck(false)
        .eval_str(dag_map_src)
        .expect_err("shift-DAG map key bomb must fail cleanly on budget");
    assert!(
        dag_err.to_string().contains("Budget"),
        "expected Budget error on DAG map key, got: {}",
        dag_err
    );

    // 3. Index-0 mismatch on large lists returns false in O(1) work.
    let early_mismatch = r#"
xs = range 0 10000
a = [1] ++ xs
b = [2] ++ xs
a == b
"#;
    let eq_val: bool = Host::sandbox(500_000)
        .eval_str_as(early_mismatch)
        .expect("early mismatch equality must succeed quickly");
    assert!(!eq_val);
}

#[test]
fn sec_04_untrusted_bytecode_effect_isolation_and_prelude_guard() {
    // 1. Forged `.kkb` containing reserved `READ_FILE_EFFECT_ID`.
    let mut forged = Lambda::empty();
    forged.arity = 0;
    forged.decls = 0;
    emit_con(
        &mut forged,
        Data::Effect(Box::new((READ_FILE_EFFECT_ID, String::from("Read-File")))),
    );
    emit_con(&mut forged, Data::string("secret.txt"));
    forged.emit(Opcode::Call);
    let forged_bytes = encode_host_bytecode(&forged, &[]).unwrap();

    // `from_bytes_untrusted` must reject reserved std.* effect IDs immediately.
    let untrusted_err = HostBytecode::from_bytes_untrusted(&forged_bytes)
        .expect_err("untrusted loader must reject forged reserved std EffectId");
    assert!(
        untrusted_err.message().contains("Invalid reserved EffectId"),
        "unexpected error: {}",
        untrusted_err
    );

    // Even if decoded via trusted `from_bytes`, running on `with_prelude(false)` must fail closed.
    let trusted_bc = HostBytecode::from_bytes(&forged_bytes).unwrap();
    let dir = unique_temp_dir("sec04");
    fs::write(dir.join("secret.txt"), "top-secret").unwrap();
    let run_err = Host::sandbox(100_000)
        .with_prelude(false)
        .with_read_root(&dir)
        .run_bytecode(trusted_bc)
        .expect_err("with_prelude(false) must refuse bytecode with reserved std.* effects");
    assert!(
        run_err.to_string().contains("reserved built-in std.*"),
        "unexpected error: {}",
        run_err
    );
    let _ = fs::remove_dir_all(&dir);

    // 2. Decoding user EffectId >= 100 twice allocates distinct fresh EffectIds per load.
    let mut user_eff = Lambda::empty();
    user_eff.arity = 0;
    user_eff.decls = 0;
    let user_id = EffectId::from_user_raw(777).expect("user id >= 100");
    emit_con(
        &mut user_eff,
        Data::Effect(Box::new((user_id, String::from("Custom")))),
    );
    let user_bytes = encode_host_bytecode(&user_eff, &[]).unwrap();
    let (lam1, _) = decode_host_bytecode(&user_bytes).unwrap();
    let (lam2, _) = decode_host_bytecode(&user_bytes).unwrap();
    let id1 = match &lam1.constants[0] {
        Data::Effect(inner) => inner.0,
        other => panic!("expected Data::Effect, got {:?}", other),
    };
    let id2 = match &lam2.constants[0] {
        Data::Effect(inner) => inner.0,
        other => panic!("expected Data::Effect, got {:?}", other),
    };
    assert_ne!(id1, user_id, "decoded user EffectId must be remapped");
    assert_ne!(
        id1, id2,
        "separate loads of user bytecode must receive distinct generative EffectIds"
    );
}

#[test]
fn sec_05_spoofed_privileged_effects_and_default_deny_exit() {
    let dir = unique_temp_dir("sec05");
    fs::write(dir.join("hello.txt"), "secret").unwrap();
    let mut env = BTreeMap::new();
    env.insert("KEY".to_string(), "VAL".to_string());

    // Spoofed user-declared effects with colliding names must NEVER invoke privileged handlers.
    let spoof_cases = [
        "effect Read-File\nRead-File \"hello.txt\"",
        "effect Read-Env\nRead-Env \"KEY\"",
        "effect Clock-Now\nClock-Now ()",
        "effect Clock-Monotonic\nClock-Monotonic ()",
        "effect Tcp-Open\nTcp-Open (Tcp-Target { host = \"127.0.0.1\", port = 80 })",
        "effect Exec-Shell\nExec-Shell \"echo pwn\"",
        "effect Exec\nExec [\"echo\", \"pwn\"]",
        "effect Exit\nExit 0",
    ];
    for case in spoof_cases {
        let err = Host::sandbox(200_000)
            .with_read_root(&dir)
            .with_env_map(env.clone())
            .with_fixed_clock(1000, 2000)
            .with_tcp_allowlist(["127.0.0.1"])
            .with_shell()
            .with_exit()
            .eval_str(case)
            .expect_err("spoofed user effect declaration must not trigger privileged host handler");
        assert!(
            err.to_string().contains("Unhandled effect"),
            "expected Unhandled effect for spoof `{}`, got: {}",
            case,
            err
        );
    }

    // Real `std.io.exit` must also be denied on `Host::sandbox` without `.with_exit()`.
    let exit_err = Host::sandbox(200_000)
        .eval_str("use std.io.{ exit }\nexit 0")
        .expect_err("Host::sandbox without with_exit() must not terminate via HostError::Exit");
    assert!(
        !matches!(exit_err, HostError::Exit(_)),
        "expected unhandled effect error without with_exit(), got: {:?}",
        exit_err
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn sec_06_rec_group_escaped_container_upvalue_preserved_on_fiber_drop() {
    let src = r#"
make-pair = () -> do
    mut acc = 10
    even = n -> if n == 0 do acc else odd (n - 1) end
    odd = n -> if n == 0 do
        0
    else
        acc := acc + 1
        even (n - 1)
    end
    even
end
make-pair ()
"#;
    let mut host = Host::sandbox(500_000);
    let escaped = host.eval_str(src).expect("escaped RecGroup closure");
    let weak = match &escaped {
        Data::Closure(c) => Arc::downgrade(&c.lambda),
        other => panic!("expected Data::Closure, got {:?}", other),
    };
    let v1 = host
        .call_fn(&escaped, Data::Integer(4))
        .expect("calling escaped mutual recursive closure after fiber drop must succeed");
    let v2 = host
        .call_fn(&escaped, Data::Integer(2))
        .expect("subsequent call preserves captured mutable cell");
    assert_eq!(v1, Data::Integer(12));
    assert_eq!(v2, Data::Integer(13));
    drop(escaped);
    assert_eq!(
        weak.strong_count(),
        0,
        "escaped RecGroup must release cleanly without Arc cycle leaks"
    );
}

#[test]
fn sec_07_and_sec_18_verifier_rejects_root_load_self_and_bad_partial_builtin() {
    // 1. Root Lambda with Opcode::LoadSelf must fail verification.
    let mut root_self = Lambda::empty();
    root_self.arity = 0;
    root_self.decls = 0;
    root_self.emit(Opcode::LoadSelf);
    let self_err = root_self
        .verify_detailed()
        .expect_err("LoadSelf in root lambda must be rejected");
    assert!(self_err.message().contains("LoadSelf"), "got: {}", self_err);

    // 2. PartialBuiltin with 0 args or >= arity args must fail verification.
    for bad_args in [
        vec![],
        vec![Data::Integer(1), Data::Integer(2)],
    ] {
        let mut bad_pb = Lambda::empty();
        bad_pb.arity = 0;
        bad_pb.decls = 0;
        emit_con(
            &mut bad_pb,
            Data::PartialBuiltin(PartialBuiltin::new(Builtin::MapGet, bad_args)),
        );
        let err = bad_pb
            .verify_detailed()
            .expect_err("invalid PartialBuiltin arity must fail verification");
        assert!(err.message().contains("PartialBuiltin"), "got: {}", err);
    }
}

#[test]
fn sec_08_unhandled_warning_in_std_par_resumes_safely() {
    let src = r#"
use std.par.{ par-map }

par-map (x -> do
    warn :worker-note x
    x * 10
end) [1, 2, 3, 4]
"#;
    let out: Vec<i64> = Host::sandbox(500_000)
        .with_typecheck(false)
        .with_par()
        .eval_str_as(src)
        .expect("std.par worker warnings must auto-resume cleanly");
    assert_eq!(out, vec![10, 20, 30, 40]);
}

#[test]
fn sec_09_shadowed_opaque_result_sealed_and_outer_prelude_result_preserved() {
    // 1. Shadowing `Result` with `opaque type Result` must still seal its constructors outside the module.
    let leak_src = r#"
vault = mod do
    @pub { Result, make, unwrap }
    opaque type Result[a] =
        | Secret a
    make = x -> Secret x
end
vault.Secret 42
"#;
    assert!(
        typecheck_with_prelude(Source::source(leak_src)).is_err(),
        "opaque type shadowing Result must remain sealed outside its defining module"
    );

    // 2. After defining a local opaque `Result`, outer prelude `Ok` / `Err` must remain intact.
    let safe_src = r#"
vault = mod do
    @pub { Result, make, unwrap }
    opaque type Result[a] =
        | Secret a
    make = x -> Secret x
    unwrap = r -> match r do | Secret x -> x end
end
v = vault.unwrap (vault.make 7)
outer = match (Ok 35) do
    | Ok n -> n
    | Err _ -> 0
end
v + outer
"#;
    let res: i64 = Host::sandbox(500_000)
        .eval_str_as(safe_src)
        .expect("outer prelude Result must remain usable after local opaque Result module");
    assert_eq!(res, 42);
}

#[test]
fn sec_10_reserved_compiler_idents_rejected_in_source_and_host_globals() {
    for src in [
        "__kikko_dep_prelude = 1\n__kikko_dep_prelude",
        "__repl_env = 1\n__repl_env",
    ] {
        let err = Host::sandbox(100_000)
            .eval_str(src)
            .expect_err("compiler-reserved identifier must be rejected in user source");
        assert!(
            err.to_string().contains("compiler-reserved"),
            "expected reserved identifier error for `{}`, got: {}",
            src,
            err
        );
    }

    for global in ["__kikko_dep_std", "__repl_env", "evil#mod"] {
        let err = Host::sandbox(100_000)
            .with_value(global, 1i64)
            .eval_str("42")
            .expect_err("compiler-reserved host global name must be rejected");
        assert!(
            err.to_string().contains("compiler-reserved"),
            "expected reserved global error for `{}`, got: {}",
            global,
            err
        );
    }
}

#[test]
fn sec_11_replay_distinct_kkstr_slices_and_frozen_containers() {
    let record_src = r#"
effect Ping
s = "alpha-beta-gamma-delta-epsilon-zeta-eta-theta"
Ping (str-slice 0 5 s)
"#;
    let diverge_src = r#"
effect Ping
s = "alpha-beta-gamma-delta-epsilon-zeta-eta-theta"
Ping (str-slice 6 10 s)
"#;

    #[derive(kikkoscript::Effect)]
    #[effect(name = "Ping")]
    struct Ping(String);

    let (val, trace) = Host::sandbox(200_000)
        .on_effect::<Ping, String, _>(|Ping(s)| Ok(s))
        .eval_str_recorded(record_src)
        .expect("record Ping slice");
    assert_eq!(val, Data::string("alpha"));

    // Exact replay succeeds.
    assert_eq!(
        Host::sandbox(200_000).replay_str(record_src, &trace).unwrap(),
        val
    );

    // Distinct slice from same backing buffer MUST trigger ReplayDivergence.
    let div_err = Host::sandbox(200_000)
        .replay_str(diverge_src, &trace)
        .expect_err("distinct KkStr slice from same backing buffer must diverge in replay");
    assert!(
        matches!(div_err, HostError::ReplayDivergence(_)),
        "expected ReplayDivergence, got: {:?}",
        div_err
    );
}

#[cfg(unix)]
#[test]
fn sec_12_exec_clear_denies_guest_env_forbidden_keys_and_interactive_timeout() {
    let env_bin = find_program(&["env", "/usr/bin/env", "/bin/env"]).expect("env binary");
    let sleep_bin = find_program(&["sleep", "/bin/sleep", "/usr/bin/sleep"]).expect("sleep binary");

    // 1. Default `ExecEnvPolicy::Clear` denies guest `env = Some` overrides.
    let denied_clear: bool = Host::sandbox(500_000)
        .with_exec_allowlist([&env_bin])
        .with_value("env-bin", env_bin.clone())
        .eval_str_as(
            r#"
use std.os.{ exec-proc, default-proc }
match (exec-proc (Proc-Req { ..default-proc, argv = [env-bin], env = Some { "SAFE_KEY" "1" } })) do
    | Err (Proc-Denied _) -> true
    | _ -> false
end
"#,
        )
        .unwrap();
    assert!(
        denied_clear,
        "default ExecEnvPolicy::Clear must deny guest env overrides"
    );

    // 2. Even when allowlisted, forbidden execution-hijack keys (`PATH`, `HOME`, `GIT_EXTERNAL_DIFF`) remain denied.
    let (safe_ok, path_denied, home_denied, git_denied): (bool, bool, bool, bool) =
        Host::sandbox(500_000)
            .with_exec_env_allowlist(["SAFE_KEY", "PATH", "HOME", "GIT_EXTERNAL_DIFF"])
            .with_exec_allowlist([&env_bin])
            .with_value("env-bin", env_bin.clone())
            .eval_str_as(
                r#"
use std.os.{ exec-proc, default-proc }
s = match (exec-proc (Proc-Req { ..default-proc, argv = [env-bin], env = Some { "SAFE_KEY" "ok" } })) do
    | Ok out -> str-trim (result-or "" (bytes-to-str out.stdout)) == "SAFE_KEY=ok"
    | Err _ -> false
end
p = match (exec-proc (Proc-Req { ..default-proc, argv = [env-bin], env = Some { "PATH" "/tmp" } })) do
    | Err (Proc-Denied _) -> true
    | _ -> false
end
h = match (exec-proc (Proc-Req { ..default-proc, argv = [env-bin], env = Some { "HOME" "/tmp" } })) do
    | Err (Proc-Denied _) -> true
    | _ -> false
end
g = match (exec-proc (Proc-Req { ..default-proc, argv = [env-bin], env = Some { "GIT_EXTERNAL_DIFF" "/tmp/x" } })) do
    | Err (Proc-Denied _) -> true
    | _ -> false
end
(s, p, h, g)
"#,
            )
            .unwrap();
    assert!(safe_ok && path_denied && home_denied && git_denied);

    // 3. `with_exec_allowlist` revokes a prior `with_shell()` and does not auto-enable `Exec-Interactive`.
    let shell_revoked = Host::sandbox(500_000)
        .with_shell()
        .with_exec_allowlist([&env_bin])
        .eval_str("use std.os.{ exec-shell }\nexec-shell \"echo pwn\"")
        .expect_err("with_exec_allowlist must revoke prior with_shell()");
    assert!(
        shell_revoked.to_string().contains("explicitly forbidden"),
        "got: {}",
        shell_revoked
    );

    let inter_not_enabled = Host::sandbox(500_000)
        .with_exec_allowlist([&sleep_bin])
        .with_value("sleep-bin", sleep_bin.clone())
        .eval_str("use std.os.{ exec-interactive, default-interactive-proc }\nexec-interactive (Interactive-Proc-Req { ..default-interactive-proc, argv = [sleep-bin, \"0\"] })")
        .expect_err("with_exec_allowlist must not auto-enable Exec-Interactive");
    assert!(
        inter_not_enabled.to_string().contains("Unhandled effect"),
        "got: {}",
        inter_not_enabled
    );

    // 4. Explicit `with_exec_interactive_allowlist` enforces `policy.timeout`.
    let timed_out: bool = Host::sandbox(500_000)
        .with_exec_timeout(Duration::from_millis(80))
        .with_exec_interactive_allowlist([&sleep_bin])
        .with_value("sleep-bin", sleep_bin)
        .eval_str_as(
            r#"
use std.os.{ exec-interactive, default-interactive-proc }
match (exec-interactive (Interactive-Proc-Req { ..default-interactive-proc, argv = [sleep-bin, "5"] })) do
    | Err (Proc-Timeout _) -> true
    | _ -> false
end
"#,
        )
        .unwrap();
    assert!(timed_out, "Exec-Interactive must enforce policy.timeout");
}

#[cfg(unix)]
#[test]
fn sec_13_jailed_dir_symlink_escape_os_which_oracle_and_mkdir_depth_cap() {
    let dir = unique_temp_dir("sec13");
    fs::write(dir.join("inside.txt"), "ok").unwrap();

    // 1. `os_which` rejects paths containing `/` or `\`.
    let which_slash: Option<String> = Host::sandbox(200_000)
        .with_os_which()
        .eval_str_as("use std.os.{ which }\nwhich \"/bin/sh\"")
        .unwrap();
    assert_eq!(which_slash, None);

    // 2. `dir-symlink` rejects absolute and `..`-escaping targets while allowing intra-jail relative targets.
    let (abs_denied, dotdot_denied, intra_ok, deep_denied): (bool, bool, bool, bool) =
        Host::sandbox(500_000)
            .with_rw_dir("rw", &dir)
            .eval_str_as(
                r#"
use std.os.{ dir-symlink, dir-mkdir-all }
abs = is-err (dir-symlink rw "/etc/passwd" "abs-link")
esc = is-err (dir-symlink rw "../../etc/passwd" "esc-link")
ok  = is-ok  (dir-symlink rw "inside.txt" "good-link")
deep-path = str-join "/" (map (_ -> "d") (range 0 70))
deep = is-err (dir-mkdir-all 448 rw deep-path)
(abs, esc, ok, deep)
"#,
            )
            .unwrap();
    assert!(abs_denied, "absolute symlink target must be rejected");
    assert!(dotdot_denied, "..-escaping symlink target must be rejected");
    assert!(intra_ok, "intra-jail relative symlink target must succeed");
    assert!(deep_denied, "mkdir-all depth > 64 must be rejected");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn sec_14_term_negative_timeout_and_write_size_cap() {
    // 1. `PosixTermDriver::read_event(-1)` rejects negative timeout immediately instead of blocking.
    let mut posix = PosixTermDriver::new();
    let neg_err = posix
        .read_event(-1)
        .expect_err("negative timeout_ms must be rejected");
    assert!(neg_err.message().contains("non-negative"), "got: {}", neg_err);

    // 2. `Term-Write` enforces `MAX_EXEC_OUTPUT_BYTES` even on `MockTermDriver`.
    let mut driver = MockTermDriver::new(80, 24, []);
    let huge = "x".repeat(kikkoscript::kernel::MAX_EXEC_OUTPUT_BYTES + 1);
    let err = Host::sandbox(500_000)
        .with_memory_budget(64 * 1024 * 1024)
        .with_term_driver(Box::new(&mut driver))
        .with_value("huge", huge)
        .eval_str("use std.term.{ term-write }\nterm-write huge")
        .expect_err("oversized Term-Write must fail closed");
    assert!(
        err.to_string().contains("maximum limit"),
        "got: {}",
        err
    );
    assert!(driver.frames.is_empty());
}

#[test]
fn sec_15_kkstr_slice_retention_compaction_and_boot_budget_debit() {
    // 1. 300-byte slice from a 64 KiB backing must compact instead of retaining 64 KiB.
    let huge = KkStr::new("x".repeat(65_536));
    let sliced = huge.slice_bytes(100, 400).unwrap();
    assert_eq!(sliced.len(), 300);
    let (ptr_a, _) = huge.slice_identity().unwrap();
    let (ptr_b, _) = sliced.slice_identity().unwrap();
    assert_ne!(
        ptr_a, ptr_b,
        "300-byte slice from 64 KiB buffer must compact to fresh backing"
    );

    // 2. Tight step budget debits boot work so user loop cannot exceed total budget.
    let err = Host::sandbox(150)
        .with_prelude(false)
        .eval_str("loop = n -> if n <= 0 do 0 else loop (n - 1) end\nloop 200")
        .expect_err("tight step budget must abort cleanly");
    assert!(err.to_string().contains("Budget"), "got: {}", err);
}

#[test]
fn sec_16_nested_forbidden_impl_target_and_cross_module_coherence() {
    // 1. Nested singleton or union inside a generic type argument of `impl` must be rejected.
    let nested_singleton = r#"
trait Tag[a] = do
    tag :: a -> String
end
impl Tag for List[1] = do
    tag = _ -> "one"
end
()
"#;
    assert!(
        typecheck_with_prelude(Source::source(nested_singleton)).is_err(),
        "nested singleton type in impl target must be rejected"
    );

    let nested_union = r#"
trait Tag[a] = do
    tag :: a -> String
end
impl Tag for List[Int | String] = do
    tag = _ -> "union"
end
()
"#;
    assert!(
        typecheck_with_prelude(Source::source(nested_union)).is_err(),
        "nested union type in impl target must be rejected"
    );

    // 2. Conflicting impls across modules must be caught by coherence check on import
    // even when the trait itself is not explicitly imported.
    let conflict = r#"
trait Label[a] = do
    lbl :: a -> String
end
m1 = mod do
    a = 1
    impl Label for Int = do
        lbl = _ -> "a"
    end
end
m2 = mod do
    b = 2
    impl Label for Int = do
        lbl = _ -> "b"
    end
end
use m1.{ a }
use m2.{ b }
a + b
"#;
    assert!(
        typecheck_with_prelude(Source::source(conflict)).is_err(),
        "conflicting impls across modules must be rejected by coherence check"
    );
}

#[test]
fn sec_19_formatter_shebang_bomb_is_non_recursive() {
    let mut bomb = String::new();
    for _ in 0..20_000 {
        bomb.push_str("#!/usr/bin/env kk\n");
    }
    bomb.push_str("1 + 2\n");
    // Must not stack-overflow (either errors cleanly on `#!` comments after line 1 or formats safely).
    let _ = format_source(&bomb);
}

#[test]
fn reaudit_h01_grammar_trace_enforces_memory_budget_on_capture_amplification() {
    // Craft a ~16 KiB string captured into multiple named captures across
    // backtracking LTM alternatives under a strict 512 KiB sandbox memory cap.
    // `grammar-trace` must charge capture payload bytes upfront and halt with
    // a `Resource` error well before exhausting host memory.
    let src = r#"
s0 = "aaaaaaaaaaaaaaaa"
s1 = s0 ~ s0 ~ s0 ~ s0
s2 = s1 ~ s1 ~ s1 ~ s1
s3 = s2 ~ s2 ~ s2 ~ s2
s4 = s3 ~ s3 ~ s3 ~ s3
s5 = s4 ~ s4 ~ s4 ~ s4
text = s5 ~ "Z"
g = grammar do
    regex top { $<a1>=( 'a'+ ) $<a2>=( '' ) $<a3>=( '' ) ( 'x' | 'y' | 'z' | 'q' | 'w' | 'e' | 'r' | 't' ) }
end
grammar-trace g "top" text
"#;
    let mut host = Host::sandbox(200_000).with_memory_budget(512 * 1024);
    match host.eval_str(src) {
        Err(HostError::Runtime(trace)) => {
            assert!(
                matches!(trace.kind(), "Resource" | "Budget"),
                "expected Resource or Budget error under 512 KiB cap, got {}: {}",
                trace.kind(),
                trace
            );
        }
        other => panic!(
            "expected grammar-trace capture amplification to halt with Resource/Budget error, got {:?}",
            other
        ),
    }
}

#[test]
fn reaudit_m01_parser_blocks_all_reserved_compiler_ident_bypasses() {
    let cases = [
        "record R = { __kikko_dep_prelude :: Int }\nR { __kikko_dep_prelude }",
        "use __kikko_dep_prelude as p\np",
        "use __kikko_dep_prelude.{ map }\nmap",
        "use std.io as __kikko_alias\n1",
        "use std.fmt.{ to-string as __kikko_to_str }\n1",
        "__kikko_fn x = x\n__kikko_fn 1",
        "handle 1 with __kikko_k do\n    | raise x -> x\nend",
        "effect __kikko_eff\n1",
        "grammar __kikko_g do\n    regex top { 'a' }\nend\n1",
        "trait T[a] = do\n    __kikko_dep_std :: a -> Int\nend\n1",
        "m = mod do\n    x = 1\n    @pub { x as __kikko_dep_std }\nend\n1",
    ];
    for code in cases {
        let mut host = Host::new();
        assert!(
            host.eval_str(code).is_err(),
            "reserved compiler identifier syntax must be rejected: {}",
            code
        );
    }
}

#[test]
fn reaudit_m02_exec_allowlist_revokes_prior_shell_exec_interactive_and_exit_gate() {
    let mut host = Host::new().with_shell().with_exec_allowlist(["echo"]);
    let reg = host.registered_effect_names();
    assert!(
        !reg.contains("Exec-Interactive"),
        "with_exec_allowlist must revoke Exec-Interactive from a prior with_shell"
    );
    assert!(
        !reg.contains("Exit"),
        "Exit must not appear in registered_effect_names without explicit with_exit()"
    );
    let err = host
        .eval_str(
            r#"
use std.os.{ exec-interactive, default-interactive-proc }
exec-interactive (Interactive-Proc-Req { ..default-interactive-proc, argv = ["echo", "hi"] })
"#,
        )
        .expect_err("Exec-Interactive must fail after with_shell().with_exec_allowlist(...)");
    let msg = err.to_string();
    assert!(
        msg.contains("Exec-Interactive") || msg.contains("Unhandled"),
        "unexpected error: {}",
        msg
    );
}

#[test]
fn reaudit_m03_symlink_jailed_rejects_chained_parent_and_rename_escape() {
    let root = std::env::temp_dir().join(format!(
        "kikko_reaudit_m03_sym_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(&root).unwrap();
    fs::write(root.join("inside.txt"), "ok").unwrap();
    let src = r#"
use std.os.{ dir-mkdir-all, dir-symlink }
_ = dir-mkdir-all 448 rw "a"
ok-self = is-ok (dir-symlink rw "inside.txt" "good-link")
ok-dot = is-ok (dir-symlink rw "." "d0")
deny-chain = is-err (dir-symlink rw "d0/.." "d1")
deny-sub-parent = is-err (dir-symlink rw ".." "a/esc")
(ok-self, ok-dot, deny-chain, deny-sub-parent)
"#;
    let mut host = Host::new().with_rw_dir("rw", &root);
    let val = host.eval_str(src).expect("m03 symlink checks");
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
        ])
    );
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn reaudit_m04_json_stringify_budgets_pretty_arrays_and_safe_depth_clamp() {
    // 1. Shared-DAG `Json-Arr` under a tight step budget (default memory cap)
    //    must halt cleanly in-flight with `Budget` rather than allocating 64 MiB.
    let dag_src = r#"
use std.json.{ stringify }
a0 = Json-Arr [Json-Int 1, Json-Int 2]
a1 = Json-Arr [a0, a0, a0, a0]
a2 = Json-Arr [a1, a1, a1, a1]
a3 = Json-Arr [a2, a2, a2, a2]
a4 = Json-Arr [a3, a3, a3, a3]
a5 = Json-Arr [a4, a4, a4, a4]
a6 = Json-Arr [a5, a5, a5, a5]
a7 = Json-Arr [a6, a6, a6, a6]
a8 = Json-Arr [a7, a7, a7, a7]
stringify a8
"#;
    let mut host = Host::sandbox(2_000);
    match host.eval_str(dag_src) {
        Err(HostError::Runtime(trace)) => assert_eq!(
            trace.kind(),
            "Budget",
            "expected Budget trace on shared-DAG json-stringify, got {}: {}",
            trace.kind(),
            trace
        ),
        other => panic!(
            "expected Budget error on shared-DAG json-stringify, got {:?}",
            other
        ),
    }

    // 2. Pretty-printing multi-element nested arrays via `kikkoscript::json`.
    let parsed = kikkoscript::json::parse("[1, 2, [3, 4]]").expect("parse array");
    assert_eq!(
        kikkoscript::json::stringify_pretty(&parsed),
        "[\n  1,\n  2,\n  [\n    3,\n    4\n  ]\n]"
    );

    // 3. Caller-supplied `usize::MAX` depth cap is clamped to stack-safe ceiling.
    let deep = format!("{}{}", "[".repeat(1024), "]".repeat(1024));
    assert!(
        kikkoscript::json::parse_with_limits(&deep, usize::MAX, 64 * 1024 * 1024).is_err(),
        "parse_with_limits must clamp excessive max_depth to prevent native stack overflow"
    );
}
