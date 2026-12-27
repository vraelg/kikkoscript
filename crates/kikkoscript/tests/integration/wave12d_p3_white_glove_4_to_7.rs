//! Wave 12D Pass 3 & Wave 12E Pass 1 integration tests covering:
//! - White-Glove #4: unified `Proc-Cwd` (`Cwd-Path` / `Cwd-Dir`) on `Proc-Req`
//!   and `Interactive-Proc-Req`, `dir-walk-entries`, `Write-Opts` +
//!   `dir-write-{bytes,file}-opts`, `sha256-sri` / `dir-sha256-sri`,
//!   strict-by-default `bytes-from-hex`, `svuid`/`fsuid` in `Os-Uid-Info`,
//!   `std.os.environ` (`Read-Environ`), and Pass 1 R2 `forbid_exec_interactive`
//!   reset semantics.
//! - White-Glove #5: `std.grammar` `Line-Index`, `Source-Loc`, `Scan-Span`,
//!   `make-line-index`, `offset-to-line-col`, `span-to-loc`,
//!   `format-span-diagnostic`, `scan-spans`, `scan-spans-opts`, `find-all`,
//!   `find-all-opts` (`grammar-scan-spans`, `grammar-scan-spans-opts`).
//! - White-Glove #6: `std.json.stringify-strict` (`json-stringify-strict`),
//!   `std.ii.from-json-str-strict`, and `std.ii.to-json-projected`.
//! - White-Glove #7: `str-byte-index-of`, `str-byte-index-of-from`,
//!   `str-last-index-of`, `str-strip-prefix`, `str-strip-suffix`,
//!   `str-split-once`, and `str-rsplit-once`.

use std::{
    collections::BTreeMap,
    fs,
    sync::{
        atomic::{AtomicUsize, Ordering},
        Arc,
    },
};

use kikkoscript::{
    common::Data,
    compile_with_prelude_checked,
    host::Host,
    kernel::{ExecInteractive, TermEvent},
    EffectType, ResumeSignal, Source, TermDriver, TermError,
};

use crate::test_helpers::{block_on_ready, find_program, unique_temp_dir};

#[test]
fn wave12d_p3_wg4_cwd_dir_with_mktemp_revocation_and_conflict() {
    let Some(pwd_bin) = find_program(&["/bin/pwd", "/usr/bin/pwd", "pwd"]) else {
        return;
    };
    let Some(true_bin) = find_program(&["/bin/true", "/usr/bin/true", "true"]) else {
        return;
    };

    let tmp_base = unique_temp_dir("w12d_p3_cwd_dir_base");
    let other_root = unique_temp_dir("w12d_p3_cwd_dir_other");

    // 1. Under BOTH `forbid_exec_explicit_cwd()` (AmbientOnly) and
    //    `with_exec_cwd_roots([other_root])` (Roots), `Cwd-Dir` backed by a
    //    capability from `mktemp-dir` runs in root and subdir on BOTH
    //    `exec-proc` / `exec-proc-batch` AND `exec-interactive`, rejects
    //    symlink / file / `..` / path-outside targets, and fails closed after
    //    `dir-remove-temp`.
    for mode in ["ambient-only", "roots"] {
        let mut host = Host::sandbox(2_000_000)
            .with_mktemp_dir(&tmp_base)
            .with_exec_allowlist([pwd_bin.clone()])
            .with_exec_interactive_allowlist([true_bin.clone()])
            .with_value("pwd-bin", pwd_bin.clone())
            .with_value("true-bin", true_bin.clone());
        host = if mode == "ambient-only" {
            host.forbid_exec_explicit_cwd()
        } else {
            host.with_exec_cwd_roots([other_root.clone()])
        };

        let checks: Vec<bool> = host
            .eval_str_as(
                r#"
use std.os.{
    mktemp-dir, dir-mkdir, dir-write-file, dir-symlink, dir-remove-temp,
    exec-proc, exec-proc-batch, exec-interactive,
    default-proc, default-interactive-proc,
}

tmp = unwrap (mktemp-dir "cwddir")
_ = unwrap (dir-mkdir 0o700 tmp.dir "sub")
_ = unwrap (dir-write-file tmp.dir "file.txt" "hi")
_ = unwrap (dir-symlink tmp.dir "sub" "sub-link")

run-pwd = rel -> match exec-proc (Proc-Req {
    ..default-proc,
    argv = [pwd-bin],
    cwd = Some (Cwd-Dir (tmp.dir, rel)),
}) do
    | Ok out if out.exit-code == 0 -> Ok (str-trim (result-or "" (bytes-to-str out.stdout)))
    | Ok out -> Err ("exit " ~ to-string out.exit-code)
    | Err (Proc-Denied msg) -> Err msg
    | Err _ -> Err "other"
end

root-ok = match run-pwd "" do
    | Ok p -> p == tmp.path
    | Err _ -> false
end

sub-ok = match run-pwd "sub" do
    | Ok p -> p == (tmp.path ~ "/sub")
    | Err _ -> false
end

batch-res = exec-proc-batch 2 [
    Proc-Req { ..default-proc, argv = [pwd-bin], cwd = Some (Cwd-Dir (tmp.dir, "")) },
    Proc-Req { ..default-proc, argv = [pwd-bin], cwd = Some (Cwd-Dir (tmp.dir, "sub")) },
]
batch-ok = match batch-res do
    | [Ok o1, Ok o2] ->
        str-trim (result-or "" (bytes-to-str o1.stdout)) == tmp.path
        and str-trim (result-or "" (bytes-to-str o2.stdout)) == (tmp.path ~ "/sub")
    | _ -> false
end

path-denied = match exec-proc (Proc-Req {
    ..default-proc,
    argv = [pwd-bin],
    cwd = Some (Cwd-Path tmp.path),
}) do
    | Err (Proc-Denied _) -> true
    | _ -> false
end

inter-cwd-dir-ok = exec-interactive (Interactive-Proc-Req {
    ..default-interactive-proc,
    argv = [true-bin],
    cwd = Some (Cwd-Dir (tmp.dir, "sub")),
}) == Ok 0

inter-escape-denied = match exec-interactive (Interactive-Proc-Req {
    ..default-interactive-proc,
    argv = [true-bin],
    cwd = Some (Cwd-Dir (tmp.dir, "../")),
}) do
    | Err (Proc-Denied msg) -> str-contains "escapes" msg
    | _ -> false
end

inter-sym-denied = match exec-interactive (Interactive-Proc-Req {
    ..default-interactive-proc,
    argv = [true-bin],
    cwd = Some (Cwd-Dir (tmp.dir, "sub-link")),
}) do
    | Err (Proc-Denied msg) -> str-contains "symlink" msg
    | _ -> false
end

inter-path-denied = match exec-interactive (Interactive-Proc-Req {
    ..default-interactive-proc,
    argv = [true-bin],
    cwd = Some (Cwd-Path tmp.path),
}) do
    | Err (Proc-Denied _) -> true
    | _ -> false
end

escape-denied = match run-pwd "../" do
    | Err msg -> str-contains "escapes" msg
    | Ok _ -> false
end

file-denied = match run-pwd "file.txt" do
    | Err msg -> str-contains "not a directory" msg
    | Ok _ -> false
end

sym-denied = match run-pwd "sub-link" do
    | Err msg -> str-contains "symlink" msg
    | Ok _ -> false
end

_ = unwrap (dir-remove-temp tmp.dir)

revoked-denied = match run-pwd "" do
    | Err msg -> str-contains "revoked" msg
    | Ok _ -> false
end

inter-revoked-denied = match exec-interactive (Interactive-Proc-Req {
    ..default-interactive-proc,
    argv = [true-bin],
    cwd = Some (Cwd-Dir (tmp.dir, "")),
}) do
    | Err (Proc-Denied msg) -> str-contains "revoked" msg
    | _ -> false
end

[
    root-ok, sub-ok, batch-ok, path-denied,
    inter-cwd-dir-ok, inter-escape-denied, inter-sym-denied, inter-path-denied,
    escape-denied, file-denied, sym-denied, revoked-denied, inter-revoked-denied,
]
"#,
            )
            .unwrap_or_else(|e| panic!("Cwd-Dir test failed in mode {}: {}", mode, e));

        assert_eq!(checks.len(), 13);
        assert!(checks[0], "root Cwd-Dir failed in mode {}", mode);
        assert!(checks[1], "subdir Cwd-Dir failed in mode {}", mode);
        assert!(checks[2], "batch Cwd-Dir failed in mode {}", mode);
        assert!(checks[3], "Cwd-Path not denied in mode {}", mode);
        assert!(checks[4], "exec-interactive Cwd-Dir failed in mode {}", mode);
        assert!(checks[5], "exec-interactive .. escape not denied in mode {}", mode);
        assert!(checks[6], "exec-interactive symlink Cwd-Dir not denied in mode {}", mode);
        assert!(checks[7], "exec-interactive Cwd-Path not denied in mode {}", mode);
        assert!(checks[8], ".. escape not denied in mode {}", mode);
        assert!(checks[9], "regular file Cwd-Dir not denied in mode {}", mode);
        assert!(checks[10], "symlink Cwd-Dir not denied in mode {}", mode);
        assert!(checks[11], "revoked temp cap Cwd-Dir not denied in mode {}", mode);
        assert!(checks[12], "exec-interactive revoked temp cap Cwd-Dir not denied in mode {}", mode);
    }

    // 2. Compile-time rejection of removed `cwd-dir` field on `Proc-Req` and
    //    bare string `cwd = Some "/tmp"` (dual-cwd conflict is unrepresentable).
    for bad in [
        "use std.os.{ default-proc }\nProc-Req { ..default-proc, cwd-dir = None }",
        "use std.os.{ default-proc }\nProc-Req { ..default-proc, cwd = Some \"/tmp\" }",
        "use std.os.{ default-interactive-proc }\nInteractive-Proc-Req { ..default-interactive-proc, cwd = Some \"/tmp\" }",
    ] {
        assert!(
            compile_with_prelude_checked(Source::source(bad)).is_err(),
            "removed cwd-dir or raw string cwd must fail typecheck: `{}`",
            bad
        );
    }

    // 3. Lazy auto-loading of `std.os` via `Proc-Cwd` / `Cwd-Path` alone.
    let mut lazy = Host::sandbox(500_000);
    let lazy_ok: bool = lazy
        .eval_str_as("match Cwd-Path \"/tmp\" do | Cwd-Path p -> p == \"/tmp\" | Cwd-Dir _ -> false end")
        .expect("bare Cwd-Path must lazily load std.os");
    assert!(lazy_ok);

    let _ = fs::remove_dir_all(&tmp_base);
    let _ = fs::remove_dir_all(&other_root);
}

#[test]
fn wave12d_p3_wg4_walk_entries_write_mode_sri_hex_uid_and_environ() {
    let root = unique_temp_dir("w12d_p3_fs_sri");
    let outside = unique_temp_dir("w12d_p3_fs_outside");
    fs::write(outside.join("secret.txt"), b"outside").unwrap();

    let mut env_map = BTreeMap::new();
    env_map.insert("APP_MODE".to_string(), "staging".to_string());
    env_map.insert("KK_LANG".to_string(), "kikko".to_string());

    let mut host = Host::sandbox(2_000_000)
        .with_rw_dir("work", &root)
        .with_ro_dir("ro", &root)
        .with_env_map(env_map)
        .with_fixed_uid(1000, 1000, 0o022);

    let ((walk_paths, walk_kinds, walk_file_size), (mode_644, mode_755, sri_empty, sri_abc), flags): (
        (Vec<String>, Vec<String>, i64),
        (i64, i64, String, String),
        Vec<bool>,
    ) = host
        .eval_str_as(
            r##"
use std.os.{
    dir-cap, dir-mkdir, default-write-opts, dir-write-file-opts, dir-write-bytes-opts,
    dir-lstat, dir-walk-entries, dir-symlink, sha256-sri, dir-sha256-sri,
    uid, env, environ,
}

work = unwrap (dir-cap "work")
ro = unwrap (dir-cap "ro")

_ = unwrap (dir-mkdir 0o700 work "sub")
;; Exercise all 4 (mode, sync) combinations across `dir-write-file-opts` & `dir-write-bytes-opts`:
;; 1. (Some 0o644, false) via `dir-write-file-opts`
_ = unwrap (dir-write-file-opts (Write-Opts { ..default-write-opts, mode = Some 0o644 }) work "hello.txt" "abc")
;; 2. (Some 0o755, true) via `dir-write-file-opts`
_ = unwrap (dir-write-file-opts (Write-Opts { mode = Some 0o755, sync = true }) work "sub/run.sh" "#!/bin/sh\n")
;; 3. (None, false) via `dir-write-bytes-opts` -> default 0o600
_ = unwrap (dir-write-bytes-opts default-write-opts work "sub/def.bin" (bytes-from-str "0"))
;; 4. (None, true) via `dir-write-bytes-opts` -> default 0o600 with sync
_ = unwrap (dir-write-bytes-opts (Write-Opts { ..default-write-opts, sync = true }) work "sub/sync.bin" (bytes-from-str "1"))
_ = unwrap (dir-symlink work "hello.txt" "link.txt")

st-hello = unwrap (dir-lstat work "hello.txt")
st-run = unwrap (dir-lstat work "sub/run.sh")
st-def = unwrap (dir-lstat work "sub/def.bin")
st-sync = unwrap (dir-lstat work "sub/sync.bin")
default-modes-ok = st-def.mode == 0o600 and st-sync.mode == 0o600
bad-mode-err = is-err (dir-write-file-opts (Write-Opts { ..default-write-opts, mode = Some 0o4755 }) work "bad.txt" "x")
ro-write-err = is-err (dir-write-file-opts (Write-Opts { mode = Some 0o644, sync = true }) ro "ro.txt" "x")

;; Verify `sync = false` dispatches `Dir-Write-Bytes` and `sync = true` dispatches `Dir-Write-Bytes-Sync`.
dispatch-ok = do
    ((), log) = run-state [] (-> do
        on-effect k do
            | Dir-Write-Bytes req -> do
                modify-state (xs -> [..xs, (:nosync, req.mode)])
                k.resume (Ok ())
            end
            | Dir-Write-Bytes-Sync req -> do
                modify-state (xs -> [..xs, (:sync, req.mode)])
                k.resume (Ok ())
            end
        end
        _ = dir-write-file-opts default-write-opts work "a" "x"
        _ = dir-write-file-opts (Write-Opts { ..default-write-opts, sync = true }) work "b" "x"
        _ = dir-write-bytes-opts (Write-Opts { mode = Some 0o644, sync = false }) work "c" (bytes-from-str "x")
        _ = dir-write-bytes-opts (Write-Opts { mode = Some 0o755, sync = true }) work "d" (bytes-from-str "x")
        ()
    end)
    log == [(:nosync, None), (:sync, None), (:nosync, Some 0o644), (:sync, Some 0o755)]
end

entries = unwrap (dir-walk-entries work "")
walk-paths = map (e -> e.path) entries
kind-name = k -> match k do
    | Fs-File -> "file"
    | Fs-Dir -> "dir"
    | Fs-Symlink -> "symlink"
    | _ -> "other"
end
walk-kinds = map (e -> kind-name e.stat.kind) entries
walk-file-size = match find (e -> e.path == "hello.txt") entries do
    | Some e -> e.stat.size
    | None -> -1
end

sri-empty = sha256-sri (bytes-from-str "")
sri-abc = sha256-sri (bytes-from-str "abc")
dir-sri-match = match dir-sha256-sri work "hello.txt" do
    | Ok s -> s == sri-abc
    | Err _ -> false
end
dir-sri-sym-err = is-err (dir-sha256-sri work "link.txt")

hex-strict-ok = match bytes-from-hex "0aFF" do
    | Ok bs -> bytes-to-list bs == [10, 255]
    | Err _ -> false
end
hex-strict-rejects-ws =
    is-err (bytes-from-hex " 0a ")
    and is-err (bytes-from-hex "0a\n")
    and is-err (bytes-from-hex "0a\r\n")
    and is-err (bytes-from-hex "0a 0b")
    and is-err (bytes-from-hex "abc")
    and is-ok (bytes-from-hex "")

u = unwrap (uid ())
uid-sv-none = u.uid == 1000 and u.euid == 1000 and u.svuid == None and u.fsuid == None

em = environ ()
env-all-ok =
    map-count em == 2
    and map-get "APP_MODE" em == Some "staging"
    and map-get "KK_LANG" em == Some "kikko"
    and env "APP_MODE" == Some "staging"
    and env "PATH" == None

(
    (walk-paths, walk-kinds, walk-file-size),
    (st-hello.mode, st-run.mode, sri-empty, sri-abc),
    [
        default-modes-ok, dispatch-ok,
        bad-mode-err, ro-write-err, dir-sri-match, dir-sri-sym-err,
        hex-strict-ok, hex-strict-rejects-ws, uid-sv-none, env-all-ok,
    ],
)
"##,
        )
        .expect("WG4 script must succeed");

    assert_eq!(
        walk_paths,
        vec![
            "hello.txt",
            "link.txt",
            "sub",
            "sub/def.bin",
            "sub/run.sh",
            "sub/sync.bin"
        ]
    );
    assert_eq!(
        walk_kinds,
        vec!["file", "symlink", "dir", "file", "file", "file"]
    );
    assert_eq!(walk_file_size, 3);
    assert_eq!(mode_644, 0o644);
    assert_eq!(mode_755, 0o755);
    assert_eq!(
        sri_empty,
        "sha256-47DEQpj8HBSa+/TImW+5JCeuQeRkm5NMpJWZG3hSuFU="
    );
    assert_eq!(
        sri_abc,
        "sha256-ungWv48Bz+pBQUDeXa4iI7ADYaOWF3qctBD/YfIAFa0="
    );
    assert_eq!(flags, vec![true; 10]);

    // Retired `dir-write-*` suffix helpers and `bytes-from-hex-strict` must fail to resolve.
    for retired in [
        "bytes-from-hex-strict \"0a\"",
        "use std.os.{ dir-write-bytes-sync }\ndir-write-bytes-sync",
        "use std.os.{ dir-write-bytes-mode }\ndir-write-bytes-mode",
        "use std.os.{ dir-write-file-mode }\ndir-write-file-mode",
        "use std.os.{ dir-write-file-mode-sync }\ndir-write-file-mode-sync",
    ] {
        assert!(
            compile_with_prelude_checked(Source::source(retired)).is_err(),
            "retired function must fail to resolve: `{}`",
            retired
        );
    }

    // Lazy loading of `std.os` via `Write-Opts` alone.
    let mut lazy_wo = Host::sandbox(500_000);
    let lazy_wo_ok: bool = lazy_wo
        .eval_str_as("(Write-Opts { mode = Some 0o644, sync = true }).sync")
        .expect("bare Write-Opts must lazily load std.os");
    assert!(lazy_wo_ok);

    // `Read-Environ` stays sealed by default on `Host::sandbox()`.
    let mut sealed = Host::sandbox(500_000);
    let err = sealed
        .eval_str("use std.os.{ environ }\nenviron ()")
        .expect_err("Read-Environ must fail unhandled by default");
    assert!(err.to_string().contains("Read-Environ"), "got: {}", err);

    // Lazy loading of `std.os` when mentioning `Read-Environ` or `Dir-Walk-Entry` directly.
    let mut lazy_host = Host::sandbox(500_000).with_env_map(BTreeMap::new());
    let empty_count: i64 = lazy_host
        .eval_str_as("map-count (Read-Environ ())")
        .expect("bare Read-Environ must lazily load std.os");
    assert_eq!(empty_count, 0);

    // Real Linux OS UID inspection populates `svuid = Some _` and `fsuid = Some _`.
    #[cfg(target_os = "linux")]
    {
        let mut uid_host = Host::sandbox(500_000).with_os_uid();
        let (has_sv, has_fs): (bool, bool) = uid_host
            .eval_str_as(
                r#"
use std.os.{ uid }
u = unwrap (uid ())
(is-some u.svuid, is-some u.fsuid)
"#,
            )
            .expect("Linux with_os_uid must populate svuid and fsuid");
        assert!(has_sv && has_fs);
    }

    // `bytes-from-hex` pre-charges step and memory budgets before allocating.
    let huge_hex = "ab".repeat(50_000);
    let mut hex_step_tight = Host::sandbox(50).with_value("h", huge_hex.clone());
    let hex_step_err = hex_step_tight
        .eval_str("bytes-from-hex h")
        .expect_err("bytes-from-hex must fail fatally under tight step budget");
    assert!(
        hex_step_err.to_string().contains("Budget")
            || hex_step_err.to_string().contains("step budget"),
        "expected Budget error, got: {}",
        hex_step_err
    );
    let mut hex_mem_tight = Host::new()
        .with_memory_budget(4 * 1024)
        .with_value("h", huge_hex);
    let hex_mem_err = hex_mem_tight
        .eval_str("bytes-from-hex h")
        .expect_err("bytes-from-hex must fail fatally under tight memory budget");
    assert!(
        hex_mem_err.to_string().contains("Resource")
            || hex_mem_err.to_string().contains("memory"),
        "expected Resource/memory error, got: {}",
        hex_mem_err
    );

    let _ = fs::remove_dir_all(&root);
    let _ = fs::remove_dir_all(&outside);
}

#[test]
fn wave12d_p3_pass1_r2_forbid_exec_interactive_cleared_on_override_and_allowlist() {
    struct CountingDriver {
        raw: bool,
        suspends: Arc<AtomicUsize>,
        resumes: Arc<AtomicUsize>,
    }

    impl TermDriver for CountingDriver {
        fn enter_raw(&mut self) -> Result<(), TermError> {
            self.raw = true;
            Ok(())
        }
        fn exit_raw(&mut self) -> Result<(), TermError> {
            self.raw = false;
            Ok(())
        }
        fn enter_alt(&mut self) -> Result<(), TermError> {
            Ok(())
        }
        fn exit_alt(&mut self) -> Result<(), TermError> {
            Ok(())
        }
        fn hide_cursor(&mut self) -> Result<(), TermError> {
            Ok(())
        }
        fn show_cursor(&mut self) -> Result<(), TermError> {
            Ok(())
        }
        fn size(&mut self) -> Result<(i64, i64), TermError> {
            Ok((80, 24))
        }
        fn write(&mut self, _data: &str) -> Result<(), TermError> {
            Ok(())
        }
        fn read_event(&mut self, _timeout_ms: i64) -> Result<TermEvent, TermError> {
            Ok(TermEvent::Eof)
        }
        fn is_raw(&self) -> bool {
            self.raw
        }
        fn is_active(&self) -> bool {
            self.raw
        }
        fn suspend(&mut self) -> Result<(), TermError> {
            self.suspends.fetch_add(1, Ordering::SeqCst);
            Ok(())
        }
        fn resume(&mut self) -> Result<(), TermError> {
            self.resumes.fetch_add(1, Ordering::SeqCst);
            Ok(())
        }
    }

    let script = r#"
use std.term.{ term-size }
use std.os.{ exec-interactive, default-interactive-proc }
_ = term-size ()
_ = Term-Enter-Raw ()
exec-interactive (Interactive-Proc-Req { ..default-interactive-proc, argv = ["true"] })
"#;

    // 1. `forbid_exec_interactive_with_message` overridden by `on_effect::<ExecInteractive, ...>`
    //    clears `forbid_exec_interactive` so the active driver suspends and resumes.
    let susp1 = Arc::new(AtomicUsize::new(0));
    let res1 = Arc::new(AtomicUsize::new(0));
    let mut h1 = Host::sandbox(1_000_000)
        .with_term_driver(Box::new(CountingDriver {
            raw: false,
            suspends: Arc::clone(&susp1),
            resumes: Arc::clone(&res1),
        }))
        .forbid_exec_interactive_with_message("banned")
        .on_effect::<ExecInteractive, Result<i64, kikkoscript::kernel::ProcError>, _>(|_| Ok(Ok(0)));
    let out1 = h1.eval_str(script).expect("on_effect override must succeed");
    assert_eq!(out1, Data::label("Ok", Data::Integer(0)));
    assert_eq!(susp1.load(Ordering::SeqCst), 1);
    assert_eq!(res1.load(Ordering::SeqCst), 1);

    // 2. `forbid_exec_interactive_with_message` overridden by `on_effect_signal::<ExecInteractive, ...>`
    //    likewise clears `forbid_exec_interactive`.
    let susp2 = Arc::new(AtomicUsize::new(0));
    let res2 = Arc::new(AtomicUsize::new(0));
    let mut h2 = Host::sandbox(1_000_000)
        .with_term_driver(Box::new(CountingDriver {
            raw: false,
            suspends: Arc::clone(&susp2),
            resumes: Arc::clone(&res2),
        }))
        .forbid_exec_interactive_with_message("banned")
        .on_effect_signal::<ExecInteractive, _>(|_, _| {
            Ok(ResumeSignal::Value(Data::label("Ok", Data::Integer(0))))
        });
    let out2 = h2
        .eval_str(script)
        .expect("on_effect_signal override must succeed");
    assert_eq!(out2, Data::label("Ok", Data::Integer(0)));
    assert_eq!(susp2.load(Ordering::SeqCst), 1);
    assert_eq!(res2.load(Ordering::SeqCst), 1);

    // 3. `with_exec_allowlist` clears `forbid_exec_interactive` so an async
    //    `Exec-Interactive` handler still suspends and resumes cleanly.
    let susp3 = Arc::new(AtomicUsize::new(0));
    let res3 = Arc::new(AtomicUsize::new(0));
    let mut h3 = Host::sandbox(1_000_000)
        .with_term_driver(Box::new(CountingDriver {
            raw: false,
            suspends: Arc::clone(&susp3),
            resumes: Arc::clone(&res3),
        }))
        .forbid_exec_interactive_with_message("banned")
        .with_exec_allowlist(["true"]);
    let out3 = block_on_ready(h3.eval_str_async(script, |eff| async move {
        if eff.name() == ExecInteractive::NAME {
            Some(Ok(ResumeSignal::Value(Data::label("Ok", Data::Integer(0)))))
        } else {
            None
        }
    }))
    .expect("async Exec-Interactive after with_exec_allowlist must succeed");
    assert_eq!(out3, Data::label("Ok", Data::Integer(0)));
    assert_eq!(susp3.load(Ordering::SeqCst), 1);
    assert_eq!(res3.load(Ordering::SeqCst), 1);
}

#[test]
fn wave12d_p3_wg5_grammar_line_index_diagnostic_scan_spans_and_find_all() {
    let mut host = Host::sandbox(2_000_000);
    let (diag_exact, flags): (String, Vec<bool>) = host
        .eval_str_as(
            r#"
use std.grammar.{
    default-opts, make-line-index, offset-to-line-col, span-to-loc,
    format-span-diagnostic, scan-spans, scan-spans-opts, find-all, find-all-opts,
}

;; 1. Line-Index + UTF-8 + CRLF + clamping
src = "αβ\r\nγδ\nend"
idx = make-line-index src
;; byte layout: α(0..2) β(2..4) \r(4) \n(5) γ(6..8) δ(8..10) \n(10) e(11) n(12) d(13)
starts-ok = idx.line-starts == [0, 6, 11]

l0 = offset-to-line-col idx 0
l-mid = offset-to-line-col idx 3 ; mid-codepoint inside β -> clamps to 2
l-l2 = offset-to-line-col idx 8  ; δ on line 2 col 2
l-neg = offset-to-line-col idx -5
l-eof = offset-to-line-col idx 999

locs-ok =
    l0 == Source-Loc { line = 1, col = 1, offset = 0 }
    and l-mid == Source-Loc { line = 1, col = 2, offset = 2 }
    and l-l2 == Source-Loc { line = 2, col = 2, offset = 8 }
    and l-neg == Source-Loc { line = 1, col = 1, offset = 0 }
    and l-eof == Source-Loc { line = 3, col = 4, offset = 14 }

(s1, s2) = span-to-loc idx 6 10
span-pair-ok = s1.line == 2 and s1.col == 1 and s2.line == 2 and s2.col == 3

;; 2. format-span-diagnostic exact layout
code = "let x = 1\nlet y = bad + 2\n"
cidx = make-line-index code
diag-exact = format-span-diagnostic "app.kk" cidx 18 21 "unknown identifier"

;; 3. CRLF, tabs, ESC, BiDi override, and Unicode line separator sanitization
tricky = "\tfoo\u{001b}[31m\u{202e}bar\u{2028}baz\u{2029}qux\r\nnext"
tidx = make-line-index tricky
tdiag = format-span-diagnostic "t.kk" tidx 1 4 "bad token"
diag-crlf-tab-bidi-ok =
    not (str-contains "\r" tdiag)
    and not (str-contains "\t" tdiag)
    and not (str-contains "\u{001b}" tdiag)
    and not (str-contains "\u{202e}" tdiag)
    and not (str-contains "\u{2028}" tdiag)
    and not (str-contains "\u{2029}" tdiag)
    and list-len (str-split "\n" tdiag) == 3
    and str-contains "bar baz qux" tdiag
    and str-contains "t.kk:1:2: bad token" tdiag
    and str-contains " |  ^^^" tdiag

;; 3b. Header file and message also sanitize ANSI escapes, BiDi controls, and raw newlines
hdr-diag = format-span-diagnostic "evil\u{001b}[31m\n\r\u{202e}.kk" cidx 18 21 "bad\u{001b}[0m\nmsg\u{202e}\r"
diag-header-sanitized-ok =
    not (str-contains "\u{001b}" hdr-diag)
    and not (str-contains "\u{202e}" hdr-diag)
    and not (str-contains "\r" hdr-diag)
    and list-len (str-split "\n" hdr-diag) == 3
    and str-starts-with "evil?[31m???.kk:2:9: bad?[0m?msg??\n" hdr-diag

;; 4. Huge single line bounded cleanly around error span
huge = str-repeat 5000 "a" ~ "BOOM" ~ str-repeat 5000 "b"
hidx = make-line-index huge
hdiag = format-span-diagnostic "min.js" hidx 5000 5004 "syntax error"
diag-huge-bounded =
    str-byte-len hdiag < 450
    and str-contains "..." hdiag
    and str-contains "BOOM" hdiag
    and str-contains "^^^^" hdiag

;; 5. scan-spans and find-all
grammar Lex-G do
    token word { <alpha>+ }
    token num { \d+ }
    token item { <word> | <num> }
end

scan-spans-ok = match scan-spans Lex-G "item" "foo 123 bar" do
    | Ok spans ->
        ;; 3 top-level `item` spans (depth 0) + 3 nested subrule spans (depth 1) = 6
        list-len spans == 6
        and any (s -> s.rule == "word" and s.depth == 1 and s.start == 0 and s.end == 3) spans
        and any (s -> s.rule == "num" and s.depth == 1 and s.start == 4 and s.end == 7) spans
        and any (s -> s.rule == "item" and s.depth == 0 and s.start == 8 and s.end == 11) spans
    | Err _ -> false
end

find-all-ok = match find-all Lex-G "item" "foo 123 bar" do
    | Ok matches ->
        map ((sp, txt) -> (sp.rule, sp.start, sp.end, txt)) matches
        == [("item", 0, 3, "foo"), ("item", 4, 7, "123"), ("item", 8, 11, "bar")]
    | Err _ -> false
end

missing-rule-ok = match scan-spans Lex-G "no-such-rule" "abc" do
    | Err err -> err.kind == "Missing-Rule" and err.rule == "no-such-rule"
    | Ok _ -> false
end

;; 5b. `scan-spans-opts` and `find-all-opts` with custom `max-depth`, `max-steps`, and `max-bytes`
grammar Nested-G do
    token expr { '(' <expr> ')' | 'x' }
end
deep-paren = str-repeat 120 "(" ~ "x" ~ str-repeat 120 ")"
opts-depth-ok =
    match scan-spans-opts (Grammar-Opts { ..default-opts, max-depth = 160 }) Nested-G "expr" (" " ~ deep-paren ~ " ") do
        | Ok spans -> any (s -> s.rule == "expr" and s.depth == 0 and s.start == 1 and s.end == 242) spans
        | Err _ -> false
    end
    and match scan-spans-opts (Grammar-Opts { ..default-opts, max-depth = 4 }) Nested-G "expr" deep-paren do
        | Err err -> err.kind == "Max-Depth"
        | Ok _ -> false
    end
    and match find-all-opts (Grammar-Opts { ..default-opts, max-depth = 160 }) Nested-G "expr" (" " ~ deep-paren ~ " x") do
        | Ok matches ->
            map ((sp, txt) -> (sp.rule, txt)) matches == [("expr", deep-paren), ("expr", "x")]
        | Err _ -> false
    end

;; Caller tight `max-steps` returns recoverable `Err Parse-Error { kind = "Step-Budget" }`
;; even inside a sandbox host with a larger outer fiber budget.
opts-steps-ok = match scan-spans-opts (Grammar-Opts { ..default-opts, max-steps = 20 }) Lex-G "item" (str-repeat 200 "foo ") do
    | Err err -> err.kind == "Step-Budget"
    | Ok _ -> false
end

opts-bytes-ok =
    match find-all-opts (Grammar-Opts { ..default-opts, max-bytes = 5 }) Lex-G "item" "foo 123" do
        | Err err -> err.kind == "Input-Too-Large"
        | Ok _ -> false
    end
    and match find-all-opts (Grammar-Opts { ..default-opts, max-bytes = 12 }) Lex-G "item" "foo 123" do
        | Ok matches -> map ((_, txt) -> txt) matches == ["foo", "123"]
        | Err _ -> false
    end

;; 6. O(N) make-line-index on 1,000-line file stays well within sandbox step budget
big-src = str-repeat 1000 "line payload here\n"
big-idx = make-line-index big-src
big-loc = offset-to-line-col big-idx (str-byte-len big-src - 2)
big-index-ok = list-len big-idx.line-starts == 1001 and big-loc.line == 1000

(
    diag-exact,
    [
        starts-ok, locs-ok, span-pair-ok,
        diag-crlf-tab-bidi-ok, diag-header-sanitized-ok, diag-huge-bounded,
        scan-spans-ok, find-all-ok, missing-rule-ok,
        opts-depth-ok, opts-steps-ok, opts-bytes-ok, big-index-ok,
    ],
)
"#,
        )
        .expect("WG5 std.grammar script must succeed");

    assert_eq!(
        diag_exact,
        "app.kk:2:9: unknown identifier\n  2 | let y = bad + 2\n    |         ^^^"
    );
    assert_eq!(flags, vec![true; 13]);

    // Budget enforcement for `grammar-scan-spans` & `grammar-scan-spans-opts` (step + memory).
    let mut step_tight = Host::sandbox(2_000);
    let step_err = step_tight
        .eval_str(
            r#"
grammar G do
    token t { 'a' }
end
grammar-scan-spans G "t" (str-repeat 5000 "a")
"#,
        )
        .expect_err("tight step budget must fail fatally on grammar-scan-spans");
    assert!(
        step_err.to_string().contains("Budget") || step_err.to_string().contains("step budget"),
        "expected Budget error, got: {}",
        step_err
    );

    // Outer fiber step budget still fails FATALLY on `grammar-scan-spans-opts` even when
    // caller requests a huge `max-steps` (5_000_000).
    let mut opts_step_tight = Host::sandbox(2_000);
    let opts_step_err = opts_step_tight
        .eval_str(
            r#"
grammar G do
    token t { 'a' }
end
opts = Grammar-Opts { max-depth = 96, max-steps = 5000000, max-bytes = 16777216 }
grammar-scan-spans-opts opts G "t" (str-repeat 5000 "a")
"#,
        )
        .expect_err("tight outer step budget must fail fatally on grammar-scan-spans-opts");
    assert!(
        opts_step_err.to_string().contains("Budget")
            || opts_step_err.to_string().contains("step budget"),
        "expected Budget error on grammar-scan-spans-opts, got: {}",
        opts_step_err
    );

    // Lazy auto-loading of `std.grammar` via bare `grammar-scan-spans-opts` without `use std.grammar`.
    let mut lazy_scan = Host::sandbox(500_000);
    let lazy_scan_ok: bool = lazy_scan
        .eval_str_as(
            r#"
grammar G do
    token t { 'a' }
end
opts = Grammar-Opts { max-depth = 96, max-steps = 500000, max-bytes = 1024 }
match grammar-scan-spans-opts opts G "t" "aba" do
    | Ok spans -> list-len spans == 2
    | Err _ -> false
end
"#,
        )
        .expect("bare grammar-scan-spans-opts must lazily load std.grammar");
    assert!(lazy_scan_ok);

    // Shadowed user-declared `record Grammar-Opts` must be rejected statically.
    assert!(
        compile_with_prelude_checked(Source::source(
            r#"
record Grammar-Opts = {
    max-depth :: Int,
    max-steps :: Int,
    max-bytes :: Int,
}
grammar G do
    token t { 'a' }
end
fake = Grammar-Opts { max-depth = 10, max-steps = 100, max-bytes = 100 }
grammar-scan-spans-opts fake G "t" "a"
"#
        ))
        .is_err(),
        "shadowed Grammar-Opts record must be rejected by grammar-scan-spans-opts"
    );

    let mut mem_tight = Host::new().with_memory_budget(4 * 1024);
    let mem_err = mem_tight
        .eval_str(
            r#"
grammar G do
    token t { 'a' }
end
grammar-scan-spans G "t" (str-repeat 500 "a")
"#,
        )
        .expect_err("tight memory budget must fail fatally on grammar-scan-spans");
    assert!(
        mem_err.to_string().contains("Resource") || mem_err.to_string().contains("memory"),
        "expected Resource/memory error, got: {}",
        mem_err
    );
}

#[test]
fn wave12d_p3_wg6_json_stringify_strict_and_ii_interop() {
    let mut host = Host::sandbox(2_000_000)
        .with_value("nan-val", f64::NAN)
        .with_value("inf-val", f64::INFINITY)
        .with_value("ninf-val", f64::NEG_INFINITY);
    let flags: Vec<bool> = host
        .eval_str_as(
            r#"
use std.json.{ stringify-strict }
use std.ii.{ from-json-str-strict, to-json-projected, parse }

strict-ok =
    stringify-strict (Json-Obj { "a" (Json-Int 42), "b" (Json-Num 1.5), "z" (Json-Num -0.0) })
    == Ok "{\"a\":42,\"b\":1.5,\"z\":0}"

strict-nan-err = is-err (stringify-strict (Json-Num nan-val))
strict-inf-err = is-err (stringify-strict (Json-Num inf-val)) and is-err (stringify-strict (Json-Num ninf-val))
strict-nested-err = is-err (stringify-strict (Json-Obj { "items" (Json-Arr [Json-Int 1, Json-Num nan-val]) }))

;; `from-json-str-strict` preserves exact > 2^53 Int and rejects duplicate keys
from-json-strict-ok = match from-json-str-strict "{\"big\":9007199254740993,\"ok\":true}" do
    | Ok (II-Map m) ->
        map-get (II-Str "big") m == Some (II-Int 9007199254740993)
        and map-get (II-Str "ok") m == Some (II-Bool true)
    | _ -> false
end
from-json-strict-dup-err = is-err (from-json-str-strict "{\"a\":1,\"a\":2}")

;; `to-json-projected` covers every `II` variant deterministically
doc = unwrap (parse "{ :host \"localhost\", :db/port 5432, :ratio 0.5, :flt 1.5e0, :kw :db/ok, :tags #{\"b\", \"a\"}, :opt Some 7, :none None, :unit (), :ts #inst \"2026-01-01T00:00:00Z\", :id #uuid \"550e8400-e29b-41d4-a716-446655440000\", :pt #point [1, 2], :rec User { name = \"ada\" } }")
projected-ok = match to-json-projected doc do
    | Ok (Json-Obj m) ->
        map-get "host" m == Some (Json-Str "localhost")
        and map-get "db/port" m == Some (Json-Int 5432)
        and map-get "ratio" m == Some (Json-Num 0.5)
        and map-get "flt" m == Some (Json-Num 1.5)
        and map-get "kw" m == Some (Json-Str "db/ok")
        and map-get "tags" m == Some (Json-Arr [Json-Str "a", Json-Str "b"])
        and map-get "opt" m == Some (Json-Int 7)
        and map-get "none" m == Some Json-Null
        and map-get "unit" m == Some Json-Null
        and map-get "ts" m == Some (Json-Str "2026-01-01T00:00:00Z")
        and map-get "id" m == Some (Json-Str "550e8400-e29b-41d4-a716-446655440000")
        and map-get "pt" m == Some (Json-Obj { "$tag" (Json-Str "point"), "$value" (Json-Arr [Json-Int 1, Json-Int 2]) })
        and map-get "rec" m == Some (Json-Obj { "name" (Json-Str "ada") })
    | _ -> false
end

;; Key collision between `"host"` and `:host` fails closed
colliding = II-Map { (II-Str "host") (II-Int 1), (II-Keyword :host) (II-Int 2) }
projected-collision-err = match to-json-projected colliding do
    | Err msg -> str-contains "Duplicate projected JSON key" msg
    | Ok _ -> false
end

;; Non-string/non-keyword map key fails closed
bad-key = II-Map { (II-Int 1) (II-Str "x") }
projected-bad-key-err = is-err (to-json-projected bad-key)

;; Non-finite Float fails closed
projected-nonfinite-err = is-err (to-json-projected (II-Float nan-val))

[
    strict-ok, strict-nan-err, strict-inf-err, strict-nested-err,
    from-json-strict-ok, from-json-strict-dup-err,
    projected-ok, projected-collision-err, projected-bad-key-err, projected-nonfinite-err,
]
"#,
        )
        .expect("WG6 JSON/II script must succeed");

    assert_eq!(flags, vec![true; 10]);

    // Lazy loading of `std.json` when bare `json-stringify-strict` is referenced.
    let mut lazy = Host::sandbox(500_000);
    let lazy_res: bool = lazy
        .eval_str_as("json-stringify-strict (Json-Int 9) == Ok \"9\"")
        .expect("bare json-stringify-strict must lazily load std.json");
    assert!(lazy_res);

    // Budget enforcement on `json-stringify-strict` under tight step & memory limits.
    let mut mem_tight = Host::new().with_memory_budget(4 * 1024);
    let mem_err = mem_tight
        .eval_str(
            r#"
use std.json.{ stringify-strict }
stringify-strict (Json-Str (str-repeat 8000 "a"))
"#,
        )
        .expect_err("tight memory budget must fail fatally on json-stringify-strict");
    assert!(
        mem_err.to_string().contains("Resource") || mem_err.to_string().contains("memory"),
        "expected Resource/memory error, got: {}",
        mem_err
    );
}

#[test]
fn wave12d_p3_wg7_seven_string_builtins_unicode_and_budgets() {
    let mut host = Host::sandbox(2_000_000);
    let flags: Vec<bool> = host
        .eval_str_as(
            r#"
;; 1. str-byte-index-of (returns UTF-8 byte offset, not grapheme index)
byte-idx-ok =
    str-byte-index-of "b" "αβb" == Some 4
    and str-index-of "b" "αβb" == Some 2
    and str-byte-index-of "" "abc" == Some 0
    and str-byte-index-of "z" "abc" == None

;; 2. str-byte-index-of-from (handles boundaries, EOF, negative, mid-UTF-8)
byte-idx-from-ok =
    str-byte-index-of-from "\n" 0 "a\nb\nc" == Some 1
    and str-byte-index-of-from "\n" 2 "a\nb\nc" == Some 3
    and str-byte-index-of-from "\n" 4 "a\nb\nc" == None
    and str-byte-index-of-from "\n" 5 "a\nb\nc" == None
    and str-byte-index-of-from "" 5 "a\nb\nc" == Some 5
    and str-byte-index-of-from "a" -1 "abc" == None
    and str-byte-index-of-from "a" 99 "abc" == None
    and str-byte-index-of-from "β" 1 "αβ" == None  ; byte 1 is mid-α
    and str-byte-index-of-from "β" 2 "αβ" == Some 2

;; 3. str-last-index-of (grapheme-aligned last occurrence)
last-idx-ok =
    str-last-index-of "ab" "abxab" == Some 3
    and str-last-index-of "" "abc" == Some 3
    and str-last-index-of "" "" == Some 0
    and str-last-index-of "" "e\u{0301}x" == Some 2
    and str-last-index-of "e" "e\u{0301}" == None
    and str-last-index-of "e" "ee\u{0301}" == Some 0
    and str-last-index-of "e" "e\u{0301}e" == Some 1
    and str-last-index-of "\r" "\r\n" == None
    and str-last-index-of "\r" "\r\n\r" == Some 1
    and str-last-index-of "🇺🇸" "🇺🇸x🇺🇸" == Some 2
    and str-last-index-of "missing" "🇺🇸x🇺🇸" == None

;; 4. str-strip-prefix
strip-prefix-ok =
    str-strip-prefix "sha256-" "sha256-abc" == Some "abc"
    and str-strip-prefix "sha256-" "md5-abc" == None
    and str-strip-prefix "" "abc" == Some "abc"
    and str-strip-prefix "αβ" "αβγ" == Some "γ"
    and str-strip-prefix "abc" "abc" == Some ""

;; 5. str-strip-suffix
strip-suffix-ok =
    str-strip-suffix ".kk" "main.kk" == Some "main"
    and str-strip-suffix ".rs" "main.kk" == None
    and str-strip-suffix "" "abc" == Some "abc"
    and str-strip-suffix "βγ" "αβγ" == Some "α"
    and str-strip-suffix "abc" "abc" == Some ""

;; 6. str-split-once
split-once-ok =
    str-split-once "=" "k=v=extra" == Some ("k", "v=extra")
    and str-split-once "=" "no-eq" == None
    and str-split-once "" "abc" == Some ("", "abc")
    and str-split-once "" "" == Some ("", "")
    and str-split-once "é" "aébéc" == Some ("a", "béc")

;; 7. str-rsplit-once
rsplit-once-ok =
    str-rsplit-once "/" "a/b/c.kk" == Some ("a/b", "c.kk")
    and str-rsplit-once "/" "plain.kk" == None
    and str-rsplit-once "" "abc" == Some ("abc", "")
    and str-rsplit-once "" "" == Some ("", "")
    and str-rsplit-once "é" "aébéc" == Some ("aéb", "c")

[
    byte-idx-ok, byte-idx-from-ok, last-idx-ok,
    strip-prefix-ok, strip-suffix-ok, split-once-ok, rsplit-once-ok,
]
"#,
        )
        .expect("WG7 string builtins script must succeed");

    assert_eq!(flags, vec![true; 7]);

    // Budget enforcement on huge scans for byte-index-of, byte-index-of-from, and last-index-of.
    let huge_ascii = "a".repeat(200_000);
    let mut huge_uni = String::with_capacity(200_004);
    huge_uni.push('\u{00E9}');
    huge_uni.push_str(&huge_ascii);

    for (label, expr) in [
        ("str-byte-index-of", r#"str-byte-index-of "z" hay"#),
        ("str-byte-index-of-from", r#"str-byte-index-of-from "z" 0 hay"#),
        ("str-last-index-of ascii", r#"str-last-index-of "z" hay"#),
        ("str-split-once", r#"str-split-once "z" hay"#),
        ("str-rsplit-once", r#"str-rsplit-once "z" hay"#),
    ] {
        let mut h = Host::sandbox(200).with_value("hay", huge_ascii.clone());
        let err = h
            .eval_str(expr)
            .expect_err(&format!("{} must hit Budget on huge input under tight step budget", label));
        assert!(
            err.to_string().contains("Budget") || err.to_string().contains("step budget"),
            "{}: expected Budget error, got: {}",
            label,
            err
        );
    }

    let mut h_uni = Host::sandbox(200).with_value("hay", huge_uni);
    let err_uni = h_uni
        .eval_str(r#"str-last-index-of "z" hay"#)
        .expect_err("str-last-index-of non-ASCII must hit Budget under tight step budget");
    assert!(
        err_uni.to_string().contains("Budget") || err_uni.to_string().contains("step budget"),
        "expected Budget error, got: {}",
        err_uni
    );

    // Retention-compaction memory budget pre-charging before allocating sliced copies.
    let big_pad = "a".repeat(80 * 1024);
    let small_keep = "b".repeat(8 * 1024);
    let hay_tail = format!("{}X{}", big_pad, small_keep);
    let pre_strip = format!("{}X", big_pad);
    let hay_head = format!("{}X{}", small_keep, big_pad);
    let suf_strip = format!("X{}", big_pad);

    for (label, expr, hay, fix) in [
        (
            "str-strip-prefix",
            r#"str-strip-prefix fix hay"#,
            hay_tail.as_str(),
            pre_strip.as_str(),
        ),
        (
            "str-strip-suffix",
            r#"str-strip-suffix fix hay"#,
            hay_head.as_str(),
            suf_strip.as_str(),
        ),
        (
            "str-split-once",
            r#"str-split-once "X" hay"#,
            hay_tail.as_str(),
            "",
        ),
        (
            "str-rsplit-once",
            r#"str-rsplit-once "X" hay"#,
            hay_head.as_str(),
            "",
        ),
    ] {
        let mut h_mem = Host::new()
            .with_memory_budget(4 * 1024)
            .with_value("hay", hay.to_string())
            .with_value("fix", fix.to_string());
        let err = h_mem
            .eval_str(expr)
            .expect_err(&format!("{} retention compaction must hit memory budget", label));
        assert!(
            err.to_string().contains("Resource") || err.to_string().contains("memory"),
            "{}: expected Resource/memory error, got: {}",
            label,
            err
        );
    }
}

#[test]
fn kkb_v2_legacy_bytes_from_hex_strict_decodes_and_preserves_strict_semantics() {
    use kikkoscript::{
        common::{
            bytecode::decode_host_bytecode,
            sha256::Sha256,
            Builtin,
        },
        host::HostBytecode,
    };

    let src = r#"
ok = match bytes-from-hex "0aFF" do
    | Ok b -> bytes-to-hex b == "0aff"
    | Err _ -> false
end
ws-rejected = match bytes-from-hex "0a ff" do
    | Err _ -> true
    | Ok _ -> false
end
odd-rejected = match bytes-from-hex "abc" do
    | Err _ -> true
    | Ok _ -> false
end
prefix-rejected = match bytes-from-hex "0x0a" do
    | Err _ -> true
    | Ok _ -> false
end
[ok, ws-rejected, odd-rejected, prefix-rejected]
"#;
    let host = Host::sandbox(500_000);
    let compiled = host
        .compile_bytecode(Source::source(src))
        .expect("bytes-from-hex script must compile to .kkb v2");
    let canonical_bytes = compiled.to_bytes().expect("to_bytes must succeed");

    // Rewrite every TAG_BUILTIN "bytes-from-hex" wire constant to legacy
    // TAG_BUILTIN "bytes-from-hex-strict", update header payload_len, and
    // recompute the SHA-256 integrity trailer.
    let old_pat = {
        let mut v = vec![11u8]; // TAG_BUILTIN
        v.extend_from_slice(&(b"bytes-from-hex".len() as u32).to_be_bytes());
        v.extend_from_slice(b"bytes-from-hex");
        v
    };
    let new_pat = {
        let mut v = vec![11u8]; // TAG_BUILTIN
        v.extend_from_slice(&(b"bytes-from-hex-strict".len() as u32).to_be_bytes());
        v.extend_from_slice(b"bytes-from-hex-strict");
        v
    };

    let payload = &canonical_bytes[16..canonical_bytes.len() - 32];
    let mut legacy_payload = Vec::with_capacity(payload.len() + 64);
    let mut idx = 0usize;
    let mut replaced = 0usize;
    while idx < payload.len() {
        if payload[idx..].starts_with(&old_pat) {
            legacy_payload.extend_from_slice(&new_pat);
            idx += old_pat.len();
            replaced += 1;
        } else {
            legacy_payload.push(payload[idx]);
            idx += 1;
        }
    }
    assert!(
        replaced > 0,
        "expected at least one TAG_BUILTIN bytes-from-hex constant in compiled .kkb payload"
    );

    let mut legacy_kkb = Vec::with_capacity(16 + legacy_payload.len() + 32);
    legacy_kkb.extend_from_slice(&canonical_bytes[..12]);
    legacy_kkb.extend_from_slice(&(legacy_payload.len() as u32).to_be_bytes());
    legacy_kkb.extend_from_slice(&legacy_payload);
    legacy_kkb.extend_from_slice(&Sha256::digest_bytes(&legacy_kkb));

    let (decoded_lam, _) =
        decode_host_bytecode(&legacy_kkb).expect("legacy bytes-from-hex-strict .kkb must decode");
    fn contains_bytes_from_hex(lam: &kikkoscript::common::lambda::Lambda) -> bool {
        lam.constants.iter().any(|c| match c {
            Data::Builtin(Builtin::BytesFromHex) => true,
            Data::Lambda(inner) => contains_bytes_from_hex(inner),
            _ => false,
        })
    }
    assert!(
        contains_bytes_from_hex(&decoded_lam),
        "decoded legacy .kkb must resolve bytes-from-hex-strict to Builtin::BytesFromHex"
    );

    let legacy_bc =
        HostBytecode::from_bytes(&legacy_kkb).expect("HostBytecode::from_bytes must succeed");
    let mut runner = Host::sandbox(500_000);
    let out = runner
        .run_bytecode(legacy_bc.clone())
        .expect("decoded legacy .kkb must execute cleanly");
    assert_eq!(
        out,
        Data::list(vec![
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
        ])
    );

    // Round-trip re-encode and re-execute to confirm canonical strict semantics survive.
    let reencoded = legacy_bc.to_bytes().expect("re-encode must succeed");
    let round_tripped = HostBytecode::from_bytes(&reencoded).expect("re-decode must succeed");
    let out2 = runner
        .run_bytecode(round_tripped)
        .expect("round-tripped .kkb must preserve strict semantics");
    assert_eq!(out2, out);
}
