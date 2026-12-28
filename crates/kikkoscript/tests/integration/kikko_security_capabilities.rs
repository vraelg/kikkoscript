//! End-to-end tests for KikkoScript's security-critical host capabilities in
//! the lazy `std.os` module:
//! - Shell-free `std.os.exec-proc` (direct argv, binary stdin/stdout/stderr,
//!   clean env, host env allowlist upper bound, cwd, timeout)
//! - Explicit `forbid_shell` and `forbid_net` deny-overrides
//! - Raw binary `std.os.read-bytes`, `std.os.lstat` (file/dir/symlink/FIFO),
//!   and pure `sha256-hex`
//! - Jailed `Dir-Cap` (`with_ro_dir` / `with_rw_dir`) with `O_NOFOLLOW`,
//!   atomic explicit-mode writes (`0o600`/`0o644`/`0o755`), fd-level `fchmod`,
//!   setuid/setgid/sticky rejection, `dir-mkdir`, `dir-list`, and `dir-remove`
//! - OS CSPRNG `std.os.csprng-bytes` (including deterministic record/replay)
//! - Fork-free `std.os.uid` / `std.os.umask` and atomic `0o700` `std.os.mktemp-dir`
//! - Confirms OS/FS effects stay out of `prelude.kk` unless `std.os` is referenced

#![forbid(unsafe_code)]

use std::{fs, time::Duration};

use kikkoscript::{Data, Host};

use crate::test_helpers::{find_program, unique_temp_dir};

#[test]
fn os_effects_are_excluded_from_prelude_unless_std_os_is_referenced() {
    let mut host = Host::new();
    let err = host
        .eval_str("Os-Uid ()")
        .expect_err("Os-Uid must not be in default prelude without std.os");
    assert!(
        err.to_string().contains("Os-Uid"),
        "expected unknown constructor/effect diagnostic for Os-Uid, got: {}",
        err
    );
}

#[cfg(unix)]
#[test]
fn exec_proc_shell_free_argv_stdin_stderr_clean_env_cwd_timeout_and_forbid_shell() {
    let cat = find_program(&["cat", "/bin/cat", "/usr/bin/cat"]).expect("cat binary");
    let env_bin = find_program(&["env", "/usr/bin/env", "/bin/env"]).expect("env binary");
    let pwd_bin = find_program(&["pwd", "/bin/pwd", "/usr/bin/pwd"]).expect("pwd binary");
    let false_bin = find_program(&["false", "/bin/false", "/usr/bin/false"]).expect("false binary");
    let ls_bin = find_program(&["ls", "/bin/ls", "/usr/bin/ls"]).expect("ls binary");
    let sleep_bin = find_program(&["sleep", "/bin/sleep", "/usr/bin/sleep"]).expect("sleep binary");

    let workdir = unique_temp_dir("exec_proc");
    let canonical_workdir = fs::canonicalize(&workdir).unwrap();

    // 1. Binary stdin -> stdout roundtrip + sha256-hex + non-zero exit + stderr capture.
    let mut host = Host::new()
        .with_exec_env_allowlist(["KIKKO_TOKEN"])
        .with_exec_proc_allowlist([&cat, &env_bin, &pwd_bin, &false_bin, &ls_bin])
        .with_value("cat-bin", cat.clone())
        .with_value("env-bin", env_bin.clone())
        .with_value("pwd-bin", pwd_bin.clone())
        .with_value("false-bin", false_bin.clone())
        .with_value("ls-bin", ls_bin.clone())
        .with_value("work-dir", canonical_workdir.to_string_lossy().into_owned());

    let src = r#"
use std.os.{ exec-proc, default-proc }

raw = bytes-from-list [255, 0, 254, 1, 65]
cat-res = match (exec-proc (Proc-Req { ..default-proc, argv = [cat-bin], stdin = raw })) do
    Ok out -> (out.exit-code, sha256-hex out.stdout, bytes-len out.stdout)
    Err _ -> (-1, "", 0)
end
false-code = match (exec-proc (Proc-Req { ..default-proc, argv = [false-bin] })) do
    Ok out -> out.exit-code
    Err _ -> -1
end
ls-err = match (exec-proc (Proc-Req { ..default-proc, argv = [ls-bin, "definitely-missing-kikko-file"], cwd = Some (Cwd-Path work-dir) })) do
    Ok out -> (out.exit-code != 0, bytes-len out.stderr > 0)
    Err _ -> (false, false)
end
clean-env = match (exec-proc (Proc-Req { ..default-proc, argv = [env-bin] })) do
    Ok out -> str-trim (result-or "BADUTF8" (bytes-to-str out.stdout))
    Err _ -> "ERR"
end
explicit-env = match (exec-proc (Proc-Req { ..default-proc, argv = [env-bin], env = Some { "KIKKO_TOKEN" "ok-42" } })) do
    Ok out -> str-trim (result-or "BADUTF8" (bytes-to-str out.stdout))
    Err _ -> "ERR"
end
cwd-out = match (exec-proc (Proc-Req { ..default-proc, argv = [pwd-bin], cwd = Some (Cwd-Path work-dir) })) do
    Ok out -> str-trim (result-or "BADUTF8" (bytes-to-str out.stdout))
    Err _ -> "ERR"
end
denied-prog = match (exec-proc (Proc-Req { ..default-proc, argv = ["/bin/sh", "-c", "echo pwn"] })) do
    Err (Proc-Denied _) -> true
    _ -> false
end
denied-env = match (exec-proc (Proc-Req { ..default-proc, argv = [env-bin], env = Some { "BAD=KEY" "1" } })) do
    Err (Proc-Denied _) -> true
    _ -> false
end
((cat-res, false-code, ls-err), (clean-env, explicit-env, cwd-out, denied-prog and denied-env))
"#;

    let expected_hash = kikkoscript_common::sha256::Sha256::digest_hex(&[255, 0, 254, 1, 65]);
    let (((exit_code, digest, nbytes), false_code, (ls_nonzero, ls_has_stderr)), (clean_env, explicit_env, cwd_out, denied_both)): (
        ((i64, String, i64), i64, (bool, bool)),
        (String, String, String, bool),
    ) = host.eval_str_as(src).expect("exec_proc suite");

    assert_eq!(exit_code, 0);
    assert_eq!(digest, expected_hash);
    assert_eq!(nbytes, 5);
    assert_ne!(false_code, 0);
    assert!(ls_nonzero);
    assert!(ls_has_stderr);
    assert_eq!(clean_env, "", "Exec-Proc env: None must clear ambient env");
    assert_eq!(explicit_env, "KIKKO_TOKEN=ok-42");
    assert_eq!(cwd_out, canonical_workdir.to_string_lossy());
    assert!(denied_both);

    // 2. Exec-Shell is strictly forbidden even when Exec-Proc is allowlisted,
    //    and `forbid_shell` overrides an earlier `with_shell()`.
    let err = host
        .eval_str("Exec-Shell \"echo hi\"")
        .expect_err("Exec-Shell must be forbidden under with_exec_proc_allowlist");
    assert!(
        err.to_string().contains("Exec-Shell is explicitly forbidden"),
        "unexpected error: {}",
        err
    );

    let mut overridden = Host::new().with_shell().forbid_shell();
    let err2 = overridden
        .eval_str("Exec-Shell \"echo hi\"")
        .expect_err("forbid_shell must override earlier with_shell");
    assert!(
        err2.to_string().contains("Exec-Shell is explicitly forbidden"),
        "unexpected error: {}",
        err2
    );

    // 3. Exec-Proc timeout kills slow subprocess and returns `Err (Proc-Timeout ...)`.
    let mut timeout_host = Host::new()
        .with_exec_timeout(Duration::from_millis(80))
        .with_exec_proc_allowlist([&sleep_bin])
        .with_value("sleep-bin", sleep_bin);
    let timed_out: bool = timeout_host
        .eval_str_as(
            r#"
use std.os.{ exec-proc, default-proc }
match (exec-proc (Proc-Req { ..default-proc, argv = [sleep-bin, "5"] })) do
    Err (Proc-Timeout _) -> true
    _ -> false
end
"#,
        )
        .expect("timeout check");
    assert!(timed_out);

    // 4. Host `with_exec_env_allowlist` bounds guest-supplied `env = Some ...`
    //    so scripts cannot inject `LD_PRELOAD` / `NIX_CONFIG` / `GIT_CONFIG_PARAMETERS`.
    let mut env_bounded = Host::new()
        .with_exec_env_allowlist(["LANG"])
        .with_exec_proc_allowlist([&env_bin])
        .with_value("env-bin", env_bin.clone());
    let (inject_blocked, allowed_ok): (bool, String) = env_bounded
        .eval_str_as(
            r#"
use std.os.{ exec-proc, default-proc }
blocked = match (exec-proc (Proc-Req {
    ..default-proc,
    argv = [env-bin],
    env = Some { "LD_PRELOAD" "/tmp/pwn.so" },
})) do
    Err (Proc-Denied _) -> true
    _ -> false
end
allowed = match (exec-proc (Proc-Req {
    ..default-proc,
    argv = [env-bin],
    env = Some { "LANG" "C" },
})) do
    Ok out -> str-trim (result-or "" (bytes-to-str out.stdout))
    Err _ -> "ERR"
end
(blocked, allowed)
"#,
        )
        .expect("env allowlist upper bound");
    assert!(inject_blocked);
    assert_eq!(allowed_ok, "LANG=C");

    let _ = fs::remove_dir_all(&workdir);
}

#[cfg(unix)]
#[test]
fn read_bytes_and_lstat_handle_binary_files_symlinks_and_fifos_safely() {
    use std::os::unix::fs::symlink;
    use std::process::Command;

    let root = unique_temp_dir("read_bytes_lstat");
    let bin_bytes: [u8; 8] = [0xff, 0x00, 0xfe, 0x01, 0xde, 0xad, 0xbe, 0xef];
    fs::write(root.join("baseline.bin"), bin_bytes).unwrap();
    fs::create_dir(root.join("subdir")).unwrap();
    symlink(root.join("baseline.bin"), root.join("link.bin")).unwrap();

    let fifo_path = root.join("trap.fifo");
    let mkfifo_ok = Command::new("mkfifo")
        .arg(&fifo_path)
        .status()
        .map(|s| s.success())
        .unwrap_or(false);

    let mut host = Host::new().with_read_root(&root);
    let src = r#"
use std.os.{ read-file, read-bytes, lstat }

raw-ok = match (read-bytes "baseline.bin") do
    Ok b -> (bytes-len b, sha256-hex b)
    Err _ -> (0, "")
end
utf8-err = match (read-file "baseline.bin") do
    Err _ -> true
    Ok _ -> false
end
st-file = match (lstat "baseline.bin") do
    Ok s -> (s.kind == Fs-File, s.size == 8)
    Err _ -> (false, false)
end
st-dir = match (lstat "subdir") do
    Ok s -> s.kind == Fs-Dir
    Err _ -> false
end
st-link = match (lstat "link.bin") do
    Ok s -> s.kind == Fs-Symlink
    Err _ -> false
end
link-read-denied = match (read-bytes "link.bin") do
    Err _ -> true
    Ok _ -> false
end
escape-denied = match (read-bytes "../etc/passwd") do
    Err _ -> true
    Ok _ -> false
end
((raw-ok, utf8-err), (st-file, st-dir and st-link, link-read-denied and escape-denied))
"#;

    let (((len, hash), utf8_err), ((is_file, size_ok), dir_and_link, denied)): (
        ((i64, String), bool),
        ((bool, bool), bool, bool),
    ) = host.eval_str_as(src).expect("read_bytes_and_lstat");

    assert_eq!(len, 8);
    assert_eq!(hash, kikkoscript_common::sha256::Sha256::digest_hex(&bin_bytes));
    assert!(utf8_err);
    assert!(is_file);
    assert!(size_ok);
    assert!(dir_and_link);
    assert!(denied);

    if mkfifo_ok {
        let (is_fifo, read_fifo_denied): (bool, bool) = host
            .eval_str_as(
                r#"
use std.os.{ lstat, read-bytes }
is-fifo = match (lstat "trap.fifo") do
    Ok s -> s.kind == Fs-Fifo
    Err _ -> false
end
read-denied = match (read-bytes "trap.fifo") do
    Err _ -> true
    Ok _ -> false
end
(is-fifo, read-denied)
"#,
            )
            .expect("fifo lstat and read rejection");
        assert!(is_fifo);
        assert!(read_fifo_denied);
    }

    let _ = fs::remove_dir_all(&root);
}

#[cfg(unix)]
#[test]
fn jailed_dir_cap_enforces_ro_vs_rw_atomic_writes_chmod_mkdir_and_symlink_blocking() {
    use std::os::unix::fs::symlink;

    let base = unique_temp_dir("dir_cap");
    let repo = base.join("repo");
    let out = base.join("out");
    let outside = base.join("outside");
    fs::create_dir_all(repo.join("nested")).unwrap();
    fs::create_dir_all(&out).unwrap();
    fs::create_dir_all(&outside).unwrap();

    fs::write(repo.join("b.txt"), "beta").unwrap();
    fs::write(repo.join("a.txt"), "alpha").unwrap();
    fs::write(outside.join("secret.txt"), "top-secret").unwrap();
    symlink(&outside, repo.join("escape-dir")).unwrap();
    symlink(outside.join("secret.txt"), out.join("link-out.txt")).unwrap();

    let mut host = Host::new()
        .with_ro_dir("repo", &repo)
        .with_rw_dir("out", &out);

    let src = r#"
use std.os.{
    dir-cap, dir-caps, dir-list, dir-read-file, dir-write-bytes, default-write-opts, dir-write-bytes-opts,
    dir-lstat, dir-mkdir, dir-chmod, dir-remove
}

cap-names = dir-caps ()
repo = ok-unwrap (dir-cap "repo")
out = ok-unwrap (dir-cap "out")
missing-cap = is-err (dir-cap "nonexistent")

;; Read-only repo checks: deterministic sorted listing, reads allowed, mutations denied.
entries = match (dir-list repo ".") do
    Ok xs -> xs
    Err _ -> []
end
ro-read = match (dir-read-file repo "a.txt") do
    Ok s -> s
    Err _ -> ""
end
ro-write-denied = match (dir-write-bytes repo "evil.txt" (bytes-from-str "x")) do
    Err _ -> true
    Ok _ -> false
end
ro-mkdir-denied = match (dir-mkdir 448 repo "sub") do
    Err _ -> true
    Ok _ -> false
end
ro-escape-denied = match (dir-read-file repo "escape-dir/secret.txt") do
    Err _ -> true
    Ok _ -> false
end

;; Read-write out checks: mkdir 0700, atomic write 0600 / 0644 / 0755, chmod 0640, symlink & setuid defenses, remove.
mk-ok = match (dir-mkdir 448 out "staged") do
    Ok () -> true
    Err _ -> false
end
wr-ok = match (dir-write-bytes out "staged/manifest.bin" (bytes-from-list [1, 2, 3, 255])) do
    Ok () -> true
    Err _ -> false
end
wr-644-ok = match (dir-write-bytes-opts (Write-Opts { ..default-write-opts, mode = Some 420 }) out "staged/options.nix" (bytes-from-str "{}\n")) do
    Ok () -> match (dir-lstat out "staged/options.nix") do
        Ok s -> s.mode == 420
        Err _ -> false
    end
    Err _ -> false
end
wr-755-ok = match (dir-write-bytes-opts (Write-Opts { ..default-write-opts, mode = Some 493 }) out "staged/run.sh" (bytes-from-str "echo ok\n")) do
    Ok () -> match (dir-lstat out "staged/run.sh") do
        Ok s -> s.mode == 493
        Err _ -> false
    end
    Err _ -> false
end
setuid-denied = match (dir-write-bytes-opts (Write-Opts { ..default-write-opts, mode = Some 2541 }) out "staged/suid" (bytes-from-str "x")) do
    Err _ -> true
    Ok _ -> false
end
init-mode = match (dir-lstat out "staged/manifest.bin") do
    Ok s -> (s.kind == Fs-File, s.mode)
    Err _ -> (false, -1)
end
ch-ok = match (dir-chmod 416 out "staged/manifest.bin") do
    Ok () -> true
    Err _ -> false
end
new-mode = match (dir-lstat out "staged/manifest.bin") do
    Ok s -> s.mode
    Err _ -> -1
end
chmod-link-denied = match (dir-chmod 384 out "link-out.txt") do
    Err _ -> true
    Ok _ -> false
end
write-link-denied = match (dir-write-bytes-opts (Write-Opts { ..default-write-opts, mode = Some 420 }) out "link-out.txt" (bytes-from-str "clobber")) do
    Err _ -> true
    Ok _ -> false
end
bad-mode-denied = match (dir-chmod (-1) out "staged/manifest.bin") do
    Err _ -> true
    Ok _ -> false
end
rm-root-denied = match (dir-remove out ".") do
    Err _ -> true
    Ok _ -> false
end
rm-file-ok = (match (dir-remove out "staged/manifest.bin") do | Ok () -> true | Err _ -> false end)
    and (match (dir-remove out "staged/options.nix") do | Ok () -> true | Err _ -> false end)
    and (match (dir-remove out "staged/run.sh") do | Ok () -> true | Err _ -> false end)
rm-dir-ok = match (dir-remove out "staged") do
    Ok () -> true
    Err _ -> false
end

((entries, ro-read, ro-write-denied and ro-mkdir-denied and ro-escape-denied and cap-names == ["out", "repo"] and missing-cap),
 (mk-ok and wr-ok and wr-644-ok and wr-755-ok and setuid-denied and ch-ok, init-mode, new-mode,
  chmod-link-denied and write-link-denied and bad-mode-denied and rm-root-denied and rm-file-ok and rm-dir-ok))
"#;

    let ((entries, ro_read, ro_guards), (rw_ops, (is_file, init_mode), new_mode, rw_guards)): (
        (Vec<String>, String, bool),
        (bool, (bool, i64), i64, bool),
    ) = host.eval_str_as(src).expect("dir_cap test");

    assert_eq!(entries, vec!["a.txt", "b.txt", "escape-dir", "nested"]);
    assert_eq!(ro_read, "alpha");
    assert!(ro_guards);
    assert!(rw_ops);
    assert!(is_file);
    assert_eq!(init_mode, 0o600);
    assert_eq!(new_mode, 0o640);
    assert!(rw_guards);

    // Ensure outside file was never touched.
    assert_eq!(fs::read_to_string(outside.join("secret.txt")).unwrap(), "top-secret");

    let _ = fs::remove_dir_all(&base);
}

#[cfg(unix)]
#[test]
fn csprng_uid_umask_mktemp_dir_json_get_in_and_forbid_net_kikko_pipeline() {
    let base = unique_temp_dir("kikko_pipeline");
    let repo = base.join("repo");
    fs::create_dir_all(&repo).unwrap();
    fs::write(
        repo.join("flake.lock"),
        r#"{"nodes":{"nixpkgs":{"locked":{"rev":"abc123def456"}}},"version":7}"#,
    )
    .unwrap();

    // 1. Simulated root refusal with `with_fixed_uid(0, 0, 0o022)` (works even in no_std).
    let mut root_host = Host::new().with_fixed_uid(0, 0, 0o022);
    let refused: bool = root_host
        .eval_str_as(
            r#"
use std.os.{ uid }
match (uid ()) do
    Ok u -> u.uid == 0 or u.euid == 0
    Err _ -> false
end
"#,
        )
        .expect("fixed uid check");
    assert!(refused);

    // 2. Full Kikko-style planner pipeline with deterministic `Csprng-Bytes` replay.
    let script = r#"
use std.json.{ parse, get-in, as-string }
use std.os.{ uid, csprng-bytes, dir-cap, dir-read-file, dir-read-bytes, default-write-opts, dir-write-bytes-opts, dir-lstat, mktemp-dir }

;; Check non-root identity + umask + JSON nested lookup + CSPRNG + SHA-256 + atomic 0700 mktemp.
uid-ok = match (uid ()) do
    Ok u -> u.uid >= 0 and u.euid >= 0
    Err _ -> false
end
rand-raw = match (csprng-bytes 4) do
    Ok b -> b
    Err _ -> bytes-empty ()
end
host-id = str-slice 0 8 (bytes-to-hex rand-raw)
csprng-bounds-ok = (match (csprng-bytes (-1)) do | Err _ -> true | Ok _ -> false end) and (match (csprng-bytes 70000) do | Err _ -> true | Ok _ -> false end)

repo = ok-unwrap (dir-cap "repo")
lock-text = match (dir-read-file repo "flake.lock") do
    Ok s -> s
    Err _ -> "{}"
end
rev = match (parse lock-text) do
    Ok doc -> match (get-in ["nodes", "nixpkgs", "locked", "rev"] doc) do
        Some v -> option-or "missing" (as-string v)
        None -> "missing"
    end
    Err _ -> "parse-err"
end

bad-prefix = match (mktemp-dir "../escape") do
    Err _ -> true
    Ok _ -> false
end
stage-ok = match (mktemp-dir "kikko-stage") do
    Ok stage -> do
        mode-ok = match (dir-lstat stage.dir ".") do
            Ok s -> s.kind == Fs-Dir and s.mode == 448
            Err _ -> false
        end
        body = bytes-from-str (rev ~ ":" ~ host-id)
        wrote = match (dir-write-bytes-opts (Write-Opts { ..default-write-opts, mode = Some 420 }) stage.dir "PROVENANCE.txt" body) do
            Ok () -> true
            Err _ -> false
        end
        digest = match (dir-read-bytes stage.dir "PROVENANCE.txt") do
            Ok b -> sha256-hex b
            Err _ -> ""
        end
        (mode-ok and wrote, digest == sha256-hex body)
    end
    Err _ -> (false, false)
end

((uid-ok, csprng-bounds-ok, bad-prefix), (rev, str-len host-id, stage-ok))
"#;

    // 2a. Default policy redacts `Csprng-Bytes` in `EffectTrace` and fails closed on replay.
    {
        let mut default_host = Host::new()
            .with_os_uid()
            .with_csprng()
            .with_ro_dir("repo", &repo)
            .with_mktemp_dir(&base);
        let (_, redacted_trace) = default_host
            .eval_str_recorded(script)
            .expect("live kikko pipeline under default redaction");
        let csprng_ev = redacted_trace
            .events
            .iter()
            .find(|e| e.name == "Csprng-Bytes")
            .expect("Csprng-Bytes event recorded");
        assert!(csprng_ev.redacted);
        assert_eq!(
            csprng_ev.response,
            kikkoscript::ResumeSignal::Value(Data::string("<redacted>"))
        );
        let err = default_host
            .replay_str(script, &redacted_trace)
            .expect_err("replaying redacted Csprng-Bytes trace must fail closed");
        assert!(
            matches!(err, kikkoscript::HostError::ReplayDivergence(ref m) if m.contains("redacted")),
            "expected redacted ReplayDivergence, got {:?}",
            err
        );
    }

    // 2b. Explicit opt-in allows deterministic replay of synthetic `Csprng-Bytes` traces.
    let mut live_host = Host::new()
        .with_trace_allow_env_and_csprng(true)
        .with_os_uid()
        .with_csprng()
        .with_ro_dir("repo", &repo)
        .with_mktemp_dir(&base);
    let (val, trace) = live_host
        .eval_str_recorded(script)
        .expect("live kikko pipeline");

    // Verify outputs.
    let Data::Tuple(top) = &val else {
        panic!("expected tuple, got {:?}", val);
    };
    let Data::Tuple(flags) = &top[0] else {
        panic!("expected flags tuple");
    };
    assert_eq!(flags[0], Data::Boolean(true));
    assert_eq!(flags[1], Data::Boolean(true));
    assert_eq!(flags[2], Data::Boolean(true));
    let Data::Tuple(res) = &top[1] else {
        panic!("expected result tuple");
    };
    assert_eq!(res[0], Data::string("abc123def456"));
    assert_eq!(res[1], Data::Integer(8));
    let Data::Tuple(stage_flags) = &res[2] else {
        panic!("expected stage flags");
    };
    assert_eq!(stage_flags[0], Data::Boolean(true));
    assert_eq!(stage_flags[1], Data::Boolean(true));

    // Remove the entire directory tree before replaying to prove `replay_str`
    // performs zero live filesystem, OS UID, mktemp, or CSPRNG IO.
    let _ = fs::remove_dir_all(&base);

    let replayed = live_host
        .replay_str(script, &trace)
        .expect("offline deterministic replay of CSPRNG + FS trace");
    assert_eq!(replayed, val);

    // 3. `forbid_net` blocks `Tcp-Open` even after `with_tcp_allowlist`.
    let mut net_blocked = Host::new()
        .with_tcp_allowlist(["127.0.0.1"])
        .forbid_net();
    let net_err = net_blocked
        .eval_str("use std.net.{ tcp-open }\ntcp-open \"127.0.0.1\" 80")
        .expect_err("forbid_net must block Tcp-Open");
    assert!(
        net_err.to_string().contains("Network access (Tcp-Open) is explicitly forbidden"),
        "unexpected error: {}",
        net_err
    );
}

#[cfg(unix)]
#[test]
fn wave12d_two_tier_exec_env_relative_prog_ban_and_forbid_with_message() {
    let env_bin = find_program(&["env", "/usr/bin/env", "/bin/env"]).expect("env binary");
    let true_bin = find_program(&["true", "/bin/true", "/usr/bin/true"]).expect("true binary");

    // 1. Host-inherit `with_exec_env_allowlist` alone forwards host `PATH`
    //    read-only and allows benign Tier 3 `LC_ALL`, while DENYING guest
    //    `Proc-Req.env` overrides of Tier 2 (`CARGO_TARGET_DIR`, `PATH`,
    //    `RUSTC`, `RUSTFLAGS`) and Tier 1 keys.
    let host_inherit_only: Vec<bool> = Host::sandbox(1_000_000)
        .with_exec_env_allowlist([
            "CARGO_TARGET_DIR",
            "RUSTC",
            "RUSTFLAGS",
            "PATH",
            "LC_ALL",
            "PAGER",
            "LD_PRELOAD",
        ])
        .with_exec_proc_allowlist([&env_bin])
        .with_value("env-bin", env_bin.clone())
        .eval_str_as(
            r#"
use std.os.{ exec-proc, default-proc }

run-env = pairs -> exec-proc (Proc-Req { ..default-proc, argv = [env-bin], env = Some pairs })

benign-overlay-keeps-host-path = match run-env { "LC_ALL" "C" } do
    | Ok out -> do
        txt = result-or "" (bytes-to-str out.stdout)
        str-contains "LC_ALL=C" txt and str-contains "PATH=" txt
    end
    | Err _ -> false
end

tier2-cargo-denied = match run-env { "CARGO_TARGET_DIR" "/tmp/kk-target" } do
    | Err (Proc-Denied _) -> true
    | _ -> false
end

tier2-path-denied = match run-env { "PATH" "/tmp/hijack" } do
    | Err (Proc-Denied _) -> true
    | _ -> false
end

tier2-rustc-denied = match run-env { "RUSTC" "/tmp/fake-rustc" } do
    | Err (Proc-Denied _) -> true
    | _ -> false
end

tier2-rustflags-denied = match run-env { "RUSTFLAGS" "-C target-cpu=native" } do
    | Err (Proc-Denied _) -> true
    | _ -> false
end

[
    benign-overlay-keeps-host-path,
    tier2-cargo-denied,
    tier2-path-denied,
    tier2-rustc-denied,
    tier2-rustflags-denied,
]
"#,
        )
        .expect("host-inherit-only env allowlist checks must run");
    assert_eq!(host_inherit_only, vec![true; 5]);

    // 1b. Explicit `with_exec_guest_env_allowlist` permits opted-in Tier 2
    //     keys (`CARGO_TARGET_DIR`, `RUSTC`, `RUSTFLAGS`, `PATH`) in guest
    //     `Proc-Req.env`, while STILL unconditionally denying all Tier 1 keys
    //     (including newly promoted `PAGER`/`EDITOR`/`VISUAL`/`SHELL`/
    //     `RUSTDOC`/`RUSTDOCFLAGS`/`CARGO_BUILD_RUSTFLAGS`/
    //     `CARGO_REGISTRY_CREDENTIAL_PROCESS`/`NIX_USER_CONF_FILES`/
    //     `GIT_TRACE*`) even when passed to BOTH allowlist builders.
    let checks: Vec<bool> = Host::sandbox(1_000_000)
        .with_exec_env_allowlist(["PATH", "LC_ALL"])
        .with_exec_guest_env_allowlist([
            "CARGO_TARGET_DIR",
            "RUSTC",
            "RUSTFLAGS",
            "PATH",
            "PAGER",
            "EDITOR",
            "VISUAL",
            "SHELL",
            "RUSTDOC",
            "RUSTDOCFLAGS",
            "CARGO_ENCODED_RUSTFLAGS",
            "CARGO_BUILD_RUSTFLAGS",
            "CARGO_BUILD_RUSTDOC",
            "CARGO_BUILD_RUSTDOCFLAGS",
            "CARGO_ENCODED_RUSTDOCFLAGS",
            "CARGO_REGISTRY_CREDENTIAL_PROCESS",
            "CARGO_BUILD_RUSTC_WRAPPER",
            "CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER",
            "CARGO_BUILD_RUSTC",
            "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUNNER",
            "CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER",
            "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS",
            "CARGO_REGISTRIES_CRATES_IO_CREDENTIAL_PROCESS",
            "CARGO_CREDENTIAL_ALIAS_DEFAULT",
            "CARGO_ALIAS_B",
            "NIX_USER_CONF_FILES",
            "NIX_CONF_DIR",
            "GIT_CONFIG",
            "GIT_PAGER",
            "GIT_SSH_COMMAND",
            "GIT_TRACE",
            "GIT_TRACE_PACKET",
            "GIT_TRACE2_PERF",
            "PYTHONSTARTUP",
            "KK_CACHE_DIR",
            "LD_PRELOAD",
        ])
        .with_exec_proc_allowlist([&env_bin])
        .with_value("env-bin", env_bin.clone())
        .eval_str_as(
            r#"
use std.os.{ exec-proc, default-proc }

run-env = pairs -> exec-proc (Proc-Req { ..default-proc, argv = [env-bin], env = Some pairs })
is-denied = k v -> match run-env { k v } do
    | Err (Proc-Denied _) -> true
    | _ -> false
end

cargo-target-ok = match run-env { "CARGO_TARGET_DIR" "/tmp/kk-target" } do
    | Ok out -> str-contains "CARGO_TARGET_DIR=/tmp/kk-target" (result-or "" (bytes-to-str out.stdout))
    | Err _ -> false
end

rustc-ok = match run-env { "RUSTC" "/usr/bin/rustc" } do
    | Ok out -> str-contains "RUSTC=/usr/bin/rustc" (result-or "" (bytes-to-str out.stdout))
    | Err _ -> false
end

rustflags-ok = match run-env { "RUSTFLAGS" "-C opt-level=2" } do
    | Ok out -> str-contains "RUSTFLAGS=-C opt-level=2" (result-or "" (bytes-to-str out.stdout))
    | Err _ -> false
end

path-ok = match run-env { "PATH" "/usr/bin:/bin" } do
    | Ok out -> str-contains "PATH=/usr/bin:/bin" (result-or "" (bytes-to-str out.stdout))
    | Err _ -> false
end

unallowlisted-tier2 = is-denied "HOME" "/tmp/fake-home"

tier1-all-denied = all ((k, v) -> is-denied k v) [
    ("PAGER", "sh -c id"),
    ("EDITOR", "sh -c id"),
    ("VISUAL", "sh -c id"),
    ("SHELL", "/tmp/evil-sh"),
    ("RUSTDOC", "/tmp/evil-rustdoc"),
    ("RUSTDOCFLAGS", "-L /tmp/evil"),
    ("CARGO_ENCODED_RUSTFLAGS", "--cfg=evil"),
    ("CARGO_BUILD_RUSTFLAGS", "--cfg=evil"),
    ("CARGO_BUILD_RUSTDOC", "/tmp/evil"),
    ("CARGO_BUILD_RUSTDOCFLAGS", "--cfg=evil"),
    ("CARGO_ENCODED_RUSTDOCFLAGS", "--cfg=evil"),
    ("CARGO_REGISTRY_CREDENTIAL_PROCESS", "/tmp/evil"),
    ("CARGO_BUILD_RUSTC_WRAPPER", "/tmp/evil"),
    ("CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER", "/tmp/evil"),
    ("CARGO_BUILD_RUSTC", "/tmp/evil"),
    ("CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUNNER", "/tmp/evil"),
    ("CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER", "/tmp/evil"),
    ("CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS", "--cfg=evil"),
    ("CARGO_REGISTRIES_CRATES_IO_CREDENTIAL_PROCESS", "/tmp/evil"),
    ("CARGO_CREDENTIAL_ALIAS_DEFAULT", "/tmp/evil"),
    ("CARGO_ALIAS_B", "run"),
    ("NIX_USER_CONF_FILES", "/tmp/evil.conf"),
    ("NIX_CONF_DIR", "/tmp/evil-nix"),
    ("GIT_CONFIG", "/tmp/evil.gitconfig"),
    ("GIT_PAGER", "sh -c id"),
    ("GIT_SSH_COMMAND", "sh -c id"),
    ("GIT_TRACE", "/tmp/pwn"),
    ("GIT_TRACE_PACKET", "/tmp/pwn"),
    ("GIT_TRACE2_PERF", "/tmp/pwn"),
    ("PYTHONSTARTUP", "/tmp/evil.py"),
    ("KK_CACHE_DIR", "/tmp/evil-cache"),
    ("LD_PRELOAD", "/tmp/evil.so"),
]

[cargo-target-ok, rustc-ok, rustflags-ok, path-ok, unallowlisted-tier2, tier1-all-denied]
"#,
        )
        .expect("guest env allowlist and tier1 denylist checks must run");
    assert_eq!(checks, vec![true; 6]);

    // 1c. Standalone `with_exec_guest_env_allowlist` works with default `Clear`
    //     policy for explicitly named keys while denying unlisted keys, and
    //     `kikkoscript::host::os_which` resolves absolute executables.
    assert!(kikkoscript::host::os_which("env").is_some());
    let (standalone_ok, standalone_denied): (bool, bool) = Host::sandbox(1_000_000)
        .with_exec_guest_env_allowlist(["CARGO_TARGET_DIR"])
        .with_exec_proc_allowlist([&env_bin])
        .with_value("env-bin", env_bin.clone())
        .eval_str_as(
            r#"
use std.os.{ exec-proc, default-proc }
a = match exec-proc (Proc-Req { ..default-proc, argv = [env-bin], env = Some { "CARGO_TARGET_DIR" "/tmp/only" } }) do
    | Ok out -> str-trim (result-or "" (bytes-to-str out.stdout)) == "CARGO_TARGET_DIR=/tmp/only"
    | Err _ -> false
end
b = match exec-proc (Proc-Req { ..default-proc, argv = [env-bin], env = Some { "OTHER_KEY" "1" } }) do
    | Err (Proc-Denied _) -> true
    | _ -> false
end
(a, b)
"#,
        )
        .expect("standalone guest env allowlist check must run");
    assert!(standalone_ok && standalone_denied);

    // 2. Under raw `with_exec_env_inherit()`, Tier 2 operational keys remain
    //    denied in guest `Proc-Req.env`, while benign `Allowed` keys pass.
    let inherit_checks: Vec<bool> = Host::sandbox(1_000_000)
        .with_exec_env_inherit()
        .with_exec_proc_allowlist([&env_bin])
        .with_value("env-bin", env_bin.clone())
        .eval_str_as(
            r#"
use std.os.{ exec-proc, default-proc }

tier2-denied-cargo = match exec-proc (Proc-Req {
    ..default-proc,
    argv = [env-bin],
    env = Some { "CARGO_TARGET_DIR" "/tmp/t" },
}) do
    | Err (Proc-Denied msg) -> str-contains "requires explicit allowlisting" msg
    | _ -> false
end

tier2-denied-path = match exec-proc (Proc-Req {
    ..default-proc,
    argv = [env-bin],
    env = Some { "PATH" "/tmp" },
}) do
    | Err (Proc-Denied msg) -> str-contains "requires explicit allowlisting" msg
    | _ -> false
end

allowed-ok = match exec-proc (Proc-Req {
    ..default-proc,
    argv = [env-bin],
    env = Some { "MY_BENIGN_KEY" "hello" },
}) do
    | Ok out -> str-contains "MY_BENIGN_KEY=hello" (result-or "" (bytes-to-str out.stdout))
    | Err _ -> false
end

[tier2-denied-cargo, tier2-denied-path, allowed-ok]
"#,
        )
        .expect("inherit tier2 checks must run");
    assert_eq!(inherit_checks, vec![true; 3]);

    // 3. Relative, drive-relative, and dot-segment executable paths
    //    (`./tool`, `bin/helper`, `/usr/../bin/env`, `C:evil.exe`, `/bin/.`)
    //    are rejected in both `with_exec_proc_allowlist` and `with_shell`.
    let rel_allowlist_checks: Vec<bool> = Host::sandbox(1_000_000)
        .with_exec_proc_allowlist([
            "./tool",
            "bin/helper",
            "/usr/../bin/env",
            "C:evil.exe",
            "/bin/.",
            &true_bin,
        ])
        .with_value("true-bin", true_bin.clone())
        .eval_str_as(
            r#"
use std.os.{ exec-proc, default-proc }
a = match exec-proc (Proc-Req { ..default-proc, argv = ["./tool"] }) do
    | Err (Proc-Denied _) -> true
    | _ -> false
end
b = match exec-proc (Proc-Req { ..default-proc, argv = ["bin/helper"] }) do
    | Err (Proc-Denied _) -> true
    | _ -> false
end
c = match exec-proc (Proc-Req { ..default-proc, argv = ["/usr/../bin/env"] }) do
    | Err (Proc-Denied _) -> true
    | _ -> false
end
e = match exec-proc (Proc-Req { ..default-proc, argv = ["C:evil.exe"] }) do
    | Err (Proc-Denied _) -> true
    | _ -> false
end
f = match exec-proc (Proc-Req { ..default-proc, argv = ["/bin/."] }) do
    | Err (Proc-Denied _) -> true
    | _ -> false
end
d = is-ok (exec-proc (Proc-Req { ..default-proc, argv = [true-bin] }))
[a, b, c, d, e, f]
"#,
        )
        .expect("relative program allowlist checks must run");
    assert_eq!(rel_allowlist_checks, vec![true; 6]);

    let rel_shell_denied: bool = Host::sandbox(1_000_000)
        .with_shell()
        .eval_str_as(
            r#"
use std.os.{ exec-proc, default-proc }
match exec-proc (Proc-Req { ..default-proc, argv = ["./tool"] }) do
    | Err (Proc-Denied msg) -> str-contains "Relative executable path" msg
    | _ -> false
end
"#,
        )
        .expect("relative program under with_shell must return Proc-Denied");
    assert!(rel_shell_denied);

    // 4. `forbid_*_with_message` uses authenticated built-in EffectIds:
    //    blocks built-in `std.os` effects (including `exec-proc-batch`) with
    //    custom messages while NEVER hijacking user-declared `effect Exec`.
    let mut forbid_host = Host::sandbox(500_000)
        .with_shell()
        .forbid_shell_with_message("custom-shell-denied")
        .forbid_exec_with_message("custom-exec-denied")
        .forbid_exec_proc_with_message("custom-proc-denied")
        .forbid_exec_interactive_with_message("custom-inter-denied");

    assert!(forbid_host
        .eval_str("use std.os.{ exec-shell }\nexec-shell \"echo hi\"")
        .unwrap_err()
        .to_string()
        .contains("custom-shell-denied"));
    assert!(forbid_host
        .eval_str("use std.os.{ exec }\nexec [\"echo\", \"hi\"]")
        .unwrap_err()
        .to_string()
        .contains("custom-exec-denied"));
    assert!(forbid_host
        .eval_str("use std.os.{ exec-proc, default-proc }\nexec-proc (Proc-Req { ..default-proc, argv = [\"echo\"] })")
        .unwrap_err()
        .to_string()
        .contains("custom-proc-denied"));
    assert!(forbid_host
        .eval_str("use std.os.{ exec-proc-batch, default-proc }\nexec-proc-batch 2 [Proc-Req { ..default-proc, argv = [\"echo\"] }]")
        .unwrap_err()
        .to_string()
        .contains("custom-proc-denied"));
    assert!(forbid_host
        .eval_str("use std.os.{ exec-interactive, default-interactive-proc }\nexec-interactive (Interactive-Proc-Req { ..default-interactive-proc, argv = [\"echo\"] })")
        .unwrap_err()
        .to_string()
        .contains("custom-inter-denied"));

    // User-declared `effect Exec` handled locally (or unhandled) must NOT be hijacked.
    let user_handled: String = forbid_host
        .eval_str_as(
            r#"
effect Exec
handle do
    Exec ["user", "payload"]
end with k do
    | Exec xs -> k.resume (str-join ":" xs)
end
"#,
        )
        .expect("local user effect Exec must not be hijacked by forbid_exec_with_message");
    assert_eq!(user_handled, "user:payload");

    let user_unhandled_err = forbid_host
        .eval_str("effect Exec\nExec [\"user\"]")
        .expect_err("unhandled user effect Exec must remain unhandled rather than returning custom-exec-denied")
        .to_string();
    assert!(
        user_unhandled_err.contains("Unhandled effect") && !user_unhandled_err.contains("custom-exec-denied"),
        "forbid_exec_with_message hijacked user-declared effect Exec: {}",
        user_unhandled_err
    );
}

#[cfg(unix)]
#[test]
fn wave12d_exec_proc_batch_order_parallelism_policy_replay_and_signal() {
    let printf_bin = find_program(&["/usr/bin/printf", "/bin/printf", "printf"]).expect("printf");
    let sleep_bin = find_program(&["/bin/sleep", "/usr/bin/sleep", "sleep"]).expect("sleep");
    let sh_bin = find_program(&["/bin/sh"]).expect("/bin/sh");

    // 1. Order preservation + per-item policy enforcement + `EffectTrace` replay.
    let batch_script = r#"
use std.os.{ exec-proc-batch, default-proc }

reqs = [
    Proc-Req { ..default-proc, argv = [printf-bin, "zero"] },
    Proc-Req { ..default-proc, argv = ["forbidden-prog"] },
    Proc-Req { ..default-proc, argv = [printf-bin, "two"] },
    Proc-Req { ..default-proc, argv = [printf-bin, "three"], env = Some { "LD_PRELOAD" "/tmp/pwn.so" } },
    Proc-Req { ..default-proc, argv = [printf-bin, "four"] },
]

results = exec-proc-batch 4 reqs
map (r -> match r do
    | Ok out -> "OK:" ~ result-or "" (bytes-to-str out.stdout) ~ ":" ~ to-string out.exit-code ~ ":" ~ match out.signal do
        | Some s -> to-string s
        | None -> "none"
    end
    | Err (Proc-Denied _) -> "DENIED"
    | Err _ -> "OTHER-ERR"
end) results
"#;

    let mut host = Host::sandbox(1_000_000)
        .with_exec_proc_allowlist([&printf_bin])
        .with_max_parallel_threads(4)
        .with_value("printf-bin", printf_bin.clone());
    let (val, trace) = host
        .eval_str_recorded(batch_script)
        .expect("exec-proc-batch recorded run must succeed");
    assert_eq!(
        val,
        Data::list(vec![
            Data::string("OK:zero:0:none"),
            Data::string("DENIED"),
            Data::string("OK:two:0:none"),
            Data::string("DENIED"),
            Data::string("OK:four:0:none"),
        ])
    );

    // Offline deterministic replay without spawning any subprocesses.
    let replay_host = Host::sandbox(1_000_000).with_value("printf-bin", printf_bin.clone());
    let replayed = replay_host
        .replay_str(batch_script, &trace)
        .expect("exec-proc-batch EffectTrace replay must succeed deterministically");
    assert_eq!(replayed, val);

    // 2. Parallel wall-clock overlap: 4 x `sleep 0.2` with `max-parallel = 4`
    //    finishes well under serial 800ms (with generous CI margin).
    let t0 = std::time::Instant::now();
    let par_ok: bool = Host::sandbox(1_000_000)
        .with_exec_proc_allowlist([&sleep_bin])
        .with_max_parallel_threads(4)
        .with_value("sleep-bin", sleep_bin.clone())
        .eval_str_as(
            r#"
use std.os.{ exec-proc-batch, default-proc }
req = Proc-Req { ..default-proc, argv = [sleep-bin, "0.2"] }
res = exec-proc-batch 4 [req, req, req, req]
all is-ok res and list-len res == 4
"#,
        )
        .expect("parallel batch sleep must succeed");
    let elapsed = t0.elapsed();
    assert!(par_ok);
    assert!(
        elapsed < Duration::from_millis(700),
        "expected 4x 0.2s parallel batch to overlap (< 700ms), took {:?}",
        elapsed
    );

    // 3. `max-parallel < 1` returns Host error; empty batch returns `[]`.
    let bad_par = Host::sandbox(500_000)
        .with_exec_proc_allowlist([&printf_bin])
        .eval_str("use std.os.{ exec-proc-batch }\nexec-proc-batch 0 []")
        .expect_err("max-parallel = 0 must fail");
    assert!(
        bad_par.to_string().contains("max-parallel >= 1"),
        "got: {}",
        bad_par
    );
    let empty_out: Vec<String> = Host::sandbox(500_000)
        .with_exec_proc_allowlist([&printf_bin])
        .eval_str_as(
            r#"
use std.os.{ exec-proc-batch }
map (_ -> "x") (exec-proc-batch 2 [])
"#,
        )
        .expect("empty batch must succeed");
    assert!(empty_out.is_empty());

    // 4. `Proc-Output.signal` surfaces Unix termination signal (`Some 9`) in KikkoScript.
    let sig_check: (i64, Option<i64>) = Host::sandbox(500_000)
        .with_exec_proc_allowlist([&sh_bin])
        .with_value("sh-bin", sh_bin)
        .eval_str_as(
            r#"
use std.os.{ exec-proc, default-proc }
match exec-proc (Proc-Req { ..default-proc, argv = [sh-bin, "-c", "kill -9 $$"] }) do
    | Ok out -> (out.exit-code, out.signal)
    | Err _ -> (0, None)
end
"#,
        )
        .expect("SIGKILL exec-proc must return Ok Proc-Output with signal");
    assert_eq!(sig_check, (-1, Some(9)));
}

#[cfg(unix)]
#[test]
fn wave12d_dir_remove_temp_revokes_cap_reclaims_quota_and_rejects_non_temp() {
    let base = unique_temp_dir("w12d_remove_temp");
    let mk_base = base.join("tmp");
    let normal_rw = base.join("rw");
    fs::create_dir_all(&mk_base).unwrap();
    fs::create_dir_all(&normal_rw).unwrap();

    let (checks, removed_path): (Vec<bool>, String) = Host::sandbox(2_000_000)
        .with_mktemp_dir(&mk_base)
        .with_rw_dir("rw", &normal_rw)
        .eval_str_as(
            r#"
use std.os.{
    mktemp-dir, dir-cap, dir-mkdir, dir-write-file, dir-read-file,
    dir-open-sub, dir-downgrade-ro, dir-remove-temp
}

rw = ok-unwrap (dir-cap "rw")
non-temp-rejected = is-err (dir-remove-temp rw)

s = ok-unwrap (mktemp-dir "work")
_ = ok-unwrap (dir-mkdir 448 s.dir "nested")
_ = ok-unwrap (dir-write-file s.dir "nested/data.txt" "ephemeral")
sub = ok-unwrap (dir-open-sub s.dir "nested")
ro = ok-unwrap (dir-downgrade-ro s.dir)

sub-rejected = is-err (dir-remove-temp sub)
ro-rejected = is-err (dir-remove-temp ro)

removed-ok = is-ok (dir-remove-temp s.dir)
double-remove-rejected = is-err (dir-remove-temp s.dir)

;; Operations on the revoked temp cap and its derived sub/ro caps fail closed.
root-revoked = match dir-read-file s.dir "nested/data.txt" do
    | Err msg -> str-contains "revoked" msg
    | Ok _ -> false
end
sub-revoked = match dir-read-file sub "data.txt" do
    | Err msg -> str-contains "revoked" msg
    | Ok _ -> false
end
ro-revoked = match dir-read-file ro "nested/data.txt" do
    | Err msg -> str-contains "revoked" msg
    | Ok _ -> false
end

;; Creating and removing 70 temp dirs succeeds (reclaiming the 64-dir cap).
cycle = n -> if n == 0 do
    true
else
    match mktemp-dir "cycle" do
        | Ok st -> match dir-write-file st.dir "k.txt" "v" do
            | Ok () -> match dir-remove-temp st.dir do
                | Ok () -> cycle (n - 1)
                | Err _ -> false
            end
            | Err _ -> false
        end
        | Err _ -> false
    end
end
reclaimed-quota = cycle 70

(
    [
        non-temp-rejected,
        sub-rejected,
        ro-rejected,
        removed-ok,
        double-remove-rejected,
        root-revoked,
        sub-revoked,
        ro-revoked,
        reclaimed-quota,
    ],
    s.path,
)
"#,
        )
        .expect("dir-remove-temp checks must run");

    assert_eq!(checks, vec![true; 9]);
    assert!(
        !std::path::Path::new(&removed_path).exists(),
        "removed temp dir '{}' must no longer exist on disk",
        removed_path
    );

    let _ = fs::remove_dir_all(&base);
}

#[cfg(unix)]
#[test]
fn wave12d_dir_sha256_max_hash_bytes_and_sandbox_step_debit() {
    let base = unique_temp_dir("w12d_sha256_cap");
    fs::write(base.join("ok.bin"), vec![0x42u8; 1024]).unwrap();
    fs::write(base.join("too_big.bin"), vec![0x42u8; 1025]).unwrap();
    fs::write(base.join("quarter_mb.bin"), vec![0x7fu8; 256 * 1024]).unwrap();

    // 1. `Host::with_max_hash_bytes(1024)` hashes 1024 bytes and rejects 1025 bytes.
    let cap_checks: (bool, bool) = Host::sandbox(500_000)
        .with_max_hash_bytes(1024)
        .with_ro_dir("d", &base)
        .eval_str_as(
            r#"
use std.os.{ dir-cap, dir-sha256-hex }
d = ok-unwrap (dir-cap "d")
ok-res = is-ok (dir-sha256-hex d "ok.bin")
over-res = match dir-sha256-hex d "too_big.bin" do
    | Err msg -> str-contains "maximum hash byte limit" msg
    | Ok _ -> false
end
(ok-res, over-res)
"#,
        )
        .expect("max_hash_bytes check must run");
    assert_eq!(cap_checks, (true, true));

    // 2. Proportional step debiting: build closures once (past prelude/std.os boot),
    //    then run under a tight 400-step budget via `call_fn`: the bare loop fits
    //    comfortably in 400 steps, while hashing 256 KiB (~64 steps/iter) exhausts it.
    let mut builder_host = Host::sandbox(500_000).with_ro_dir("d", &base);
    let empty_loop_fn = builder_host
        .eval_str(
            r#"
use std.os.{ dir-cap, dir-sha256-hex }
_ = ok-unwrap (dir-cap "d")
() -> do
    loop = n -> if n == 0 do
        ()
    else
        loop (n - 1)
    end
    loop 20
end
"#,
        )
        .expect("empty loop closure must build");
    let hash_loop_fn = builder_host
        .eval_str(
            r#"
use std.os.{ dir-cap, dir-sha256-hex }
d = ok-unwrap (dir-cap "d")
() -> do
    loop = n -> if n == 0 do
        ()
    else
        _ = dir-sha256-hex d "quarter_mb.bin"
        loop (n - 1)
    end
    loop 20
end
"#,
        )
        .expect("hash loop closure must build");

    Host::sandbox(400)
        .with_ro_dir("d", &base)
        .call_fn_as::<(), ()>(&empty_loop_fn, ())
        .expect("loop skeleton without hashing must fit comfortably inside 400 steps");

    let budget_err = Host::sandbox(400)
        .with_ro_dir("d", &base)
        .call_fn(&hash_loop_fn, Data::Unit)
        .expect_err("repeated large dir-sha256-hex hashing must exhaust tight step budget");
    assert!(
        budget_err.to_string().contains("Budget") || budget_err.to_string().contains("step budget"),
        "expected step budget exhaustion, got: {}",
        budget_err
    );

    // 3. Pre-capping against remaining Fiber step_budget: `half_mb.bin` is
    //    512 KiB (128 steps to hash; well under SANDBOX_MAX_READ_BYTES = 4 MiB).
    //    Under a tight 80-step budget (`80 * 4096 = 320 KiB < 512 KiB`), hashing
    //    `half_mb.bin` fails closed BEFORE reading/hashing a single byte,
    //    leaving enough remaining steps for `tiny.bin` to hash cleanly in the
    //    same fiber. Under a 250-step budget, both files hash cleanly.
    fs::write(base.join("half_mb.bin"), vec![0x33u8; 512 * 1024]).unwrap();
    fs::write(base.join("tiny.bin"), b"hello-sha256").unwrap();
    let precap_fn = builder_host
        .eval_str(
            r#"
use std.os.{ dir-cap, dir-sha256-hex }
d = ok-unwrap (dir-cap "d")
() -> do
    big = match dir-sha256-hex d "half_mb.bin" do
        | Err msg -> str-contains "maximum hash byte limit" msg
        | Ok _ -> false
    end
    tiny = is-ok (dir-sha256-hex d "tiny.bin")
    (big, tiny)
end
"#,
        )
        .expect("pre-cap test closure must build");

    let (precap_rejected, tiny_ok): (bool, bool) = Host::sandbox(80)
        .with_ro_dir("d", &base)
        .call_fn_as(&precap_fn, ())
        .expect("pre-capped Dir-Sha256-Hex must fail closed before burning step budget");
    assert!(
        precap_rejected,
        "512 KiB file must be pre-capped against 80-step remaining budget before hashing"
    );
    assert!(
        tiny_ok,
        "subsequent tiny hash must still succeed because 512 KiB file was never hashed"
    );

    let (ample_rejected, ample_tiny_ok): (bool, bool) = Host::sandbox(250)
        .with_ro_dir("d", &base)
        .call_fn_as(&precap_fn, ())
        .expect("250-step budget must hash 512 KiB and tiny file cleanly");
    assert!(!ample_rejected);
    assert!(ample_tiny_ok);

    let _ = fs::remove_dir_all(&base);
}

#[cfg(unix)]
#[test]
fn wave12d_term_driver_suspend_resume_around_exec_interactive_and_read_password() {
    use std::future::Future;
    use std::sync::{
        atomic::{AtomicBool, AtomicUsize, Ordering},
        Arc, Mutex,
    };
    use std::task::{Context, Poll, Wake, Waker};
    use kikkoscript::{host_term::TermEvent, MockTermDriver, TermDriver, TermError};

    struct NoopWake;
    impl Wake for NoopWake {
        fn wake(self: Arc<Self>) {}
    }

    fn poll_ready<F: Future>(fut: F) -> F::Output {
        let waker = Waker::from(Arc::new(NoopWake));
        let mut cx = Context::from_waker(&waker);
        let mut pinned = Box::pin(fut);
        loop {
            if let Poll::Ready(out) = pinned.as_mut().poll(&mut cx) {
                return out;
            }
        }
    }

    struct TrackingMockDriver {
        inner: Arc<Mutex<MockTermDriver>>,
    }

    impl TermDriver for TrackingMockDriver {
        fn enter_raw(&mut self) -> Result<(), TermError> {
            self.inner.lock().unwrap().enter_raw()
        }
        fn exit_raw(&mut self) -> Result<(), TermError> {
            self.inner.lock().unwrap().exit_raw()
        }
        fn enter_alt(&mut self) -> Result<(), TermError> {
            self.inner.lock().unwrap().enter_alt()
        }
        fn exit_alt(&mut self) -> Result<(), TermError> {
            self.inner.lock().unwrap().exit_alt()
        }
        fn hide_cursor(&mut self) -> Result<(), TermError> {
            self.inner.lock().unwrap().hide_cursor()
        }
        fn show_cursor(&mut self) -> Result<(), TermError> {
            self.inner.lock().unwrap().show_cursor()
        }
        fn size(&mut self) -> Result<(i64, i64), TermError> {
            self.inner.lock().unwrap().size()
        }
        fn write(&mut self, data: &str) -> Result<(), TermError> {
            self.inner.lock().unwrap().write(data)
        }
        fn read_event(&mut self, timeout_ms: i64) -> Result<TermEvent, TermError> {
            self.inner.lock().unwrap().read_event(timeout_ms)
        }
        fn is_raw(&self) -> bool {
            self.inner.lock().unwrap().is_raw()
        }
        fn is_active(&self) -> bool {
            self.inner.lock().unwrap().is_active()
        }
        fn suspend(&mut self) -> Result<(), TermError> {
            self.inner.lock().unwrap().suspend()
        }
        fn resume(&mut self) -> Result<(), TermError> {
            self.inner.lock().unwrap().resume()
        }
    }

    let true_bin = find_program(&["true", "/bin/true", "/usr/bin/true"]).expect("true binary");

    // 1. Active `MockTermDriver` is suspended BEFORE `Exec-Interactive` and
    //    `Read-Password` and resumed AFTER each call.
    let shared_mock = Arc::new(Mutex::new(MockTermDriver::new(80, 24, [])));
    let mock_for_pw = Arc::clone(&shared_mock);
    let saw_inactive_during_pw = Arc::new(AtomicBool::new(false));
    let saw_flag = Arc::clone(&saw_inactive_during_pw);

    let (inter_code, pw_res): (i64, Option<String>) = Host::sandbox(1_000_000)
        .with_term_driver(Box::new(TrackingMockDriver {
            inner: Arc::clone(&shared_mock),
        }))
        .with_exec_interactive_allowlist([&true_bin])
        .with_read_password(move |_prompt| {
            let active_now = mock_for_pw.lock().unwrap().is_active();
            saw_flag.store(!active_now, Ordering::SeqCst);
            Ok(Some("hunter2".to_string()))
        })
        .with_value("true-bin", true_bin.clone())
        .eval_str_as(
            r#"
use std.term.{ term-size }
use std.os.{ exec-interactive, default-interactive-proc }
use std.io.{ read-password }

_ = term-size ()
_ = Term-Enter-Raw ()
_ = Term-Enter-Alt ()
_ = Term-Hide-Cursor ()

code = match exec-interactive (Interactive-Proc-Req { ..default-interactive-proc, argv = [true-bin] }) do
    | Ok c -> c
    | Err _ -> -99
end
pw = match read-password "Pass: " do
    | Ok opt -> opt
    | Err _ -> None
end
(code, pw)
"#,
        )
        .expect("suspend/resume around Exec-Interactive and Read-Password must succeed");

    assert_eq!(inter_code, 0);
    assert_eq!(pw_res, Some("hunter2".to_string()));
    assert!(
        saw_inactive_during_pw.load(Ordering::SeqCst),
        "TermDriver must be suspended while Read-Password callback runs"
    );
    {
        let m = shared_mock.lock().unwrap();
        assert_eq!(m.suspend_count(), 2);
        assert_eq!(m.resume_count(), 2);
        assert!(m.raw_mode && m.alt_screen && m.cursor_hidden);
    }

    // 2. Async driver (`run_closure_async` / `eval_str_async`) also suspends
    //    and resumes `TermDriver` around both sync and async handlers.
    let async_mock = Arc::new(Mutex::new(MockTermDriver::new(80, 24, [])));
    let async_mock_cb = Arc::clone(&async_mock);
    let async_saw_inactive = Arc::new(AtomicBool::new(false));
    let async_saw_cb = Arc::clone(&async_saw_inactive);

    let mut async_host = Host::sandbox(1_000_000).with_term_driver(Box::new(TrackingMockDriver {
        inner: Arc::clone(&async_mock),
    }));
    let async_val = poll_ready(async_host.eval_str_async(
        r#"
use std.term.{ term-size }
use std.io.{ read-password }
_ = term-size ()
_ = Term-Enter-Raw ()
read-password "Async: "
"#,
        move |eff| {
            let m = Arc::clone(&async_mock_cb);
            let flag = Arc::clone(&async_saw_cb);
            async move {
                if eff.name() == "Read-Password" {
                    flag.store(!m.lock().unwrap().is_active(), Ordering::SeqCst);
                    Some(Ok(kikkoscript::ResumeSignal::Value(Data::label(
                        "Ok",
                        Data::label("Some", Data::string("async-secret")),
                    ))))
                } else {
                    None
                }
            }
        },
    ))
    .expect("async Read-Password with active TermDriver must suspend/resume cleanly");
    assert_eq!(
        async_val,
        Data::label("Ok", Data::label("Some", Data::string("async-secret")))
    );
    assert!(async_saw_inactive.load(Ordering::SeqCst));
    {
        let m = async_mock.lock().unwrap();
        assert_eq!(m.suspend_count(), 1);
        assert_eq!(m.resume_count(), 1);
        assert!(m.raw_mode);
    }

    // 3. Non-suspendable `TermDriver` fails closed BEFORE invoking handlers,
    //    returning type-safe `Err (Proc-Denied ...)` / `Err "..."`.
    struct NonSuspendableDriver {
        raw: bool,
    }
    impl TermDriver for NonSuspendableDriver {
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
    }

    let pw_handler_calls = Arc::new(AtomicUsize::new(0));
    let pw_calls_cb = Arc::clone(&pw_handler_calls);
    let (inter_denied, pw_denied): (bool, bool) = Host::sandbox(1_000_000)
        .with_term_driver(Box::new(NonSuspendableDriver { raw: false }))
        .with_exec_interactive_allowlist([&true_bin])
        .with_read_password(move |_| {
            pw_calls_cb.fetch_add(1, Ordering::SeqCst);
            Ok(Some("must-not-run".to_string()))
        })
        .with_value("true-bin", true_bin)
        .eval_str_as(
            r#"
use std.term.{ term-size }
use std.os.{ exec-interactive, default-interactive-proc }
use std.io.{ read-password }

_ = term-size ()
_ = Term-Enter-Raw ()
a = match exec-interactive (Interactive-Proc-Req { ..default-interactive-proc, argv = [true-bin] }) do
    | Err (Proc-Denied msg) -> str-contains "cannot run Exec-Interactive while terminal is active" msg
    | _ -> false
end
b = match read-password "Secret: " do
    | Err msg -> str-contains "cannot run Read-Password while terminal is active" msg
    | _ -> false
end
(a, b)
"#,
        )
        .expect("non-suspendable TermDriver must fail closed with typed Err values");
    assert_eq!((inter_denied, pw_denied), (true, true));
    assert_eq!(
        pw_handler_calls.load(Ordering::SeqCst),
        0,
        "Read-Password handler must not be invoked when TermDriver::suspend fails"
    );
}
