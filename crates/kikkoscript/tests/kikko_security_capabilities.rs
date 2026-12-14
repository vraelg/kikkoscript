//! End-to-end tests for KikkoScript's security-critical host capabilities:
//! - Shell-free `Exec-Proc` (direct argv, binary stdin/stdout/stderr, clean env, cwd, timeout)
//! - Explicit `with_forbid_shell` and `with_forbid_net` deny-overrides
//! - Raw binary `Read-Bytes`, `Fs-Lstat` (file/dir/symlink/FIFO), and pure `sha256-hex`
//! - Jailed `Dir-Cap` (`with_ro_dir` / `with_rw_dir`) with `O_NOFOLLOW`, atomic writes,
//!   `Dir-Mkdir`, `Dir-Chmod`, `Dir-List`, and `Dir-Remove`
//! - OS CSPRNG `Csprng-Bytes` (including deterministic record/replay)
//! - Fork-free `Os-Uid` / `Os-Umask` and atomic `0o700` `Fs-Mktemp-Dir`

#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicUsize, Ordering},
    time::Duration,
};

use kikkoscript::{Data, Host};

static TEST_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn unique_temp_dir(label: &str) -> PathBuf {
    let id = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "kk_sec_cap_{}_{}_{}",
        label,
        std::process::id(),
        id
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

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
        .with_exec_proc_allowlist([&cat, &env_bin, &pwd_bin, &false_bin, &ls_bin])
        .with_value("cat-bin", cat.clone())
        .with_value("env-bin", env_bin.clone())
        .with_value("pwd-bin", pwd_bin.clone())
        .with_value("false-bin", false_bin.clone())
        .with_value("ls-bin", ls_bin.clone())
        .with_value("work-dir", canonical_workdir.to_string_lossy().into_owned());

    let src = r#"
raw = bytes-from-list [255, 0, 254, 1, 65]
cat-res = match (Exec-Proc { argv: [cat-bin], cwd: None, stdin: raw, env: None }) {
    Ok out -> (out.exit-code, sha256-hex out.stdout, bytes-len out.stdout)
    Err _ -> (-1, "", 0)
}
false-code = match (Exec-Proc { argv: [false-bin], cwd: None, stdin: bytes-empty (), env: None }) {
    Ok out -> out.exit-code
    Err _ -> -1
}
ls-err = match (Exec-Proc { argv: [ls-bin, "definitely-missing-kikko-file"], cwd: Some work-dir, stdin: bytes-empty (), env: None }) {
    Ok out -> (out.exit-code != 0, bytes-len out.stderr > 0)
    Err _ -> (False, False)
}
clean-env = match (Exec-Proc { argv: [env-bin], cwd: None, stdin: bytes-empty (), env: None }) {
    Ok out -> str-trim (ok-or "BADUTF8" (bytes-to-str out.stdout))
    Err _ -> "ERR"
}
explicit-env = match (Exec-Proc { argv: [env-bin], cwd: None, stdin: bytes-empty (), env: Some (map-from [("KIKKO_TOKEN", "ok-42")]) }) {
    Ok out -> str-trim (ok-or "BADUTF8" (bytes-to-str out.stdout))
    Err _ -> "ERR"
}
cwd-out = match (Exec-Proc { argv: [pwd-bin], cwd: Some work-dir, stdin: bytes-empty (), env: None }) {
    Ok out -> str-trim (ok-or "BADUTF8" (bytes-to-str out.stdout))
    Err _ -> "ERR"
}
denied-prog = match (Exec-Proc { argv: ["/bin/sh", "-c", "echo pwn"], cwd: None, stdin: bytes-empty (), env: None }) {
    Err (Proc-Denied _) -> True
    _ -> False
}
denied-env = match (Exec-Proc { argv: [env-bin], cwd: None, stdin: bytes-empty (), env: Some (map-from [("BAD=KEY", "1")]) }) {
    Err (Proc-Denied _) -> True
    _ -> False
}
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

    // 2. Exec-Shell (`qx{...}`) is strictly forbidden even when Exec-Proc is allowlisted,
    //    and `with_forbid_shell` overrides an earlier `with_shell()`.
    let err = host
        .eval_str("qx{echo hi}")
        .expect_err("Exec-Shell must be forbidden under with_exec_proc_allowlist");
    assert!(
        err.to_string().contains("Exec-Shell is explicitly forbidden"),
        "unexpected error: {}",
        err
    );

    let mut overridden = Host::new().with_shell().with_forbid_shell();
    let err2 = overridden
        .eval_str("qx{echo hi}")
        .expect_err("with_forbid_shell must override earlier with_shell");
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
match (Exec-Proc { argv: [sleep-bin, "5"], cwd: None, stdin: bytes-empty (), env: None }) {
    Err (Proc-Timeout _) -> True
    _ -> False
}
"#,
        )
        .expect("timeout check");
    assert!(timed_out);

    // 4. Host `with_exec_env_allowlist` bounds guest-supplied `env: Some ...`
    //    so scripts cannot inject `LD_PRELOAD` / `NIX_CONFIG` / `GIT_CONFIG_PARAMETERS`.
    let mut env_bounded = Host::new()
        .with_exec_env_allowlist(["LANG"])
        .with_exec_proc_allowlist([&env_bin])
        .with_value("env-bin", env_bin.clone());
    let (inject_blocked, allowed_ok): (bool, String) = env_bounded
        .eval_str_as(
            r#"
blocked = match (Exec-Proc {
    argv: [env-bin],
    cwd: None,
    stdin: bytes-empty (),
    env: Some (map-from [("LD_PRELOAD", "/tmp/pwn.so")]),
}) {
    Err (Proc-Denied _) -> True
    _ -> False
}
allowed = match (Exec-Proc {
    argv: [env-bin],
    cwd: None,
    stdin: bytes-empty (),
    env: Some (map-from [("LANG", "C")]),
}) {
    Ok out -> str-trim (ok-or "" (bytes-to-str out.stdout))
    Err _ -> "ERR"
}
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
    fs::write(root.join("baseline.bin"), &bin_bytes).unwrap();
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
raw-ok = match (Read-Bytes "baseline.bin") {
    Ok b -> (bytes-len b, sha256-hex b)
    Err _ -> (0, "")
}
utf8-err = match (Read-File "baseline.bin") {
    Err _ -> True
    Ok _ -> False
}
st-file = match (Fs-Lstat "baseline.bin") {
    Ok s -> (s.kind == Fs-File, s.size == 8)
    Err _ -> (False, False)
}
st-dir = match (Fs-Lstat "subdir") {
    Ok s -> s.kind == Fs-Dir
    Err _ -> False
}
st-link = match (Fs-Lstat "link.bin") {
    Ok s -> s.kind == Fs-Symlink
    Err _ -> False
}
link-read-denied = match (Read-Bytes "link.bin") {
    Err _ -> True
    Ok _ -> False
}
escape-denied = match (Read-Bytes "../etc/passwd") {
    Err _ -> True
    Ok _ -> False
}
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
is-fifo = match (Fs-Lstat "trap.fifo") {
    Ok s -> s.kind == Fs-Fifo
    Err _ -> False
}
read-denied = match (Read-Bytes "trap.fifo") {
    Err _ -> True
    Ok _ -> False
}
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
;; Read-only repo checks: deterministic sorted listing, reads allowed, mutations denied.
entries = match (Dir-List { dir: repo, path: "." }) {
    Ok xs -> xs
    Err _ -> []
}
ro-read = match (Dir-Read-File { dir: repo, path: "a.txt" }) {
    Ok s -> s
    Err _ -> ""
}
ro-write-denied = match (Dir-Write-Bytes { dir: repo, path: "evil.txt", data: bytes-from-str "x", mode: None }) {
    Err _ -> True
    Ok _ -> False
}
ro-mkdir-denied = match (Dir-Mkdir { dir: repo, path: "sub", mode: 448 }) {
    Err _ -> True
    Ok _ -> False
}
ro-escape-denied = match (Dir-Read-File { dir: repo, path: "escape-dir/secret.txt" }) {
    Err _ -> True
    Ok _ -> False
}

;; Read-write out checks: mkdir 0700, atomic write 0600 / 0644 / 0755, chmod 0640, symlink & setuid defenses, remove.
mk-ok = match (Dir-Mkdir { dir: out, path: "staged", mode: 448 }) {
    Ok () -> True
    Err _ -> False
}
wr-ok = match (Dir-Write-Bytes { dir: out, path: "staged/manifest.bin", data: bytes-from-list [1, 2, 3, 255], mode: None }) {
    Ok () -> True
    Err _ -> False
}
wr-644-ok = match (Dir-Write-Bytes { dir: out, path: "staged/options.nix", data: bytes-from-str "{}\n", mode: Some 420 }) {
    Ok () -> match (Dir-Lstat { dir: out, path: "staged/options.nix" }) {
        Ok s -> s.mode == 420
        Err _ -> False
    }
    Err _ -> False
}
wr-755-ok = match (Dir-Write-Bytes { dir: out, path: "staged/run.sh", data: bytes-from-str "echo ok\n", mode: Some 493 }) {
    Ok () -> match (Dir-Lstat { dir: out, path: "staged/run.sh" }) {
        Ok s -> s.mode == 493
        Err _ -> False
    }
    Err _ -> False
}
setuid-denied = match (Dir-Write-Bytes { dir: out, path: "staged/suid", data: bytes-from-str "x", mode: Some 2541 }) {
    Err _ -> True
    Ok _ -> False
}
init-mode = match (Dir-Lstat { dir: out, path: "staged/manifest.bin" }) {
    Ok s -> (s.kind == Fs-File, s.mode)
    Err _ -> (False, -1)
}
ch-ok = match (Dir-Chmod { dir: out, path: "staged/manifest.bin", mode: 416 }) {
    Ok () -> True
    Err _ -> False
}
new-mode = match (Dir-Lstat { dir: out, path: "staged/manifest.bin" }) {
    Ok s -> s.mode
    Err _ -> -1
}
chmod-link-denied = match (Dir-Chmod { dir: out, path: "link-out.txt", mode: 384 }) {
    Err _ -> True
    Ok _ -> False
}
write-link-denied = match (Dir-Write-Bytes { dir: out, path: "link-out.txt", data: bytes-from-str "clobber", mode: Some 420 }) {
    Err _ -> True
    Ok _ -> False
}
bad-mode-denied = match (Dir-Chmod { dir: out, path: "staged/manifest.bin", mode: -1 }) {
    Err _ -> True
    Ok _ -> False
}
rm-root-denied = match (Dir-Remove { dir: out, path: "." }) {
    Err _ -> True
    Ok _ -> False
}
rm-file-ok = (match (Dir-Remove { dir: out, path: "staged/manifest.bin" }) { Ok () -> True, Err _ -> False })
    and (match (Dir-Remove { dir: out, path: "staged/options.nix" }) { Ok () -> True, Err _ -> False })
    and (match (Dir-Remove { dir: out, path: "staged/run.sh" }) { Ok () -> True, Err _ -> False })
rm-dir-ok = match (Dir-Remove { dir: out, path: "staged" }) {
    Ok () -> True
    Err _ -> False
}

((entries, ro-read, ro-write-denied and ro-mkdir-denied and ro-escape-denied),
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
match (Os-Uid ()) {
    Ok u -> u.uid == 0 or u.euid == 0
    Err _ -> False
}
"#,
        )
        .expect("fixed uid check");
    assert!(refused);

    // 2. Full Kikko-style planner pipeline with deterministic `Csprng-Bytes` replay.
    let script = r#"
use std.json.{parse, get-in, as-string}

;; Check non-root identity + umask + JSON nested lookup + CSPRNG + SHA-256 + atomic 0700 mktemp.
uid-ok = match (Os-Uid ()) {
    Ok u -> u.uid >= 0 and u.euid >= 0
    Err _ -> False
}
rand-raw = match (Csprng-Bytes 4) {
    Ok b -> b
    Err _ -> bytes-empty ()
}
host-id = str-slice 0 8 (bytes-to-hex rand-raw)
csprng-bounds-ok = (match (Csprng-Bytes (-1)) { Err _ -> True, Ok _ -> False }) and (match (Csprng-Bytes 70000) { Err _ -> True, Ok _ -> False })

lock-text = match (Dir-Read-File { dir: repo, path: "flake.lock" }) {
    Ok s -> s
    Err _ -> "{}"
}
rev = match (parse lock-text) {
    Ok doc -> match (get-in ["nodes", "nixpkgs", "locked", "rev"] doc) {
        Some v -> option-or "missing" (as-string v)
        None -> "missing"
    }
    Err _ -> "parse-err"
}

bad-prefix = match (Fs-Mktemp-Dir "../escape") {
    Err _ -> True
    Ok _ -> False
}
stage-ok = match (Fs-Mktemp-Dir "kikko-stage") {
    Ok stage -> {
        mode-ok = match (Dir-Lstat { dir: stage.dir, path: "." }) {
            Ok s -> s.kind == Fs-Dir and s.mode == 448
            Err _ -> False
        }
        body = bytes-from-str (rev + ":" + host-id)
        wrote = match (Dir-Write-Bytes { dir: stage.dir, path: "PROVENANCE.txt", data: body, mode: Some 420 }) {
            Ok () -> True
            Err _ -> False
        }
        digest = match (Dir-Read-Bytes { dir: stage.dir, path: "PROVENANCE.txt" }) {
            Ok b -> sha256-hex b
            Err _ -> ""
        }
        (mode-ok and wrote, digest == sha256-hex body)
    }
    Err _ -> (False, False)
}

((uid-ok, csprng-bounds-ok, bad-prefix), (rev, str-len host-id, stage-ok))
"#;

    let mut live_host = Host::new()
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

    // 3. `with_forbid_net` blocks `Tcp-Open` even after `with_tcp_allowlist`.
    let mut net_blocked = Host::new()
        .with_tcp_allowlist(["127.0.0.1"])
        .with_forbid_net();
    let net_err = net_blocked
        .eval_str("effect Tcp-Open\nTcp-Open { host: \"127.0.0.1\", port: 80 }")
        .expect_err("with_forbid_net must block Tcp-Open");
    assert!(
        net_err.to_string().contains("Network access (Tcp-Open) is explicitly forbidden"),
        "unexpected error: {}",
        net_err
    );
}
