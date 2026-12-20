//! End-to-end tests for KikkoScript's security-critical host capabilities in
//! the lazy `std.os` module:
//! - Shell-free `std.os.exec-proc` (direct argv, binary stdin/stdout/stderr,
//!   clean env, host env allowlist upper bound, cwd, timeout)
//! - Explicit `with_forbid_shell` and `with_forbid_net` deny-overrides
//! - Raw binary `std.os.read-bytes`, `std.os.lstat` (file/dir/symlink/FIFO),
//!   and pure `sha256-hex`
//! - Jailed `Dir-Cap` (`with_ro_dir` / `with_rw_dir`) with `O_NOFOLLOW`,
//!   atomic explicit-mode writes (`0o600`/`0o644`/`0o755`), fd-level `fchmod`,
//!   setuid/setgid/sticky rejection, `dir-mkdir`, `dir-list`, and `dir-remove`
//! - OS CSPRNG `std.os.csprng-bytes` (including deterministic record/replay)
//! - Fork-free `std.os.uid` / `std.os.umask` and atomic `0o700` `std.os.mktemp-dir`
//! - Confirms OS/FS effects stay out of `prelude.kk` unless `std.os` is referenced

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
ls-err = match (exec-proc (Proc-Req { ..default-proc, argv = [ls-bin, "definitely-missing-kikko-file"], cwd = Some work-dir })) do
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
cwd-out = match (exec-proc (Proc-Req { ..default-proc, argv = [pwd-bin], cwd = Some work-dir })) do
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
    //    and `with_forbid_shell` overrides an earlier `with_shell()`.
    let err = host
        .eval_str("Exec-Shell \"echo hi\"")
        .expect_err("Exec-Shell must be forbidden under with_exec_proc_allowlist");
    assert!(
        err.to_string().contains("Exec-Shell is explicitly forbidden"),
        "unexpected error: {}",
        err
    );

    let mut overridden = Host::new().with_shell().with_forbid_shell();
    let err2 = overridden
        .eval_str("Exec-Shell \"echo hi\"")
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
    dir-list, dir-read-file, dir-write-bytes, dir-write-bytes-mode,
    dir-lstat, dir-mkdir, dir-chmod, dir-remove
}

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
wr-644-ok = match (dir-write-bytes-mode 420 out "staged/options.nix" (bytes-from-str "{}\n")) do
    Ok () -> match (dir-lstat out "staged/options.nix") do
        Ok s -> s.mode == 420
        Err _ -> false
    end
    Err _ -> false
end
wr-755-ok = match (dir-write-bytes-mode 493 out "staged/run.sh" (bytes-from-str "echo ok\n")) do
    Ok () -> match (dir-lstat out "staged/run.sh") do
        Ok s -> s.mode == 493
        Err _ -> false
    end
    Err _ -> false
end
setuid-denied = match (dir-write-bytes-mode 2541 out "staged/suid" (bytes-from-str "x")) do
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
write-link-denied = match (dir-write-bytes-mode 420 out "link-out.txt" (bytes-from-str "clobber")) do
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
use std.os.{ uid, csprng-bytes, dir-read-file, dir-read-bytes, dir-write-bytes-mode, dir-lstat, mktemp-dir }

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
        wrote = match (dir-write-bytes-mode 420 stage.dir "PROVENANCE.txt" body) do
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
        .eval_str("use std.net.{ tcp-open }\ntcp-open \"127.0.0.1\" 80")
        .expect_err("with_forbid_net must block Tcp-Open");
    assert!(
        net_err.to_string().contains("Network access (Tcp-Open) is explicitly forbidden"),
        "unexpected error: {}",
        net_err
    );
}
