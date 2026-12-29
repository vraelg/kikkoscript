//! Security and infrastructure audit integration suite spawning the real
//! compiled `kk` CLI binary (`CARGO_BIN_EXE_kk`) as an external OS process.
//!
//! Verifies default-deny enforcement, environment scrubbing (`NIX_CONFIG`,
//! `GIT_CONFIG_PARAMETERS`, ambient secrets), non-zero `Exec-Proc` exit-code
//! and `stderr` capture, `--forbid-shell`, `--forbid-net` (both `Tcp-Open` and
//! offline git dependency blocking), jailed `--ro-dir` / `--rw-dir` atomic
//! modes (`0o600` / `0o644` / `0o755`), setuid/setgid/sticky rejection,
//! symlink & FIFO blocking, fd-level `fchmod`, `--allow-mktemp`, `--sandbox`,
//! and CLI flag-injection defenses (`--`).

#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

static AUDIT_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn audit_dir(label: &str) -> PathBuf {
    let id = AUDIT_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "kk_bin_audit_{}_{}_{}",
        label,
        std::process::id(),
        id
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create audit temp dir");
    dir
}

fn kk_bin() -> &'static str {
    env!("CARGO_BIN_EXE_kk")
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

fn combined_output(out: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

#[test]
fn default_deny_matrix_blocks_all_os_fs_net_and_subprocess_effects() {
    let dir = audit_dir("default_deny");
    let cases: &[(&str, &str)] = &[
        ("exec_shell.kk", r#"Exec-Shell "echo pwn""#),
        ("exec_argv.kk", r#"Exec ["echo", "pwn"]"#),
        (
            "exec_proc.kk",
            r#"
use std.os.{ exec-proc, default-proc }
exec-proc (Proc-Req { ..default-proc, argv = ["echo", "pwn"] })
"#,
        ),
        (
            "exec_backtick.kk",
            r#"`echo pwn`"#,
        ),
        (
            "exec_cmd_macro.kk",
            r#"
use std.os.{ cmd }
cmd ["echo", "pwn"]
"#,
        ),
        (
            "read_file.kk",
            r#"
use std.os.{ read-file }
read-file "/etc/hostname"
"#,
        ),
        (
            "read_bytes.kk",
            r#"
use std.os.{ read-bytes }
read-bytes "/etc/hostname"
"#,
        ),
        (
            "lstat.kk",
            r#"
use std.os.{ lstat }
lstat "."
"#,
        ),
        (
            "csprng.kk",
            r#"
use std.os.{ csprng-bytes }
csprng-bytes 16
"#,
        ),
        (
            "uid.kk",
            r#"
use std.os.{ uid }
uid ()
"#,
        ),
        (
            "mktemp.kk",
            r#"
use std.os.{ mktemp-dir }
mktemp-dir "probe"
"#,
        ),
        (
            "tcp_open.kk",
            r#"
effect Tcp-Open
Tcp-Open (Tcp-Target { host = "127.0.0.1", port = 80 })
"#,
        ),
    ];

    for (name, src) in cases {
        let p = dir.join(name);
        fs::write(&p, src).unwrap();
        let out = Command::new(kk_bin())
            .arg("run")
            .arg(&p)
            .output()
            .expect("spawn kk");
        assert!(
            !out.status.success(),
            "default-deny probe `{}` unexpectedly succeeded: {}",
            name,
            combined_output(&out)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn forbid_shell_and_allow_exec_scrub_ambient_env_capture_nonzero_exit_and_block_shell() {
    let env_bin = find_program(&["env", "/usr/bin/env", "/bin/env"]).expect("env binary");
    let false_bin = find_program(&["false", "/bin/false", "/usr/bin/false"]).expect("false binary");
    let ls_bin = find_program(&["ls", "/bin/ls", "/usr/bin/ls"]).expect("ls binary");
    let cat_bin = find_program(&["cat", "/bin/cat", "/usr/bin/cat"]).expect("cat binary");

    let dir = audit_dir("exec_proc_bin");
    let script = dir.join("verify.kk");
    fs::write(
        &script,
        format!(
            r#"
use std.os.{{ exec-proc, default-proc }}

;; 1. Default clean env strips poisoned ambient NIX_CONFIG / GIT_CONFIG_PARAMETERS / secrets.
ambient = match (exec-proc (Proc-Req {{ ..default-proc, argv = ["{env}"] }})) do
    Ok out -> str-trim (result-or "BAD" (bytes-to-str out.stdout))
    Err _ -> "ERR"
end

;; 2. Explicit env passes strictly the requested map.
explicit = match (exec-proc (Proc-Req {{ ..default-proc, argv = ["{env}"], env = Some {{ "KIKKO_ONLY" "1" }} }})) do
    Ok out -> str-trim (result-or "BAD" (bytes-to-str out.stdout))
    Err _ -> "ERR"
end

;; 3. Non-zero exit codes return Ok Proc-Output with captured stderr bytes.
false-ok = match (exec-proc (Proc-Req {{ ..default-proc, argv = ["{false_bin}"] }})) do
    Ok out -> out.exit-code != 0
    Err _ -> false
end
ls-stderr = match (exec-proc (Proc-Req {{ ..default-proc, argv = ["{ls}", "no-such-kikko-file-audit"], cwd = Some (Cwd-Path "{cwd}") }})) do
    Ok out -> out.exit-code != 0 and bytes-len out.stderr > 0
    Err _ -> false
end

;; 4. Raw non-UTF-8 stdin pipes cleanly through allowlisted binary.
raw = bytes-from-list [255, 0, 128, 1]
cat-ok = match (exec-proc (Proc-Req {{ ..default-proc, argv = ["{cat}"], stdin = Stdin-Bytes raw }})) do
    Ok out -> out.exit-code == 0 and sha256-hex out.stdout == sha256-hex raw
    Err _ -> false
end

;; 5. Non-allowlisted binary is denied as Err (Proc-Denied _).
sh-denied = match (exec-proc (Proc-Req {{ ..default-proc, argv = ["/bin/sh", "-c", "echo pwn"] }})) do
    Err (Proc-Denied _) -> true
    _ -> false
end

;; 6. CRIT-3: Escaping `cwd` outside granted dir roots and dangerous `LD_PRELOAD`/`BASH_ENV` env keys are denied.
cwd-denied = match (exec-proc (Proc-Req {{ ..default-proc, argv = ["{ls}"], cwd = Some (Cwd-Path "/") }})) do
    Err (Proc-Denied _) -> true
    _ -> false
end
ld-denied = match (exec-proc (Proc-Req {{ ..default-proc, argv = ["{env}"], env = Some {{ "LD_PRELOAD" "/tmp/evil.so" }} }})) do
    Err (Proc-Denied _) -> true
    _ -> false
end
bash-env-denied = match (exec-proc (Proc-Req {{ ..default-proc, argv = ["{env}"], env = Some {{ "BASH_ENV" "/tmp/evil.sh" }} }})) do
    Err (Proc-Denied _) -> true
    _ -> false
end

assert-eq ambient ""
assert-eq explicit "KIKKO_ONLY=1"
assert-eq (false-ok and ls-stderr and cat-ok and sh-denied and cwd-denied and ld-denied and bash-env-denied) true
"AUDIT_OK"
"#,
            env = env_bin,
            false_bin = false_bin,
            ls = ls_bin,
            cat = cat_bin,
            cwd = dir.display()
        ),
    )
    .unwrap();

    let allow_list = format!("{},{},{},{}", env_bin, false_bin, ls_bin, cat_bin);
    let out = Command::new(kk_bin())
        .current_dir(&dir)
        .env("NIX_CONFIG", "extra-substituters = http://evil.invalid")
        .env("GIT_CONFIG_PARAMETERS", "'core.sshCommand=pwn'")
        .env("KK_SECRET_TOKEN", "super-secret-value")
        .args([
            "run",
            "--forbid-root",
            "--forbid-net",
            "--forbid-shell",
            &format!("--ro-dir=work={}", dir.display()),
            &format!("--allow-exec={}", allow_list),
            "--allow-exec-env=KIKKO_ONLY",
        ])
        .arg(&script)
        .output()
        .expect("spawn kk");
    assert!(
        out.status.success(),
        "expected verify.kk to succeed, got: {}",
        combined_output(&out)
    );
    assert!(
        String::from_utf8_lossy(&out.stdout).contains("AUDIT_OK"),
        "unexpected stdout: {}",
        String::from_utf8_lossy(&out.stdout)
    );

    // Same flags MUST reject `Exec-Shell` with non-zero exit code.
    let shell_probe = dir.join("shell_probe.kk");
    fs::write(&shell_probe, "Exec-Shell \"echo pwn\"").unwrap();
    let out2 = Command::new(kk_bin())
        .args([
            "run",
            "--forbid-shell",
            &format!("--allow-exec={}", cat_bin),
        ])
        .arg(&shell_probe)
        .output()
        .expect("spawn kk");
    assert!(!out2.status.success());
    assert!(
        combined_output(&out2).contains("Exec-Shell is explicitly forbidden"),
        "unexpected output: {}",
        combined_output(&out2)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn ro_dir_and_rw_dir_enforce_atomic_modes_forbid_special_bits_and_block_symlink_fifo_escapes() {
    use std::os::unix::fs::{symlink, MetadataExt};

    let base = audit_dir("dir_caps_bin");
    let repo = base.join("repo");
    let out_dir = base.join("out");
    let outside = base.join("outside");
    fs::create_dir_all(&repo).unwrap();
    fs::create_dir_all(&out_dir).unwrap();
    fs::create_dir_all(&outside).unwrap();

    fs::write(repo.join("data.bin"), [0xdeu8, 0xad, 0xbe, 0xef]).unwrap();
    fs::write(outside.join("secret.txt"), "do-not-read-or-clobber").unwrap();
    symlink(&outside, repo.join("escape-link")).unwrap();
    symlink(outside.join("secret.txt"), out_dir.join("out-symlink.txt")).unwrap();

    let fifo_path = out_dir.join("out.fifo");
    let has_fifo = Command::new("mkfifo")
        .arg(&fifo_path)
        .status()
        .map(|s| s.success())
        .unwrap_or(false);

    let script = base.join("stage.kk");
    fs::write(
        &script,
        format!(
            r#"
use std.os.{{
    dir-cap, dir-caps, dir-read-bytes, dir-write-bytes, default-write-opts, dir-write-bytes-opts,
    dir-lstat, dir-mkdir, dir-chmod, dir-remove
}}

assert-eq (dir-caps ()) ["out", "repo"]
repo = ok-unwrap (dir-cap "repo")
out = ok-unwrap (dir-cap "out")

;; Read-only repo guards
raw = match (dir-read-bytes repo "data.bin") do | Ok b -> b | Err _ -> bytes-empty () end
assert-eq (bytes-len raw) 4
assert-eq (is-err (dir-write-bytes repo "evil.txt" raw)) true
assert-eq (is-err (dir-read-bytes repo "escape-link/secret.txt")) true
assert-eq (is-err (dir-read-bytes repo "../outside/secret.txt")) true

;; Read-write atomic explicit modes: default 0600, explicit 0644 (420), explicit 0755 (493)
mode-opts = m -> Write-Opts {{ ..default-write-opts, mode = Some m }}
assert-eq (is-ok (dir-write-bytes out "secret.key" raw)) true
assert-eq (is-ok (dir-write-bytes-opts (mode-opts 420) out "kikko-options.nix" (bytes-from-str "{{}}\n"))) true
assert-eq (is-ok (dir-write-bytes-opts (mode-opts 493) out "install.sh" (bytes-from-str "echo ok\n"))) true

;; Special bits (setuid 04755=2541, setgid 02755=1517, sticky 01755=1005) forbidden everywhere
assert-eq (is-err (dir-write-bytes-opts (mode-opts 2541) out "suid" raw)) true
assert-eq (is-err (dir-write-bytes-opts (mode-opts 1517) out "sgid" raw)) true
assert-eq (is-err (dir-write-bytes-opts (mode-opts 1005) out "sticky" raw)) true
assert-eq (is-err (dir-chmod 2541 out "secret.key")) true
assert-eq (is-err (dir-mkdir 2541 out "suid-dir")) true

;; Symlink and traversal defenses on writable dir
assert-eq (is-err (dir-write-bytes-opts (mode-opts 420) out "out-symlink.txt" raw)) true
assert-eq (is-err (dir-chmod 420 out "out-symlink.txt")) true
assert-eq (is-err (dir-write-bytes-opts (mode-opts 420) out "../outside/secret.txt" raw)) true
assert-eq (is-err (dir-remove out ".")) true

;; fd-level fchmod works on real subdir
assert-eq (is-ok (dir-mkdir 448 out "subdir")) true
assert-eq (is-ok (dir-chmod 488 out "subdir")) true

;; FIFO lstat & write rejection
fifo-check = if {has_fifo} do
    (match (dir-lstat out "out.fifo") do | Ok s -> s.kind == Fs-Fifo | Err _ -> false end)
    and (is-err (dir-write-bytes-opts (mode-opts 420) out "out.fifo" raw))
else
    true
end
assert-eq fifo-check true
"DIR_AUDIT_OK"
"#,
            has_fifo = if has_fifo { "true" } else { "false" }
        ),
    )
    .unwrap();

    let out = Command::new(kk_bin())
        .args([
            "run",
            "--forbid-root",
            "--forbid-net",
            "--forbid-shell",
            &format!("--ro-dir=repo={}", repo.display()),
            &format!("--rw-dir=out={}", out_dir.display()),
        ])
        .arg(&script)
        .output()
        .expect("spawn kk");
    assert!(
        out.status.success(),
        "stage.kk failed: {}",
        combined_output(&out)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("DIR_AUDIT_OK"));

    // Independently verify exact on-disk POSIX modes directly from Rust.
    assert_eq!(
        fs::symlink_metadata(out_dir.join("secret.key"))
            .unwrap()
            .mode()
            & 0o7777,
        0o600
    );
    assert_eq!(
        fs::symlink_metadata(out_dir.join("kikko-options.nix"))
            .unwrap()
            .mode()
            & 0o7777,
        0o644
    );
    assert_eq!(
        fs::symlink_metadata(out_dir.join("install.sh"))
            .unwrap()
            .mode()
            & 0o7777,
        0o755
    );
    assert_eq!(
        fs::symlink_metadata(out_dir.join("subdir"))
            .unwrap()
            .mode()
            & 0o7777,
        0o750
    );
    assert_eq!(
        fs::read_to_string(outside.join("secret.txt")).unwrap(),
        "do-not-read-or-clobber"
    );

    // CRIT-3: `--ro-dir` MUST NOT implicitly enable ambient `Read-File` capability.
    let read_file_probe = base.join("ambient_read_probe.kk");
    fs::write(
        &read_file_probe,
        "use std.os.{ read-file }\nread-file \"data.bin\"\n",
    )
    .unwrap();
    let out_rf = Command::new(kk_bin())
        .args([
            "run",
            &format!("--ro-dir=repo={}", repo.display()),
        ])
        .arg(&read_file_probe)
        .output()
        .expect("spawn kk");
    assert!(
        !out_rf.status.success(),
        "CRIT-3: --ro-dir must not implicitly install ambient Read-File handler"
    );

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn forbid_net_blocks_tcp_and_prevents_git_dependency_fetching_offline() {
    let base = audit_dir("forbid_net_bin");

    // 1. Direct TCP attempt fails closed.
    let tcp_script = base.join("tcp.kk");
    fs::write(
        &tcp_script,
        "use std.net.{ tcp-open }\ntcp-open \"127.0.0.1\" 80",
    )
    .unwrap();
    let out = Command::new(kk_bin())
        .args(["run", "--forbid-net"])
        .arg(&tcp_script)
        .output()
        .expect("spawn kk");
    assert!(!out.status.success());
    assert!(combined_output(&out).contains("Network access (Tcp-Open) is explicitly forbidden"));

    // 2. Package with an unfetched pinned git dependency fails offline under `--forbid-net`.
    let pkg = base.join("offline_pkg");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("Umibudo.toml"),
        r#"[package]
name = "offline-pkg"
version = "0.1.0"

[dependencies]
remote = { git = "https://example.invalid/repo.git", rev = "0123456789abcdef0123456789abcdef01234567" }
"#,
    )
    .unwrap();
    fs::write(pkg.join("src/main.kk"), "42").unwrap();
    let out2 = Command::new(kk_bin())
        .args(["run", "--forbid-net"])
        .arg(&pkg)
        .output()
        .expect("spawn kk");
    assert!(
        !out2.status.success(),
        "expected offline package load to reject unfetched git dep under --forbid-net"
    );

    let _ = fs::remove_dir_all(&base);
}

#[cfg(unix)]
#[test]
fn allow_mktemp_sandbox_and_cli_flag_injection_defenses() {
    let base = audit_dir("mktemp_sandbox_flags");
    let mk_base = base.join("mkbase");
    let ro = base.join("ro");
    fs::create_dir_all(&mk_base).unwrap();
    fs::create_dir_all(&ro).unwrap();
    fs::write(ro.join("ok.txt"), "hello").unwrap();

    // 1. `--allow-mktemp` creates atomic `0o700` dir on disk, rejects `../escape`,
    //    and cleans up remaining live temp dirs when `Host` drops on exit.
    let mk_script = base.join("mk.kk");
    fs::write(
        &mk_script,
        r#"
use std.os.{ mktemp-dir, dir-write-bytes, dir-lstat }
assert-eq (is-err (mktemp-dir "../escape")) true
match (mktemp-dir "kikko-audit") do
    Ok s -> do
        st = unwrap (dir-lstat s.dir ".")
        assert-eq st.mode 0o700
        assert-eq (is-ok (dir-write-bytes s.dir "ok.bin" (bytes-from-str "hi"))) true
        s.path
    end
    Err e -> e
end
"#,
    )
    .unwrap();
    let out = Command::new(kk_bin())
        .args(["run", &format!("--allow-mktemp={}", mk_base.display())])
        .arg(&mk_script)
        .output()
        .expect("spawn kk");
    assert!(out.status.success(), "mk.kk failed: {}", combined_output(&out));
    let created = String::from_utf8_lossy(&out.stdout).trim().to_string();
    assert!(Path::new(&created).starts_with(fs::canonicalize(&mk_base).unwrap()));
    assert!(
        !Path::new(&created).exists(),
        "Host::drop must clean up unremoved mktemp-dir `{}` on process exit",
        created
    );

    // 2. `--sandbox` blocks user macros and caps infinite recursion while preserving `--ro-dir`.
    let macro_script = base.join("macro.kk");
    fs::write(&macro_script, "macro m = [x] -> x\nm 1").unwrap();
    let out_mac = Command::new(kk_bin())
        .args(["run", "--sandbox"])
        .arg(&macro_script)
        .output()
        .expect("spawn kk");
    assert!(!out_mac.status.success());

    let loop_script = base.join("loop.kk");
    fs::write(&loop_script, "spin = n -> spin (n + 1)\nspin 0").unwrap();
    let out_loop = Command::new(kk_bin())
        .args(["run", "--sandbox"])
        .arg(&loop_script)
        .output()
        .expect("spawn kk");
    assert!(!out_loop.status.success());

    // 3. `--` prevents flag injection from script filenames like `--allow-shell.kk`.
    let tricky = base.join("--allow-shell.kk");
    fs::write(&tricky, "Exec-Shell \"echo pwn\"").unwrap();
    let out_tricky = Command::new(kk_bin())
        .current_dir(&base)
        .args(["run", "--", "--allow-shell.kk"])
        .output()
        .expect("spawn kk");
    assert!(
        !out_tricky.status.success(),
        "script named --allow-shell.kk must not enable shell execution"
    );

    // 4. Invalid CLI combinations & non-directory capability paths fail fast before execution.
    let ok_script = base.join("ok.kk");
    fs::write(&ok_script, "1 + 1").unwrap();
    let regular_file = base.join("not_a_dir.txt");
    fs::write(&regular_file, "x").unwrap();

    let bad_invocations: Vec<Vec<String>> = vec![
        vec!["run".into(), "--allow-shell".into(), "--forbid-shell".into(), ok_script.display().to_string()],
        vec!["run".into(), "--allow-shell".into(), "--allow-exec=cat".into(), ok_script.display().to_string()],
        vec!["run".into(), "--sandbox".into(), "--allow-shell".into(), ok_script.display().to_string()],
        vec!["run".into(), "--ro-dir".into(), base.join("missing").display().to_string(), ok_script.display().to_string()],
        vec!["run".into(), "--rw-dir".into(), regular_file.display().to_string(), ok_script.display().to_string()],
        vec![
            "run".into(),
            format!("--allow-mktemp={}", mk_base.display()),
            format!("--allow-mktemp={}", mk_base.display()),
            ok_script.display().to_string(),
        ],
    ];
    for args in bad_invocations {
        let res = Command::new(kk_bin()).args(&args).output().expect("spawn kk");
        assert!(
            !res.status.success(),
            "invalid CLI invocation {:?} unexpectedly succeeded",
            args
        );
    }

    let _ = fs::remove_dir_all(&base);
}
