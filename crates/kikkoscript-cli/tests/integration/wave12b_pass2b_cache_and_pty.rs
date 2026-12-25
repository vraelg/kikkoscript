//! End-to-end Wave 12B Pass 2B integration tests spawning the real compiled
//! `kk` CLI binary (`CARGO_BIN_EXE_kk`):
//! - Real PTY test for `std.io.read-password` (`kk run --allow-stdin`)
//!   verifying prompt output, `ECHO` disabled during secret entry (zero
//!   secret bytes echoed back to the PTY master), exact secret delivery, and
//!   clean `ECHO` restoration afterward.
//! - Repo-free persistent bytecode cache tests (`KK-P2-03`) covering
//!   `--no-cache`, `--cache-dir`, `KK_CACHE_DIR`, `XDG_CACHE_HOME`, multi-repo
//!   16-hex SHA-256 namespacing, warm cache reuse, and conflict/symlink
//!   rejections.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

static TEST_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn temp_dir(label: &str) -> PathBuf {
    let id = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "kk_w12b_p2b_{}_{}_{}",
        label,
        std::process::id(),
        id
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

fn kk_bin() -> &'static str {
    env!("CARGO_BIN_EXE_kk")
}

fn combined_output(out: &Output) -> String {
    format!(
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn collect_kkb_files(dir: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let Ok(entries) = fs::read_dir(dir) else {
        return out;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            out.extend(collect_kkb_files(&path));
        } else if path.extension().and_then(|s| s.to_str()) == Some("kkb") {
            out.push(path);
        }
    }
    out.sort();
    out
}

fn collect_repo_hash_dirs(dir: &Path) -> Vec<String> {
    let mut names = Vec::new();
    let Ok(entries) = fs::read_dir(dir) else {
        return names;
    };
    for entry in entries.flatten() {
        if entry.path().is_dir() {
            if let Some(name) = entry.file_name().to_str() {
                names.push(name.to_string());
            }
        }
    }
    names.sort();
    names
}

#[cfg(unix)]
#[test]
fn pty_read_password_disables_echo_returns_secret_and_restores_echo() {
    let py_check = Command::new("python3")
        .args([
            "-c",
            "import pty, os, select, subprocess, fcntl, termios, struct; m, s = pty.openpty(); os.close(m); os.close(s)",
        ])
        .output();
    match py_check {
        Ok(o) if o.status.success() => {}
        _ => {
            eprintln!("skipping PTY read-password test: python3 or pty unavailable");
            return;
        }
    }

    let dir = temp_dir("pty_read_password");
    let script = dir.join("pw_prompt.kk");
    // Encode the received password as hex so plaintext `"s3cr3t"` is never
    // printed by the script itself, making absence of `"s3cr3t"` in the PTY
    // master stream a direct proof that terminal ECHO was disabled.
    fs::write(
        &script,
        r#"use std.io.{ println, read-password, read-line, flush }

pw = match read-password "Password: " do
    | Ok (Some s) -> "OK:" ~ s
    | Ok None -> "EOF"
    | Err e -> "ERR:" ~ e
end
println ("GOT_HEX:" ~ bytes-to-hex (bytes-from-str pw))
_ = flush ()
after = option-or "<EOF>" (read-line ())
println ("AFTER_LINE:" ~ after)
"#,
    )
    .unwrap();

    let harness = r#"
import fcntl, json, os, pty, select, struct, subprocess, sys, termios, time

argv = sys.argv[1:]
master_fd, slave_fd = pty.openpty()
buf = bytearray()
deadline = time.monotonic() + 15.0

def read_until(proc, marker, stage):
    while marker not in buf:
        rem = deadline - time.monotonic()
        if rem <= 0:
            proc.kill()
            raise RuntimeError(f"timeout waiting for {stage}; captured={repr(bytes(buf))}")
        r, _, _ = select.select([master_fd], [], [], min(0.05, rem))
        if r:
            try:
                chunk = os.read(master_fd, 4096)
            except OSError:
                break
            if not chunk:
                break
            buf.extend(chunk)
        elif proc.poll() is not None:
            break
    if marker not in buf:
        raise RuntimeError(
            f"missing marker {repr(marker)} at {stage}; rc={proc.returncode}; captured={repr(bytes(buf))}"
        )

try:
    fcntl.ioctl(slave_fd, termios.TIOCSWINSZ, struct.pack("HHHH", 24, 80, 0, 0))
    init_attrs = termios.tcgetattr(slave_fd)
    init_attrs[3] = init_attrs[3] | termios.ECHO | termios.ICANON
    termios.tcsetattr(slave_fd, termios.TCSANOW, init_attrs)

    proc = subprocess.Popen(
        argv,
        stdin=slave_fd,
        stdout=slave_fd,
        stderr=slave_fd,
        close_fds=True,
        start_new_session=True,
    )

    # 1. Wait for prompt written by `std.io.read-password "Password: "`.
    read_until(proc, b"Password: ", "password_prompt")
    echo_during = bool(termios.tcgetattr(slave_fd)[3] & termios.ECHO)

    # 2. Type secret while ECHO is disabled.
    os.write(master_fd, b"s3cr3t\n")

    # 3. Wait for script output confirming receipt of `Ok (Some "s3cr3t")`.
    read_until(proc, b"GOT_HEX:4f4b3a733363723374\r\n", "got_secret_hex")
    echo_after = bool(termios.tcgetattr(slave_fd)[3] & termios.ECHO)

    # 4. Send a visible canonical line to confirm ECHO is restored in practice.
    os.write(master_fd, b"visible-after\n")
    read_until(proc, b"AFTER_LINE:visible-after\r\n", "after_line")

    os.close(slave_fd)
    slave_fd = -1
    rc = proc.wait(timeout=5)

    # Final non-blocking drain.
    while True:
        r2, _, _ = select.select([master_fd], [], [], 0.02)
        if not r2:
            break
        try:
            chunk = os.read(master_fd, 4096)
        except OSError:
            break
        if not chunk:
            break
        buf.extend(chunk)

    sys.stdout.write(json.dumps({
        "rc": rc,
        "echo_during": echo_during,
        "echo_after": echo_after,
        "pty_hex": bytes(buf).hex(),
    }))
finally:
    if slave_fd >= 0:
        os.close(slave_fd)
    os.close(master_fd)
"#;

    let script_str = script.to_string_lossy().into_owned();
    let out = Command::new("python3")
        .arg("-c")
        .arg(harness)
        .args([kk_bin(), "run", "--allow-stdin", &script_str])
        .output()
        .expect("spawn python3 read-password PTY harness");
    assert!(
        out.status.success(),
        "PTY read-password harness failed:\n{}",
        combined_output(&out)
    );

    let stdout_str = String::from_utf8(out.stdout).expect("UTF-8 json from PTY harness");
    let parsed = kikkoscript::json::parse(&stdout_str).expect("parse PTY harness json");
    let rc = match parsed.get("rc") {
        Some(kikkoscript::json::JsonValue::Int(n)) => *n,
        other => panic!("expected integer rc, got {:?}", other),
    };
    let echo_during = match parsed.get("echo_during") {
        Some(kikkoscript::json::JsonValue::Bool(b)) => *b,
        other => panic!("expected bool echo_during, got {:?}", other),
    };
    let echo_after = match parsed.get("echo_after") {
        Some(kikkoscript::json::JsonValue::Bool(b)) => *b,
        other => panic!("expected bool echo_after, got {:?}", other),
    };
    let pty_hex = parsed
        .get("pty_hex")
        .and_then(|v| v.as_str())
        .expect("pty_hex string");
    let mut pty_bytes = Vec::with_capacity(pty_hex.len() / 2);
    for pair in pty_hex.as_bytes().chunks_exact(2) {
        let hex_pair = std::str::from_utf8(pair).unwrap();
        pty_bytes.push(u8::from_str_radix(hex_pair, 16).unwrap());
    }
    let pty_text = String::from_utf8_lossy(&pty_bytes);

    assert_eq!(rc, 0, "kk run --allow-stdin failed; pty={:?}", pty_text);
    assert!(
        pty_text.contains("Password: "),
        "expected prompt written to PTY, got {:?}",
        pty_text
    );
    assert!(
        !echo_during,
        "terminal ECHO must be disabled while read-password is active"
    );
    assert!(
        !pty_text.contains("s3cr3t"),
        "typed secret must never be echoed back to PTY master, got {:?}",
        pty_text
    );
    assert!(
        pty_text.contains("GOT_HEX:4f4b3a733363723374\r\n"),
        "script must receive Ok (Some \"s3cr3t\"), got {:?}",
        pty_text
    );
    assert!(
        echo_after,
        "terminal ECHO must be restored after read-password returns"
    );
    assert!(
        pty_text.matches("visible-after").count() >= 2,
        "follow-up canonical input should echo back on restored PTY and print AFTER_LINE, got {:?}",
        pty_text
    );

    let _ = fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn kk_run_repo_free_cache_dir_env_xdg_no_cache_and_rejections() {
    use std::os::unix::fs::symlink;

    let base = temp_dir("repo_free_cache");
    let pkg_a = base.join("pkg-a");
    let pkg_b = base.join("pkg-b");
    fs::create_dir_all(pkg_a.join("src")).unwrap();
    fs::create_dir_all(pkg_b.join("src")).unwrap();

    fs::write(
        pkg_a.join("Umibudo.toml"),
        "[package]\nname = \"pkg-a\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(pkg_a.join("src/helper.kk"), "@pub { answer }\nanswer = 42\n").unwrap();
    fs::write(
        pkg_a.join("src/main.kk"),
        "use helper.{ answer }\nuse std.io.{ println }\nprintln (\"pkg-a:\" ~ to-string answer)\n",
    )
    .unwrap();

    fs::write(
        pkg_b.join("Umibudo.toml"),
        "[package]\nname = \"pkg-b\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        pkg_b.join("src/main.kk"),
        "use std.io.{ println }\nprintln \"pkg-b:99\"\n",
    )
    .unwrap();

    // 1. `--no-cache` writes zero files into `<repo>/.umibudo/` or env cache dirs.
    let no_cache_env = base.join("no_cache_env");
    fs::create_dir_all(&no_cache_env).unwrap();
    let run_no_cache = Command::new(kk_bin())
        .env_remove("KK_CACHE_DIR")
        .env_remove("XDG_CACHE_HOME")
        .args(["run", "--no-cache"])
        .arg(&pkg_a)
        .output()
        .expect("kk run --no-cache");
    assert!(
        run_no_cache.status.success(),
        "kk run --no-cache failed:\n{}",
        combined_output(&run_no_cache)
    );
    assert_eq!(String::from_utf8_lossy(&run_no_cache.stdout), "pkg-a:42\n");
    assert!(!pkg_a.join(".umibudo").exists());

    let run_no_cache_with_env = Command::new(kk_bin())
        .env("KK_CACHE_DIR", &no_cache_env)
        .env("XDG_CACHE_HOME", &no_cache_env)
        .args(["run", "--no-cache"])
        .arg(&pkg_a)
        .output()
        .expect("kk run --no-cache with env");
    assert!(run_no_cache_with_env.status.success());
    assert!(!pkg_a.join(".umibudo").exists());
    assert_eq!(fs::read_dir(&no_cache_env).unwrap().count(), 0);

    // 2. `--cache-dir <ext>` stores cache entries externally, leaves repo clean,
    //    reuses cached entries across repeated runs, and isolates multiple repos
    //    under distinct 16-hex SHA-256 namespaces.
    let ext_cli = base.join("ext_cli_cache");
    let unused_xdg = base.join("unused_xdg");
    fs::create_dir_all(&ext_cli).unwrap();
    fs::create_dir_all(&unused_xdg).unwrap();

    let run_cli_1 = Command::new(kk_bin())
        .env_remove("KK_CACHE_DIR")
        .env("XDG_CACHE_HOME", &unused_xdg)
        .args(["run", "--cache-dir"])
        .arg(&ext_cli)
        .arg(&pkg_a)
        .output()
        .expect("cold kk run --cache-dir");
    assert!(
        run_cli_1.status.success(),
        "cold kk run --cache-dir failed:\n{}",
        combined_output(&run_cli_1)
    );
    assert_eq!(String::from_utf8_lossy(&run_cli_1.stdout), "pkg-a:42\n");
    assert!(
        !pkg_a.join(".umibudo").exists(),
        "--cache-dir must not create .umibudo inside repo"
    );
    assert!(
        !unused_xdg.join("kikkoscript/umibudo-cache").exists(),
        "--cache-dir must take precedence over XDG_CACHE_HOME"
    );

    let hashes_after_a = collect_repo_hash_dirs(&ext_cli);
    assert_eq!(hashes_after_a.len(), 1);
    assert_eq!(hashes_after_a[0].len(), 16);
    let kkb_files_a = collect_kkb_files(&ext_cli.join(&hashes_after_a[0]));
    assert_eq!(kkb_files_a.len(), 1);
    assert!(fs::read(&kkb_files_a[0]).unwrap().starts_with(b"KKBCACHE\x01"));

    // Warm hit on repeated run preserves exact cache entry and still never touches repo.
    let run_cli_2 = Command::new(kk_bin())
        .env_remove("KK_CACHE_DIR")
        .env("XDG_CACHE_HOME", &unused_xdg)
        .args(["run", &format!("--cache-dir={}", ext_cli.display())])
        .arg(&pkg_a)
        .output()
        .expect("warm kk run --cache-dir");
    assert!(run_cli_2.status.success());
    assert_eq!(String::from_utf8_lossy(&run_cli_2.stdout), "pkg-a:42\n");
    assert!(!pkg_a.join(".umibudo").exists());
    assert_eq!(collect_kkb_files(&ext_cli.join(&hashes_after_a[0])), kkb_files_a);

    // Sharing one `--cache-dir` across `pkg_a` and `pkg_b` creates distinct 16-hex namespaces.
    let run_cli_b = Command::new(kk_bin())
        .env_remove("KK_CACHE_DIR")
        .env("XDG_CACHE_HOME", &unused_xdg)
        .args(["run", "--cache-dir"])
        .arg(&ext_cli)
        .arg(&pkg_b)
        .output()
        .expect("pkg-b kk run --cache-dir");
    assert!(run_cli_b.status.success());
    assert_eq!(String::from_utf8_lossy(&run_cli_b.stdout), "pkg-b:99\n");
    assert!(!pkg_b.join(".umibudo").exists());
    let hashes_after_b = collect_repo_hash_dirs(&ext_cli);
    assert_eq!(hashes_after_b.len(), 2);

    // 3. `KK_CACHE_DIR=<ext_env>` beats `XDG_CACHE_HOME`, leaves repo clean, and hits cache.
    let ext_env = base.join("ext_env_cache");
    fs::create_dir_all(&ext_env).unwrap();
    for pass in 0..2 {
        let out = Command::new(kk_bin())
            .env("KK_CACHE_DIR", &ext_env)
            .env("XDG_CACHE_HOME", &unused_xdg)
            .args(["run"])
            .arg(&pkg_a)
            .output()
            .expect("kk run with KK_CACHE_DIR");
        assert!(
            out.status.success(),
            "KK_CACHE_DIR pass {} failed:\n{}",
            pass,
            combined_output(&out)
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout), "pkg-a:42\n");
    }
    assert!(!pkg_a.join(".umibudo").exists());
    assert!(!unused_xdg.join("kikkoscript/umibudo-cache").exists());
    assert_eq!(collect_kkb_files(&ext_env).len(), 1);

    // 4. `XDG_CACHE_HOME=<ext_xdg>` populates `<ext_xdg>/kikkoscript/umibudo-cache/<hash>/`
    //    and leaves repo completely clean across cold and warm runs.
    let ext_xdg = base.join("ext_xdg_cache");
    fs::create_dir_all(&ext_xdg).unwrap();
    for pass in 0..2 {
        let out = Command::new(kk_bin())
            .env_remove("KK_CACHE_DIR")
            .env("XDG_CACHE_HOME", &ext_xdg)
            .args(["run"])
            .arg(&pkg_a)
            .output()
            .expect("kk run with XDG_CACHE_HOME");
        assert!(
            out.status.success(),
            "XDG_CACHE_HOME pass {} failed:\n{}",
            pass,
            combined_output(&out)
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout), "pkg-a:42\n");
    }
    assert!(!pkg_a.join(".umibudo").exists());
    let xdg_umibudo = ext_xdg.join("kikkoscript/umibudo-cache");
    assert_eq!(collect_repo_hash_dirs(&xdg_umibudo).len(), 1);
    assert_eq!(collect_kkb_files(&xdg_umibudo).len(), 1);

    // 5. Rejections: `--cache-dir` + `--no-cache`, leaf symlink, trailing-slash symlink,
    //    relative intermediate symlink, `..`, empty `--cache-dir`, and symlink `KK_CACHE_DIR`.
    let conflict = Command::new(kk_bin())
        .args(["run", "--cache-dir"])
        .arg(&ext_cli)
        .arg("--no-cache")
        .arg(&pkg_a)
        .output()
        .expect("kk run --cache-dir --no-cache");
    assert!(!conflict.status.success());
    let conflict_out = combined_output(&conflict);
    assert!(
        conflict_out.contains("--cache-dir") && conflict_out.contains("--no-cache"),
        "expected conflict error, got:\n{}",
        conflict_out
    );

    let sym_target = base.join("sym_real");
    fs::create_dir_all(sym_target.join("sub")).unwrap();
    let sym_dir = base.join("sym_cache");
    symlink(&sym_target, &sym_dir).unwrap();

    for bad_dir in [
        sym_dir.to_string_lossy().into_owned(),
        format!("{}/", sym_dir.display()),
    ] {
        let out = Command::new(kk_bin())
            .args(["run", "--cache-dir", &bad_dir])
            .arg(&pkg_a)
            .output()
            .expect("kk run --cache-dir symlink");
        assert!(!out.status.success());
        assert!(
            combined_output(&out).contains("symlink"),
            "expected symlink rejection for {}, got:\n{}",
            bad_dir,
            combined_output(&out)
        );
    }

    let rel_sym_out = Command::new(kk_bin())
        .current_dir(&base)
        .args(["run", "--cache-dir", "sym_cache/sub"])
        .arg(&pkg_a)
        .output()
        .expect("kk run relative intermediate symlink");
    assert!(!rel_sym_out.status.success());
    assert!(
        combined_output(&rel_sym_out).contains("symlink"),
        "expected relative intermediate symlink error, got:\n{}",
        combined_output(&rel_sym_out)
    );

    let parent_out = Command::new(kk_bin())
        .args(["run", "--cache-dir", "../escape"])
        .arg(&pkg_a)
        .output()
        .expect("kk run --cache-dir ..");
    assert!(!parent_out.status.success());
    assert!(combined_output(&parent_out).contains(".."));

    let empty_out = Command::new(kk_bin())
        .args(["run", "--cache-dir="])
        .arg(&pkg_a)
        .output()
        .expect("kk run --cache-dir=");
    assert!(!empty_out.status.success());

    let env_sym_out = Command::new(kk_bin())
        .env("KK_CACHE_DIR", &sym_dir)
        .args(["run"])
        .arg(&pkg_a)
        .output()
        .expect("kk run KK_CACHE_DIR symlink");
    assert!(!env_sym_out.status.success());
    assert!(
        combined_output(&env_sym_out).contains("symlink"),
        "expected KK_CACHE_DIR symlink error, got:\n{}",
        combined_output(&env_sym_out)
    );

    // 6. `--sandbox` rejects explicit `--cache-dir`, while silently ignoring
    //    ambient `KK_CACHE_DIR` / `XDG_CACHE_HOME` and leaving both repo and env dirs clean.
    let sb_conflict = Command::new(kk_bin())
        .args(["run", "--sandbox", "--cache-dir"])
        .arg(&ext_cli)
        .arg(&pkg_a)
        .output()
        .expect("kk run --sandbox --cache-dir");
    assert!(!sb_conflict.status.success());
    let sb_conflict_out = combined_output(&sb_conflict);
    assert!(
        sb_conflict_out.contains("Cannot combine `--sandbox` with `--cache-dir`"),
        "expected --sandbox/--cache-dir conflict error, got:\n{}",
        sb_conflict_out
    );

    let sb_env_unused = base.join("sb_env_unused");
    fs::create_dir_all(&sb_env_unused).unwrap();
    let sb_ambient = Command::new(kk_bin())
        .env("KK_CACHE_DIR", &sb_env_unused)
        .env("XDG_CACHE_HOME", &sb_env_unused)
        .args(["run", "--sandbox"])
        .arg(&pkg_a)
        .output()
        .expect("kk run --sandbox with ambient cache env");
    assert!(
        sb_ambient.status.success(),
        "kk run --sandbox with ambient cache env must succeed:\n{}",
        combined_output(&sb_ambient)
    );
    assert_eq!(String::from_utf8_lossy(&sb_ambient.stdout), "pkg-a:42\n");
    assert!(!pkg_a.join(".umibudo").exists());
    assert_eq!(fs::read_dir(&sb_env_unused).unwrap().count(), 0);

    let _ = fs::remove_dir_all(&base);
}
