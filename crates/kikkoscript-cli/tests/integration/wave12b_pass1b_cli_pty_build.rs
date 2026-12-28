//! End-to-end Wave 12B Pass 1B integration tests spawning the real compiled
//! `kk` CLI binary (`CARGO_BIN_EXE_kk`):
//! - Real PTY live-TUI test (`KK-P0-01`) for both `kk run --allow-term --allow-stdin`
//!   and `kk build --allow-term`, verifying live keystrokes, `OPOST`/`ONLCR`
//!   preservation (`\n` -> `\r\n`), clean post-raw `read-line`, and default-off
//!   `allow-term` on `kk build`.
//! - Multi-file Umibudo package `std.os.dir-cap` (`effect Dir-Lookup`) parity
//!   across `kk check`, `kk test` (mocked via `on-effect`), `kk run`, and
//!   `kk build` standalone execution (`KK-P0-02`, `KK-P0-03`, `KK-P1-05`).
//! - End-to-end `--sandbox` flag exclusions and `--ro-dir` allowance (`KK-P1-02`).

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
        "kk_w12b_p1b_{}_{}_{}",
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

#[cfg(unix)]
fn find_program(names: &[&str]) -> Option<String> {
    for candidate in names {
        if Path::new(candidate).exists() {
            return Some((*candidate).to_string());
        }
    }
    if let Ok(path_var) = std::env::var("PATH") {
        for dir in std::env::split_paths(&path_var) {
            if !dir.is_absolute() {
                continue;
            }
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
fn run_pty_harness(cmd_argv: &[&str]) -> Option<(i32, Vec<u8>, Vec<u8>)> {
    let py_check = Command::new("python3")
        .args(["-c", "import pty, os, select, subprocess, fcntl, termios, struct"])
        .output();
    match py_check {
        Ok(o) if o.status.success() => {}
        _ => {
            eprintln!("skipping PTY integration test: python3 or pty module unavailable");
            return None;
        }
    }

    let harness = r#"
import fcntl, json, os, pty, select, struct, subprocess, sys, termios, time

argv = sys.argv[1:]
master_fd, slave_fd = pty.openpty()
try:
    fcntl.ioctl(slave_fd, termios.TIOCSWINSZ, struct.pack("HHHH", 24, 80, 0, 0))
    proc = subprocess.Popen(
        argv,
        stdin=slave_fd,
        stdout=slave_fd,
        stderr=subprocess.PIPE,
        close_fds=True,
        start_new_session=True,
    )
finally:
    os.close(slave_fd)

buf = bytearray()
deadline = time.monotonic() + 15.0

def read_until(marker, stage):
    while marker not in buf:
        rem = deadline - time.monotonic()
        if rem <= 0:
            proc.kill()
            raise RuntimeError(f"timeout waiting for {stage}; captured={bytes(buf)!r}")
        r, _, _ = select.select([master_fd], [], [], min(0.1, rem))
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
        _, err = proc.communicate(timeout=3)
        raise RuntimeError(
            f"missing marker {marker!r} at {stage}; rc={proc.returncode}; captured={bytes(buf)!r}; stderr={err!r}"
        )

try:
    # 1. Wait for raw-mode prompt written via `term-write "RAW_READY\nLINE2\n"`.
    #    Requiring `\r\n` directly confirms `OPOST`/`ONLCR` preservation.
    read_until(b"RAW_READY\r\nLINE2\r\n", "raw_ready_onlcr")

    # 2. Send live keystrokes: printable 'k' followed by ANSI Up arrow CSI sequence.
    os.write(master_fd, b"k")
    os.write(master_fd, b"\x1b[A")

    # 3. Wait until `with-raw-term` has exited raw mode and printed decoded events.
    read_until(b"AFTER_RAW:CHAR:k,UP\r\n", "after_raw_events")

    # 4. Send canonical line for `std.io.read-line` after raw mode exits.
    os.write(master_fd, b"clean-post-raw-line\n")

    read_until(b"LINE:clean-post-raw-line\r\n", "post_raw_read_line")

    # Drain remaining PTY output until process finishes.
    while True:
        rem = deadline - time.monotonic()
        if rem <= 0:
            proc.kill()
            raise RuntimeError("timeout waiting for child exit")
        r, _, _ = select.select([master_fd], [], [], min(0.05, rem))
        if r:
            try:
                chunk = os.read(master_fd, 4096)
            except OSError:
                break
            if not chunk:
                break
            buf.extend(chunk)
        if proc.poll() is not None:
            # One last non-blocking drain.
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
            break

    _, stderr_bytes = proc.communicate(timeout=5)
    sys.stdout.write(json.dumps({
        "rc": proc.returncode,
        "pty_hex": bytes(buf).hex(),
        "stderr": stderr_bytes.decode("utf-8", errors="replace"),
    }))
finally:
    os.close(master_fd)
"#;

    let mut py = Command::new("python3");
    py.arg("-c").arg(harness).args(cmd_argv);
    let out = py.output().expect("spawn python3 PTY harness");
    assert!(
        out.status.success(),
        "PTY harness failed for {:?}:\n{}",
        cmd_argv,
        combined_output(&out)
    );
    let stdout_str = String::from_utf8(out.stdout).expect("UTF-8 json from PTY harness");
    let parsed = kikkoscript::json::parse(&stdout_str).expect("parse PTY harness json");
    let rc = match parsed.get("rc") {
        Some(kikkoscript::json::JsonValue::Int(n)) => *n as i32,
        other => panic!("expected integer rc from PTY harness, got {:?}", other),
    };
    let pty_hex = parsed
        .get("pty_hex")
        .and_then(|v| v.as_str())
        .expect("pty_hex string");
    let stderr_str = parsed
        .get("stderr")
        .and_then(|v| v.as_str())
        .unwrap_or("");
    let mut pty_bytes = Vec::with_capacity(pty_hex.len() / 2);
    let hb = pty_hex.as_bytes();
    for pair in hb.chunks_exact(2) {
        let hex_pair = std::str::from_utf8(pair).unwrap();
        pty_bytes.push(u8::from_str_radix(hex_pair, 16).unwrap());
    }
    Some((rc, pty_bytes, stderr_str.as_bytes().to_vec()))
}

#[cfg(unix)]
#[test]
fn pty_live_tui_receives_keystrokes_preserves_onlcr_and_clean_post_raw_read_line() {
    let dir = temp_dir("pty_tui");
    let script = dir.join("tui_e2e.kk");
    fs::write(
        &script,
        r#"use std.io.{ println, read-line, flush }
use std.term.{ with-raw-term, term-write, term-read-event }

ev-label = ev -> match ev do
    | Ev-Key (Key-Char c) -> "CHAR:" ~ c
    | Ev-Key Key-Up -> "UP"
    | Ev-Timeout -> "TIMEOUT"
    | Ev-Eof -> "EOF"
    | Ev-Resize (w, h) -> "RESIZE:" ~ to-string w ~ "x" ~ to-string h
    | _ -> "OTHER"
end

(ev1, ev2) = with-raw-term (-> do
    _ = term-write "RAW_READY\nLINE2\n"
    e1 = term-read-event 3000
    e2 = term-read-event 3000
    (ev-label e1, ev-label e2)
end)

println ("AFTER_RAW:" ~ ev1 ~ "," ~ ev2)
_ = flush ()
line = option-or "<EOF>" (read-line ())
println ("LINE:" ~ line)
"#,
    )
    .unwrap();

    let script_str = script.to_string_lossy().into_owned();

    // 1. Live `kk run --allow-term --allow-stdin` inside a real PTY.
    if let Some((rc, pty_bytes, stderr_bytes)) =
        run_pty_harness(&[kk_bin(), "run", "--allow-term", "--allow-stdin", &script_str])
    {
        let pty_text = String::from_utf8_lossy(&pty_bytes);
        assert_eq!(
            rc,
            0,
            "kk run PTY test failed (stderr: {}, pty: {:?})",
            String::from_utf8_lossy(&stderr_bytes),
            pty_text
        );
        assert!(
            pty_text.contains("RAW_READY\r\nLINE2\r\n"),
            "expected OPOST/ONLCR CRLF output, got {:?}",
            pty_text
        );
        assert!(
            pty_text.contains("AFTER_RAW:CHAR:k,UP\r\n"),
            "expected live keystrokes without deadlock/timeout, got {:?}",
            pty_text
        );
        assert!(
            pty_text.contains("LINE:clean-post-raw-line\r\n"),
            "expected clean post-raw read-line with zero stolen bytes, got {:?}",
            pty_text
        );
    }

    // 2. Standalone `kk build --allow-term` binary inside a real PTY.
    let tui_bin = dir.join("tui-bin");
    let build_term = Command::new(kk_bin())
        .args(["build", "--allow-term", "-o"])
        .arg(&tui_bin)
        .arg(&script)
        .output()
        .expect("build --allow-term");
    assert!(
        build_term.status.success(),
        "kk build --allow-term failed:\n{}",
        combined_output(&build_term)
    );
    let tui_bin_str = tui_bin.to_string_lossy().into_owned();
    if let Some((rc, pty_bytes, stderr_bytes)) = run_pty_harness(&[&tui_bin_str]) {
        let pty_text = String::from_utf8_lossy(&pty_bytes);
        assert_eq!(
            rc,
            0,
            "standalone --allow-term PTY test failed (stderr: {}, pty: {:?})",
            String::from_utf8_lossy(&stderr_bytes),
            pty_text
        );
        assert!(pty_text.contains("RAW_READY\r\nLINE2\r\n"));
        assert!(pty_text.contains("AFTER_RAW:CHAR:k,UP\r\n"));
        assert!(pty_text.contains("LINE:clean-post-raw-line\r\n"));
    }

    // 3. Default `kk build` (WITHOUT `--allow-term`) catches `Term-*` statically
    //    at build time, and `--no-typecheck` still enforces runtime denial.
    let no_term_bin = dir.join("no-term-bin");
    let build_default = Command::new(kk_bin())
        .args(["build", "-o"])
        .arg(&no_term_bin)
        .arg(&script)
        .output()
        .expect("build default cli profile");
    assert!(
        !build_default.status.success(),
        "default `kk build` must statically reject `Term-*` effects without `--allow-term`:\n{}",
        combined_output(&build_default)
    );
    assert!(
        combined_output(&build_default).contains("Term-Enter-Raw"),
        "expected static Term-Enter-Raw diagnostic, got:\n{}",
        combined_output(&build_default)
    );
    let build_default_unchecked = Command::new(kk_bin())
        .args(["build", "--no-typecheck", "-o"])
        .arg(&no_term_bin)
        .arg(&script)
        .output()
        .expect("build default cli profile with --no-typecheck");
    assert!(
        build_default_unchecked.status.success(),
        "default kk build --no-typecheck failed:\n{}",
        combined_output(&build_default_unchecked)
    );
    let run_no_term = Command::new(&no_term_bin)
        .output()
        .expect("run default cli binary");
    assert!(
        !run_no_term.status.success(),
        "default `kk build` binary must refuse `Term-*` effects without `--allow-term`:\n{}",
        combined_output(&run_no_term)
    );
    let err_out = combined_output(&run_no_term);
    assert!(
        err_out.contains("Term-Enter-Raw") || err_out.contains("Unhandled"),
        "expected unhandled Term-Enter-Raw error, got:\n{}",
        err_out
    );

    let _ = fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn pty_per_call_stdin_uses_one_byte_tty_reads_without_stealing_typeahead_from_raw_term() {
    let py_check = Command::new("python3")
        .args(["-c", "import pty, os, select, subprocess, fcntl, termios, struct"])
        .output();
    match py_check {
        Ok(o) if o.status.success() => {}
        _ => {
            eprintln!("skipping PTY typeahead test: python3 or pty module unavailable");
            return;
        }
    }

    let dir = temp_dir("pty_tty_one_byte");
    let script = dir.join("typeahead.kk");
    fs::write(
        &script,
        r#"use std.io.{ println, read-line, flush }
use std.term.{ with-raw-term, term-read-event }

println "PROMPT_READY"
_ = flush ()
line = option-or "<EOF>" (read-line ())
ev = with-raw-term (-> match term-read-event 3000 do
    | Ev-Key (Key-Char c) -> "CHAR:" ~ c
    | Ev-Timeout -> "TIMEOUT"
    | Ev-Eof -> "EOF"
    | _ -> "OTHER"
end)
println ("RESULT:" ~ line ~ "|" ~ ev)
"#,
    )
    .unwrap();

    // Disable ICANON on slave PTY before spawn so a single write of
    // `b"typed-line\nk"` is immediately available as 12 bytes to any `read(2)`.
    // Only 1-byte TTY reads in `PerCallStdin::fill_buf` stop at `\n` and leave
    // `'k'` in the kernel PTY queue for `PosixTermDriver::read_event`.
    let harness = r#"
import fcntl, json, os, pty, select, struct, subprocess, sys, termios, time

argv = sys.argv[1:]
master_fd, slave_fd = pty.openpty()
try:
    fcntl.ioctl(slave_fd, termios.TIOCSWINSZ, struct.pack("HHHH", 24, 80, 0, 0))
    attrs = termios.tcgetattr(slave_fd)
    attrs[3] = attrs[3] & ~(termios.ICANON | termios.ECHO)
    attrs[6][termios.VMIN] = 1
    attrs[6][termios.VTIME] = 0
    termios.tcsetattr(slave_fd, termios.TCSANOW, attrs)
    proc = subprocess.Popen(
        argv,
        stdin=slave_fd,
        stdout=slave_fd,
        stderr=subprocess.PIPE,
        close_fds=True,
        start_new_session=True,
    )
finally:
    os.close(slave_fd)

buf = bytearray()
deadline = time.monotonic() + 15.0

def read_until(marker, stage):
    while marker not in buf:
        rem = deadline - time.monotonic()
        if rem <= 0:
            proc.kill()
            raise RuntimeError(f"timeout waiting for {stage}; captured={bytes(buf)!r}")
        r, _, _ = select.select([master_fd], [], [], min(0.1, rem))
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
        _, err = proc.communicate(timeout=3)
        raise RuntimeError(
            f"missing marker {marker!r} at {stage}; rc={proc.returncode}; captured={bytes(buf)!r}; stderr={err!r}"
        )

try:
    read_until(b"PROMPT_READY\r\n", "prompt_ready")
    # Single write delivers line + trailing raw keystroke `'k'` together.
    os.write(master_fd, b"typed-line\nk")
    read_until(b"RESULT:typed-line|CHAR:k\r\n", "typeahead_preserved")
    _, stderr_bytes = proc.communicate(timeout=5)
    sys.stdout.write(json.dumps({
        "rc": proc.returncode,
        "stderr": stderr_bytes.decode("utf-8", errors="replace"),
    }))
finally:
    os.close(master_fd)
"#;

    let run_case = |argv: &[&str]| {
        let out = Command::new("python3")
            .arg("-c")
            .arg(harness)
            .args(argv)
            .output()
            .expect("spawn python3 typeahead PTY harness");
        assert!(
            out.status.success(),
            "typeahead PTY harness failed for {:?}:\n{}",
            argv,
            combined_output(&out)
        );
        let parsed =
            kikkoscript::json::parse(std::str::from_utf8(&out.stdout).unwrap()).unwrap();
        let rc = match parsed.get("rc") {
            Some(kikkoscript::json::JsonValue::Int(n)) => *n,
            other => panic!("unexpected rc: {:?}", other),
        };
        assert_eq!(rc, 0, "expected exit code 0 for {:?}", argv);
    };

    let script_str = script.to_string_lossy().into_owned();
    run_case(&[kk_bin(), "run", "--allow-term", "--allow-stdin", &script_str]);

    let tui_bin = dir.join("typeahead-bin");
    let built = Command::new(kk_bin())
        .args(["build", "--allow-term", "-o"])
        .arg(&tui_bin)
        .arg(&script)
        .output()
        .expect("build typeahead binary");
    assert!(
        built.status.success(),
        "kk build --allow-term failed:\n{}",
        combined_output(&built)
    );
    let tui_bin_str = tui_bin.to_string_lossy().into_owned();
    run_case(&[&tui_bin_str]);

    let _ = fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn multifile_umibudo_dir_lookup_passes_check_test_run_and_standalone_build() {
    let env_bin = find_program(&["env", "/usr/bin/env", "/bin/env"]).expect("env binary");
    let base = temp_dir("dir_lookup_parity");
    let pkg = base.join("kikko-mini");
    let repo = base.join("repo");
    let out_run = base.join("out_run");
    let out_build = base.join("out_build");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::create_dir_all(pkg.join("tests")).unwrap();
    fs::create_dir_all(&repo).unwrap();
    fs::create_dir_all(&out_run).unwrap();
    fs::create_dir_all(&out_build).unwrap();

    fs::write(repo.join("seed.txt"), "kikko-seed-payload").unwrap();
    fs::write(repo.join("oversized.txt"), "x".repeat(70_000)).unwrap();

    fs::write(
        pkg.join("Umibudo.toml"),
        format!(
            r#"[package]
name = "kikko-mini"
version = "0.1.0"
edition = "2026"

[build]
profile = "cli"
forbid-root = true
allow-ro-dir = true
allow-rw-dir = true
allow-exec = ["{env}"]
allow-exec-env = ["PATH", "LC_ALL"]
max-io-bytes = 65536
"#,
            env = env_bin
        ),
    )
    .unwrap();

    fs::write(
        pkg.join("src/planner.kk"),
        format!(
            r#"@pub {{ render-plan, run-plan }}
use std.os.{{
    dir-cap, dir-caps, dir-path, dir-read-file, default-write-opts, dir-write-bytes-opts,
    exec-proc, default-proc
}}

render-plan :: String -> String -> String
render-plan = tag seed -> tag ~ ":" ~ seed

run-plan :: String -> Result[String, String] can (Dir-Lookup, Dir-Caps, Dir-Path-Query, Dir-Read-File, Dir-Write-Bytes, Dir-Write-Bytes-Sync, Exec-Proc)
run-plan = tag -> do
    caps = dir-caps ()
    match dir-cap "repo" do
        | Err e -> Err e
        | Ok repo -> match dir-cap "out" do
            | Err e -> Err e
            | Ok out -> match dir-read-file repo "seed.txt" do
                | Err e -> Err e
                | Ok seed -> match dir-path repo do
                    | Err e -> Err e
                    | Ok repo-path -> do
                        ;; Verify max-io-bytes cap rejects 70 KiB file when capped at 64 KiB.
                        big-capped = is-err (dir-read-file repo "oversized.txt")
                        env-ok = match exec-proc (Proc-Req {{
                            ..default-proc,
                            argv = ["{env}"],
                            cwd = Some (Cwd-Path repo-path),
                            env = Some {{ "LC_ALL" "C" }},
                        }}) do
                            | Ok p -> match bytes-to-str p.stdout do
                                | Ok txt -> str-contains "LC_ALL=C" txt and str-contains "PATH=" txt
                                | Err _ -> false
                            end
                            | Err _ -> false
                        end
                        path-override-denied = match exec-proc (Proc-Req {{
                            ..default-proc,
                            argv = ["{env}"],
                            cwd = Some (Cwd-Path repo-path),
                            env = Some {{ "PATH" "/tmp/kk-denied-path" }},
                        }}) do
                            | Err (Proc-Denied _) -> true
                            | _ -> false
                        end
                        body = render-plan tag seed ~ "|caps=" ~ str-join "," caps ~ "|big=" ~ to-string big-capped ~ "|env=" ~ to-string (env-ok and path-override-denied)
                        match dir-write-bytes-opts (Write-Opts {{ ..default-write-opts, sync = true }}) out "plan.txt" (bytes-from-str body) do
                            | Err e -> Err e
                            | Ok () -> Ok body
                        end
                    end
                end
            end
        end
    end
end
"#,
            env = env_bin
        ),
    )
    .unwrap();

    fs::write(
        pkg.join("src/main.kk"),
        r#"use planner.{ run-plan }
use std.io.{ println, eprintln, exit }
use std.os.{ args }

tag = match args () do
    | ["--tag", t] -> t
    | _ -> "default"
end

match run-plan tag do
    | Ok summary -> println summary
    | Err msg -> do
        eprintln msg
        exit 1
    end
end
"#,
    )
    .unwrap();

    fs::write(
        pkg.join("tests/planner_test.kk"),
        r#"use planner.{ render-plan }
use std.os.{ dir-cap, dir-caps, dir-read-file }

assert-eq (render-plan "v1" "abc") "v1:abc"

;; Mock `Dir-Lookup` and `Dir-Caps` offline via `on-effect` with zero host FS grants.
mocked = do
    on-effect k do
        | Dir-Caps () -> k.resume ["out", "repo"]
        | Dir-Lookup "repo" -> k.resume (Err "mock-denied-repo")
        | Dir-Lookup name -> k.resume (Err ("missing:" ~ name))
        | Dir-Read-File _ -> k.resume (Ok "unused")
    end
    (dir-caps (), dir-cap "repo", dir-cap "other")
end

assert-eq mocked (["out", "repo"], Err "mock-denied-repo", Err "missing:other")
"#,
    )
    .unwrap();

    // 1. `kk check` succeeds identically with zero ambient `--ro-dir`/`--rw-dir` globals.
    let check_out = Command::new(kk_bin())
        .args(["check", "--tests"])
        .arg(&pkg)
        .output()
        .expect("kk check");
    assert!(
        check_out.status.success(),
        "kk check failed on Dir-Lookup package:\n{}",
        combined_output(&check_out)
    );

    // 2. `kk test` passes offline using `on-effect` mocking `Dir-Lookup`.
    let test_out = Command::new(kk_bin())
        .arg("test")
        .arg(&pkg)
        .output()
        .expect("kk test");
    assert!(
        test_out.status.success(),
        "kk test failed on Dir-Lookup package:\n{}",
        combined_output(&test_out)
    );

    // 3. `kk run --forbid-root --ro-dir ... --rw-dir ... --max-io-bytes=65536` runs cleanly.
    let run_out = Command::new(kk_bin())
        .args([
            "run",
            "--forbid-root",
            &format!("--ro-dir=repo={}", repo.display()),
            &format!("--rw-dir=out={}", out_run.display()),
            &format!("--allow-exec={}", env_bin),
            "--allow-exec-env=PATH,LC_ALL",
            "--max-io-bytes=65536",
        ])
        .arg(&pkg)
        .args(["--", "--tag", "run-mode"])
        .output()
        .expect("kk run");
    assert!(
        run_out.status.success(),
        "kk run failed:\n{}",
        combined_output(&run_out)
    );
    let expected_run = "run-mode:kikko-seed-payload|caps=out,repo|big=true|env=true";
    assert_eq!(String::from_utf8_lossy(&run_out.stdout).trim(), expected_run);
    assert_eq!(
        fs::read_to_string(out_run.join("plan.txt")).unwrap(),
        expected_run
    );

    // 4. `kk build --trust-manifest-caps` produces standalone binary supporting runtime
    //    `--ro-dir`/`--rw-dir`, `--forbid-root`, `allow-exec-env` overlay, and `max-io-bytes`.
    let trusted_bin = base.join("kikko-mini-bin");
    let build_out = Command::new(kk_bin())
        .args(["build", "--trust-manifest-caps", "-o"])
        .arg(&trusted_bin)
        .arg(&pkg)
        .output()
        .expect("kk build --trust-manifest-caps");
    assert!(
        build_out.status.success(),
        "kk build --trust-manifest-caps failed:\n{}",
        combined_output(&build_out)
    );

    let bin_run = Command::new(&trusted_bin)
        .args([
            "--ro-dir",
            &format!("repo={}", repo.display()),
            &format!("--rw-dir=out={}", out_build.display()),
            "--tag",
            "build-mode",
        ])
        .output()
        .expect("run standalone binary with runtime dir caps");
    assert!(
        bin_run.status.success(),
        "standalone binary run failed:\n{}",
        combined_output(&bin_run)
    );
    let expected_build = "build-mode:kikko-seed-payload|caps=out,repo|big=true|env=true";
    assert_eq!(
        String::from_utf8_lossy(&bin_run.stdout).trim(),
        expected_build
    );
    assert_eq!(
        fs::read_to_string(out_build.join("plan.txt")).unwrap(),
        expected_build
    );

    // 4b. Invoking dir-cap-enabled standalone binary with ZERO runtime `--ro-dir`/`--rw-dir`
    //     args MUST still have `Dir-Caps`/`Dir-Lookup` handlers installed (returning clean
    //     `Unknown directory capability 'repo'` instead of crashing with `Unhandled effect`).
    let zero_dirs_run = Command::new(&trusted_bin)
        .output()
        .expect("run standalone binary with zero dir caps");
    assert!(!zero_dirs_run.status.success());
    let zero_dirs_out = combined_output(&zero_dirs_run);
    assert!(
        zero_dirs_out.contains("Unknown directory capability 'repo'")
            && !zero_dirs_out.contains("Unhandled effect"),
        "expected clean Unknown directory capability error without Unhandled effect, got:\n{}",
        zero_dirs_out
    );

    // 4c. Relative intermediate symlink `--ro-dir=repo=sym_link/sub` MUST be rejected
    //     by both `kk run` and standalone binaries.
    {
        use std::os::unix::fs::symlink;
        let real_sub = repo.join("sub");
        fs::create_dir_all(&real_sub).unwrap();
        let sym_link = base.join("sym_link");
        symlink(&repo, &sym_link).unwrap();

        let rel_run = Command::new(kk_bin())
            .current_dir(&base)
            .args([
                "run",
                "--ro-dir=repo=sym_link/sub",
                &format!("--rw-dir=out={}", out_run.display()),
            ])
            .arg(&pkg)
            .output()
            .expect("kk run with relative intermediate symlink");
        assert!(
            !rel_run.status.success(),
            "kk run must reject relative intermediate symlink in --ro-dir:\n{}",
            combined_output(&rel_run)
        );
        assert!(
            combined_output(&rel_run).contains("symlink"),
            "expected symlink error from kk run, got:\n{}",
            combined_output(&rel_run)
        );

        let rel_bin = Command::new(&trusted_bin)
            .current_dir(&base)
            .args(["--ro-dir=repo=sym_link/sub"])
            .output()
            .expect("standalone binary with relative intermediate symlink");
        assert!(
            !rel_bin.status.success(),
            "standalone binary must reject relative intermediate symlink in --ro-dir:\n{}",
            combined_output(&rel_bin)
        );
        assert!(
            combined_output(&rel_bin).contains("symlink"),
            "expected symlink error from standalone binary, got:\n{}",
            combined_output(&rel_bin)
        );
    }

    // 5. Building WITHOUT `--trust-manifest-caps` ignores manifest `allow-ro-dir`/`allow-rw-dir`
    //    and `allow-exec`, catching disallowed dir/exec effects statically at build time, while
    //    `--no-typecheck` still enforces runtime denial.
    let untrusted_bin = base.join("kikko-mini-untrusted");
    let build_untrusted = Command::new(kk_bin())
        .args(["build", "-o"])
        .arg(&untrusted_bin)
        .arg(&pkg)
        .output()
        .expect("kk build without --trust-manifest-caps");
    assert!(
        !build_untrusted.status.success(),
        "untrusted kk build must statically reject manifest-only dir-cap / exec grants:\n{}",
        combined_output(&build_untrusted)
    );
    assert!(
        combined_output(&build_untrusted).contains("Dir-Lookup")
            || combined_output(&build_untrusted).contains("Dir-Caps"),
        "expected static Dir-* diagnostic, got:\n{}",
        combined_output(&build_untrusted)
    );
    let build_untrusted_unchecked = Command::new(kk_bin())
        .args(["build", "--no-typecheck", "-o"])
        .arg(&untrusted_bin)
        .arg(&pkg)
        .output()
        .expect("kk build --no-typecheck without --trust-manifest-caps");
    assert!(
        build_untrusted_unchecked.status.success(),
        "untrusted kk build --no-typecheck failed:\n{}",
        combined_output(&build_untrusted_unchecked)
    );
    let run_untrusted = Command::new(&untrusted_bin)
        .args([&format!("--ro-dir=repo={}", repo.display())])
        .output()
        .expect("run untrusted standalone binary");
    assert!(
        !run_untrusted.status.success(),
        "untrusted standalone binary must NOT have manifest dir-cap / exec grants:\n{}",
        combined_output(&run_untrusted)
    );

    // 6. Verify `--emit-rust` with full capability parity emits expected builder wiring.
    let emitted_rs = base.join("kikko-mini.rs");
    let emit_res = Command::new(kk_bin())
        .args(["build", "--trust-manifest-caps", "--emit-rust", "-o"])
        .arg(&emitted_rs)
        .arg(&pkg)
        .output()
        .expect("kk build --emit-rust");
    assert!(
        emit_res.status.success(),
        "kk build --emit-rust failed:\n{}",
        combined_output(&emit_res)
    );
    let rs_src = fs::read_to_string(&emitted_rs).unwrap();
    assert!(rs_src.contains("current_os_all_uids()"));
    assert!(rs_src.contains("struct PerCallStdin"));
    assert!(!rs_src.contains("stdin.lock()"));
    assert!(!rs_src.contains(".with_posix_term()"));
    assert!(rs_src.contains("fn peel_dir_caps("));
    assert!(rs_src.contains("host = host.with_dir_cap_handlers();"));
    assert!(rs_src.contains("if stdin.is_terminal() { 1 } else { 8192 }"));
    assert!(rs_src.contains(".with_exec_env_allowlist([\"LC_ALL\", \"PATH\"])"));
    assert!(rs_src.contains(".with_exec_max_output_bytes(65536)"));
    assert!(rs_src.contains(".with_stdin_max_bytes(&mut stdin_reader, 65536)"));
    assert!(rs_src.contains(".with_ro_dir_max_bytes(name, &dir, 65536)"));
    assert!(rs_src.contains(".with_rw_dir_max_bytes(name, &dir, 65536, 65536)"));

    let _ = fs::remove_dir_all(&base);
}

#[cfg(unix)]
#[test]
fn kk_run_sandbox_rejects_privileged_flags_and_allows_ro_dir_end_to_end() {
    let base = temp_dir("sandbox_matrix");
    let ro = base.join("ro");
    let rw = base.join("rw");
    fs::create_dir_all(&ro).unwrap();
    fs::create_dir_all(&rw).unwrap();
    fs::write(ro.join("msg.txt"), "sandbox-ro-ok").unwrap();

    let script = base.join("read_ro.kk");
    fs::write(
        &script,
        r#"use std.os.{ dir-cap, dir-read-file }
repo = ok-unwrap (dir-cap "repo")
ok-unwrap (dir-read-file repo "msg.txt")
"#,
    )
    .unwrap();

    // `--sandbox` + `--ro-dir` succeeds cleanly.
    let ok_out = Command::new(kk_bin())
        .args([
            "run",
            "--sandbox",
            &format!("--ro-dir=repo={}", ro.display()),
        ])
        .arg(&script)
        .output()
        .expect("kk run --sandbox --ro-dir");
    assert!(
        ok_out.status.success(),
        "--sandbox --ro-dir must succeed:\n{}",
        combined_output(&ok_out)
    );
    assert!(String::from_utf8_lossy(&ok_out.stdout).contains("sandbox-ro-ok"));

    // Every privileged capability flag must be rejected immediately with `--sandbox`.
    let rw_arg = format!("--rw-dir=out={}", rw.display());
    let mk_arg = format!("--allow-mktemp={}", rw.display());
    let forbidden: &[&[&str]] = &[
        &["--allow-shell"],
        &["--allow-exec=cat"],
        &["--allow-exec-interactive=less"],
        &["--allow-exec-env=LC_ALL"],
        &["--allow-exec-env-override=CARGO_TARGET_DIR"],
        &[&rw_arg],
        &[&mk_arg],
        &["--allow-tcp=127.0.0.1:443"],
        &["--allow-env=HOME"],
        &["--allow-term"],
        &["--allow-csprng"],
        &["--allow-uid"],
        &["--allow-pid"],
        &["--allow-cwd"],
        &["--allow-which"],
        &["--allow-clock"],
        &["--allow-par"],
    ];
    for extra in forbidden {
        let out = Command::new(kk_bin())
            .args(["run", "--sandbox"])
            .args(*extra)
            .arg(&script)
            .output()
            .expect("spawn kk");
        assert!(
            !out.status.success(),
            "`kk run --sandbox {:?}` unexpectedly succeeded:\n{}",
            extra,
            combined_output(&out)
        );
        assert!(
            combined_output(&out).contains("Cannot combine `--sandbox`"),
            "expected `--sandbox` conflict error for {:?}, got:\n{}",
            extra,
            combined_output(&out)
        );
    }

    // Budget ceiling escalations under `--sandbox` must be rejected end-to-end.
    let over_io = format!("--max-io-bytes={}", kikkoscript::SANDBOX_MAX_READ_BYTES + 1);
    let over_mem = format!("--memory-budget={}", kikkoscript::SANDBOX_MEMORY_BUDGET + 1);
    let over_frames = format!("--max-frames={}", kikkoscript::SANDBOX_MAX_FRAMES + 1);
    for over_flag in [
        over_io.as_str(),
        "--step-budget=5000001",
        over_mem.as_str(),
        over_frames.as_str(),
    ] {
        let out = Command::new(kk_bin())
            .args(["run", "--sandbox", over_flag])
            .arg(&script)
            .output()
            .expect("spawn kk");
        assert!(
            !out.status.success(),
            "`kk run --sandbox {}` unexpectedly succeeded:\n{}",
            over_flag,
            combined_output(&out)
        );
        assert!(
            combined_output(&out).contains("sandbox ceiling"),
            "expected sandbox ceiling error for {}, got:\n{}",
            over_flag,
            combined_output(&out)
        );
    }

    // Tier 1 hard-forbidden `--allow-exec-env` and `--allow-exec-env-override`
    // keys fail closed on `kk run` end-to-end.
    for bad_key in [
        "LD_PRELOAD",
        "PROMPT_COMMAND",
        "RESOLV_HOST_CONF",
        "GIT_SSH_COMMAND",
        "GLIBC_TUNABLES",
        "KK_CACHE_DIR",
        "CARGO_BUILD_RUSTC_WRAPPER",
        "CARGO_BUILD_RUSTFLAGS",
        "NODE_OPTIONS",
        "PYTHONSTARTUP",
        "RUSTC_WRAPPER",
        "RUSTDOC",
        "OPENSSL_CONF",
        "PAGER",
        "EDITOR",
        "SHELL",
        "NIX_USER_CONF_FILES",
        "GIT_TRACE",
    ] {
        for flag in ["--allow-exec-env", "--allow-exec-env-override"] {
            let out = Command::new(kk_bin())
                .args(["run", &format!("{}={}", flag, bad_key)])
                .arg(&script)
                .output()
                .expect("spawn kk");
            assert!(
                !out.status.success(),
                "`kk run {}={}` unexpectedly succeeded:\n{}",
                flag,
                bad_key,
                combined_output(&out)
            );
            assert!(
                combined_output(&out).contains("Forbidden subprocess environment key"),
                "expected forbidden exec-env error for {}={}, got:\n{}",
                flag,
                bad_key,
                combined_output(&out)
            );
        }
    }

    let _ = fs::remove_dir_all(&base);
}

#[cfg(unix)]
#[test]
fn pty_read_event_before_raw_and_blocked_reader_teardown_never_deadlock() {
    let py_check = Command::new("python3")
        .args(["-c", "import pty, os, select, subprocess, fcntl, termios, struct"])
        .output();
    match py_check {
        Ok(o) if o.status.success() => {}
        _ => {
            eprintln!("skipping PTY teardown regression test: python3 or pty module unavailable");
            return;
        }
    }

    let dir = temp_dir("pty_r1_a_h1");

    // 1. Calling `term-read-event 0` before `Term-Enter-Raw ()` on a live PTY
    //    must fail fast instead of spawning `kk-term-stdin` on a canonical TTY,
    //    and leave the PTY in cooked canonical mode with zero deadlock.
    let pre_raw_script = dir.join("pre_raw_read.kk");
    fs::write(
        &pre_raw_script,
        r#"use std.term.{ term-read-event, with-raw-term }

_ = term-read-event 0
with-raw-term (-> ())
"#,
    )
    .unwrap();

    // 2. Subsequent normal `with-raw-term` (`Term-Enter-Raw ()` -> `Term-Exit-Raw ()`)
    //    on the same PTY succeeds cleanly and restores canonical termios flags.
    let raw_roundtrip_script = dir.join("raw_roundtrip.kk");
    fs::write(
        &raw_roundtrip_script,
        r#"use std.io.{ println }
use std.term.{ with-raw-term, term-read-event }

_ = with-raw-term (-> term-read-event 20)
println "RAW_ROUNDTRIP_OK"
"#,
    )
    .unwrap();

    // 3. Even if a child process alters PTY mode to blocking `min 1 time 0`
    //    while `kk-term-stdin` is active inside `with-raw-term`, bounded reader
    //    teardown (`<= 300 ms`) prevents deadlock and restores `stty` unconditionally.
    let stty_bin = find_program(&[
        "/bin/stty",
        "/usr/bin/stty",
        "/run/current-system/sw/bin/stty",
        "stty",
    ]);
    let sabotaged_script = dir.join("sabotaged_raw.kk");
    if let Some(ref stty_path) = stty_bin {
        fs::write(
            &sabotaged_script,
            format!(
                r#"use std.io.{{ println }}
use std.os.{{ exec-interactive, default-interactive-proc, sleep-ms }}
use std.term.{{ with-raw-term, term-read-event }}

stty-rc = with-raw-term (-> do
    _ = term-read-event 20
    rc = exec-interactive (Interactive-Proc-Req {{
        ..default-interactive-proc,
        argv = ["{stty}", "-icanon", "-echo", "-isig", "min", "1", "time", "0"],
    }})
    _ = sleep-ms 150
    rc
end)
match stty-rc do
    | Ok 0 -> println "SABOTAGED_EXIT_OK"
    | Ok n -> println ("SABOTAGED_BAD_CODE:" ~ to-string n)
    | Err _ -> println "SABOTAGED_PROC_ERR"
end
"#,
                stty = stty_path
            ),
        )
        .unwrap();
    }

    let harness = r#"
import fcntl, json, os, pty, select, struct, subprocess, sys, termios, time

kk_bin = sys.argv[1]
pre_raw_script = sys.argv[2]
raw_roundtrip_script = sys.argv[3]
stty_bin = sys.argv[4]
sabotaged_script = sys.argv[5]

master_fd, slave_fd = pty.openpty()

def run_on_pty(argv, timeout_s=8.0):
    proc = subprocess.Popen(
        argv,
        stdin=slave_fd,
        stdout=slave_fd,
        stderr=subprocess.PIPE,
        close_fds=True,
        start_new_session=True,
    )
    buf = bytearray()
    t0 = time.monotonic()
    deadline = t0 + timeout_s
    while True:
        rem = deadline - time.monotonic()
        if rem <= 0:
            proc.kill()
            _, err = proc.communicate(timeout=3)
            raise RuntimeError(
                f"deadlock/timeout running {argv!r}; captured={bytes(buf)!r}; stderr={err!r}"
            )
        r, _, _ = select.select([master_fd], [], [], min(0.05, rem))
        if r:
            try:
                chunk = os.read(master_fd, 4096)
            except OSError:
                chunk = b""
            if chunk:
                buf.extend(chunk)
        if proc.poll() is not None:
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
            break
    _, stderr_bytes = proc.communicate(timeout=3)
    lflag = termios.tcgetattr(slave_fd)[3]
    cooked_ok = bool(
        (lflag & termios.ICANON)
        and (lflag & termios.ECHO)
        and (lflag & termios.ISIG)
    )
    return {
        "rc": proc.returncode,
        "elapsed_ms": int((time.monotonic() - t0) * 1000),
        "pty": bytes(buf).decode("utf-8", errors="replace"),
        "stderr": stderr_bytes.decode("utf-8", errors="replace"),
        "cooked_ok": cooked_ok,
    }

try:
    fcntl.ioctl(slave_fd, termios.TIOCSWINSZ, struct.pack("HHHH", 24, 80, 0, 0))
    res = {}
    res["pre_raw"] = run_on_pty([kk_bin, "run", "--allow-term", pre_raw_script])
    res["roundtrip"] = run_on_pty([kk_bin, "run", "--allow-term", raw_roundtrip_script])
    if stty_bin:
        res["sabotaged"] = run_on_pty([
            kk_bin,
            "run",
            "--allow-term",
            "--allow-clock",
            f"--allow-exec-interactive={stty_bin}",
            sabotaged_script,
        ])
    sys.stdout.write(json.dumps(res))
finally:
    os.close(slave_fd)
    os.close(master_fd)
"#;

    let out = Command::new("python3")
        .arg("-c")
        .arg(harness)
        .arg(kk_bin())
        .arg(&pre_raw_script)
        .arg(&raw_roundtrip_script)
        .arg(stty_bin.as_deref().unwrap_or(""))
        .arg(&sabotaged_script)
        .output()
        .expect("spawn python3 PTY teardown harness");
    assert!(
        out.status.success(),
        "PTY teardown harness failed:\n{}",
        combined_output(&out)
    );

    let parsed = kikkoscript::json::parse(
        std::str::from_utf8(&out.stdout).expect("UTF-8 json from PTY teardown harness"),
    )
    .expect("parse PTY teardown harness json");

    let pre_raw = parsed.get("pre_raw").expect("pre_raw result");
    let pre_rc = match pre_raw.get("rc") {
        Some(kikkoscript::json::JsonValue::Int(n)) => *n,
        other => panic!("unexpected pre_raw rc: {:?}", other),
    };
    assert_ne!(
        pre_rc, 0,
        "term-read-event before term-enter-raw on TTY must fail cleanly"
    );
    let pre_stderr = pre_raw.get("stderr").and_then(|v| v.as_str()).unwrap_or("");
    assert!(
        pre_stderr.contains("Term-Read-Event on a TTY requires Term-Enter-Raw first"),
        "expected raw-mode precondition error, got stderr: {:?}",
        pre_stderr
    );
    assert_eq!(
        pre_raw.get("cooked_ok"),
        Some(&kikkoscript::json::JsonValue::Bool(true)),
        "PTY must remain cooked (ICANON | ECHO | ISIG) after pre-raw error"
    );

    let roundtrip = parsed.get("roundtrip").expect("roundtrip result");
    assert_eq!(
        roundtrip.get("rc"),
        Some(&kikkoscript::json::JsonValue::Int(0)),
        "subsequent with-raw-term roundtrip failed: {:?}",
        roundtrip
    );
    assert!(
        roundtrip
            .get("pty")
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .contains("RAW_ROUNDTRIP_OK\r\n"),
        "expected RAW_ROUNDTRIP_OK in PTY output: {:?}",
        roundtrip
    );
    assert_eq!(
        roundtrip.get("cooked_ok"),
        Some(&kikkoscript::json::JsonValue::Bool(true)),
        "PTY must be restored to cooked mode after with-raw-term"
    );

    if stty_bin.is_some() {
        let sabotaged = parsed.get("sabotaged").expect("sabotaged result");
        assert_eq!(
            sabotaged.get("rc"),
            Some(&kikkoscript::json::JsonValue::Int(0)),
            "sabotaged raw teardown must exit 0 without deadlock: {:?}",
            sabotaged
        );
        assert!(
            sabotaged
                .get("pty")
                .and_then(|v| v.as_str())
                .unwrap_or("")
                .contains("SABOTAGED_EXIT_OK\r\n"),
            "expected SABOTAGED_EXIT_OK in PTY output: {:?}",
            sabotaged
        );
        assert_eq!(
            sabotaged.get("cooked_ok"),
            Some(&kikkoscript::json::JsonValue::Bool(true)),
            "PTY must be restored to cooked mode (ICANON | ECHO | ISIG) even when reader timed out"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
