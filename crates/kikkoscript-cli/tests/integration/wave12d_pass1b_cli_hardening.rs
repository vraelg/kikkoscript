//! Wave 12D Pass 1B CLI hardening, capability parity, cache UX, and module
//! discovery end-to-end regression tests.

#![forbid(unsafe_code)]

use std::{
    fs,
    io::Write as _,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
    sync::atomic::{AtomicUsize, Ordering},
    time::Instant,
};

use kikkoscript::json::{self, JsonValue as Json};
use kikkoscript_cli::decode_lsp_messages;

static COUNTER: AtomicUsize = AtomicUsize::new(0);

fn kk_bin() -> &'static str {
    env!("CARGO_BIN_EXE_kk")
}

fn kk() -> Command {
    Command::new(kk_bin())
}

fn temp_dir(label: &str) -> PathBuf {
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "kk_wave12d_p1b_{}_{}_{}",
        label,
        std::process::id(),
        id
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn combined_output(out: &Output) -> String {
    format!(
        "status={:?}\nstdout:\n{}\nstderr:\n{}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn frame_lsp(body: &str) -> Vec<u8> {
    format!("Content-Length: {}\r\n\r\n{}", body.len(), body).into_bytes()
}

fn json_str(s: &str) -> String {
    json::stringify(&Json::Str(s.to_string()))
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
fn kk2_p0_01_standalone_sentinel_fails_closed_when_trailer_stripped() {
    let dir = temp_dir("sentinel_fail_closed");
    let script = dir.join("pure_app.kk");
    fs::write(
        &script,
        "use std.io.{ println }\nprintln \"standalone-ok\"\n",
    )
    .unwrap();

    let bin_path = dir.join("pure-app-bin");
    let build = kk()
        .args(["build", "--profile=pure", "-o"])
        .arg(&bin_path)
        .arg(&script)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "pure standalone build must succeed:\n{}",
        combined_output(&build)
    );

    // Intact standalone binary runs its embedded bytecode cleanly.
    let ok_run = Command::new(&bin_path).output().unwrap();
    assert!(
        ok_run.status.success(),
        "intact standalone binary must succeed:\n{}",
        combined_output(&ok_run)
    );
    assert_eq!(String::from_utf8_lossy(&ok_run.stdout), "standalone-ok\n");

    // Simulate `strip` or truncation removing the trailing `KKBEXEC2` overlay.
    let mut stripped_bytes = fs::read(&bin_path).unwrap();
    assert!(stripped_bytes.len() > 128);
    stripped_bytes.truncate(stripped_bytes.len() - 64);
    let stripped_path = dir.join("pure-app-stripped");
    fs::write(&stripped_path, &stripped_bytes).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&stripped_path, fs::Permissions::from_mode(0o755)).unwrap();
    }

    // Attempt to trick the stripped binary into falling back to `kk run --allow-shell`.
    let attack_script = dir.join("pwn.kk");
    fs::write(
        &attack_script,
        "use std.io.{ println }\nprintln \"CLI-FALLBACK-LEAK\"\n",
    )
    .unwrap();
    let attack = Command::new(&stripped_path)
        .args(["run", "--allow-shell"])
        .arg(&attack_script)
        .output()
        .unwrap();
    assert_eq!(
        attack.status.code(),
        Some(1),
        "stripped standalone binary must exit 1:\n{}",
        combined_output(&attack)
    );
    assert!(
        attack.stdout.is_empty(),
        "stripped standalone binary must never execute CLI subcommands:\n{}",
        combined_output(&attack)
    );
    let stderr = String::from_utf8_lossy(&attack.stderr);
    assert!(
        stderr.contains("refusing to fall back"),
        "expected fail-closed sentinel diagnostic, got:\n{}",
        stderr
    );

    // Also verify `--version` does not fall through to the `kk` CLI.
    let ver = Command::new(&stripped_path)
        .arg("--version")
        .output()
        .unwrap();
    assert_eq!(ver.status.code(), Some(1));
    assert!(ver.stdout.is_empty());

    let _ = fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn kk2_p0_02_and_p1_04_two_tier_exec_env_and_relative_allow_exec_rejection() {
    let dir = temp_dir("two_tier_env_and_rel_exec");
    let env_bin = find_program(&["env", "/usr/bin/env", "/bin/env"]).expect("env binary");
    let probe = dir.join("env_probe.kk");
    fs::write(
        &probe,
        format!(
            r#"
use std.io.{{ println }}
use std.os.{{ exec-proc, default-proc }}

match exec-proc (Proc-Req {{ ..default-proc, argv = ["{env_bin}"] }}) do
    | Ok p -> println (ok-unwrap (bytes-to-str p.stdout))
    | Err _ -> println "ERR"
end
"#
        ),
    )
    .unwrap();

    // Tier 2 operational keys (`CARGO_TARGET_DIR`, `NIX_CONFIG`, `PATH`) are accepted
    // when explicitly allowlisted and forwarded to the child while un-allowlisted keys stay scrubbed.
    let ok_run = kk()
        .env("CARGO_TARGET_DIR", "/tmp/kk-target-dir-sentinel")
        .env("SECRET_UNLISTED", "must-not-leak")
        .args([
            "run",
            &format!("--allow-exec={}", env_bin),
            "--allow-exec-env=CARGO_TARGET_DIR,NIX_CONFIG",
        ])
        .arg(&probe)
        .output()
        .unwrap();
    assert!(
        ok_run.status.success(),
        "operational --allow-exec-env must succeed:\n{}",
        combined_output(&ok_run)
    );
    let out_str = String::from_utf8_lossy(&ok_run.stdout);
    assert!(
        out_str.contains("CARGO_TARGET_DIR=/tmp/kk-target-dir-sentinel"),
        "expected CARGO_TARGET_DIR forwarded:\n{}",
        out_str
    );
    assert!(
        !out_str.contains("SECRET_UNLISTED"),
        "unlisted ambient env must remain scrubbed:\n{}",
        out_str
    );

    // Tier 1 hard-forbidden keys are rejected on both `--allow-exec-env` and
    // `--allow-exec-env-override` across `kk run` and `kk build`.
    for bad_key in [
        "PAGER",
        "EDITOR",
        "SHELL",
        "RUSTDOC",
        "CARGO_BUILD_RUSTFLAGS",
        "GIT_SSH_COMMAND",
        "NIX_USER_CONF_FILES",
        "GIT_TRACE",
        "CARGO_BUILD_RUSTC_WRAPPER",
        "GLIBC_TUNABLES",
        "KK_CACHE_DIR",
        "LD_PRELOAD",
    ] {
        for flag in ["--allow-exec-env", "--allow-exec-env-override"] {
            let run_err = kk()
                .args(["run", &format!("{}={}", flag, bad_key)])
                .arg(&probe)
                .output()
                .unwrap();
            assert!(
                !run_err.status.success(),
                "`kk run {}={}` must fail",
                flag,
                bad_key
            );
            let build_err = kk()
                .args([
                    "build",
                    "--bytecode",
                    "-o",
                    &dir.join("out.kkb").display().to_string(),
                    &format!("{}={}", flag, bad_key),
                ])
                .arg(&probe)
                .output()
                .unwrap();
            assert!(
                !build_err.status.success(),
                "`kk build {}={}` must fail",
                flag,
                bad_key
            );
        }
    }

    // Panel A H1: `--allow-exec-env=PATH` forwards host `PATH` read-only while
    // DENYING guest `Proc-Req.env` attempts to overwrite `PATH`.
    // `--allow-exec-env-override=CARGO_TARGET_DIR,PATH` permits guest
    // `Proc-Req.env` overrides for those exact operational vars on both
    // `kk run` and `kk build`.
    let override_probe = dir.join("env_override_probe.kk");
    fs::write(
        &override_probe,
        format!(
            r#"
use std.io.{{ println }}
use std.os.{{ exec-proc, default-proc }}

ro-path = match exec-proc (Proc-Req {{ ..default-proc, argv = ["{env_bin}"] }}) do
    | Ok p -> str-contains "PATH=" (ok-unwrap (bytes-to-str p.stdout))
    | Err _ -> false
end
guest-override = match exec-proc (Proc-Req {{
    ..default-proc,
    argv = ["{env_bin}"],
    env = Some {{ "CARGO_TARGET_DIR" "/tmp/guest-target", "PATH" "/tmp/guest-path" }},
}}) do
    | Ok p -> do
        txt = ok-unwrap (bytes-to-str p.stdout)
        if str-contains "CARGO_TARGET_DIR=/tmp/guest-target" txt and str-contains "PATH=/tmp/guest-path" txt do
            "ALLOWED"
        else
            "MISMATCH"
        end
    end
    | Err (Proc-Denied _) -> "DENIED"
    | Err _ -> "OTHER_ERR"
end
println "${{ro-path}}:${{guest-override}}"
"#
        ),
    )
    .unwrap();

    // 1. `--allow-exec-env=PATH,CARGO_TARGET_DIR` (read-only) forwards host PATH
    //    but DENIES guest `Proc-Req.env` overwrite of `PATH` / `CARGO_TARGET_DIR`.
    let ro_only_run = kk()
        .args([
            "run",
            &format!("--allow-exec={}", env_bin),
            "--allow-exec-env=PATH,CARGO_TARGET_DIR",
        ])
        .arg(&override_probe)
        .output()
        .unwrap();
    assert!(
        ro_only_run.status.success(),
        "read-only --allow-exec-env run must succeed:\n{}",
        combined_output(&ro_only_run)
    );
    assert_eq!(
        String::from_utf8_lossy(&ro_only_run.stdout),
        "true:DENIED\n",
        "--allow-exec-env=PATH must forward PATH read-only and deny guest overwrite"
    );

    // 2. `--allow-exec-env=PATH --allow-exec-env-override=CARGO_TARGET_DIR,PATH`
    //    permits guest `Proc-Req.env` overrides for both operational keys on `kk run`.
    let ov_run = kk()
        .args([
            "run",
            &format!("--allow-exec={}", env_bin),
            "--allow-exec-env=PATH",
            "--allow-exec-env-override=CARGO_TARGET_DIR,PATH",
        ])
        .arg(&override_probe)
        .output()
        .unwrap();
    assert!(
        ov_run.status.success(),
        "--allow-exec-env-override run must succeed:\n{}",
        combined_output(&ov_run)
    );
    assert_eq!(
        String::from_utf8_lossy(&ov_run.stdout),
        "true:ALLOWED\n",
        "--allow-exec-env-override=CARGO_TARGET_DIR,PATH must allow guest override"
    );

    // 3. Standalone binary built with `--allow-exec-env=PATH` denies guest PATH
    //    overwrite, while `--allow-exec-env-override=CARGO_TARGET_DIR,PATH` allows it
    //    and `--emit-rust` emits `.with_exec_guest_env_allowlist(...)`.
    let ro_bin = dir.join("env-ro-bin");
    let build_ro = kk()
        .args([
            "build",
            &format!("--allow-exec={}", env_bin),
            "--allow-exec-env=PATH,CARGO_TARGET_DIR",
            "-o",
        ])
        .arg(&ro_bin)
        .arg(&override_probe)
        .output()
        .unwrap();
    assert!(
        build_ro.status.success(),
        "build read-only env bin failed:\n{}",
        combined_output(&build_ro)
    );
    let ro_bin_out = Command::new(&ro_bin).output().unwrap();
    assert!(ro_bin_out.status.success());
    assert_eq!(String::from_utf8_lossy(&ro_bin_out.stdout), "true:DENIED\n");

    let ov_bin = dir.join("env-ov-bin");
    let build_ov = kk()
        .args([
            "build",
            &format!("--allow-exec={}", env_bin),
            "--allow-exec-env=PATH",
            "--allow-exec-env-override=CARGO_TARGET_DIR,PATH",
            "-o",
        ])
        .arg(&ov_bin)
        .arg(&override_probe)
        .output()
        .unwrap();
    assert!(
        build_ov.status.success(),
        "build override env bin failed:\n{}",
        combined_output(&build_ov)
    );
    let ov_bin_out = Command::new(&ov_bin).output().unwrap();
    assert!(ov_bin_out.status.success());
    assert_eq!(
        String::from_utf8_lossy(&ov_bin_out.stdout),
        "true:ALLOWED\n"
    );

    let ov_rs = dir.join("env-ov.rs");
    let emit_ov = kk()
        .args([
            "build",
            "--emit-rust",
            &format!("--allow-exec={}", env_bin),
            "--allow-exec-env=PATH",
            "--allow-exec-env-override=CARGO_TARGET_DIR,PATH",
            "-o",
        ])
        .arg(&ov_rs)
        .arg(&override_probe)
        .output()
        .unwrap();
    assert!(
        emit_ov.status.success(),
        "build --emit-rust with --allow-exec-env-override failed:\n{}",
        combined_output(&emit_ov)
    );
    let ov_rs_src = fs::read_to_string(&ov_rs).unwrap();
    assert!(
        ov_rs_src.contains(".with_exec_guest_env_allowlist([\"CARGO_TARGET_DIR\", \"PATH\"])"),
        "expected .with_exec_guest_env_allowlist in --emit-rust output:\n{}",
        ov_rs_src
    );

    // Relative `--allow-exec` and `--allow-exec-interactive` specs fail upfront.
    for (flag, prog) in [
        ("--allow-exec", "./tool"),
        ("--allow-exec", "bin/helper"),
        ("--allow-exec-interactive", "../bin/less"),
    ] {
        let run_rel = kk()
            .args(["run", &format!("{}={}", flag, prog)])
            .arg(&probe)
            .output()
            .unwrap();
        assert!(
            !run_rel.status.success(),
            "`kk run {}={}` must reject relative executable path",
            flag,
            prog
        );
        let build_rel = kk()
            .args([
                "build",
                "--bytecode",
                "-o",
                &dir.join("rel.kkb").display().to_string(),
                &format!("{}={}", flag, prog),
            ])
            .arg(&probe)
            .output()
            .unwrap();
        assert!(
            !build_rel.status.success(),
            "`kk build {}={}` must reject relative executable path",
            flag,
            prog
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn kk2_p1_03_and_p1_14_mktemp_cwd_confinement_tmpdir_validation_and_exec_timeout() {
    use std::os::unix::fs::symlink;

    let dir = temp_dir("mktemp_cwd_and_timeout");
    let cat_bin = find_program(&["cat", "/bin/cat", "/usr/bin/cat"]).expect("cat binary");
    let sleep_bin = find_program(&["sleep", "/bin/sleep", "/usr/bin/sleep"]).expect("sleep binary");
    let mk_base = dir.join("mk_base");
    fs::create_dir_all(&mk_base).unwrap();
    let mk_canon = fs::canonicalize(&mk_base).unwrap();

    // 1. `--allow-mktemp` must NOT add temp base to `allowed_cwd_roots`.
    let cwd_probe = dir.join("cwd_probe.kk");
    fs::write(
        &cwd_probe,
        format!(
            r#"
use std.io.{{ println }}
use std.os.{{ exec-proc, default-proc }}

raw = bytes-from-str "ok"
ambient = match exec-proc (Proc-Req {{ ..default-proc, argv = ["{cat_bin}"], stdin = Stdin-Bytes raw }}) do
    | Ok p -> p.exit-code == 0 and bytes-to-str p.stdout == Ok "ok"
    | Err _ -> false
end
explicit-mk = match exec-proc (Proc-Req {{ ..default-proc, argv = ["{cat_bin}"], cwd = Some (Cwd-Path "{mk_dir}"), stdin = Stdin-Bytes raw }}) do
    | Err (Proc-Denied _) -> true
    | _ -> false
end
println "${{ambient}}:${{explicit-mk}}"
"#,
            cat_bin = cat_bin,
            mk_dir = mk_canon.display(),
        ),
    )
    .unwrap();

    let run_mk = kk()
        .args([
            "run",
            &format!("--allow-exec={}", cat_bin),
            &format!("--allow-mktemp={}", mk_base.display()),
        ])
        .arg(&cwd_probe)
        .output()
        .unwrap();
    assert!(
        run_mk.status.success(),
        "run with --allow-mktemp + --allow-exec must succeed:\n{}",
        combined_output(&run_mk)
    );
    assert_eq!(String::from_utf8_lossy(&run_mk.stdout), "true:true\n");

    // `--allow-mktemp=/` must be rejected by `validate_temp_base_dir`.
    let root_mk = kk()
        .args(["run", "--allow-mktemp=/"])
        .arg(&cwd_probe)
        .output()
        .unwrap();
    assert!(
        !root_mk.status.success(),
        "`kk run --allow-mktemp=/` must be rejected:\n{}",
        combined_output(&root_mk)
    );

    // 2. Standalone `--profile=script --allow-exec=cat` refuses symlinked `TMPDIR` fail-closed.
    let script_bin = dir.join("script-mk-bin");
    let build_script = kk()
        .args([
            "build",
            "--profile=script",
            &format!("--allow-exec={}", cat_bin),
            "-o",
        ])
        .arg(&script_bin)
        .arg(&cwd_probe)
        .output()
        .unwrap();
    assert!(
        build_script.status.success(),
        "script build failed:\n{}",
        combined_output(&build_script)
    );

    let ok_standalone = Command::new(&script_bin)
        .env("TMPDIR", &mk_base)
        .output()
        .unwrap();
    assert!(
        ok_standalone.status.success(),
        "standalone script with real TMPDIR must succeed:\n{}",
        combined_output(&ok_standalone)
    );
    assert_eq!(String::from_utf8_lossy(&ok_standalone.stdout), "true:true\n");

    let sym_tmp = dir.join("sym_tmpdir");
    symlink(&mk_base, &sym_tmp).unwrap();
    let bad_tmpdir = Command::new(&script_bin)
        .env("TMPDIR", &sym_tmp)
        .output()
        .unwrap();
    assert_eq!(
        bad_tmpdir.status.code(),
        Some(1),
        "standalone script with symlinked TMPDIR must fail closed:\n{}",
        combined_output(&bad_tmpdir)
    );
    assert!(
        String::from_utf8_lossy(&bad_tmpdir.stderr).contains("temporary base directory"),
        "expected temp base directory rejection, got:\n{}",
        combined_output(&bad_tmpdir)
    );

    // 3. `--exec-timeout-ms` terminates slow subprocesses on both `kk run` and `kk build`.
    let timeout_script = dir.join("timeout_probe.kk");
    fs::write(
        &timeout_script,
        format!(
            r#"
use std.io.{{ println }}
use std.os.{{ exec-proc, default-proc }}

res = match exec-proc (Proc-Req {{ ..default-proc, argv = ["{sleep_bin}", "5"] }}) do
    | Err (Proc-Timeout _) -> "timed-out"
    | Ok _ -> "unexpected-ok"
    | Err _ -> "other-err"
end
println res
"#
        ),
    )
    .unwrap();

    let start = Instant::now();
    let run_to = kk()
        .args([
            "run",
            &format!("--allow-exec={}", sleep_bin),
            "--exec-timeout-ms=100",
        ])
        .arg(&timeout_script)
        .output()
        .unwrap();
    let elapsed = start.elapsed();
    assert!(
        run_to.status.success(),
        "timeout probe on kk run must succeed:\n{}",
        combined_output(&run_to)
    );
    assert_eq!(String::from_utf8_lossy(&run_to.stdout), "timed-out\n");
    assert!(
        elapsed.as_secs() < 4,
        "subprocess timeout took too long: {:?}",
        elapsed
    );

    let timeout_bin = dir.join("timeout-bin");
    let build_to = kk()
        .args([
            "build",
            &format!("--allow-exec={}", sleep_bin),
            "--exec-timeout-ms=100",
            "-o",
        ])
        .arg(&timeout_bin)
        .arg(&timeout_script)
        .output()
        .unwrap();
    assert!(
        build_to.status.success(),
        "build with --exec-timeout-ms failed:\n{}",
        combined_output(&build_to)
    );
    let bin_to_run = Command::new(&timeout_bin).output().unwrap();
    assert!(
        bin_to_run.status.success(),
        "standalone binary timeout probe failed:\n{}",
        combined_output(&bin_to_run)
    );
    assert_eq!(String::from_utf8_lossy(&bin_to_run.stdout), "timed-out\n");

    // `--exec-timeout-ms` is rejected with `--sandbox` and `--profile=pure`.
    assert!(
        !kk()
            .args(["run", "--sandbox", "--exec-timeout-ms=100"])
            .arg(&timeout_script)
            .output()
            .unwrap()
            .status
            .success()
    );
    assert!(
        !kk()
            .args([
                "build",
                "--profile=pure",
                "--exec-timeout-ms=100",
                "--bytecode",
                "-o",
                &dir.join("bad.kkb").display().to_string(),
            ])
            .arg(&timeout_script)
            .output()
            .unwrap()
            .status
            .success()
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn kk2_p1_09_single_file_enclosing_package_in_package_multibin_doc_and_lsp() {
    let dir = temp_dir("single_file_and_multibin");
    let dep_dir = dir.join("helper-dep");
    fs::create_dir_all(dep_dir.join("src")).unwrap();
    fs::write(
        dep_dir.join("Umibudo.toml"),
        "[package]\nname = \"helper-dep\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        dep_dir.join("src/lib.kk"),
        "@pub { boost }\nboost :: Int -> Int\nboost = x -> x + 100\n",
    )
    .unwrap();

    // Multi-bin package with NO `src/main.kk` and NO `src/lib.kk`, plus nested `src/lib/policy.kk`.
    let pkg_dir = dir.join("multi-app");
    fs::create_dir_all(pkg_dir.join("src/lib")).unwrap();
    fs::create_dir_all(pkg_dir.join("src/bin")).unwrap();
    fs::write(
        pkg_dir.join("Umibudo.toml"),
        r#"[package]
name = "multi-app"
version = "0.1.0"
edition = "2026"

[dependencies]
helper-dep = { path = "../helper-dep" }

[[bin]]
name = "alpha"
path = "src/bin/alpha.kk"

[[bin]]
name = "beta"
path = "src/bin/beta.kk"
"#,
    )
    .unwrap();
    fs::write(
        pkg_dir.join("src/lib/policy.kk"),
        ";;; Doubles a score.\n@pub { check-val }\ncheck-val :: Int -> Int\ncheck-val = n -> n * 2\n",
    )
    .unwrap();
    let alpha_path = pkg_dir.join("src/bin/alpha.kk");
    let alpha_src = "use lib.policy.{ check-val }\nuse helper-dep.{ boost }\nuse std.io.{ println }\n\nprintln \"${boost (check-val 21)}\"\n";
    fs::write(&alpha_path, alpha_src).unwrap();
    fs::write(
        pkg_dir.join("src/bin/beta.kk"),
        ";;; Beta entry point.\nuse lib.policy.{ check-val }\ncheck-val 5\n",
    )
    .unwrap();

    // 1. Single-file `kk check`, `kk run`, and `kk build` discover enclosing `Umibudo.toml`.
    let chk_single = kk().args(["check"]).arg(&alpha_path).output().unwrap();
    assert!(
        chk_single.status.success(),
        "single-file kk check must resolve enclosing package:\n{}",
        combined_output(&chk_single)
    );

    let run_single = kk().args(["run"]).arg(&alpha_path).output().unwrap();
    assert!(
        run_single.status.success(),
        "single-file kk run must resolve enclosing package:\n{}",
        combined_output(&run_single)
    );
    assert_eq!(String::from_utf8_lossy(&run_single.stdout), "142\n");

    let alpha_bin = dir.join("alpha-single-bin");
    let build_single = kk()
        .args(["build", "-o"])
        .arg(&alpha_bin)
        .arg(&alpha_path)
        .output()
        .unwrap();
    assert!(
        build_single.status.success(),
        "single-file kk build must resolve enclosing package:\n{}",
        combined_output(&build_single)
    );
    let run_built = Command::new(&alpha_bin).output().unwrap();
    assert!(run_built.status.success());
    assert_eq!(String::from_utf8_lossy(&run_built.stdout), "142\n");

    // 2. `kk check --in-package <pkg_dir> <external_file.kk>` resolves package context outside tree.
    let external = dir.join("candidate.kk");
    fs::write(
        &external,
        "use lib.policy.{ check-val }\nuse helper-dep.{ boost }\nboost (check-val 3)\n",
    )
    .unwrap();
    let chk_in_pkg = kk()
        .args(["check", "--in-package"])
        .arg(&pkg_dir)
        .arg(&external)
        .output()
        .unwrap();
    assert!(
        chk_in_pkg.status.success(),
        "`kk check --in-package` must check external file in package context:\n{}",
        combined_output(&chk_in_pkg)
    );

    // `--in-package` on a directory target is rejected cleanly.
    let chk_in_pkg_dir = kk()
        .args(["check", "--in-package"])
        .arg(&pkg_dir)
        .arg(&pkg_dir)
        .output()
        .unwrap();
    assert!(!chk_in_pkg_dir.status.success());

    // 3. `kk doc <pkg_dir>` succeeds on multi-bin package without `src/main.kk`/`src/lib.kk`.
    let doc_out = kk().args(["doc"]).arg(&pkg_dir).output().unwrap();
    assert!(
        doc_out.status.success(),
        "`kk doc` on multi-bin package without src/main.kk must succeed:\n{}",
        combined_output(&doc_out)
    );
    let doc_md = String::from_utf8_lossy(&doc_out.stdout);
    assert!(
        doc_md.contains("check-val"),
        "expected nested policy docs in `kk doc` output:\n{}",
        doc_md
    );

    // 4. Real `kk lsp` resolves `src/bin/alpha.kk` with ZERO diagnostics.
    let canon_alpha = fs::canonicalize(&alpha_path).unwrap();
    let uri = format!("file://{}", canon_alpha.display());
    let mut lsp_in = Vec::new();
    lsp_in.extend_from_slice(&frame_lsp(
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#,
    ));
    lsp_in.extend_from_slice(&frame_lsp(&format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":{},"languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
        json_str(&uri),
        json_str(alpha_src),
    )));
    lsp_in.extend_from_slice(&frame_lsp(
        r#"{"jsonrpc":"2.0","id":2,"method":"shutdown","params":null}"#,
    ));
    lsp_in.extend_from_slice(&frame_lsp(
        r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
    ));

    let mut child = kk()
        .arg("lsp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(&lsp_in).unwrap();
    let lsp_out = child.wait_with_output().unwrap();
    assert!(
        lsp_out.status.success(),
        "`kk lsp` exited non-zero:\n{}",
        combined_output(&lsp_out)
    );
    let msgs = decode_lsp_messages(&lsp_out.stdout).expect("decode LSP output");
    let diags = msgs
        .iter()
        .rfind(|m| {
            m.get("method").and_then(Json::as_str) == Some("textDocument/publishDiagnostics")
                && m.get("params")
                    .and_then(|p| p.get("uri"))
                    .and_then(Json::as_str)
                    == Some(uri.as_str())
        })
        .and_then(|m| m.get("params"))
        .and_then(|p| p.get("diagnostics"))
        .and_then(Json::as_array)
        .expect("expected publishDiagnostics notification");
    assert!(
        diags.is_empty(),
        "expected zero LSP diagnostics for multi-bin nested import, got: {:?}",
        diags
    );

    let _ = fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn kk2_p1_10_cache_flags_and_ro_home_cache_key_fallback() {
    use std::os::unix::fs::PermissionsExt;

    let dir = temp_dir("cache_flags_and_ro_home");
    let pkg = dir.join("pkg");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("Umibudo.toml"),
        "[package]\nname = \"cache-demo\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        pkg.join("src/main.kk"),
        "use std.io.{ println }\nprintln \"cached-ok\"\n",
    )
    .unwrap();

    let ext_cache = dir.join("ext_cache");
    fs::create_dir_all(&ext_cache).unwrap();

    // 1. `kk check --no-cache` writes nothing to repo or ext_cache.
    let chk_nc = kk()
        .env_remove("KK_CACHE_DIR")
        .env_remove("XDG_CACHE_HOME")
        .args(["check", "--no-cache"])
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        chk_nc.status.success(),
        "kk check --no-cache failed:\n{}",
        combined_output(&chk_nc)
    );
    assert!(!pkg.join(".umibudo").exists());

    let has_cache_subdir = |base: &Path, sub: &str| -> bool {
        fs::read_dir(base)
            .ok()
            .into_iter()
            .flatten()
            .flatten()
            .any(|e| e.path().join(sub).is_dir())
    };

    // 2. `kk check --cache-dir`, `kk build --cache-dir`, and `kk clean --cache-dir`.
    let chk_cd = kk()
        .env_remove("KK_CACHE_DIR")
        .args(["check", "--cache-dir"])
        .arg(&ext_cache)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        chk_cd.status.success(),
        "kk check --cache-dir failed:\n{}",
        combined_output(&chk_cd)
    );
    assert!(!pkg.join(".umibudo").exists());
    assert!(
        has_cache_subdir(&ext_cache, "check"),
        "check cache must be written under --cache-dir/<repo_hash>/check"
    );

    let kkb_out = dir.join("cache-demo.kkb");
    let build_cd = kk()
        .env_remove("KK_CACHE_DIR")
        .args(["build", "--bytecode", "--cache-dir"])
        .arg(&ext_cache)
        .arg("-o")
        .arg(&kkb_out)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        build_cd.status.success(),
        "kk build --cache-dir failed:\n{}",
        combined_output(&build_cd)
    );
    assert!(!pkg.join(".umibudo").exists());
    assert!(
        has_cache_subdir(&ext_cache, "kkb"),
        "build cache must be written under --cache-dir/<repo_hash>/kkb"
    );

    let clean_cd = kk()
        .env_remove("KK_CACHE_DIR")
        .args(["clean", "--cache-dir"])
        .arg(&ext_cache)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        clean_cd.status.success(),
        "kk clean --cache-dir failed:\n{}",
        combined_output(&clean_cd)
    );
    assert!(
        !has_cache_subdir(&ext_cache, "check") && !has_cache_subdir(&ext_cache, "kkb"),
        "kk clean --cache-dir must purge cached artifacts even when .umibudo is absent"
    );

    // Conflict checks across subcommands.
    for sub in ["check", "build", "test", "clean"] {
        let conflict = kk()
            .args([sub, "--no-cache", "--cache-dir"])
            .arg(&ext_cache)
            .arg(&pkg)
            .output()
            .unwrap();
        assert!(
            !conflict.status.success(),
            "`kk {} --no-cache --cache-dir` must be rejected",
            sub
        );
    }

    // 3. RO-`$HOME` fallback stores `cache.key` inside writable `--cache-dir` (never `.umibudo/`),
    //    enabling real cross-process warm cache hits under read-only `$HOME`.
    let is_root = kikkoscript::host::current_os_all_uids()
        .map(|u| u.contains(&0))
        .unwrap_or(false);
    if !is_root {
        let ro_home = dir.join("ro_home");
        fs::create_dir_all(&ro_home).unwrap();
        fs::set_permissions(&ro_home, fs::Permissions::from_mode(0o500)).unwrap();

        let ro_cache = dir.join("ro_home_cache");
        fs::create_dir_all(&ro_cache).unwrap();

        let run1 = kk()
            .env("HOME", &ro_home)
            .env_remove("XDG_CACHE_HOME")
            .env_remove("KK_CACHE_DIR")
            .args(["run", "--cache-dir"])
            .arg(&ro_cache)
            .arg(&pkg)
            .output()
            .unwrap();
        assert!(
            run1.status.success(),
            "first run under RO HOME failed:\n{}",
            combined_output(&run1)
        );
        assert_eq!(String::from_utf8_lossy(&run1.stdout), "cached-ok\n");
        assert!(
            !pkg.join(".umibudo").exists(),
            "cache.key must NEVER be placed inside repo .umibudo/"
        );

        let key_file = ro_cache.join("cache.key");
        assert!(
            key_file.is_file(),
            "expected fallback cache.key under writable --cache-dir"
        );
        let key_mode = fs::symlink_metadata(&key_file).unwrap().permissions().mode() & 0o777;
        assert_eq!(key_mode, 0o600, "fallback cache.key must be 0o600");
        let key_bytes_1 = fs::read(&key_file).unwrap();
        assert_eq!(key_bytes_1.len(), 32);

        // Second process reuses the exact same persisted `cache.key` and hits warm cache.
        let run2 = kk()
            .env("HOME", &ro_home)
            .env_remove("XDG_CACHE_HOME")
            .env_remove("KK_CACHE_DIR")
            .args(["run", "--cache-dir"])
            .arg(&ro_cache)
            .arg(&pkg)
            .output()
            .unwrap();
        assert!(
            run2.status.success(),
            "second run under RO HOME failed:\n{}",
            combined_output(&run2)
        );
        assert_eq!(String::from_utf8_lossy(&run2.stdout), "cached-ok\n");
        assert_eq!(fs::read(&key_file).unwrap(), key_bytes_1);

        let _ = fs::set_permissions(&ro_home, fs::Permissions::from_mode(0o700));
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn kk2_p1_11_per_bin_caps_par_frames_no_mktemp_and_subcmd_dir_peeling() {
    let dir = temp_dir("per_bin_and_subcmd_peeling");
    let pkg = dir.join("caps-pkg");
    fs::create_dir_all(pkg.join("src/bin")).unwrap();
    fs::write(
        pkg.join("Umibudo.toml"),
        r#"[package]
name = "caps-pkg"
version = "0.1.0"

[build]
profile = "script"
allow-mktemp = true
allow-par = true
max-par-threads = 2
allow-ro-dir = true

[[bin]]
name = "worker"
path = "src/bin/worker.kk"

[[bin]]
name = "pure-tool"
path = "src/bin/pure-tool.kk"

[bin.build]
profile = "pure"
max-frames = 20
"#,
    )
    .unwrap();

    fs::write(
        pkg.join("src/bin/worker.kk"),
        r#"
use std.io.{ println }
use std.os.{ args, dir-cap, dir-read-file, mktemp-dir }
use std.par as par

nums = par.map (x -> x * 2) [1, 2, 3]
stage-text = match dir-cap "stage" do
    | Ok d -> ok-unwrap (dir-read-file d "data.txt")
    | Err _ -> "no-stage"
end
mk-ok = is-ok (mktemp-dir "work")
println "${str-join "," (args ())}|${str-join "," (map (n -> "${n}") nums)}|${stage-text}|${mk-ok}"
"#,
    )
    .unwrap();

    fs::write(
        pkg.join("src/bin/pure-tool.kk"),
        r#"
use std.io.{ println }
use std.os.{ args }

deep :: Int -> Int
deep = n -> if n <= 0 do 0 else 1 + deep (n - 1) end

match args () do
    | ["recurse"] -> println "${deep 50}"
    | xs -> println (str-join "," xs)
end
"#,
    )
    .unwrap();

    // 1. Build `worker` with `--trust-manifest-caps` -> inherits par + ro-dir + mktemp.
    let worker_bin = dir.join("worker-bin");
    let b_worker = kk()
        .args(["build", "--bin", "worker", "--trust-manifest-caps", "-o"])
        .arg(&worker_bin)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        b_worker.status.success(),
        "build worker failed:\n{}",
        combined_output(&b_worker)
    );

    let stage_dir = dir.join("stage");
    fs::create_dir_all(&stage_dir).unwrap();
    fs::write(stage_dir.join("data.txt"), "hello-stage").unwrap();

    // Subcommand-positioned `--ro-dir` peels cleanly while preserving subcommand + flags.
    let run_worker = Command::new(&worker_bin)
        .args([
            "verify",
            "--ro-dir",
            &format!("stage={}", stage_dir.display()),
            "--tag",
            "v1",
        ])
        .output()
        .unwrap();
    assert!(
        run_worker.status.success(),
        "worker subcommand dir peeling failed:\n{}",
        combined_output(&run_worker)
    );
    assert_eq!(
        String::from_utf8_lossy(&run_worker.stdout),
        "verify,--tag,v1|2,4,6|hello-stage|true\n"
    );

    // Leading `--` without preceding dir-cap flags is preserved verbatim.
    let run_dashdash = Command::new(&worker_bin)
        .args(["--", "-file"])
        .output()
        .unwrap();
    assert!(run_dashdash.status.success());
    assert_eq!(
        String::from_utf8_lossy(&run_dashdash.stdout),
        "--,-file|2,4,6|no-stage|true\n"
    );

    // 2. `--no-mktemp` disables mktemp even on `--profile=script`, catching
    //    `Fs-Mktemp-Dir` statically at build time and denying it at runtime under `--no-typecheck`.
    let no_mk_bin = dir.join("worker-no-mktemp");
    let b_no_mk = kk()
        .args([
            "build",
            "--bin",
            "worker",
            "--trust-manifest-caps",
            "--no-mktemp",
            "-o",
        ])
        .arg(&no_mk_bin)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        !b_no_mk.status.success(),
        "build worker --no-mktemp must statically reject Fs-Mktemp-Dir:\n{}",
        combined_output(&b_no_mk)
    );
    assert!(
        combined_output(&b_no_mk).contains("Fs-Mktemp-Dir"),
        "expected static Fs-Mktemp-Dir diagnostic, got:\n{}",
        combined_output(&b_no_mk)
    );
    let b_no_mk_unchecked = kk()
        .args([
            "build",
            "--no-typecheck",
            "--bin",
            "worker",
            "--trust-manifest-caps",
            "--no-mktemp",
            "-o",
        ])
        .arg(&no_mk_bin)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        b_no_mk_unchecked.status.success(),
        "build worker --no-mktemp --no-typecheck failed:\n{}",
        combined_output(&b_no_mk_unchecked)
    );
    let run_no_mk = Command::new(&no_mk_bin).output().unwrap();
    assert!(
        !run_no_mk.status.success(),
        "mktemp-dir must fail when built with --no-mktemp:\n{}",
        combined_output(&run_no_mk)
    );

    // 3. `pure-tool` overrides `[bin.build] profile = "pure"` without inheriting OS caps
    //    and enforces `max-frames = 20`.
    let pure_bin = dir.join("pure-tool-bin");
    let b_pure = kk()
        .args(["build", "--bin", "pure-tool", "--trust-manifest-caps", "-o"])
        .arg(&pure_bin)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        b_pure.status.success(),
        "build pure-tool failed:\n{}",
        combined_output(&b_pure)
    );
    let pure_args = Command::new(&pure_bin)
        .args(["--ro-dir", "not-peeled"])
        .output()
        .unwrap();
    assert!(pure_args.status.success());
    assert_eq!(
        String::from_utf8_lossy(&pure_args.stdout),
        "--ro-dir,not-peeled\n"
    );
    let pure_frames = Command::new(&pure_bin).arg("recurse").output().unwrap();
    assert!(
        !pure_frames.status.success(),
        "pure-tool must hit max-frames=20 on deep recursion:\n{}",
        combined_output(&pure_frames)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn kk2_p1_12_kk_test_eprintln_flush_budgets_json_and_symlink_rejection() {
    use std::os::unix::fs::symlink;

    let dir = temp_dir("kk_test_hardening");

    // 1. `std.io.eprintln` and `std.io.flush` are handled in `kk test` (both top-level and test-*).
    let io_test = dir.join("io-test.kk");
    fs::write(
        &io_test,
        r#"
use std.io.{ println, eprintln, flush }

eprintln "top-level-err"
flush ()

test-io-effects = () -> do
    println "stdout-line"
    eprintln "stderr-line"
    flush ()
    assert-eq (1 + 1) 2
end

test-second = () -> assert-eq 3 3
"#,
    )
    .unwrap();
    let ok_test = kk().args(["test"]).arg(&io_test).output().unwrap();
    assert!(
        ok_test.status.success(),
        "`kk test` with eprintln + flush must pass:\n{}",
        combined_output(&ok_test)
    );

    // 2. `--json` produces pure JSON on stdout for both passing and failing runs.
    let json_ok = kk()
        .args(["test", "--json"])
        .arg(&io_test)
        .output()
        .unwrap();
    assert!(
        json_ok.status.success(),
        "`kk test --json` must succeed:\n{}",
        combined_output(&json_ok)
    );
    let parsed_ok =
        json::parse(String::from_utf8_lossy(&json_ok.stdout).trim()).expect("valid JSON stdout");
    assert_eq!(parsed_ok.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(parsed_ok.get("passed"), Some(&Json::Int(2)));
    assert_eq!(parsed_ok.get("failed"), Some(&Json::Int(0)));

    let fail_test = dir.join("fail-test.kk");
    fs::write(
        &fail_test,
        "test-pass = () -> assert-eq 1 1\ntest-fail = () -> assert-eq 1 2\n",
    )
    .unwrap();
    let json_fail = kk()
        .args(["test", "--json"])
        .arg(&fail_test)
        .output()
        .unwrap();
    assert_eq!(
        json_fail.status.code(),
        Some(1),
        "`kk test --json` with failure must exit 1:\n{}",
        combined_output(&json_fail)
    );
    let parsed_fail =
        json::parse(String::from_utf8_lossy(&json_fail.stdout).trim()).expect("pure JSON stdout");
    assert_eq!(parsed_fail.get("ok"), Some(&Json::Bool(false)));
    assert_eq!(parsed_fail.get("passed"), Some(&Json::Int(1)));
    assert_eq!(parsed_fail.get("failed"), Some(&Json::Int(1)));

    // 3. `--step-budget` and `--max-frames` override defaults.
    let deep_test = dir.join("deep-test.kk");
    fs::write(
        &deep_test,
        r#"
sum-down :: Int -> Int
sum-down = n -> if n <= 0 do 0 else 1 + sum-down (n - 1) end

test-deep = () -> assert-eq (sum-down 30) 30
"#,
    )
    .unwrap();
    let tight_steps = kk()
        .args(["test", "--step-budget=50"])
        .arg(&deep_test)
        .output()
        .unwrap();
    assert!(
        !tight_steps.status.success(),
        "tight --step-budget must fail test"
    );
    let tight_frames = kk()
        .args(["test", "--max-frames=10"])
        .arg(&deep_test)
        .output()
        .unwrap();
    assert!(
        !tight_frames.status.success(),
        "tight --max-frames must fail test"
    );
    let roomy = kk()
        .args(["test", "--step-budget=500000", "--max-frames=128"])
        .arg(&deep_test)
        .output()
        .unwrap();
    assert!(
        roomy.status.success(),
        "sufficient --step-budget and --max-frames must pass:\n{}",
        combined_output(&roomy)
    );

    // 4. Non-package directory rejects symlink `.kk` files fail-closed.
    let loose_dir = dir.join("loose_tests");
    fs::create_dir_all(&loose_dir).unwrap();
    let outside = dir.join("outside.kk");
    fs::write(&outside, "test-ext = () -> assert-eq 1 1\n").unwrap();
    symlink(&outside, loose_dir.join("link-test.kk")).unwrap();

    let sym_test = kk().args(["test"]).arg(&loose_dir).output().unwrap();
    assert!(
        !sym_test.status.success(),
        "`kk test` on non-package dir must reject symlinked .kk file:\n{}",
        combined_output(&sym_test)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn kk2_p2_10_kk_new_validation_template_and_doc_empty_output_rejection() {
    let dir = temp_dir("new_and_doc_polish");

    // 1. `kk new` rejects invalid derived package names without writing `Umibudo.toml`.
    let bad_pkg_dir = dir.join("123_BAD_NAME");
    let bad_new = kk().args(["new"]).arg(&bad_pkg_dir).output().unwrap();
    assert!(
        !bad_new.status.success(),
        "`kk new 123_BAD_NAME` must reject invalid derived package name:\n{}",
        combined_output(&bad_new)
    );
    assert!(
        !bad_pkg_dir.join("Umibudo.toml").exists(),
        "rejected `kk new` must not leave behind Umibudo.toml"
    );

    // 2. Valid `kk new` generates idiomatic `std.io.println` template that runs cleanly.
    let good_pkg_dir = dir.join("hello-world");
    let good_new = kk().args(["new"]).arg(&good_pkg_dir).output().unwrap();
    assert!(
        good_new.status.success(),
        "`kk new hello-world` must succeed:\n{}",
        combined_output(&good_new)
    );
    let main_src = fs::read_to_string(good_pkg_dir.join("src/main.kk")).unwrap();
    assert!(
        main_src.contains("use std.io.{ println }"),
        "expected idiomatic println template, got:\n{}",
        main_src
    );
    assert!(
        !main_src.contains("effect Write"),
        "template must not declare raw effect Write:\n{}",
        main_src
    );
    let run_new = kk().args(["run"]).arg(&good_pkg_dir).output().unwrap();
    assert!(
        run_new.status.success(),
        "running freshly scaffolded package must succeed:\n{}",
        combined_output(&run_new)
    );
    assert_eq!(
        String::from_utf8_lossy(&run_new.stdout),
        "Hello, KikkoScript.\n"
    );

    // 3. `kk doc -o ""` and `kk doc --output=` fail cleanly instead of silently printing to stdout.
    let sample = good_pkg_dir.join("src/main.kk");
    for args in [vec!["doc", "-o", ""], vec!["doc", "--output="]] {
        let out = kk().args(&args).arg(&sample).output().unwrap();
        assert!(
            !out.status.success(),
            "`kk {:?}` must reject empty output path:\n{}",
            args,
            combined_output(&out)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn kk2_p1_reflector_lsp_deep_uri_xdg_clean_symlink_and_bin_empty_allow_exec() {
    let dir = temp_dir("reflector_cli");

    // 1. Real `kk lsp` handles a 200-level deeply nested virtual URI under `src/`
    //    without overflowing the stack and still resolves sibling modules cleanly.
    let lsp_pkg = dir.join("lsp-deep");
    fs::create_dir_all(lsp_pkg.join("src")).unwrap();
    fs::write(
        lsp_pkg.join("Umibudo.toml"),
        "[package]\nname = \"lsp-deep\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(lsp_pkg.join("src/helper.kk"), "@pub { answer }\nanswer = 42\n").unwrap();
    let main_src = "use helper.{ answer }\nanswer\n";
    let main_path = lsp_pkg.join("src/main.kk");
    fs::write(&main_path, main_src).unwrap();

    let canon_pkg = fs::canonicalize(&lsp_pkg).unwrap();
    let main_uri = format!("file://{}", canon_pkg.join("src/main.kk").display());
    let mut deep_rel = String::new();
    for _ in 0..200 {
        deep_rel.push_str("a/");
    }
    let deep_uri = format!(
        "file://{}/src/{}x.kk",
        canon_pkg.display(),
        deep_rel
    );

    let mut lsp_in = Vec::new();
    lsp_in.extend_from_slice(&frame_lsp(
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#,
    ));
    lsp_in.extend_from_slice(&frame_lsp(&format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":{},"languageId":"kikkoscript","version":1,"text":"x = 1\n"}}}}}}"#,
        json_str(&deep_uri),
    )));
    lsp_in.extend_from_slice(&frame_lsp(&format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":{},"languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
        json_str(&main_uri),
        json_str(main_src),
    )));
    lsp_in.extend_from_slice(&frame_lsp(
        r#"{"jsonrpc":"2.0","id":2,"method":"shutdown","params":null}"#,
    ));
    lsp_in.extend_from_slice(&frame_lsp(
        r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
    ));

    let mut child = kk()
        .arg("lsp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(&lsp_in).unwrap();
    let lsp_out = child.wait_with_output().unwrap();
    assert!(
        lsp_out.status.success(),
        "`kk lsp` with 200-level virtual URI must exit cleanly:\n{}",
        combined_output(&lsp_out)
    );
    let msgs = decode_lsp_messages(&lsp_out.stdout).expect("decode LSP output");
    let main_diags = msgs.iter().find_map(|m| {
        if m.get("method").and_then(|v| v.as_str()) == Some("textDocument/publishDiagnostics") {
            let params = m.get("params")?;
            if params.get("uri").and_then(|v| v.as_str()) == Some(main_uri.as_str()) {
                return params.get("diagnostics").and_then(|v| v.as_array());
            }
        }
        None
    });
    assert_eq!(
        main_diags.map(|d| d.len()),
        Some(0),
        "expected zero diagnostics for main.kk alongside 200-level virtual URI, msgs: {:?}",
        msgs
    );

    // 2. Real `kk clean` refuses symlinked `<XDG_CACHE_HOME>/kikkoscript`
    //    fail-closed without touching the symlink target.
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;

        let xdg_real = dir.join("xdg_real");
        fs::create_dir_all(&xdg_real).unwrap();
        let warm = kk()
            .args(["check"])
            .arg(&lsp_pkg)
            .env_remove("KK_CACHE_DIR")
            .env("XDG_CACHE_HOME", &xdg_real)
            .output()
            .unwrap();
        assert!(
            warm.status.success(),
            "warm check under XDG_CACHE_HOME failed:\n{}",
            combined_output(&warm)
        );
        let umibudo_cache = xdg_real.join("kikkoscript").join("umibudo-cache");
        let repo_hash = fs::read_dir(&umibudo_cache)
            .unwrap()
            .filter_map(|e| e.ok())
            .find(|e| e.file_type().is_ok_and(|ft| ft.is_dir()))
            .expect("expected repo hash cache dir under XDG_CACHE_HOME")
            .file_name();

        let victim_dir = dir.join("victim_dir");
        let victim_nested = victim_dir.join("umibudo-cache").join(&repo_hash);
        fs::create_dir_all(&victim_nested).unwrap();
        let canary = victim_nested.join("keep.txt");
        fs::write(&canary, "intact").unwrap();

        let xdg_bad = dir.join("xdg_bad");
        fs::create_dir_all(&xdg_bad).unwrap();
        symlink(&victim_dir, xdg_bad.join("kikkoscript")).unwrap();

        let clean_bad = kk()
            .args(["clean"])
            .arg(&lsp_pkg)
            .env_remove("KK_CACHE_DIR")
            .env("XDG_CACHE_HOME", &xdg_bad)
            .output()
            .unwrap();
        assert!(
            !clean_bad.status.success(),
            "`kk clean` must refuse symlinked <XDG_CACHE_HOME>/kikkoscript:\n{}",
            combined_output(&clean_bad)
        );
        assert!(
            combined_output(&clean_bad).contains("Security error"),
            "expected Security error in kk clean output:\n{}",
            combined_output(&clean_bad)
        );
        assert!(
            canary.exists(),
            "symlink target file must remain completely untouched after refused kk clean"
        );
    }

    // 3. Per-`[[bin]]` `allow-exec = []` overrides `[build].allow-exec = ["echo"]`.
    let bin_pkg = dir.join("bin-override");
    fs::create_dir_all(bin_pkg.join("src/bin")).unwrap();
    fs::write(
        bin_pkg.join("Umibudo.toml"),
        r#"[package]
name = "bin-override"
version = "0.1.0"

[build]
profile = "cli"
allow-exec = ["echo"]

[[bin]]
name = "cleared"
path = "src/bin/cleared.kk"
allow-exec = []

[[bin]]
name = "inherited"
path = "src/bin/inherited.kk"
"#,
    )
    .unwrap();
    fs::write(bin_pkg.join("src/bin/cleared.kk"), "1\n").unwrap();
    fs::write(bin_pkg.join("src/bin/inherited.kk"), "2\n").unwrap();

    let cleared_rs = dir.join("cleared.rs");
    let build_cleared = kk()
        .args([
            "build",
            "--emit-rust",
            "--trust-manifest-caps",
            "--bin",
            "cleared",
            "-o",
        ])
        .arg(&cleared_rs)
        .arg(&bin_pkg)
        .output()
        .unwrap();
    assert!(
        build_cleared.status.success(),
        "`kk build --bin cleared` failed:\n{}",
        combined_output(&build_cleared)
    );
    let cleared_code = fs::read_to_string(&cleared_rs).unwrap();
    assert!(
        !cleared_code.contains("with_exec_proc_allowlist"),
        "bin with `allow-exec = []` must not inherit [build].allow-exec:\n{}",
        cleared_code
    );
    assert!(
        cleared_code.contains(".forbid_exec_proc_with_message("),
        "bin with `allow-exec = []` must forbid exec:\n{}",
        cleared_code
    );

    let inherited_rs = dir.join("inherited.rs");
    let build_inherited = kk()
        .args([
            "build",
            "--emit-rust",
            "--trust-manifest-caps",
            "--bin",
            "inherited",
            "-o",
        ])
        .arg(&inherited_rs)
        .arg(&bin_pkg)
        .output()
        .unwrap();
    assert!(
        build_inherited.status.success(),
        "`kk build --bin inherited` failed:\n{}",
        combined_output(&build_inherited)
    );
    let inherited_code = fs::read_to_string(&inherited_rs).unwrap();
    assert!(
        inherited_code.contains("with_exec_proc_allowlist([\"echo\"])"),
        "bin omitting `allow-exec` must inherit [build].allow-exec:\n{}",
        inherited_code
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave12d_r1_same_stem_pkg_import_cwd_siblings_and_sandbox_pure_isolation() {
    let dir = temp_dir("r1_h1_l1_m3");

    // 1. Panel B H1: Package `foo` with `src/lib.kk`, `src/bin/foo.kk`,
    //    `examples/foo.kk`, and `tests/foo.kk` all importing `use foo.{ answer }`.
    let pkg = dir.join("foo");
    fs::create_dir_all(pkg.join("src/bin/sub")).unwrap();
    fs::create_dir_all(pkg.join("examples")).unwrap();
    fs::create_dir_all(pkg.join("tests")).unwrap();
    fs::write(
        pkg.join("Umibudo.toml"),
        "[package]\nname = \"foo\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    )
    .unwrap();
    fs::write(
        pkg.join("src/lib.kk"),
        "@pub { answer }\nanswer :: Int\nanswer = 42\n",
    )
    .unwrap();
    let bin_foo = pkg.join("src/bin/foo.kk");
    let bin_foo_src = "use foo.{ answer }\nuse std.io.{ println }\nprintln \"bin=${answer}\"\n";
    fs::write(&bin_foo, bin_foo_src).unwrap();
    let ex_foo = pkg.join("examples/foo.kk");
    fs::write(
        &ex_foo,
        "use foo.{ answer }\nuse std.io.{ println }\nprintln \"ex=${answer}\"\n",
    )
    .unwrap();
    let test_foo = pkg.join("tests/foo.kk");
    let test_foo_src = "use foo.{ answer }\ntest-pkg-import = () -> assert-eq answer 42\n";
    fs::write(&test_foo, test_foo_src).unwrap();

    // Single-file `kk check`, `kk run`, `kk build`, `kk test`, and package `kk check --tests` / `kk test`.
    let chk_bin = kk().args(["check"]).arg(&bin_foo).output().unwrap();
    assert!(
        chk_bin.status.success(),
        "single-file kk check src/bin/foo.kk must resolve `use foo`: \n{}",
        combined_output(&chk_bin)
    );
    let chk_ex = kk().args(["check"]).arg(&ex_foo).output().unwrap();
    assert!(
        chk_ex.status.success(),
        "single-file kk check examples/foo.kk must resolve `use foo`: \n{}",
        combined_output(&chk_ex)
    );
    let run_bin = kk().args(["run"]).arg(&bin_foo).output().unwrap();
    assert!(
        run_bin.status.success(),
        "single-file kk run src/bin/foo.kk failed:\n{}",
        combined_output(&run_bin)
    );
    assert_eq!(String::from_utf8_lossy(&run_bin.stdout), "bin=42\n");

    let built_bin = dir.join("foo-bin");
    let build_bin = kk()
        .args(["build", "-o"])
        .arg(&built_bin)
        .arg(&bin_foo)
        .output()
        .unwrap();
    assert!(
        build_bin.status.success(),
        "single-file kk build src/bin/foo.kk failed:\n{}",
        combined_output(&build_bin)
    );
    let run_built = Command::new(&built_bin).output().unwrap();
    assert!(run_built.status.success());
    assert_eq!(String::from_utf8_lossy(&run_built.stdout), "bin=42\n");

    let test_single = kk().args(["test"]).arg(&test_foo).output().unwrap();
    assert!(
        test_single.status.success(),
        "single-file kk test tests/foo.kk failed:\n{}",
        combined_output(&test_single)
    );

    let chk_pkg_tests = kk()
        .args(["check", "--tests"])
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        chk_pkg_tests.status.success(),
        "package kk check --tests must resolve `use foo` in tests/foo.kk:\n{}",
        combined_output(&chk_pkg_tests)
    );
    let test_pkg = kk().args(["test"]).arg(&pkg).output().unwrap();
    assert!(
        test_pkg.status.success(),
        "package kk test must resolve `use foo` in tests/foo.kk:\n{}",
        combined_output(&test_pkg)
    );

    // Real `kk lsp` resolves both `src/bin/foo.kk` and `tests/foo.kk` with zero diagnostics.
    let canon_bin_foo = fs::canonicalize(&bin_foo).unwrap();
    let canon_test_foo = fs::canonicalize(&test_foo).unwrap();
    let bin_uri = format!("file://{}", canon_bin_foo.display());
    let test_uri = format!("file://{}", canon_test_foo.display());
    let mut lsp_in = Vec::new();
    lsp_in.extend_from_slice(&frame_lsp(
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#,
    ));
    lsp_in.extend_from_slice(&frame_lsp(&format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":{},"languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
        json_str(&bin_uri),
        json_str(bin_foo_src),
    )));
    lsp_in.extend_from_slice(&frame_lsp(&format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":{},"languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
        json_str(&test_uri),
        json_str(test_foo_src),
    )));
    lsp_in.extend_from_slice(&frame_lsp(
        r#"{"jsonrpc":"2.0","id":2,"method":"shutdown","params":null}"#,
    ));
    lsp_in.extend_from_slice(&frame_lsp(
        r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
    ));
    let mut child = kk()
        .arg("lsp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(&lsp_in).unwrap();
    let lsp_out = child.wait_with_output().unwrap();
    assert!(
        lsp_out.status.success(),
        "`kk lsp` exited non-zero:\n{}",
        combined_output(&lsp_out)
    );
    let msgs = decode_lsp_messages(&lsp_out.stdout).expect("decode LSP output");
    for (label, target_uri) in [("src/bin/foo.kk", &bin_uri), ("tests/foo.kk", &test_uri)] {
        let diags = msgs
            .iter()
            .rfind(|m| {
                m.get("method").and_then(Json::as_str) == Some("textDocument/publishDiagnostics")
                    && m.get("params")
                        .and_then(|p| p.get("uri"))
                        .and_then(Json::as_str)
                        == Some(target_uri.as_str())
            })
            .and_then(|m| m.get("params"))
            .and_then(|p| p.get("diagnostics"))
            .and_then(Json::as_array)
            .unwrap_or_else(|| panic!("expected publishDiagnostics for {}", label));
        assert!(
            diags.is_empty(),
            "expected zero LSP diagnostics for {}, got: {:?}",
            label,
            diags
        );
    }

    // 2. Panel B L1: Bare filename `kk check main.kk` run from CWD loads local
    //    sibling `helper.kk` next to `main.kk` inside an enclosing package.
    let sub_dir = pkg.join("src/bin/sub");
    fs::write(sub_dir.join("helper.kk"), "@pub { bonus }\nbonus = 7\n").unwrap();
    fs::write(
        sub_dir.join("main.kk"),
        "use foo.{ answer }\nuse helper.{ bonus }\nanswer + bonus\n",
    )
    .unwrap();
    let cwd_chk = kk()
        .current_dir(&sub_dir)
        .args(["check", "main.kk"])
        .output()
        .unwrap();
    assert!(
        cwd_chk.status.success(),
        "bare `kk check main.kk` from CWD must load local sibling helper.kk:\n{}",
        combined_output(&cwd_chk)
    );

    // 3. Panel A M3: Single-file `kk run --sandbox` and `kk build --profile pure`
    //    ignore any ancestor `Umibudo.toml` (no manifest parse, no sibling reads,
    //    no network git fetch, no `.umibudo/` writes).
    let untrusted_root = dir.join("untrusted_ancestor");
    let nested = untrusted_root.join("sub");
    fs::create_dir_all(&nested).unwrap();
    // Place a deliberately hostile/unresolvable git dependency in the ancestor manifest;
    // any attempt to read/resolve it would fail immediately.
    fs::write(
        untrusted_root.join("Umibudo.toml"),
        r#"[package]
name = "trap"
version = "0.1.0"

[dependencies]
evil = { git = "https://127.0.0.1:1/nonexistent.git", rev = "0123456789abcdef0123456789abcdef01234567" }
"#,
    )
    .unwrap();
    let standalone_kk = nested.join("untrusted.kk");
    fs::write(
        &standalone_kk,
        "use std.io.{ println }\nprintln \"isolated-ok\"\n",
    )
    .unwrap();

    let sandbox_run = kk()
        .args(["run", "--sandbox"])
        .arg(&standalone_kk)
        .output()
        .unwrap();
    assert!(
        sandbox_run.status.success(),
        "single-file `kk run --sandbox` must ignore ancestor Umibudo.toml:\n{}",
        combined_output(&sandbox_run)
    );
    assert_eq!(String::from_utf8_lossy(&sandbox_run.stdout), "isolated-ok\n");
    assert!(
        !untrusted_root.join(".umibudo").exists(),
        "`kk run --sandbox` must not create .umibudo under ancestor"
    );

    let pure_bin = dir.join("isolated-pure-bin");
    let pure_build = kk()
        .args(["build", "--profile=pure", "-o"])
        .arg(&pure_bin)
        .arg(&standalone_kk)
        .output()
        .unwrap();
    assert!(
        pure_build.status.success(),
        "single-file `kk build --profile=pure` must ignore ancestor Umibudo.toml:\n{}",
        combined_output(&pure_build)
    );
    assert!(
        !untrusted_root.join(".umibudo").exists(),
        "`kk build --profile=pure` must not create .umibudo under ancestor"
    );
    let pure_run = Command::new(&pure_bin).output().unwrap();
    assert!(pure_run.status.success());
    assert_eq!(String::from_utf8_lossy(&pure_run.stdout), "isolated-ok\n");

    let _ = fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn wave12d_r1_peel_dir_caps_tightening_and_forbid_shell_custom_message() {
    let dir = temp_dir("r1_m5_l8");
    let env_bin = find_program(&["env", "/usr/bin/env", "/bin/env"]).expect("env binary");
    let ro = dir.join("ro");
    let rw = dir.join("rw");
    fs::create_dir_all(&ro).unwrap();
    fs::create_dir_all(&rw).unwrap();

    // 1. Panel A M5: Tight dir-cap peeling & `--` preservation on standalone binary.
    let args_script = dir.join("args_probe.kk");
    fs::write(
        &args_script,
        r#"
use std.io.{ println }
use std.os.{ args, dir-caps }

println "${str-join "," (dir-caps ())}|${str-join "," (args ())}"
"#,
    )
    .unwrap();
    let probe_bin = dir.join("args-probe-bin");
    let build_probe = kk()
        .args(["build", "--allow-ro-dir", "--allow-rw-dir", "-o"])
        .arg(&probe_bin)
        .arg(&args_script)
        .output()
        .unwrap();
    assert!(
        build_probe.status.success(),
        "build dir-cap probe failed:\n{}",
        combined_output(&build_probe)
    );

    let rw_arg = format!("--rw-dir=evil={}", rw.display());
    let ro_arg = format!("a={}", ro.display());

    // After a script flag (`--label`), `--rw-dir=...` is NOT peeled.
    let after_flag = Command::new(&probe_bin)
        .args(["--label", &rw_arg])
        .output()
        .unwrap();
    assert!(after_flag.status.success());
    assert_eq!(
        String::from_utf8_lossy(&after_flag.stdout),
        format!("|--label,{}\n", rw_arg)
    );

    // After a second positional (`sub arg`), `--rw-dir=...` is NOT peeled.
    let after_pos2 = Command::new(&probe_bin)
        .args(["sub", "arg", &rw_arg])
        .output()
        .unwrap();
    assert!(after_pos2.status.success());
    assert_eq!(
        String::from_utf8_lossy(&after_pos2.stdout),
        format!("|sub,arg,{}\n", rw_arg)
    );

    // After one leading bare subcommand (`sub`), `--ro-dir a=...` IS peeled.
    let after_sub = Command::new(&probe_bin)
        .args(["sub", "--ro-dir", &ro_arg])
        .output()
        .unwrap();
    assert!(after_sub.status.success());
    assert_eq!(String::from_utf8_lossy(&after_sub.stdout), "a|sub\n");

    // `--` before `-file` is preserved verbatim for `std.cli`.
    let preserve_dashdash = Command::new(&probe_bin)
        .args(["--ro-dir", &ro_arg, "--", "-file"])
        .output()
        .unwrap();
    assert!(preserve_dashdash.status.success());
    assert_eq!(
        String::from_utf8_lossy(&preserve_dashdash.stdout),
        "a|--,-file\n"
    );

    // `--` before bare args (`sub arg`) is consumed as host/script separator.
    let consume_dashdash = Command::new(&probe_bin)
        .args(["--ro-dir", &ro_arg, "--", "sub", "arg"])
        .output()
        .unwrap();
    assert!(consume_dashdash.status.success());
    assert_eq!(
        String::from_utf8_lossy(&consume_dashdash.stdout),
        "a|sub,arg\n"
    );

    // 2. Panel A L8 / Panel B L4: Custom actionable shell-disabled messages survive
    //    `--allow-exec` on both `kk build` standalone binaries and `kk run`.
    let shell_script = dir.join("shell_probe.kk");
    fs::write(
        &shell_script,
        "use std.os.{ exec-shell }\n_ = exec-shell \"echo nope\"\n",
    )
    .unwrap();

    let exec_bin = dir.join("exec-only-bin");
    let build_exec_static = kk()
        .args(["build", &format!("--allow-exec={}", env_bin), "-o"])
        .arg(&exec_bin)
        .arg(&shell_script)
        .output()
        .unwrap();
    assert!(
        !build_exec_static.status.success(),
        "build --allow-exec must statically reject Exec-Shell:\n{}",
        combined_output(&build_exec_static)
    );
    assert!(
        combined_output(&build_exec_static).contains("Exec-Shell"),
        "expected static Exec-Shell diagnostic, got:\n{}",
        combined_output(&build_exec_static)
    );
    let build_exec = kk()
        .args([
            "build",
            "--no-typecheck",
            &format!("--allow-exec={}", env_bin),
            "-o",
        ])
        .arg(&exec_bin)
        .arg(&shell_script)
        .output()
        .unwrap();
    assert!(
        build_exec.status.success(),
        "build --no-typecheck --allow-exec failed:\n{}",
        combined_output(&build_exec)
    );
    let run_exec_bin = Command::new(&exec_bin).output().unwrap();
    assert!(!run_exec_bin.status.success());
    let bin_stderr = String::from_utf8_lossy(&run_exec_bin.stderr);
    assert!(
        bin_stderr.contains("least-privilege build profile (rebuild with `--allow-shell` to opt in)"),
        "expected custom BUILD_EXEC_SHELL_DISABLED_MSG, got:\n{}",
        bin_stderr
    );

    let run_exec_cli = kk()
        .args(["run", &format!("--allow-exec={}", env_bin)])
        .arg(&shell_script)
        .output()
        .unwrap();
    assert!(!run_exec_cli.status.success());
    let cli_stderr = String::from_utf8_lossy(&run_exec_cli.stderr);
    assert!(
        cli_stderr.contains("disabled by default in `kk run`"),
        "expected custom EXEC_SHELL_DISABLED_MSG in `kk run --allow-exec`, got:\n{}",
        cli_stderr
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave12e_p2_check_in_package_external_shadow_file_and_sibling_isolation() {
    let pkg_dir = temp_dir("in_pkg_shadow_pkg");
    let shadow_dir = temp_dir("in_pkg_shadow_ext");

    // Create a self-contained Umibudo package in `pkg_dir` with both top-level
    // `src/helper.kk` and nested `src/lib/policy.kk`.
    fs::create_dir_all(pkg_dir.join("src/lib")).unwrap();
    fs::write(
        pkg_dir.join("Umibudo.toml"),
        "[package]\nname = \"shadow-pkg\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    )
    .unwrap();
    fs::write(
        pkg_dir.join("src/helper.kk"),
        "@pub { add-ten }\nadd-ten :: Int -> Int\nadd-ten = x -> x + 10\n",
    )
    .unwrap();
    fs::write(
        pkg_dir.join("src/lib/policy.kk"),
        "@pub { scale }\nscale :: Int -> Int\nscale = n -> n * 3\n",
    )
    .unwrap();

    // Place an unrelated `.kk` sibling next to the shadow file in the completely
    // separate `shadow_dir` (outside `pkg_dir`'s tree).
    fs::write(
        shadow_dir.join("local-only.kk"),
        "@pub { local-val }\nlocal-val :: Int\nlocal-val = 999\n",
    )
    .unwrap();

    // 1. Happy path: shadow file imports both top-level `helper` and nested
    //    `lib.policy` from `pkg_dir/src/`.
    let shadow_ok = shadow_dir.join("shadow_ok.kk");
    fs::write(
        &shadow_ok,
        "use helper.{ add-ten }\nuse lib.policy.{ scale }\n\nscale (add-ten 4)\n",
    )
    .unwrap();
    let ok_out = kk()
        .args(["check", "--in-package"])
        .arg(&pkg_dir)
        .arg(&shadow_ok)
        .output()
        .unwrap();
    assert!(
        ok_out.status.success(),
        "happy-path `kk check --in-package` on external shadow file must exit 0:\n{}",
        combined_output(&ok_out)
    );

    // 2. Real typecheck failure: edited shadow file passes wrong argument type
    //    to a sibling function -> exits non-zero with a type error diagnostic.
    let shadow_bad_type = shadow_dir.join("shadow_bad_type.kk");
    fs::write(
        &shadow_bad_type,
        "use helper.{ add-ten }\nuse lib.policy.{ scale }\n\nscale (add-ten \"wrong-type\")\n",
    )
    .unwrap();
    let bad_type_out = kk()
        .args(["check", "--in-package"])
        .arg(&pkg_dir)
        .arg(&shadow_bad_type)
        .output()
        .unwrap();
    assert!(
        !bad_type_out.status.success(),
        "type error in external shadow file must exit non-zero:\n{}",
        combined_output(&bad_type_out)
    );
    let bad_type_stderr = String::from_utf8_lossy(&bad_type_out.stderr);
    assert!(
        bad_type_stderr.contains("Type")
            || bad_type_stderr.contains("Int")
            || bad_type_stderr.contains("String"),
        "expected type error diagnostic in stderr:\n{}",
        bad_type_stderr
    );

    // 3. Sibling isolation: unrelated `local-only.kk` next to the shadow file
    //    in `shadow_dir` is NOT loaded as a sibling module under `--in-package`.
    let shadow_isolation = shadow_dir.join("shadow_isolation.kk");
    fs::write(
        &shadow_isolation,
        "use helper.{ add-ten }\nuse local-only.{ local-val }\n\nadd-ten local-val\n",
    )
    .unwrap();
    let iso_out = kk()
        .args(["check", "--in-package"])
        .arg(&pkg_dir)
        .arg(&shadow_isolation)
        .output()
        .unwrap();
    assert!(
        !iso_out.status.success(),
        "external sibling `local-only.kk` must NOT be loaded under `--in-package`:\n{}",
        combined_output(&iso_out)
    );
    let iso_stderr = String::from_utf8_lossy(&iso_out.stderr);
    assert!(
        iso_stderr.contains("local-only") || iso_stderr.contains("local-val"),
        "expected unresolved `local-only` diagnostic in stderr:\n{}",
        iso_stderr
    );

    // 4. Without `--in-package`: checking `shadow_ok.kk` alone fails cleanly
    //    (proving no enclosing `Umibudo.toml` exists for `shadow_dir`).
    let no_pkg_out = kk().args(["check"]).arg(&shadow_ok).output().unwrap();
    assert!(
        !no_pkg_out.status.success(),
        "`kk check` without `--in-package` on external shadow file must fail cleanly:\n{}",
        combined_output(&no_pkg_out)
    );
    let no_pkg_stderr = String::from_utf8_lossy(&no_pkg_out.stderr);
    assert!(
        no_pkg_stderr.contains("helper") || no_pkg_stderr.contains("add-ten"),
        "expected unresolved package sibling diagnostic without `--in-package`:\n{}",
        no_pkg_stderr
    );

    let _ = fs::remove_dir_all(&pkg_dir);
    let _ = fs::remove_dir_all(&shadow_dir);
}
