//! End-to-end tests for Wave 7: verified `.kkb` bytecode, `kk build`
//! self-executing standalone executables, `kk run app.kkb`, and tamper detection.

use std::{
    fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicUsize, Ordering},
};

static COUNTER: AtomicUsize = AtomicUsize::new(0);

fn temp_dir(label: &str) -> PathBuf {
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "kk_build_e2e_{}_{}_{}",
        label,
        std::process::id(),
        id
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn kk_build_standalone_executable_and_kkb_bytecode_end_to_end() {
    let kk_bin = env!("CARGO_BIN_EXE_kk");
    let dir = temp_dir("standalone");
    let app_kk = dir.join("greeter.kk");
    fs::write(
        &app_kk,
        r#"#!/usr/bin/env kk run
use std.io.{ println, eprintln, exit }
use std.cli.{ opt-spec, parse-env-args, get-opt-or }

spec = Cmd-Spec (Cmd-Info {
    name = "greeter",
    version = "1.0.0",
    about = "Standalone KikkoScript CLI",
    flags = [],
    opts = [opt-spec "greet" (Some "g") "WHO" "Name to greet"],
    args = [],
    subcommands = [],
    subcommand-required = true,
})

defer (eprintln "defer-cleaned")

match parse-env-args spec do
    | Cli-Ok p -> do
        println ("hello " ~ (get-opt-or "greet" "anon" p))
        exit 13
    end
    | Cli-Help txt -> do
        println txt
        exit 0
    end
    | Cli-Version v -> do
        println v
        exit 0
    end
    | Cli-Err msg -> do
        eprintln msg
        exit 2
    end
end
"#,
    )
    .unwrap();

    // 1. Build standalone self-executing binary.
    let bin_out = dir.join("greeter-bin");
    let build_status = Command::new(kk_bin)
        .args(["build", "-o"])
        .arg(&bin_out)
        .arg(&app_kk)
        .output()
        .expect("invoke kk build");
    assert!(
        build_status.status.success(),
        "kk build failed: {}",
        String::from_utf8_lossy(&build_status.stderr)
    );

    // Execute the standalone binary directly without `kk`.
    let run_out = Command::new(&bin_out)
        .args(["--greet", "world"])
        .output()
        .expect("execute standalone binary");
    assert_eq!(run_out.status.code(), Some(13));
    assert_eq!(String::from_utf8_lossy(&run_out.stdout), "hello world\n");
    assert_eq!(String::from_utf8_lossy(&run_out.stderr), "defer-cleaned\n");

    // Verify `--help` also works directly on the standalone binary.
    let help_out = Command::new(&bin_out)
        .arg("--help")
        .output()
        .expect("execute standalone binary --help");
    assert_eq!(help_out.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&help_out.stdout).contains("Standalone KikkoScript CLI"));

    // 2. Build `.kkb` bytecode and execute via `kk run`.
    let kkb_out = dir.join("greeter.kkb");
    let bc_status = Command::new(kk_bin)
        .args(["build", "--bytecode", "-o"])
        .arg(&kkb_out)
        .arg(&app_kk)
        .output()
        .expect("invoke kk build --bytecode");
    assert!(
        bc_status.status.success(),
        "kk build --bytecode failed: {}",
        String::from_utf8_lossy(&bc_status.stderr)
    );

    let kkb_run = Command::new(kk_bin)
        .arg("run")
        .arg(&kkb_out)
        .args(["--", "-g", "kikko"])
        .output()
        .expect("invoke kk run app.kkb");
    assert_eq!(kkb_run.status.code(), Some(13));
    assert_eq!(String::from_utf8_lossy(&kkb_run.stdout), "hello kikko\n");
    assert_eq!(String::from_utf8_lossy(&kkb_run.stderr), "defer-cleaned\n");

    // 3. Tampering with 1 byte of `.kkb` MUST fail SHA-256 verification.
    let mut tampered = fs::read(&kkb_out).unwrap();
    let mid = tampered.len() / 2;
    tampered[mid] ^= 0x40;
    let bad_kkb = dir.join("tampered.kkb");
    fs::write(&bad_kkb, &tampered).unwrap();
    let bad_run = Command::new(kk_bin)
        .arg("run")
        .arg(&bad_kkb)
        .output()
        .expect("invoke kk run tampered.kkb");
    assert_eq!(bad_run.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&bad_run.stderr).contains("SHA-256"),
        "expected SHA-256 tamper error, got: {}",
        String::from_utf8_lossy(&bad_run.stderr)
    );

    // 4. Multi-file Umibudo package standalone build.
    let pkg_dir = dir.join("demo-pkg");
    fs::create_dir_all(pkg_dir.join("src")).unwrap();
    fs::write(
        pkg_dir.join("Umibudo.toml"),
        "[package]\nname = \"demo-pkg\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    )
    .unwrap();
    fs::write(
        pkg_dir.join("src/helper.kk"),
        "@pub { answer }\nanswer = 40 + 2\n",
    )
    .unwrap();
    fs::write(
        pkg_dir.join("src/main.kk"),
        "use helper.{ answer }\nuse std.io.{ println }\nprintln \"pkg=${answer}\"\n",
    )
    .unwrap();

    let pkg_bin = dir.join("demo-pkg-bin");
    let pkg_build = Command::new(kk_bin)
        .args(["build", "-o"])
        .arg(&pkg_bin)
        .arg(&pkg_dir)
        .output()
        .expect("build multi-file package");
    assert!(
        pkg_build.status.success(),
        "package build failed: {}",
        String::from_utf8_lossy(&pkg_build.stderr)
    );
    let pkg_run = Command::new(&pkg_bin)
        .output()
        .expect("run multi-file standalone binary");
    assert!(pkg_run.status.success());
    assert_eq!(String::from_utf8_lossy(&pkg_run.stdout), "pkg=42\n");

    let _ = fs::remove_dir_all(&dir);
}
