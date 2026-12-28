//! End-to-end integration tests for Wave 5: Umibudo Package Manager & `kk` CLI
//! Cargo-parity (multi-binary targets, `examples/`, workspaces, shared
//! `Umibudo.lock`, isolated `[dev-dependencies]`, persistent `.umibudo/cache/`,
//! `kk init`/`add`/`update`/`tree`/`clean`, `--locked`/`--offline`,
//! `kk test <filter>`, least-privilege `kk build` profiles with authenticated
//! `KKBEXEC2` trailers, and `[host]`/`[effects]` manifest metadata).

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicUsize, Ordering},
};

static COUNTER: AtomicUsize = AtomicUsize::new(0);

fn temp_dir(label: &str) -> PathBuf {
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "kk_wave5_{}_{}_{}",
        label,
        std::process::id(),
        id
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn kk() -> Command {
    Command::new(env!("CARGO_BIN_EXE_kk"))
}

fn run_git(dir: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .arg("-C")
        .arg(dir)
        .args(args)
        .output()
        .expect("invoke git");
    assert!(
        out.status.success(),
        "git {:?} failed: {}",
        args,
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

#[test]
fn wave5_multi_binary_examples_and_default_run() {
    let dir = temp_dir("multibin");
    let pkg = dir.join("multi-app");
    let dev_kit = dir.join("dev-kit");
    fs::create_dir_all(pkg.join("src/bin/beta")).unwrap();
    fs::create_dir_all(pkg.join("tools")).unwrap();
    fs::create_dir_all(pkg.join("examples")).unwrap();
    fs::create_dir_all(dev_kit.join("src")).unwrap();

    fs::write(
        dev_kit.join("Umibudo.toml"),
        "[package]\nname = \"dev-kit\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        dev_kit.join("src/lib.kk"),
        "@pub { tag }\ntag = s -> \"[dev:\" ~ s ~ \"]\"\n",
    )
    .unwrap();

    fs::write(
        pkg.join("Umibudo.toml"),
        r#"[package]
name = "multi-app"
version = "0.1.0"
edition = "2026"

[[bin]]
name = "gamma"
path = "tools/gamma.kk"

[dev-dependencies]
dev-kit = { path = "../dev-kit" }
"#,
    )
    .unwrap();
    fs::write(
        pkg.join("src/lib.kk"),
        "@pub { greeting }\ngreeting = who -> \"hi \" ~ who\n",
    )
    .unwrap();
    fs::write(
        pkg.join("src/bin/alpha.kk"),
        "use lib.{ greeting }\nuse std.io.{ println }\nprintln (\"alpha:\" ~ greeting \"one\")\n",
    )
    .unwrap();
    fs::write(
        pkg.join("src/bin/beta/helper.kk"),
        "@pub { suffix }\nsuffix = \"/sub\"\n",
    )
    .unwrap();
    fs::write(
        pkg.join("src/bin/beta/main.kk"),
        "use multi-app.{ greeting }\nuse helper.{ suffix }\nuse std.io.{ println }\nprintln (\"beta:\" ~ greeting \"two\" ~ suffix)\n",
    )
    .unwrap();
    fs::write(
        pkg.join("tools/gamma.kk"),
        "use lib.{ greeting }\nuse std.io.{ println }\nprintln (\"gamma:\" ~ greeting \"three\")\n",
    )
    .unwrap();
    fs::write(
        pkg.join("examples/demo.kk"),
        "use lib.{ greeting }\nuse dev-kit.{ tag }\nuse std.io.{ println }\nprintln (tag (greeting \"example\"))\n",
    )
    .unwrap();

    // Ambiguous `kk run` without `--bin` or `default-run` must fail clearly.
    let ambig = kk().arg("run").arg(&pkg).output().unwrap();
    assert!(!ambig.status.success());
    let ambig_err = String::from_utf8_lossy(&ambig.stderr);
    assert!(
        ambig_err.contains("multiple binary targets")
            && ambig_err.contains("alpha")
            && ambig_err.contains("beta")
            && ambig_err.contains("gamma"),
        "unexpected ambiguous error: {}",
        ambig_err
    );

    for (bin, expected) in [
        ("alpha", "alpha:hi one\n"),
        ("beta", "beta:hi two/sub\n"),
        ("gamma", "gamma:hi three\n"),
    ] {
        let out = kk()
            .args(["run", "--bin", bin])
            .arg(&pkg)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "kk run --bin {} failed: {}",
            bin,
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout), expected);
    }

    // `--example demo` can access both `lib` and `[dev-dependencies]`.
    let ex_out = kk()
        .args(["run", "--example", "demo"])
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        ex_out.status.success(),
        "kk run --example demo failed: {}",
        String::from_utf8_lossy(&ex_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&ex_out.stdout), "[dev:hi example]\n");

    // `kk build --bin gamma` produces an executable standalone binary.
    let gamma_bin = dir.join("gamma-exe");
    let b_out = kk()
        .args(["build", "--bin", "gamma", "-o"])
        .arg(&gamma_bin)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        b_out.status.success(),
        "kk build --bin gamma failed: {}",
        String::from_utf8_lossy(&b_out.stderr)
    );
    let run_gamma = Command::new(&gamma_bin).output().unwrap();
    assert!(run_gamma.status.success());
    assert_eq!(String::from_utf8_lossy(&run_gamma.stdout), "gamma:hi three\n");

    // Setting `default-run = "beta"` makes bare `kk run` select `beta`.
    let updated_manifest = fs::read_to_string(pkg.join("Umibudo.toml"))
        .unwrap()
        .replace("edition = \"2026\"", "edition = \"2026\"\ndefault-run = \"beta\"");
    fs::write(pkg.join("Umibudo.toml"), updated_manifest).unwrap();
    let def_out = kk().arg("run").arg(&pkg).output().unwrap();
    assert!(
        def_out.status.success(),
        "default-run failed: {}",
        String::from_utf8_lossy(&def_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&def_out.stdout), "beta:hi two/sub\n");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave5_workspaces_shared_lock_and_dev_dependency_isolation() {
    let dir = temp_dir("workspace");
    let ws = dir.join("ws");
    let core_pkg = ws.join("crates/core-lib");
    let app_pkg = ws.join("crates/app-cli");
    let dev_kit = dir.join("test-kit");
    let nested_dev = dir.join("nested-dev");

    for p in [&core_pkg, &app_pkg, &dev_kit, &nested_dev] {
        fs::create_dir_all(p.join("src")).unwrap();
    }
    fs::create_dir_all(app_pkg.join("tests")).unwrap();
    fs::create_dir_all(core_pkg.join("tests")).unwrap();

    fs::write(
        nested_dev.join("Umibudo.toml"),
        "[package]\nname = \"nested-dev\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(nested_dev.join("src/lib.kk"), "@pub { secret }\nsecret = 99\n").unwrap();

    fs::write(
        dev_kit.join("Umibudo.toml"),
        "[package]\nname = \"test-kit\"\nversion = \"0.1.0\"\n\n[dev-dependencies]\nnested-dev = { path = \"../nested-dev\" }\n",
    )
    .unwrap();
    fs::write(
        dev_kit.join("src/lib.kk"),
        "@pub { assert-positive }\nassert-positive = n -> assert (n > 0) \"must be positive\"\n",
    )
    .unwrap();

    // Virtual workspace root with multi-line glob `members`.
    fs::write(
        ws.join("Umibudo.toml"),
        "[workspace]\nmembers = [\n    \"crates/*\",\n]\n",
    )
    .unwrap();

    fs::write(
        core_pkg.join("Umibudo.toml"),
        "[package]\nname = \"core-lib\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        core_pkg.join("src/lib.kk"),
        "@pub { twice }\ntwice :: Int -> Int\ntwice = n -> n * 2\n",
    )
    .unwrap();
    fs::write(
        core_pkg.join("tests/core-test.kk"),
        "use core-lib.{ twice }\ntest-core-twice = () -> assert-eq (twice 21) 42\n",
    )
    .unwrap();

    fs::write(
        app_pkg.join("Umibudo.toml"),
        r#"[package]
name = "app-cli"
version = "0.1.0"

[dependencies]
core-lib = { path = "../core-lib" }

[dev-dependencies]
test-kit = { path = "../../../test-kit" }
"#,
    )
    .unwrap();
    fs::write(
        app_pkg.join("src/main.kk"),
        "use core-lib.{ twice }\nuse std.io.{ println }\nprintln (to-string (twice 21))\n",
    )
    .unwrap();
    fs::write(
        app_pkg.join("tests/app-test.kk"),
        "use core-lib.{ twice }\nuse test-kit.{ assert-positive }\n\ntest-app-positive = () -> assert-positive (twice 5)\n",
    )
    .unwrap();

    // `--locked` before `kk lock` must fail cleanly.
    let pre_lock = kk()
        .args(["run", "-p", "app-cli", "--locked"])
        .arg(&ws)
        .output()
        .unwrap();
    assert!(!pre_lock.status.success());
    assert!(
        String::from_utf8_lossy(&pre_lock.stderr).contains("--locked"),
        "got: {}",
        String::from_utf8_lossy(&pre_lock.stderr)
    );

    // `kk lock` at workspace root generates ONE shared `Umibudo.lock` at `ws/`.
    let lock_out = kk().arg("lock").arg(&ws).output().unwrap();
    assert!(
        lock_out.status.success(),
        "kk lock failed: {}",
        String::from_utf8_lossy(&lock_out.stderr)
    );
    assert!(ws.join("Umibudo.lock").is_file());
    assert!(!app_pkg.join("Umibudo.lock").exists());
    assert!(!core_pkg.join("Umibudo.lock").exists());

    // `kk run -p app-cli --locked --offline` runs the selected workspace member.
    let run_out = kk()
        .args(["run", "-p", "app-cli", "--locked", "--offline"])
        .arg(&ws)
        .output()
        .unwrap();
    assert!(
        run_out.status.success(),
        "kk run -p app-cli failed: {}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_out.stdout), "42\n");

    // `kk check --tests --locked` checks every workspace member + tests.
    let chk_out = kk()
        .args(["check", "--tests", "--locked"])
        .arg(&ws)
        .output()
        .unwrap();
    assert!(
        chk_out.status.success(),
        "kk check --tests failed: {}",
        String::from_utf8_lossy(&chk_out.stderr)
    );

    // `kk test --locked` runs tests in BOTH workspace members; `test-kit` works in `app-cli/tests/`.
    let test_all = kk().args(["test", "--locked"]).arg(&ws).output().unwrap();
    assert!(
        test_all.status.success(),
        "kk test workspace failed: {}",
        String::from_utf8_lossy(&test_all.stderr)
    );
    let test_all_stdout = String::from_utf8_lossy(&test_all.stdout);
    assert!(test_all_stdout.contains("2 passed; 0 failed"), "got:\n{}", test_all_stdout);

    // `kk test -p core-lib` selects only `core-lib`.
    let test_core = kk()
        .args(["test", "-p", "core-lib", "--locked"])
        .arg(&ws)
        .output()
        .unwrap();
    assert!(test_core.status.success());
    let core_stdout = String::from_utf8_lossy(&test_core.stdout);
    assert!(core_stdout.contains("1 passed; 0 failed"), "got:\n{}", core_stdout);

    // Isolation check 1: `app-cli/src/main.kk` MUST NOT be able to import `[dev-dependencies]` `test-kit`.
    let orig_main = fs::read_to_string(app_pkg.join("src/main.kk")).unwrap();
    fs::write(
        app_pkg.join("src/main.kk"),
        "use test-kit.{ assert-positive }\nassert-positive 1\n",
    )
    .unwrap();
    let leak_run = kk()
        .args(["run", "-p", "app-cli"])
        .arg(&ws)
        .output()
        .unwrap();
    assert!(
        !leak_run.status.success(),
        "src/main.kk must NOT be able to import [dev-dependencies]"
    );
    fs::write(app_pkg.join("src/main.kk"), orig_main).unwrap();

    // Isolation check 2: transitive `[dev-dependencies]` (`nested-dev`) MUST NOT leak into `app-cli/tests/`.
    fs::write(
        app_pkg.join("tests/leak-test.kk"),
        "use nested-dev.{ secret }\ntest-leak = () -> assert-eq secret 99\n",
    )
    .unwrap();
    let leak_test = kk()
        .args(["test", "-p", "app-cli"])
        .arg(&ws)
        .output()
        .unwrap();
    assert!(
        !leak_test.status.success(),
        "transitive [dev-dependencies] must NOT leak into consumer tests"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave5_persistent_cache_invalidation_tamper_recovery_and_clean() {
    let dir = temp_dir("cache");
    let pkg = dir.join("cached-pkg");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("Umibudo.toml"),
        "[package]\nname = \"cached-pkg\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(pkg.join("src/helper.kk"), "@pub { val }\nval = 10\n").unwrap();
    fs::write(
        pkg.join("src/main.kk"),
        "use helper.{ val }\nuse std.io.{ println }\nprintln (to-string val)\n",
    )
    .unwrap();

    // Isolate from ambient `XDG_CACHE_HOME` / `KK_CACHE_DIR` so this test
    // deterministically exercises the fallback `<lock_root>/.umibudo/cache/` layout.
    let kk_local = || {
        let mut cmd = kk();
        cmd.env_remove("XDG_CACHE_HOME").env_remove("KK_CACHE_DIR");
        cmd
    };

    // 1. Cold `kk check` and `kk run` populate `.umibudo/cache/{check,kkb}` (no dead `iface/` dir).
    assert!(kk_local().arg("check").arg(&pkg).output().unwrap().status.success());
    let run1 = kk_local().arg("run").arg(&pkg).output().unwrap();
    assert!(run1.status.success());
    assert_eq!(String::from_utf8_lossy(&run1.stdout), "10\n");

    let check_dir = pkg.join(".umibudo/cache/check");
    let kkb_dir = pkg.join(".umibudo/cache/kkb");
    let iface_dir = pkg.join(".umibudo/cache/iface");
    assert!(fs::read_dir(&check_dir).unwrap().count() >= 1);
    assert!(fs::read_dir(&kkb_dir).unwrap().count() >= 1);
    assert!(!iface_dir.exists(), "dead write-only iface cache dir must not be created");

    // 2. Warm `kk check` and `kk run` succeed using cached artifacts.
    assert!(kk_local().arg("check").arg(&pkg).output().unwrap().status.success());
    let run2 = kk_local().arg("run").arg(&pkg).output().unwrap();
    assert!(run2.status.success());
    assert_eq!(String::from_utf8_lossy(&run2.stdout), "10\n");

    // 3. Corrupt every cached `.ii` and `.kkb` file -> CLI must recover cleanly via fresh compile.
    for d in [&check_dir, &kkb_dir] {
        for entry in fs::read_dir(d).unwrap().flatten() {
            fs::write(entry.path(), b"corrupted-garbage-bytes").unwrap();
        }
    }
    assert!(kk_local().arg("check").arg(&pkg).output().unwrap().status.success());
    let run3 = kk_local().arg("run").arg(&pkg).output().unwrap();
    assert!(run3.status.success());
    assert_eq!(String::from_utf8_lossy(&run3.stdout), "10\n");

    // 4. Editing a child module invalidates the content-addressed cache immediately.
    fs::write(pkg.join("src/helper.kk"), "@pub { val }\nval = 77\n").unwrap();
    let run4 = kk_local().arg("run").arg(&pkg).output().unwrap();
    assert!(run4.status.success());
    assert_eq!(String::from_utf8_lossy(&run4.stdout), "77\n");

    // 5. `kk clean` removes `.umibudo/cache/` while keeping `.umibudo/deps/` intact.
    fs::create_dir_all(pkg.join(".umibudo/deps/keep-me")).unwrap();
    let clean_out = kk().arg("clean").arg(&pkg).output().unwrap();
    assert!(clean_out.status.success());
    assert!(!pkg.join(".umibudo/cache").exists());
    assert!(pkg.join(".umibudo/deps/keep-me").is_dir());

    // `kk clean --all` removes `.umibudo/deps/` too.
    let clean_all = kk().args(["clean", "--all"]).arg(&pkg).output().unwrap();
    assert!(clean_all.status.success());
    assert!(!pkg.join(".umibudo/deps").exists());

    // 6. Symlinked `.umibudo/cache` is refused by `kk clean`.
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let victim = dir.join("victim");
        fs::create_dir_all(&victim).unwrap();
        fs::write(victim.join("keep.txt"), "do-not-delete").unwrap();
        fs::create_dir_all(pkg.join(".umibudo")).unwrap();
        symlink(&victim, pkg.join(".umibudo/cache")).unwrap();
        let sym_clean = kk().arg("clean").arg(&pkg).output().unwrap();
        assert!(!sym_clean.status.success());
        assert!(victim.join("keep.txt").is_file());
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave5_init_add_update_tree_offline_locked_and_test_filter() {
    let dir = temp_dir("ergonomics");
    let app = dir.join("demo-cli");
    let remote = dir.join("remote-dep");
    let helper = dir.join("helper-dev");
    fs::create_dir_all(&app).unwrap();
    fs::create_dir_all(remote.join("src")).unwrap();
    fs::create_dir_all(helper.join("src")).unwrap();

    // Pre-existing `.gitignore` must not be overwritten by `kk init`.
    fs::write(app.join(".gitignore"), "# custom\n").unwrap();
    let init_out = kk().arg("init").arg(&app).output().unwrap();
    assert!(
        init_out.status.success(),
        "kk init failed: {}",
        String::from_utf8_lossy(&init_out.stderr)
    );
    assert!(app.join("Umibudo.toml").is_file());
    assert!(app.join("src/main.kk").is_file());
    assert_eq!(fs::read_to_string(app.join(".gitignore")).unwrap(), "# custom\n");
    // Second `kk init` must fail safely instead of overwriting `Umibudo.toml`.
    assert!(!kk().arg("init").arg(&app).output().unwrap().status.success());

    // Initialize a local `file://` git repository at commit v1.
    fs::write(
        remote.join("Umibudo.toml"),
        "[package]\nname = \"remote-dep\"\nversion = \"0.1.0\"\n\n[host]\ncrate = \"remote-rs\"\nversion = \"0.1\"\n\n[effects]\nprovides = [\"Remote-Tag\"]\n",
    )
    .unwrap();
    fs::write(remote.join("src/lib.kk"), "@pub { ver }\nver = \"v1\"\n").unwrap();
    run_git(&remote, &["init"]);
    run_git(&remote, &["config", "user.email", "test@example.com"]);
    run_git(&remote, &["config", "user.name", "Test"]);
    run_git(&remote, &["add", "."]);
    run_git(&remote, &["commit", "--no-gpg-sign", "-m", "v1"]);
    let sha_v1 = run_git(&remote, &["rev-parse", "HEAD"]);
    let git_url = format!("file://{}", remote.display());

    // Create a local dev helper.
    fs::write(
        helper.join("Umibudo.toml"),
        "[package]\nname = \"helper-dev\"\nversion = \"0.2.0\"\n",
    )
    .unwrap();
    fs::write(helper.join("src/lib.kk"), "@pub { ok }\nok = true\n").unwrap();

    // `kk add` resolves floating git ref `HEAD` to pinned 40-hex `sha_v1`.
    let add_git = kk()
        .args(["add", "remote-dep", "--git", &git_url, "--ref", "HEAD"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        add_git.status.success(),
        "kk add --git failed: {}",
        String::from_utf8_lossy(&add_git.stderr)
    );
    let manifest_v1 = fs::read_to_string(app.join("Umibudo.toml")).unwrap();
    assert!(manifest_v1.contains(&sha_v1), "expected pinned SHA:\n{}", manifest_v1);

    // `kk add --dev --path` adds dev dependency cleanly.
    let add_dev = kk()
        .args(["add", "helper-dev", "--path", "../helper-dev", "--dev"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        add_dev.status.success(),
        "kk add --dev failed: {}",
        String::from_utf8_lossy(&add_dev.stderr)
    );

    fs::write(
        app.join("src/main.kk"),
        "use remote-dep.{ ver }\nuse std.io.{ println }\nprintln ver\n",
    )
    .unwrap();

    // Runs cleanly `--offline --locked` using cached v1.
    let run_v1 = kk()
        .args(["run", "--offline", "--locked"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        run_v1.status.success(),
        "kk run v1 failed: {}",
        String::from_utf8_lossy(&run_v1.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_v1.stdout), "v1\n");

    // `kk tree --dev --offline --locked` displays host/effects metadata and `[dev-dependencies]`.
    let tree_out = kk()
        .args(["tree", "--dev", "--offline", "--locked"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        tree_out.status.success(),
        "kk tree failed: {}",
        String::from_utf8_lossy(&tree_out.stderr)
    );
    let tree_txt = String::from_utf8_lossy(&tree_out.stdout);
    assert!(tree_txt.contains("demo-cli v0.1.0"), "got:\n{}", tree_txt);
    assert!(tree_txt.contains("remote-dep v0.1.0"), "got:\n{}", tree_txt);
    assert!(tree_txt.contains("[host: remote-rs@0.1]"), "got:\n{}", tree_txt);
    assert!(tree_txt.contains("[effects: provides Remote-Tag]"), "got:\n{}", tree_txt);
    assert!(tree_txt.contains("[dev-dependencies]"), "got:\n{}", tree_txt);
    assert!(tree_txt.contains("helper-dev v0.2.0"), "got:\n{}", tree_txt);

    // Advance local git repo to commit v2.
    fs::write(remote.join("src/lib.kk"), "@pub { ver }\nver = \"v2\"\n").unwrap();
    run_git(&remote, &["add", "."]);
    run_git(&remote, &["commit", "--no-gpg-sign", "-m", "v2"]);
    let sha_v2 = run_git(&remote, &["rev-parse", "HEAD"]);
    assert_ne!(sha_v1, sha_v2);

    // `kk update --offline` must refuse cleanly.
    let upd_off = kk().args(["update", "--offline"]).arg(&app).output().unwrap();
    assert!(!upd_off.status.success());

    // `kk update remote-dep --ref HEAD` pins `sha_v2` and updates `Umibudo.lock`.
    let upd_out = kk()
        .args(["update", "remote-dep", "--ref", "HEAD"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        upd_out.status.success(),
        "kk update failed: {}",
        String::from_utf8_lossy(&upd_out.stderr)
    );
    let manifest_v2 = fs::read_to_string(app.join("Umibudo.toml")).unwrap();
    assert!(manifest_v2.contains(&sha_v2), "expected updated SHA:\n{}", manifest_v2);
    let run_v2 = kk()
        .args(["run", "--offline", "--locked"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(run_v2.status.success());
    assert_eq!(String::from_utf8_lossy(&run_v2.stdout), "v2\n");

    // `kk test <filter>` runs only matching tests and reports filtered-out count.
    fs::create_dir_all(app.join("tests")).unwrap();
    fs::write(
        app.join("tests/suite-test.kk"),
        r#"use helper-dev.{ ok }
test-alpha = () -> assert ok "ok"
test-beta = () -> assert-eq 1 2
"#,
    )
    .unwrap();
    let filt_out = kk()
        .args(["test", "--locked", "--offline"])
        .arg(&app)
        .arg("test-alpha")
        .output()
        .unwrap();
    assert!(
        filt_out.status.success(),
        "filtered kk test should pass (skipping failing test-beta): {}",
        String::from_utf8_lossy(&filt_out.stderr)
    );
    let filt_txt = String::from_utf8_lossy(&filt_out.stdout);
    assert!(
        filt_txt.contains("1 passed; 0 failed; 0 ignored; 1 filtered out"),
        "got:\n{}",
        filt_txt
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave5_least_privilege_build_profiles_tamper_and_host_effects_doc() {
    let dir = temp_dir("profiles");
    let pkg = dir.join("vault-shim");
    fs::create_dir_all(pkg.join("src")).unwrap();

    // 1. `[host]` and `[effects]` manifest metadata surfaces in `kk doc`.
    fs::write(
        pkg.join("Umibudo.toml"),
        r#"[package]
name = "vault-shim"
version = "0.1.0"

[host]
crate = "kikko-vault"
version = "0.3"
feature = "kikkoscript"
shim = "src/lib.kk"

[effects]
requires = ["Vault-Fetch"]
provides = ["Secret-Read"]
"#,
    )
    .unwrap();
    fs::write(
        pkg.join("src/lib.kk"),
        ";;;; Companion shim for `kikko-vault`.\n\n@pub { label }\n;;; Returns a static label.\nlabel :: String\nlabel = \"vault\"\n",
    )
    .unwrap();
    let doc_out = kk().arg("doc").arg(&pkg).output().unwrap();
    assert!(
        doc_out.status.success(),
        "kk doc failed: {}",
        String::from_utf8_lossy(&doc_out.stderr)
    );
    let md = String::from_utf8_lossy(&doc_out.stdout);
    assert!(md.contains("Host Crate Integration (`[host]`)"), "got:\n{}", md);
    assert!(md.contains("`kikko-vault`"), "got:\n{}", md);
    assert!(md.contains("Declared Effects (`[effects]`)"), "got:\n{}", md);
    assert!(md.contains("`Vault-Fetch`") && md.contains("`Secret-Read`"), "got:\n{}", md);

    // 2. Standalone binary built with default `cli` profile MUST block `Exec-Shell`
    //    statically at build time, and at runtime under `--no-typecheck`.
    let shell_script = dir.join("try_shell.kk");
    fs::write(
        &shell_script,
        "use std.os.{ exec-shell }\nuse std.io.{ println }\nprintln (exec-shell \"echo hi\")\n",
    )
    .unwrap();
    let default_bin = dir.join("default-shell-bin");
    let static_reject = kk()
        .args(["build", "-o"])
        .arg(&default_bin)
        .arg(&shell_script)
        .output()
        .unwrap();
    assert!(
        !static_reject.status.success(),
        "default `kk build` must statically reject `Exec-Shell`"
    );
    assert!(
        String::from_utf8_lossy(&static_reject.stderr).contains("Exec-Shell"),
        "got: {}",
        String::from_utf8_lossy(&static_reject.stderr)
    );
    assert!(kk()
        .args(["build", "--no-typecheck", "-o"])
        .arg(&default_bin)
        .arg(&shell_script)
        .output()
        .unwrap()
        .status
        .success());
    let run_default = Command::new(&default_bin).output().unwrap();
    assert!(
        !run_default.status.success(),
        "default `kk build` binary must refuse `Exec-Shell`"
    );
    assert!(
        String::from_utf8_lossy(&run_default.stderr).contains("Exec-Shell"),
        "got: {}",
        String::from_utf8_lossy(&run_default.stderr)
    );

    // Explicit `--allow-shell` opts in cleanly.
    let shell_bin = dir.join("optin-shell-bin");
    assert!(kk()
        .args(["build", "--allow-shell", "-o"])
        .arg(&shell_bin)
        .arg(&shell_script)
        .output()
        .unwrap()
        .status
        .success());
    let run_shell = Command::new(&shell_bin).output().unwrap();
    assert!(
        run_shell.status.success(),
        "--allow-shell binary failed: {}",
        String::from_utf8_lossy(&run_shell.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_shell.stdout).trim(), "hi");

    // 3. Ambient environment variables are NOT leaked unless explicitly allowlisted via `--allow-env`.
    let env_script = dir.join("read_env.kk");
    fs::write(
        &env_script,
        "use std.os.{ env }\nuse std.io.{ println }\nprintln ((option-or \"NONE\" (env \"KK_ALLOWED\")) ~ \":\" ~ (option-or \"NONE\" (env \"KK_SECRET\")))\n",
    )
    .unwrap();
    let env_bin = dir.join("env-bin");
    assert!(kk()
        .args(["build", "--allow-env=KK_ALLOWED", "-o"])
        .arg(&env_bin)
        .arg(&env_script)
        .output()
        .unwrap()
        .status
        .success());
    let run_env = Command::new(&env_bin)
        .env("KK_ALLOWED", "visible")
        .env("KK_SECRET", "hidden")
        .output()
        .unwrap();
    assert!(run_env.status.success());
    assert_eq!(String::from_utf8_lossy(&run_env.stdout), "visible:NONE\n");

    // 4. `--profile pure` denies clock access that `cli` allows (statically and at runtime).
    let clock_script = dir.join("clock.kk");
    fs::write(
        &clock_script,
        "use std.os.{ clock-now }\nuse std.io.{ println }\nprintln (to-string (clock-now ()))\n",
    )
    .unwrap();
    let pure_bin = dir.join("pure-clock-bin");
    let pure_static = kk()
        .args(["build", "--profile=pure", "-o"])
        .arg(&pure_bin)
        .arg(&clock_script)
        .output()
        .unwrap();
    assert!(
        !pure_static.status.success(),
        "`--profile pure` must statically reject Clock-Now"
    );
    assert!(
        String::from_utf8_lossy(&pure_static.stderr).contains("Clock-Now"),
        "got: {}",
        String::from_utf8_lossy(&pure_static.stderr)
    );
    assert!(kk()
        .args(["build", "--no-typecheck", "--profile=pure", "-o"])
        .arg(&pure_bin)
        .arg(&clock_script)
        .output()
        .unwrap()
        .status
        .success());
    let run_pure = Command::new(&pure_bin).output().unwrap();
    assert!(!run_pure.status.success(), "`--profile pure` must deny clock");

    // 5. Tampering with 1 byte of the `KKBEXEC2` capability trailer causes fail-closed exit.
    let mut tampered = fs::read(&env_bin).unwrap();
    let pos = tampered.len() - 56 - 3;
    tampered[pos] ^= 0x01;
    let tampered_bin = dir.join("tampered-env-bin");
    fs::write(&tampered_bin, &tampered).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&tampered_bin, fs::Permissions::from_mode(0o755)).unwrap();
    }
    let run_tampered = Command::new(&tampered_bin).output().unwrap();
    assert!(!run_tampered.status.success());
    assert!(
        String::from_utf8_lossy(&run_tampered.stderr).contains("SHA-256"),
        "expected SHA-256 tamper rejection, got: {}",
        String::from_utf8_lossy(&run_tampered.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave5_r1_dev_dependency_isolation_for_lib_siblings_and_runtime_deps() {
    let dir = temp_dir("r1_dev_iso");
    let pkg = dir.join("app");
    let dep_a = dir.join("dep-a");
    let dev_kit = dir.join("dev-kit");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::create_dir_all(pkg.join("tests")).unwrap();
    fs::create_dir_all(pkg.join("examples")).unwrap();
    fs::create_dir_all(dep_a.join("src")).unwrap();
    fs::create_dir_all(dev_kit.join("src")).unwrap();

    fs::write(
        dev_kit.join("Umibudo.toml"),
        "[package]\nname = \"dev-kit\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(dev_kit.join("src/lib.kk"), "@pub { secret }\nsecret = 777\n").unwrap();

    fs::write(
        dep_a.join("Umibudo.toml"),
        "[package]\nname = \"dep-a\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(dep_a.join("src/lib.kk"), "@pub { base }\nbase = 10\n").unwrap();

    fs::write(
        pkg.join("Umibudo.toml"),
        r#"[package]
name = "app"
version = "0.1.0"

[dependencies]
dep-a = { path = "../dep-a" }

[dev-dependencies]
dev-kit = { path = "../dev-kit" }
"#,
    )
    .unwrap();

    fs::write(pkg.join("src/helper.kk"), "@pub { bump }\nbump = n -> n + 1\n").unwrap();
    fs::write(
        pkg.join("tests/app-test.kk"),
        "use lib.{ value }\nuse helper.{ bump }\nuse dep-a.{ base }\nuse dev-kit.{ secret }\ntest-all = () -> assert-eq (value + bump base + secret) 830\n",
    )
    .unwrap();
    fs::write(
        pkg.join("examples/demo.kk"),
        "use lib.{ value }\nuse dep-a.{ base }\nuse dev-kit.{ secret }\nuse std.io.{ println }\nprintln (to-string (value + base + secret))\n",
    )
    .unwrap();

    // Case 1: `src/lib.kk` illegally imports `[dev-dependencies]` `dev-kit`.
    // Must fail under `kk test`, `kk check --tests`, `kk run --example`, and `kk build --example`.
    fs::write(
        pkg.join("src/lib.kk"),
        "use dev-kit.{ secret }\n@pub { value }\nvalue = secret\n",
    )
    .unwrap();
    assert!(
        !kk().arg("test").arg(&pkg).output().unwrap().status.success(),
        "kk test must reject src/lib.kk importing [dev-dependencies]"
    );
    assert!(
        !kk().args(["check", "--tests"]).arg(&pkg).output().unwrap().status.success(),
        "kk check --tests must reject src/lib.kk importing [dev-dependencies]"
    );
    assert!(
        !kk().args(["run", "--example", "demo"]).arg(&pkg).output().unwrap().status.success(),
        "kk run --example must reject src/lib.kk importing [dev-dependencies]"
    );
    let bad_ex_bin = dir.join("bad-ex");
    assert!(
        !kk()
            .args(["build", "--example", "demo", "-o"])
            .arg(&bad_ex_bin)
            .arg(&pkg)
            .output()
            .unwrap()
            .status
            .success(),
        "kk build --example must reject src/lib.kk importing [dev-dependencies]"
    );

    // Restore clean `src/lib.kk`.
    fs::write(pkg.join("src/lib.kk"), "@pub { value }\nvalue = 42\n").unwrap();

    // Case 2: local `src/helper.kk` illegally imports `[dev-dependencies]` `dev-kit`.
    fs::write(
        pkg.join("src/helper.kk"),
        "use dev-kit.{ secret }\n@pub { bump }\nbump = n -> n + secret\n",
    )
    .unwrap();
    assert!(
        !kk().arg("test").arg(&pkg).output().unwrap().status.success(),
        "kk test must reject src/helper.kk importing [dev-dependencies]"
    );
    assert!(
        !kk().args(["check", "--tests"]).arg(&pkg).output().unwrap().status.success(),
        "kk check --tests must reject src/helper.kk importing [dev-dependencies]"
    );
    fs::write(pkg.join("src/helper.kk"), "@pub { bump }\nbump = n -> n + 1\n").unwrap();

    // Case 3: runtime dependency `dep-a/src/lib.kk` illegally imports consumer's `[dev-dependencies]`.
    fs::write(
        dep_a.join("src/lib.kk"),
        "use dev-kit.{ secret }\n@pub { base }\nbase = secret\n",
    )
    .unwrap();
    assert!(
        !kk().arg("test").arg(&pkg).output().unwrap().status.success(),
        "kk test must reject runtime dependency importing consumer [dev-dependencies]"
    );
    assert!(
        !kk().args(["run", "--example", "demo"]).arg(&pkg).output().unwrap().status.success(),
        "kk run --example must reject runtime dependency importing consumer [dev-dependencies]"
    );
    fs::write(dep_a.join("src/lib.kk"), "@pub { base }\nbase = 10\n").unwrap();

    // Case 4: clean library, sibling, and runtime dep succeed while test/example still use `dev-kit`.
    let ok_test = kk().arg("test").arg(&pkg).output().unwrap();
    assert!(
        ok_test.status.success(),
        "clean test failed: {}",
        String::from_utf8_lossy(&ok_test.stderr)
    );
    let ok_ex = kk()
        .args(["run", "--example", "demo"])
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        ok_ex.status.success(),
        "clean example failed: {}",
        String::from_utf8_lossy(&ok_ex.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&ok_ex.stdout), "829\n");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave5_r1_pure_profile_and_exec_cwd_confinement() {
    let dir = temp_dir("r1_pure_exec");

    // 1. `--emit-rust` with `--allow-exec` (even with `--allow-mktemp`) emits
    //    `.forbid_exec_explicit_cwd()` (never widening exec cwd roots to `/tmp`)
    //    and validates temp base via `validate_temp_base_dir`, while `--allow-ro-dir`
    //    emits `.with_exec_cwd_roots(...)`.
    let script = dir.join("hello.kk");
    fs::write(
        &script,
        "use std.io.{ println, exit }\nuse std.os.{ args }\nprintln (str-join \",\" (args ()))\nexit 7\n",
    )
    .unwrap();
    let gen_rs = dir.join("gen.rs");
    let emit_out = kk()
        .args(["build", "--allow-exec=cat", "--emit-rust", "-o"])
        .arg(&gen_rs)
        .arg(&script)
        .output()
        .unwrap();
    assert!(
        emit_out.status.success(),
        "emit-rust failed: {}",
        String::from_utf8_lossy(&emit_out.stderr)
    );
    let rs_src = fs::read_to_string(&gen_rs).unwrap();
    assert!(
        rs_src.contains("forbid_exec_explicit_cwd"),
        "emitted Rust wrapper without dir roots must forbid explicit exec cwd overrides:\n{}",
        rs_src
    );
    let gen_rs_mk = dir.join("gen_mk.rs");
    let emit_mk = kk()
        .args([
            "build",
            "--allow-exec=cat",
            "--allow-mktemp",
            "--emit-rust",
            "-o",
        ])
        .arg(&gen_rs_mk)
        .arg(&script)
        .output()
        .unwrap();
    assert!(
        emit_mk.status.success(),
        "emit-rust with --allow-mktemp failed: {}",
        String::from_utf8_lossy(&emit_mk.stderr)
    );
    let rs_mk_src = fs::read_to_string(&gen_rs_mk).unwrap();
    assert!(
        rs_mk_src.contains("validate_temp_base_dir"),
        "emitted Rust wrapper with --allow-mktemp must validate temp base dir:\n{}",
        rs_mk_src
    );
    assert!(
        rs_mk_src.contains("forbid_exec_explicit_cwd")
            && !rs_mk_src.contains("with_exec_cwd_roots"),
        "emitted Rust wrapper with --allow-mktemp alone must NOT widen exec cwd roots to /tmp:\n{}",
        rs_mk_src
    );
    let gen_rs_ro = dir.join("gen_ro.rs");
    let emit_ro = kk()
        .args([
            "build",
            "--allow-exec=cat",
            "--allow-ro-dir",
            "--emit-rust",
            "-o",
        ])
        .arg(&gen_rs_ro)
        .arg(&script)
        .output()
        .unwrap();
    assert!(
        emit_ro.status.success(),
        "emit-rust with --allow-ro-dir failed: {}",
        String::from_utf8_lossy(&emit_ro.stderr)
    );
    let rs_ro_src = fs::read_to_string(&gen_rs_ro).unwrap();
    assert!(
        rs_ro_src.contains("with_exec_cwd_roots"),
        "emitted Rust wrapper with --allow-ro-dir must confine exec cwd roots:\n{}",
        rs_ro_src
    );

    // 2. `--profile pure` binary runs pure computation + `println` + `args` + `exit` cleanly.
    let pure_ok_bin = dir.join("pure-ok-bin");
    let build_pure = kk()
        .args(["build", "--profile=pure", "-o"])
        .arg(&pure_ok_bin)
        .arg(&script)
        .output()
        .unwrap();
    assert!(
        build_pure.status.success(),
        "pure build failed: {}",
        String::from_utf8_lossy(&build_pure.stderr)
    );
    let run_pure_ok = Command::new(&pure_ok_bin)
        .args(["alpha", "beta"])
        .output()
        .unwrap();
    assert_eq!(
        run_pure_ok.status.code(),
        Some(7),
        "stderr: {}",
        String::from_utf8_lossy(&run_pure_ok.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_pure_ok.stdout), "alpha,beta\n");

    // 3. `--profile pure` rejects OS capability flags at build time.
    for extra in [
        vec!["--allow-clock"],
        vec!["--allow-env=HOME"],
        vec!["--allow-exec=cat"],
        vec!["--allow-tcp=127.0.0.1:80"],
        vec!["--allow-mktemp"],
        vec!["--allow-shell"],
    ] {
        let out = kk()
            .arg("build")
            .arg("--profile=pure")
            .args(&extra)
            .arg("-o")
            .arg(dir.join("rejected-bin"))
            .arg(&script)
            .output()
            .unwrap();
        assert!(
            !out.status.success(),
            "`--profile=pure {:?}` must fail",
            extra
        );
    }

    // 4. `--profile pure` disables user macros at compile time.
    let macro_script = dir.join("macro_use.kk");
    fs::write(
        &macro_script,
        "macro id = [x] -> quote do $x end\nid 42\n",
    )
    .unwrap();
    let macro_build = kk()
        .args(["build", "--profile=pure", "-o"])
        .arg(dir.join("pure-macro-bin"))
        .arg(&macro_script)
        .output()
        .unwrap();
    assert!(
        !macro_build.status.success(),
        "`--profile pure` must forbid user macros"
    );

    // 5. CLI `--profile pure` overrides manifest `[build]` capability grants and
    // denies `clock-now` at runtime (not bytecode verification failure).
    let pkg = dir.join("override-pkg");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("Umibudo.toml"),
        r#"[package]
name = "override-pkg"
version = "0.1.0"

[build]
profile = "cli"
allow-env = ["KK_OVERRIDE_TEST"]
allow-clock = true
"#,
    )
    .unwrap();
    fs::write(
        pkg.join("src/main.kk"),
        "use std.os.{ clock-now }\nuse std.io.{ println }\nprintln (to-string (clock-now ()))\n",
    )
    .unwrap();
    let overridden_bin = dir.join("overridden-pure-bin");
    let build_overridden_static = kk()
        .args(["build", "--profile=pure", "-o"])
        .arg(&overridden_bin)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        !build_overridden_static.status.success(),
        "CLI `--profile=pure` must statically reject Clock-Now despite manifest `[build]` grants"
    );
    assert!(
        String::from_utf8_lossy(&build_overridden_static.stderr).contains("Clock-Now"),
        "got: {}",
        String::from_utf8_lossy(&build_overridden_static.stderr)
    );
    let build_overridden = kk()
        .args(["build", "--no-typecheck", "--profile=pure", "-o"])
        .arg(&overridden_bin)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        build_overridden.status.success(),
        "CLI `--profile=pure --no-typecheck` should override manifest `[build]` grants: {}",
        String::from_utf8_lossy(&build_overridden.stderr)
    );
    let run_overridden = Command::new(&overridden_bin).output().unwrap();
    assert!(!run_overridden.status.success());
    let err_txt = String::from_utf8_lossy(&run_overridden.stderr);
    assert!(
        err_txt.contains("Clock-Now") || err_txt.contains("Unhandled"),
        "expected runtime unhandled Clock-Now error, got: {}",
        err_txt
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave5_r1_symlinks_git_tags_locked_preflight_and_dirty_cache() {
    let dir = temp_dir("r1_sec");

    // 1. Annotated Git tag resolves to underlying commit SHA; ambiguous ref fails
    // without modifying `Umibudo.toml`; bad git URLs are rejected.
    let remote = dir.join("tag-repo");
    fs::create_dir_all(remote.join("src")).unwrap();
    fs::write(
        remote.join("Umibudo.toml"),
        "[package]\nname = \"tag-repo\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(remote.join("src/lib.kk"), "@pub { v }\nv = \"tag-v1\"\n").unwrap();
    run_git(&remote, &["init"]);
    run_git(&remote, &["config", "user.email", "test@example.com"]);
    run_git(&remote, &["config", "user.name", "Test"]);
    run_git(&remote, &["add", "."]);
    run_git(&remote, &["commit", "--no-gpg-sign", "-m", "v1"]);
    let commit_v1 = run_git(&remote, &["rev-parse", "HEAD"]);
    run_git(&remote, &["tag", "-a", "v1.0", "-m", "annotated v1.0"]);
    // Create an ambiguous ref name (`dup`) pointing to both a branch and a tag.
    run_git(&remote, &["branch", "dup"]);
    run_git(&remote, &["tag", "dup"]);

    let app = dir.join("tag-app");
    fs::create_dir_all(&app).unwrap();
    assert!(kk().arg("init").arg(&app).output().unwrap().status.success());
    let manifest_before_ambig = fs::read_to_string(app.join("Umibudo.toml")).unwrap();

    let git_url = format!("file://{}", remote.display());
    let ambig_add = kk()
        .args(["add", "tag-repo", "--git", &git_url, "--ref", "dup"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(!ambig_add.status.success(), "ambiguous branch+tag ref must fail");
    assert!(
        String::from_utf8_lossy(&ambig_add.stderr).contains("Ambiguous"),
        "got: {}",
        String::from_utf8_lossy(&ambig_add.stderr)
    );
    assert_eq!(
        fs::read_to_string(app.join("Umibudo.toml")).unwrap(),
        manifest_before_ambig,
        "failed `kk add` must leave Umibudo.toml untouched"
    );

    // Malicious git URLs (`ssh://-oProxyCommand=...` and `git@host::path`) must be rejected.
    for bad_url in [
        "ssh://-oProxyCommand=id/repo.git",
        "git@example.org::repo.git",
    ] {
        let out = kk()
            .args(["add", "evil", "--git", bad_url, "--rev", &commit_v1])
            .arg(&app)
            .output()
            .unwrap();
        assert!(!out.status.success(), "malicious git URL `{}` must be rejected", bad_url);
    }

    // Annotated tag `v1.0` must peel to `commit_v1` and run cleanly.
    let add_tag = kk()
        .args(["add", "tag-repo", "--git", &git_url, "--ref", "v1.0"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        add_tag.status.success(),
        "annotated tag add failed: {}",
        String::from_utf8_lossy(&add_tag.stderr)
    );
    let manifest_after_tag = fs::read_to_string(app.join("Umibudo.toml")).unwrap();
    assert!(
        manifest_after_tag.contains(&commit_v1),
        "annotated tag must pin commit SHA {}:\n{}",
        commit_v1,
        manifest_after_tag
    );
    fs::write(
        app.join("src/main.kk"),
        "use tag-repo.{ v }\nuse std.io.{ println }\nprintln v\n",
    )
    .unwrap();
    let run_tag = kk()
        .args(["run", "--offline", "--locked"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        run_tag.status.success(),
        "run with annotated tag failed: {}",
        String::from_utf8_lossy(&run_tag.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_tag.stdout), "tag-v1\n");

    // 2. Dirty cached checkout under `.umibudo/deps/` must fail closed (M-4).
    let deps_dir = app.join(".umibudo/deps");
    let cached_checkout = fs::read_dir(&deps_dir)
        .unwrap()
        .flatten()
        .map(|e| e.path())
        .find(|p| p.is_dir())
        .expect("cached git checkout dir");
    fs::write(cached_checkout.join("untracked_poison.txt"), "poison").unwrap();
    let dirty_run = kk()
        .args(["run", "--offline", "--locked"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        !dirty_run.status.success(),
        "dirty `.umibudo/deps/` checkout must fail closed"
    );
    assert!(
        String::from_utf8_lossy(&dirty_run.stderr).contains("local modifications"),
        "got: {}",
        String::from_utf8_lossy(&dirty_run.stderr)
    );
    fs::remove_file(cached_checkout.join("untracked_poison.txt")).unwrap();

    // 3. `kk fetch --locked` must refuse to clone an unapproved Git dep added to `Umibudo.toml` (H-6).
    let unapproved_app = dir.join("unapproved-app");
    fs::create_dir_all(unapproved_app.join("src")).unwrap();
    fs::write(
        unapproved_app.join("Umibudo.toml"),
        "[package]\nname = \"unapproved-app\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(unapproved_app.join("src/main.kk"), "42\n").unwrap();
    assert!(kk().arg("lock").arg(&unapproved_app).output().unwrap().status.success());
    // Now tamper `Umibudo.toml` to add a git dep not present in `Umibudo.lock`.
    fs::write(
        unapproved_app.join("Umibudo.toml"),
        format!(
            "[package]\nname = \"unapproved-app\"\nversion = \"0.1.0\"\n\n[dependencies]\ntag-repo = {{ git = \"{}\", rev = \"{}\" }}\n",
            git_url, commit_v1
        ),
    )
    .unwrap();
    let fetch_locked = kk()
        .args(["fetch", "--locked"])
        .arg(&unapproved_app)
        .output()
        .unwrap();
    assert!(
        !fetch_locked.status.success(),
        "kk fetch --locked must reject unapproved git dep"
    );
    assert!(
        !unapproved_app.join(".umibudo/deps").exists(),
        "kk fetch --locked must NOT clone unapproved git dep before rejecting"
    );

    // 4. Symlinked `tests/` fails closed in `kk test` and `kk check --tests`,
    // and trailing-slash symlink paths fail closed in `kk init` and `kk add` (H-4).
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let outside_tests = dir.join("outside-tests");
        fs::create_dir_all(&outside_tests).unwrap();
        fs::write(outside_tests.join("t-test.kk"), "test-x = () -> assert-eq 1 1\n").unwrap();
        let sym_pkg = dir.join("sym-tests-pkg");
        fs::create_dir_all(sym_pkg.join("src")).unwrap();
        fs::write(
            sym_pkg.join("Umibudo.toml"),
            "[package]\nname = \"sym-tests-pkg\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        fs::write(sym_pkg.join("src/lib.kk"), "@pub { x }\nx = 1\n").unwrap();
        symlink(&outside_tests, sym_pkg.join("tests")).unwrap();

        assert!(
            !kk().arg("test").arg(&sym_pkg).output().unwrap().status.success(),
            "kk test must refuse symlinked tests/ directory"
        );
        assert!(
            !kk().args(["check", "--tests"]).arg(&sym_pkg).output().unwrap().status.success(),
            "kk check --tests must refuse symlinked tests/ directory"
        );

        let real_dep = dir.join("real-dep");
        fs::create_dir_all(real_dep.join("src")).unwrap();
        fs::write(
            real_dep.join("Umibudo.toml"),
            "[package]\nname = \"real-dep\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        fs::write(real_dep.join("src/lib.kk"), "@pub { y }\ny = 2\n").unwrap();
        let sym_dep = dir.join("sym-dep");
        symlink(&real_dep, &sym_dep).unwrap();
        let add_slash_sym = kk()
            .args(["add", "sym-dep", "--path", "../sym-dep/"])
            .arg(&sym_pkg)
            .output()
            .unwrap();
        assert!(
            !add_slash_sym.status.success(),
            "kk add --path with trailing-slash symlink must fail closed"
        );

        let real_empty = dir.join("real-empty");
        fs::create_dir_all(&real_empty).unwrap();
        let sym_init = dir.join("sym-init");
        symlink(&real_empty, &sym_init).unwrap();
        let init_slash = kk()
            .arg("init")
            .arg(format!("{}/", sym_init.display()))
            .output()
            .unwrap();
        assert!(
            !init_slash.status.success(),
            "kk init on trailing-slash symlink must fail closed"
        );
    }

    // 5. Empty workspace glob errors; test-only package enforces `--locked` (H-7).
    let empty_ws = dir.join("empty-ws");
    fs::create_dir_all(empty_ws.join("empty")).unwrap();
    fs::write(
        empty_ws.join("Umibudo.toml"),
        "[workspace]\nmembers = [\"empty/*\"]\n",
    )
    .unwrap();
    assert!(
        !kk().arg("check").arg(&empty_ws).output().unwrap().status.success(),
        "empty workspace glob must fail in kk check"
    );
    assert!(
        !kk().arg("test").arg(&empty_ws).output().unwrap().status.success(),
        "empty workspace glob must fail in kk test"
    );

    let test_only = dir.join("test-only");
    fs::create_dir_all(test_only.join("tests")).unwrap();
    fs::write(
        test_only.join("Umibudo.toml"),
        "[package]\nname = \"test-only\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        test_only.join("tests/only-test.kk"),
        "test-only-ok = () -> assert-eq (2 + 2) 4\n",
    )
    .unwrap();
    assert!(
        !kk().args(["test", "--locked"]).arg(&test_only).output().unwrap().status.success(),
        "test-only package must enforce --locked before kk lock"
    );
    assert!(
        !kk()
            .args(["test", "--locked"])
            .arg(test_only.join("tests/only-test.kk"))
            .output()
            .unwrap()
            .status
            .success(),
        "single-file kk test --locked must fail when Umibudo.lock is missing"
    );
    assert!(kk().arg("lock").arg(&test_only).output().unwrap().status.success());
    assert!(
        kk().args(["test", "--locked"]).arg(&test_only).output().unwrap().status.success(),
        "test-only package must pass --locked after kk lock"
    );
    assert!(
        kk()
            .args(["test", "--locked"])
            .arg(test_only.join("tests/only-test.kk"))
            .output()
            .unwrap()
            .status
            .success(),
        "single-file kk test --locked must pass after kk lock"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave5_r1_test_filter_syntax_error_and_doc_workspace_dev_deps() {
    let dir = temp_dir("r1_filter_doc");

    // 1. M-8: `kk test <filter>` must NOT silently mask a syntax error in a non-matching test file.
    let pkg = dir.join("filter-pkg");
    fs::create_dir_all(pkg.join("tests")).unwrap();
    fs::write(
        pkg.join("Umibudo.toml"),
        "[package]\nname = \"filter-pkg\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        pkg.join("tests/good-test.kk"),
        "test-ok = () -> assert-eq 1 1\n",
    )
    .unwrap();
    fs::write(pkg.join("tests/broken-test.kk"), "((( unclosed syntax\n").unwrap();
    let filt_res = kk()
        .arg("test")
        .arg(&pkg)
        .arg("test-ok")
        .output()
        .unwrap();
    assert!(
        !filt_res.status.success(),
        "kk test <filter> must fail when a test file has a syntax error, stdout:\n{}",
        String::from_utf8_lossy(&filt_res.stdout)
    );

    // 2. M-9: `kk doc -p app <ws>` resolves workspace runtime deps via workspace
    // lock root and ignores `tests/` that import `[dev-dependencies]`.
    let ws = dir.join("doc-ws");
    let core = ws.join("crates/core-lib");
    let app = ws.join("crates/app");
    let dev_kit = dir.join("doc-dev-kit");
    for p in [&core, &app, &dev_kit] {
        fs::create_dir_all(p.join("src")).unwrap();
    }
    fs::create_dir_all(app.join("tests")).unwrap();
    fs::write(
        ws.join("Umibudo.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\n",
    )
    .unwrap();
    fs::write(
        dev_kit.join("Umibudo.toml"),
        "[package]\nname = \"doc-dev-kit\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(dev_kit.join("src/lib.kk"), "@pub { check-it }\ncheck-it = x -> x\n").unwrap();
    fs::write(
        core.join("Umibudo.toml"),
        "[package]\nname = \"core-lib\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        core.join("src/lib.kk"),
        "@pub { add-one }\nadd-one :: Int -> Int\nadd-one = n -> n + 1\n",
    )
    .unwrap();
    fs::write(
        app.join("Umibudo.toml"),
        r#"[package]
name = "app"
version = "0.1.0"

[dependencies]
core-lib = { path = "../core-lib" }

[dev-dependencies]
doc-dev-kit = { path = "../../../doc-dev-kit" }
"#,
    )
    .unwrap();
    fs::write(
        app.join("src/lib.kk"),
        ";;;; App API.\n\nuse core-lib.{ add-one }\n\n@pub { inc-twice }\n;;; Adds two.\ninc-twice :: Int -> Int\ninc-twice = n -> add-one (add-one n)\n",
    )
    .unwrap();
    fs::write(
        app.join("tests/app-test.kk"),
        "use app.{ inc-twice }\nuse doc-dev-kit.{ check-it }\ntest-it = () -> assert-eq (check-it (inc-twice 40)) 42\n",
    )
    .unwrap();
    assert!(kk().arg("lock").arg(&ws).output().unwrap().status.success());

    let doc_out = kk()
        .args(["doc", "-p", "app"])
        .arg(&ws)
        .output()
        .unwrap();
    assert!(
        doc_out.status.success(),
        "kk doc -p app failed: {}",
        String::from_utf8_lossy(&doc_out.stderr)
    );
    let md = String::from_utf8_lossy(&doc_out.stdout);
    assert!(md.contains("inc-twice :: Int -> Int"), "got:\n{}", md);
    assert!(
        !md.contains("test-it"),
        "tests/ must not pollute package API docs:\n{}",
        md
    );

    // M-1: `kk doc --output <symlink>` must refuse to overwrite a symlink.
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let victim = dir.join("doc-victim.txt");
        fs::write(&victim, "keep").unwrap();
        let sym_out = dir.join("doc-out.md");
        symlink(&victim, &sym_out).unwrap();
        let bad_doc = kk()
            .args(["doc", "-p", "app", "--output"])
            .arg(&sym_out)
            .arg(&ws)
            .output()
            .unwrap();
        assert!(!bad_doc.status.success(), "kk doc must refuse symlink --output");
        assert_eq!(fs::read_to_string(&victim).unwrap(), "keep");
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave5_r2_cache_scope_invalidation_pure_memory_cap_and_symlink_ancestor_mount() {
    let dir = temp_dir("r2_fixes");

    // 1. R2-H1: Moving a dependency from `[dependencies]` to `[dev-dependencies]`
    // MUST invalidate warm `.umibudo/cache/` check and bytecode entries.
    let app = dir.join("cache-scope-app");
    let kit = dir.join("cache-kit");
    fs::create_dir_all(app.join("src")).unwrap();
    fs::create_dir_all(app.join("examples")).unwrap();
    fs::create_dir_all(kit.join("src")).unwrap();

    fs::write(
        kit.join("Umibudo.toml"),
        "[package]\nname = \"cache-kit\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(kit.join("src/lib.kk"), "@pub { secret }\nsecret = 41\n").unwrap();

    fs::write(
        app.join("Umibudo.toml"),
        r#"[package]
name = "cache-scope-app"
version = "0.1.0"

[dependencies]
cache-kit = { path = "../cache-kit" }
"#,
    )
    .unwrap();
    fs::write(
        app.join("src/helper.kk"),
        "use cache-kit.{ secret }\n@pub { bump }\nbump = n -> n + secret\n",
    )
    .unwrap();
    fs::write(
        app.join("src/lib.kk"),
        "use helper.{ bump }\n@pub { run-bump }\nrun-bump = n -> bump n\n",
    )
    .unwrap();
    fs::write(
        app.join("examples/demo.kk"),
        "use helper.{ bump }\nuse std.io.{ println }\nprintln (to-string (bump 1))\n",
    )
    .unwrap();

    // Warm the persistent cache while `cache-kit` is in `[dependencies]`.
    let warm_chk = kk().args(["check", "--tests"]).arg(&app).output().unwrap();
    assert!(
        warm_chk.status.success(),
        "warm check failed: {}",
        String::from_utf8_lossy(&warm_chk.stderr)
    );
    let ex_bin_1 = dir.join("demo-v1");
    let warm_bld = kk()
        .args(["build", "--example", "demo", "-o"])
        .arg(&ex_bin_1)
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        warm_bld.status.success(),
        "warm build failed: {}",
        String::from_utf8_lossy(&warm_bld.stderr)
    );

    // Move `cache-kit` to `[dev-dependencies]` WITHOUT touching any `.kk` file.
    fs::write(
        app.join("Umibudo.toml"),
        r#"[package]
name = "cache-scope-app"
version = "0.1.0"

[dev-dependencies]
cache-kit = { path = "../cache-kit" }
"#,
    )
    .unwrap();
    assert!(
        !kk().args(["check", "--tests"]).arg(&app).output().unwrap().status.success(),
        "warm cache must NOT bypass [dev-dependencies] isolation in kk check --tests"
    );
    let ex_bin_2 = dir.join("demo-v2");
    assert!(
        !kk()
            .args(["build", "--example", "demo", "-o"])
            .arg(&ex_bin_2)
            .arg(&app)
            .output()
            .unwrap()
            .status
            .success(),
        "warm cache must NOT bypass [dev-dependencies] isolation in kk build --example"
    );

    // 2. R2-H2 & R2-L1: Untrusted manifest `[build].memory-budget = i64::MAX`
    // MUST remain clamped to `SANDBOX_MEMORY_BUDGET` (16 MiB) under `--profile=pure`,
    // and `--profile=pure` must NOT create `.umibudo/cache/`.
    let untrusted = dir.join("untrusted-pure");
    fs::create_dir_all(untrusted.join("src")).unwrap();
    fs::write(
        untrusted.join("Umibudo.toml"),
        format!(
            "[package]\nname = \"untrusted-pure\"\nversion = \"0.1.0\"\n\n[build]\nprofile = \"cli\"\nstep-budget = {}\nmemory-budget = {}\n",
            i64::MAX,
            i64::MAX
        ),
    )
    .unwrap();
    fs::write(
        untrusted.join("src/main.kk"),
        "use std.io.{ println }\nprintln \"bounded\"\n",
    )
    .unwrap();
    let gen_pure_rs = dir.join("pure-bounded.rs");
    let emit_pure = kk()
        .args(["build", "--profile=pure", "--emit-rust", "-o"])
        .arg(&gen_pure_rs)
        .arg(&untrusted)
        .output()
        .unwrap();
    assert!(
        emit_pure.status.success(),
        "pure emit-rust failed: {}",
        String::from_utf8_lossy(&emit_pure.stderr)
    );
    let rs_txt = fs::read_to_string(&gen_pure_rs).unwrap();
    assert!(
        rs_txt.contains(".with_memory_budget(16777216)"),
        "CLI `--profile=pure` must clamp untrusted memory-budget to 16 MiB:\n{}",
        rs_txt
    );
    assert!(
        rs_txt.contains("Host::sandbox(5000000)"),
        "CLI `--profile=pure` must clamp untrusted step-budget to 5_000_000:\n{}",
        rs_txt
    );
    assert!(
        !rs_txt.contains(&i64::MAX.to_string()),
        "CLI `--profile=pure` must never emit unclamped manifest budget:\n{}",
        rs_txt
    );
    assert!(
        !untrusted.join(".umibudo").exists(),
        "`--profile=pure` must not write `.umibudo/cache/` into untrusted package directory"
    );

    // 3. R2-H3: Symlinked workspace mount ancestor (`sym-mount -> real-mount`)
    // MUST succeed for `kk init`, `kk add --path`, `kk check`, `kk run`, and `kk clean`,
    // while symlinks introduced by the relative path itself (`../sym-dep/` or
    // `../sym-parent/real`) MUST still fail closed.
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let real_mount = dir.join("real-mount");
        let sym_mount = dir.join("sym-mount");
        fs::create_dir_all(real_mount.join("ws/dep-lib/src")).unwrap();
        fs::create_dir_all(real_mount.join("ws/app-pkg")).unwrap();
        symlink(&real_mount, &sym_mount).unwrap();

        fs::write(
            real_mount.join("ws/dep-lib/Umibudo.toml"),
            "[package]\nname = \"dep-lib\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        fs::write(
            real_mount.join("ws/dep-lib/src/lib.kk"),
            "@pub { answer }\nanswer = 42\n",
        )
        .unwrap();

        let mounted_app = sym_mount.join("ws/app-pkg");
        let init_m = kk().arg("init").arg(&mounted_app).output().unwrap();
        assert!(
            init_m.status.success(),
            "kk init through symlinked mount failed: {}",
            String::from_utf8_lossy(&init_m.stderr)
        );
        let add_m = kk()
            .args(["add", "dep-lib", "--path", "../dep-lib"])
            .arg(&mounted_app)
            .output()
            .unwrap();
        assert!(
            add_m.status.success(),
            "kk add --path through symlinked mount failed: {}",
            String::from_utf8_lossy(&add_m.stderr)
        );
        fs::write(
            mounted_app.join("src/main.kk"),
            "use dep-lib.{ answer }\nuse std.io.{ println }\nprintln (to-string answer)\n",
        )
        .unwrap();
        let run_m = kk().arg("run").arg(&mounted_app).output().unwrap();
        assert!(
            run_m.status.success(),
            "kk run through symlinked mount failed: {}",
            String::from_utf8_lossy(&run_m.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&run_m.stdout), "42\n");
        let clean_m = kk().arg("clean").arg(&mounted_app).output().unwrap();
        assert!(
            clean_m.status.success(),
            "kk clean through symlinked mount failed: {}",
            String::from_utf8_lossy(&clean_m.stderr)
        );

        // Intermediate symlink in the relative dep path itself MUST still fail closed.
        let sym_inter = real_mount.join("ws/sym-inter");
        symlink(real_mount.join("ws"), &sym_inter).unwrap();
        let bad_inter = kk()
            .args(["add", "evil-inter", "--path", "../sym-inter/dep-lib"])
            .arg(&mounted_app)
            .output()
            .unwrap();
        assert!(
            !bad_inter.status.success(),
            "intermediate symlink in relative dep path must still fail closed"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
