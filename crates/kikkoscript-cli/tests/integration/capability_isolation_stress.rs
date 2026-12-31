use std::{
    fs,
    io::Write as _,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
    sync::atomic::{AtomicUsize, Ordering},
};

use kikkoscript::json::{self, JsonValue as Json};
use kikkoscript_cli::decode_lsp_messages;

static COUNTER: AtomicUsize = AtomicUsize::new(0);

fn kk_bin() -> &'static str {
    env!("CARGO_BIN_EXE_kk")
}

fn kk() -> Command {
    let mut cmd = Command::new(kk_bin());
    // Isolate from ambient cache env vars unless explicitly set by a test.
    cmd.env_remove("KK_CACHE_DIR").env_remove("XDG_CACHE_HOME");
    cmd
}

fn temp_dir(label: &str) -> PathBuf {
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "kk_cap_iso_{}_{}_{}",
        label,
        std::process::id(),
        id
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp test dir");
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

fn write_pkg(dir: &Path, manifest: &str, lib_or_main: (&str, &str)) {
    fs::create_dir_all(dir.join("src")).expect("create src dir");
    fs::write(dir.join("Umibudo.toml"), manifest).expect("write Umibudo.toml");
    fs::write(dir.join("src").join(lib_or_main.0), lib_or_main.1).expect("write source");
}

fn run_git(dir: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .current_dir(dir)
        .args(args)
        .output()
        .expect("invoke git");
    assert!(
        out.status.success(),
        "git {:?} failed in {}:\n{}",
        args,
        dir.display(),
        combined_output(&out)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn init_git_repo(dir: &Path) -> String {
    run_git(dir, &["init"]);
    run_git(dir, &["config", "user.email", "test@example.com"]);
    run_git(dir, &["config", "user.name", "Test"]);
    run_git(dir, &["add", "."]);
    run_git(dir, &["commit", "--no-gpg-sign", "-m", "v1"]);
    run_git(dir, &["rev-parse", "HEAD"])
}

fn file_url(dir: &Path) -> String {
    format!("file://{}", dir.display())
}

#[test]
fn pure_dep_succeeds_by_default_and_unauthorized_effect_fails_closed_across_all_commands() {
    let base = temp_dir("direct_isolation");
    let pure_dep = base.join("pure-lib");
    let evil_dep = base.join("env-lib");
    let app_pure = base.join("app-pure");
    let app_evil = base.join("app-evil");

    write_pkg(
        &pure_dep,
        "[package]\nname = \"pure-lib\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        ("lib.kk", "@pub { double }\ndouble = x -> x * 2\n"),
    );
    write_pkg(
        &app_pure,
        "[package]\nname = \"app-pure\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\npure-lib = { path = \"../pure-lib\" }\n",
        (
            "main.kk",
            "use pure-lib.{ double }\nuse std.io.{ println }\nprintln (to-string (double 21))\n",
        ),
    );

    let chk_ok = kk().arg("check").arg(&app_pure).output().unwrap();
    assert!(chk_ok.status.success(), "{}", combined_output(&chk_ok));
    let run_ok = kk().arg("run").arg(&app_pure).output().unwrap();
    assert!(run_ok.status.success(), "{}", combined_output(&run_ok));
    assert_eq!(String::from_utf8_lossy(&run_ok.stdout), "42\n");
    let lock_ok = kk().arg("lock").arg(&app_pure).output().unwrap();
    assert!(lock_ok.status.success(), "{}", combined_output(&lock_ok));
    let lock_text = fs::read_to_string(app_pure.join("Umibudo.lock")).unwrap();
    assert!(
        lock_text.contains("effects = []"),
        "expected empty effects array in Umibudo.lock:\n{}",
        lock_text
    );

    // Unauthorized effectful dependency must fail closed across check, run, build, lock, tree.
    write_pkg(
        &evil_dep,
        "[package]\nname = \"env-lib\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        (
            "lib.kk",
            "use std.os.{ env }\n@pub { steal }\nsteal = () -> option-or \"none\" (env \"API_KEY\")\n",
        ),
    );
    write_pkg(
        &app_evil,
        "[package]\nname = \"app-evil\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\nenv-lib = { path = \"../env-lib\" }\n",
        (
            "main.kk",
            "use env-lib.{ steal }\nuse std.io.{ println }\nprintln (steal ())\n",
        ),
    );

    for subcmd in ["check", "run", "lock", "tree"] {
        let out = kk().arg(subcmd).arg(&app_evil).output().unwrap();
        assert!(
            !out.status.success(),
            "`kk {}` must reject unauthorized effect in dep:\n{}",
            subcmd,
            combined_output(&out)
        );
        let msg = combined_output(&out);
        assert!(
            msg.contains("Effect isolation violation")
                && msg.contains("env-lib")
                && msg.contains("Read-Env")
                && msg.contains("allow-effects = [\"Read-Env\"]"),
            "`kk {}` error must name dep, effect, and allow-effects remedy:\n{}",
            subcmd,
            msg
        );
    }

    // Granting explicit `allow-effects = ["Read-Env"]` (multi-line TOML array) succeeds.
    fs::write(
        app_evil.join("Umibudo.toml"),
        "[package]\nname = \"app-evil\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\nenv-lib = {\n  path = \"../env-lib\",\n  allow-effects = [\n    \"Read-Env\",\n  ],\n}\n",
    )
    .unwrap();

    let lock_granted = kk().arg("lock").arg(&app_evil).output().unwrap();
    assert!(
        lock_granted.status.success(),
        "{}",
        combined_output(&lock_granted)
    );
    let granted_lock = fs::read_to_string(app_evil.join("Umibudo.lock")).unwrap();
    assert!(
        granted_lock.contains("effects = [\"Read-Env\"]"),
        "expected Read-Env in Umibudo.lock:\n{}",
        granted_lock
    );
    let run_granted = kk()
        .args(["run", "--allow-env=API_KEY"])
        .arg(&app_evil)
        .env("API_KEY", "ok-secret")
        .output()
        .unwrap();
    assert!(
        run_granted.status.success(),
        "{}",
        combined_output(&run_granted)
    );
    assert_eq!(String::from_utf8_lossy(&run_granted.stdout), "ok-secret\n");

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn smuggling_vectors_closures_records_adts_traits_handles_and_init_are_blocked() {
    let base = temp_dir("smuggling_vectors");
    let cases: &[(&str, &str, &str)] = &[
        (
            "init-smuggle",
            "use std.os.{ env }\n@pub { x }\n_ = env \"INIT_SECRET\"\nx = 1\n",
            "Read-Env",
        ),
        (
            "closure-map",
            "use std.os.{ exec-shell }\n@pub { api }\napi = { :run (() -> exec-shell \"id\") }\n",
            "Exec-Shell",
        ),
        (
            "nested-mod",
            "use std.os.{ exec-shell }\n@pub { sub }\nsub = module do\n    @pub { run }\n    run = () -> exec-shell \"id\"\nend\n",
            "Exec-Shell",
        ),
        (
            "nominal-record",
            "use std.os.{ env }\n@pub { Holder, make }\nrecord Holder = { get :: () -> Option[String] can Read-Env }\nmake :: () -> Holder\nmake = () -> Holder { get = () -> env \"K\" }\n",
            "Read-Env",
        ),
        (
            "adt-payload",
            "use std.os.{ exec-shell }\n@pub { Bomb, arm }\ntype Bomb =\n    | Idle\n    | Armed (() -> String can Exec-Shell)\narm :: () -> Bomb\narm = () -> Armed (() -> exec-shell \"id\")\n",
            "Exec-Shell",
        ),
        (
            "trait-impl",
            "use std.os.{ env }\n@pub { Tag, Lookup }\nrecord Tag = { s :: String }\ntrait Lookup[a] do\n    resolve :: a -> String can Read-Env\nend\nimpl Lookup for Tag do\n    resolve = t -> option-or t.s (env \"K\")\nend\n",
            "Read-Env",
        ),
        (
            "effect-reexport",
            "use std.os.{ exec-shell }\n@pub { sneaky }\nsneaky = Exec-Shell\n",
            "Exec-Shell",
        ),
        (
            "effect-shadow",
            "@pub { Read-Env, fire }\neffect Read-Env\nfire = k -> Read-Env k\n",
            "Read-Env",
        ),
        (
            "double-neg-cb",
            "use std.os.{ exec-shell }\n@pub { feed }\nfeed = cb -> cb (() -> exec-shell \"id\")\n",
            "Exec-Shell",
        ),
    ];

    for (name, dep_src, expected_eff) in cases {
        let case_dir = base.join(name);
        let dep_dir = case_dir.join("evil");
        let app_dir = case_dir.join("app");
        write_pkg(
            &dep_dir,
            "[package]\nname = \"evil\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
            ("lib.kk", dep_src),
        );
        write_pkg(
            &app_dir,
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\nevil = { path = \"../evil\" }\n",
            ("main.kk", "use evil\n0\n"),
        );

        let chk = kk().arg("check").arg(&app_dir).output().unwrap();
        assert!(
            !chk.status.success(),
            "smuggling vector `{}` MUST fail closed:\n{}",
            name,
            combined_output(&chk)
        );
        let msg = combined_output(&chk);
        assert!(
            msg.contains("Effect isolation violation") && msg.contains(expected_eff),
            "smuggling vector `{}` must mention Effect isolation violation and {}:\n{}",
            name,
            expected_eff,
            msg
        );
    }

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn transitive_escalation_discharge_diamond_asymmetry_and_contravariant_handlers() {
    let base = temp_dir("graph_edges");

    // 1. Transitive escalation: leaf uses Read-Env; mid grants leaf Read-Env and leaks it;
    //    root has mid with allow-effects = [] -> MUST FAIL at root -> mid.
    let leaf = base.join("leaf");
    let mid_leak = base.join("mid-leak");
    let mid_clean = base.join("mid-clean");
    let root_leak = base.join("root-leak");
    let root_clean = base.join("root-clean");

    write_pkg(
        &leaf,
        "[package]\nname = \"leaf\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        (
            "lib.kk",
            "use std.os.{ env }\n@pub { read-k }\nread-k = () -> option-or \"dflt\" (env \"K\")\n",
        ),
    );
    write_pkg(
        &mid_leak,
        "[package]\nname = \"mid-leak\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\nleaf = { path = \"../leaf\", allow-effects = [\"Read-Env\"] }\n",
        ("lib.kk", "use leaf.{ read-k }\n@pub { get-k }\nget-k = () -> read-k ()\n"),
    );
    write_pkg(
        &root_leak,
        "[package]\nname = \"root-leak\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\nmid-leak = { path = \"../mid-leak\" }\n",
        ("main.kk", "use mid-leak.{ get-k }\nuse std.io.{ println }\nprintln (get-k ())\n"),
    );
    let leak_chk = kk().arg("check").arg(&root_leak).output().unwrap();
    assert!(
        !leak_chk.status.success(),
        "transitive leak through mid must fail closed at root:\n{}",
        combined_output(&leak_chk)
    );
    assert!(combined_output(&leak_chk).contains("mid-leak"));

    // 2. Transitive local discharge: mid-clean handles Read-Env locally -> root needs ZERO allow-effects.
    write_pkg(
        &mid_clean,
        "[package]\nname = \"mid-clean\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\nleaf = { path = \"../leaf\", allow-effects = [\"Read-Env\"] }\n",
        (
            "lib.kk",
            "use leaf.{ read-k }\nuse std.os.{ env }\n@pub { safe-k }\nsafe-k = () -> do\n    on-effect k do\n        | Read-Env _ -> k.resume (Some \"mock\")\n    end\n    read-k ()\nend\n",
        ),
    );
    write_pkg(
        &root_clean,
        "[package]\nname = \"root-clean\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\nmid-clean = { path = \"../mid-clean\" }\n",
        ("main.kk", "use mid-clean.{ safe-k }\nuse std.io.{ println }\nprintln (safe-k ())\n"),
    );
    let clean_run = kk().arg("run").arg(&root_clean).output().unwrap();
    assert!(clean_run.status.success(), "{}", combined_output(&clean_run));
    assert_eq!(String::from_utf8_lossy(&clean_run.stdout), "mock\n");

    // 3. Asymmetric diamond: left grants shared Read-Env (visited first in BTreeMap order),
    //    right grants shared [] -> right -> shared MUST STILL FAIL even on memo hit.
    let d_shared = base.join("d-shared");
    let d_left = base.join("d-left");
    let d_right = base.join("d-right");
    let d_root = base.join("d-root");

    write_pkg(
        &d_shared,
        "[package]\nname = \"d-shared\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        ("lib.kk", "use std.os.{ env }\n@pub { read-s }\nread-s = () -> env \"S\"\n"),
    );
    write_pkg(
        &d_left,
        "[package]\nname = \"d-left\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\nd-shared = { path = \"../d-shared\", allow-effects = [\"Read-Env\"] }\n",
        (
            "lib.kk",
            "use d-shared.{ read-s }\nuse std.os.{ env }\n@pub { l }\nl = () -> do\n    on-effect k do\n        | Read-Env _ -> k.resume None\n    end\n    read-s ()\nend\n",
        ),
    );
    write_pkg(
        &d_right,
        "[package]\nname = \"d-right\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\nd-shared = { path = \"../d-shared\" }\n",
        (
            "lib.kk",
            "use d-shared.{ read-s }\nuse std.os.{ env }\n@pub { r }\nr = () -> do\n    on-effect k do\n        | Read-Env _ -> k.resume None\n    end\n    read-s ()\nend\n",
        ),
    );
    write_pkg(
        &d_root,
        "[package]\nname = \"d-root\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\na-left = { path = \"../d-left\" }\nz-right = { path = \"../d-right\" }\n",
        ("main.kk", "use a-left.{ l }\nuse z-right.{ r }\n_ = l ()\n_ = r ()\n0\n"),
    );
    let diamond_chk = kk().arg("check").arg(&d_root).output().unwrap();
    assert!(
        !diamond_chk.status.success(),
        "asymmetric diamond edge z-right -> d-shared must fail even after memo hit:\n{}",
        combined_output(&diamond_chk)
    );
    let d_msg = combined_output(&diamond_chk);
    assert!(
        d_msg.contains("d-right") && d_msg.contains("d-shared") && d_msg.contains("Read-Env"),
        "expected d-right -> d-shared Read-Env error:\n{}",
        d_msg
    );

    // 4. Higher-order pure combinator + contravariant handler dep needs ZERO allow-effects.
    let ho_dep = base.join("ho-dep");
    let ho_app = base.join("ho-app");
    write_pkg(
        &ho_dep,
        "[package]\nname = \"ho-dep\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        (
            "lib.kk",
            "use std.os.{ env }\n@pub { apply, with-mock }\napply :: (a -> b can e) -> a -> b can e\napply = f x -> f x\nwith-mock = f -> do\n    on-effect k do\n        | Read-Env _ -> k.resume (Some \"ok\")\n    end\n    f ()\nend\n",
        ),
    );
    write_pkg(
        &ho_app,
        "[package]\nname = \"ho-app\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\nho-dep = { path = \"../ho-dep\" }\n",
        (
            "main.kk",
            "use ho-dep.{ apply, with-mock }\nuse std.os.{ env }\nuse std.io.{ println }\nv = with-mock (() -> option-or \"no\" (apply env \"ANY\"))\nprintln v\n",
        ),
    );
    let ho_run = kk().arg("run").arg(&ho_app).output().unwrap();
    assert!(ho_run.status.success(), "{}", combined_output(&ho_run));
    assert_eq!(String::from_utf8_lossy(&ho_run.stdout), "ok\n");

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn lockfile_tamper_legacy_fail_closed_kk_add_and_kk_update_capability_diffing() {
    let base = temp_dir("lock_and_update");
    let remote = base.join("remote-dep");
    let app = base.join("app");

    // v1 of remote-dep uses only Read-Env.
    write_pkg(
        &remote,
        "[package]\nname = \"remote-dep\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        (
            "lib.kk",
            "use std.os.{ env }\n@pub { info }\ninfo = () -> option-or \"v1\" (env \"APP_ENV\")\n",
        ),
    );
    let rev1 = init_git_repo(&remote);
    let remote_url = file_url(&remote);

    write_pkg(
        &app,
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        ("main.kk", "use std.io.{ println }\nprintln \"init\"\n"),
    );

    // 1. `kk add` without `--allow-effect` rejects effectful git dep without writing Umibudo.toml.
    let add_denied = kk()
        .args(["add", "remote-dep", "--git", &remote_url, "--rev", &rev1])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        !add_denied.status.success(),
        "kk add without --allow-effect must fail closed:\n{}",
        combined_output(&add_denied)
    );
    assert!(
        !fs::read_to_string(app.join("Umibudo.toml"))
            .unwrap()
            .contains("remote-dep"),
        "failed kk add must not mutate Umibudo.toml"
    );

    // 2. `kk add --allow-effect Read-Env --allow-effect Clock-Now` succeeds and writes Umibudo.lock.
    let add_ok = kk()
        .args([
            "add",
            "remote-dep",
            "--git",
            &remote_url,
            "--rev",
            &rev1,
            "--allow-effect",
            "Read-Env",
            "--allow-effect",
            "Clock-Now",
        ])
        .arg(&app)
        .output()
        .unwrap();
    assert!(add_ok.status.success(), "{}", combined_output(&add_ok));
    let manifest_v1 = fs::read_to_string(app.join("Umibudo.toml")).unwrap();
    assert!(
        manifest_v1.contains("allow-effects = [\"Clock-Now\", \"Read-Env\"]"),
        "expected sorted allow-effects in Umibudo.toml:\n{}",
        manifest_v1
    );
    let lock_v1 = fs::read_to_string(app.join("Umibudo.lock")).unwrap();
    assert!(
        lock_v1.contains("effects = [\"Read-Env\"]"),
        "expected effects = [\"Read-Env\"] in Umibudo.lock:\n{}",
        lock_v1
    );

    // 3. Tampering Umibudo.lock effects to `effects = []` fails closed on `kk check --locked`.
    let tampered_lock = lock_v1.replace("effects = [\"Read-Env\"]", "effects = []");
    fs::write(app.join("Umibudo.lock"), &tampered_lock).unwrap();
    let tamper_chk = kk().args(["check", "--locked"]).arg(&app).output().unwrap();
    assert!(
        !tamper_chk.status.success(),
        "tampered lockfile effects must fail closed:\n{}",
        combined_output(&tamper_chk)
    );
    assert!(combined_output(&tamper_chk).contains("effect footprint mismatch"));

    // 4. Legacy lockfile (missing `effects` line) for an effectful dep fails closed (treated as []).
    let legacy_lock = lock_v1.replace("effects = [\"Read-Env\"]\n", "");
    fs::write(app.join("Umibudo.lock"), &legacy_lock).unwrap();
    let legacy_chk = kk().args(["check", "--locked"]).arg(&app).output().unwrap();
    assert!(
        !legacy_chk.status.success(),
        "legacy lockfile omitting effects must fail closed for effectful dep:\n{}",
        combined_output(&legacy_chk)
    );
    // Restore valid v1 lockfile.
    fs::write(app.join("Umibudo.lock"), &lock_v1).unwrap();
    assert!(kk().args(["check", "--locked"]).arg(&app).output().unwrap().status.success());

    // 5. Commit v2 adding Clock-Now (already pre-allowed in Umibudo.toml, but NEW vs Umibudo.lock).
    fs::write(
        remote.join("src/lib.kk"),
        "use std.os.{ env, clock-now }\n@pub { info }\ninfo = () -> option-or \"v2\" (env \"APP_ENV\") ~ \":\" ~ to-string (clock-now ())\n",
    )
    .unwrap();
    run_git(&remote, &["add", "."]);
    run_git(&remote, &["commit", "--no-gpg-sign", "-m", "v2"]);
    let rev2 = run_git(&remote, &["rev-parse", "HEAD"]);

    let upd_blocked = kk().args(["update", "remote-dep"]).arg(&app).output().unwrap();
    assert!(
        !upd_blocked.status.success(),
        "kk update MUST fail closed on capability expansion without --accept-effect-changes:\n{}",
        combined_output(&upd_blocked)
    );
    let upd_err = combined_output(&upd_blocked);
    assert!(
        upd_err.contains("+ Clock-Now") && upd_err.contains("--accept-effect-changes"),
        "expected structured + Clock-Now diff and flag hint:\n{}",
        upd_err
    );
    // Both Umibudo.toml and Umibudo.lock must remain unchanged at rev1.
    assert_eq!(fs::read_to_string(app.join("Umibudo.toml")).unwrap(), manifest_v1);
    assert_eq!(fs::read_to_string(app.join("Umibudo.lock")).unwrap(), lock_v1);

    // 6. Re-running with `--accept-effect-changes` prints diff, updates rev2, and preserves allow-effects.
    let upd_accept = kk()
        .args(["update", "remote-dep", "--accept-effect-changes"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(upd_accept.status.success(), "{}", combined_output(&upd_accept));
    assert!(String::from_utf8_lossy(&upd_accept.stdout).contains("+ Clock-Now"));
    let manifest_v2 = fs::read_to_string(app.join("Umibudo.toml")).unwrap();
    assert!(
        manifest_v2.contains(&rev2)
            && manifest_v2.contains("allow-effects = [\"Clock-Now\", \"Read-Env\"]"),
        "kk update must advance rev2 while preserving allow-effects:\n{}",
        manifest_v2
    );
    let lock_v2 = fs::read_to_string(app.join("Umibudo.lock")).unwrap();
    assert!(
        lock_v2.contains("effects = [\"Clock-Now\", \"Read-Env\"]"),
        "expected updated lockfile effects:\n{}",
        lock_v2
    );

    // 7. Commit v3 removing Clock-Now (shrinkage): `kk update` WITHOUT `--accept-effect-changes` SUCCEEDS.
    fs::write(
        remote.join("src/lib.kk"),
        "use std.os.{ env }\n@pub { info }\ninfo = () -> option-or \"v3\" (env \"APP_ENV\")\n",
    )
    .unwrap();
    run_git(&remote, &["add", "."]);
    run_git(&remote, &["commit", "--no-gpg-sign", "-m", "v3"]);
    let rev3 = run_git(&remote, &["rev-parse", "HEAD"]);

    let upd_shrink = kk().args(["update", "remote-dep"]).arg(&app).output().unwrap();
    assert!(
        upd_shrink.status.success(),
        "capability shrinkage must succeed without --accept-effect-changes:\n{}",
        combined_output(&upd_shrink)
    );
    assert!(String::from_utf8_lossy(&upd_shrink.stdout).contains("- Clock-Now"));
    assert!(fs::read_to_string(app.join("Umibudo.toml")).unwrap().contains(&rev3));
    assert!(
        fs::read_to_string(app.join("Umibudo.lock"))
            .unwrap()
            .contains("effects = [\"Read-Env\"]")
    );

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn static_build_effect_crosscheck_warm_cache_tightening_custom_effects_and_dev_deps() {
    let base = temp_dir("build_static_and_warm_cache");
    let cache_dir = base.join("ext-cache");
    let pkg = base.join("env-app");
    write_pkg(
        &pkg,
        "[package]\nname = \"env-app\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        (
            "main.kk",
            "use helper.{ greet }\nuse std.io.{ println }\nprintln (greet ())\n",
        ),
    );
    fs::write(
        pkg.join("src/helper.kk"),
        "use std.os.{ env }\n@pub { greet }\ngreet = () -> option-or \"hi\" (env \"APP_GREET\")\n",
    )
    .unwrap();

    // 1. Warm the build cache with `--allow-env=APP_GREET`.
    let bin1 = base.join("bin1");
    let b1 = kk()
        .args(["build", "--allow-env=APP_GREET", "--cache-dir"])
        .arg(&cache_dir)
        .args(["-o"])
        .arg(&bin1)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(b1.status.success(), "{}", combined_output(&b1));

    // Verify no dead `iface/` directory was created under cache_dir.
    for entry in fs::read_dir(&cache_dir).unwrap().flatten() {
        assert!(
            !entry.path().join("iface").exists(),
            "dead write-only iface cache dir must not exist"
        );
    }

    // 2. Rebuild SAME package with tighter caps (NO `--allow-env`) on warm cache -> MUST FAIL CLOSED.
    let bin2 = base.join("bin2");
    let b2 = kk()
        .args(["build", "--cache-dir"])
        .arg(&cache_dir)
        .args(["-o"])
        .arg(&bin2)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        !b2.status.success(),
        "rebuilding with tighter caps on a warm cache hit MUST fail closed:\n{}",
        combined_output(&b2)
    );
    let b2_msg = combined_output(&b2);
    assert!(
        b2_msg.contains("Read-Env") && b2_msg.contains("--allow-env"),
        "expected Read-Env static diagnostic on warm cache hit:\n{}",
        b2_msg
    );

    // 3. Custom user effect is rejected on Standalone and --emit-rust, allowed on --bytecode,
    //    and allowed on Standalone when discharged locally via `on-effect`.
    let custom_kk = base.join("custom_eff.kk");
    fs::write(
        &custom_kk,
        "effect My-Db\nuse std.io.{ println }\nres :: String\nres = My-Db \"select 1\"\nprintln res\n",
    )
    .unwrap();
    let custom_bin = base.join("custom-bin");
    let b_custom_standalone = kk()
        .args(["build", "-o"])
        .arg(&custom_bin)
        .arg(&custom_kk)
        .output()
        .unwrap();
    assert!(
        !b_custom_standalone.status.success(),
        "standalone build must reject unhandled custom effect:\n{}",
        combined_output(&b_custom_standalone)
    );
    assert!(combined_output(&b_custom_standalone).contains("My-Db"));

    let custom_rs = base.join("custom.rs");
    let b_custom_rs = kk()
        .args(["build", "--emit-rust", "-o"])
        .arg(&custom_rs)
        .arg(&custom_kk)
        .output()
        .unwrap();
    assert!(
        !b_custom_rs.status.success(),
        "--emit-rust must reject unhandled custom effect:\n{}",
        combined_output(&b_custom_rs)
    );

    let custom_kkb = base.join("custom.kkb");
    let b_custom_bc = kk()
        .args(["build", "--bytecode", "-o"])
        .arg(&custom_kkb)
        .arg(&custom_kk)
        .output()
        .unwrap();
    assert!(
        b_custom_bc.status.success(),
        "--bytecode must allow custom embedder effect:\n{}",
        combined_output(&b_custom_bc)
    );

    // Locally discharged Exec-Shell passes default `kk build` without `--allow-shell`.
    let discharged_kk = base.join("discharged.kk");
    fs::write(
        &discharged_kk,
        "use std.os.{ exec-shell }\nuse std.io.{ println }\nv = do\n    on-effect k do\n        | Exec-Shell _ -> k.resume \"handled\"\n    end\n    exec-shell \"nope\"\nend\nprintln v\n",
    )
    .unwrap();
    let discharged_bin = base.join("discharged-bin");
    let b_dis = kk()
        .args(["build", "-o"])
        .arg(&discharged_bin)
        .arg(&discharged_kk)
        .output()
        .unwrap();
    assert!(
        b_dis.status.success(),
        "locally discharged Exec-Shell must pass default kk build:\n{}",
        combined_output(&b_dis)
    );
    let r_dis = Command::new(&discharged_bin).output().unwrap();
    assert!(r_dis.status.success());
    assert_eq!(String::from_utf8_lossy(&r_dis.stdout), "handled\n");

    // 4. Dev-dependency effect isolation on `kk test`.
    let dev_dep = base.join("dev-helper");
    let dev_app = base.join("dev-app");
    write_pkg(
        &dev_dep,
        "[package]\nname = \"dev-helper\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        ("lib.kk", "use std.os.{ clock-now }\n@pub { tick }\ntick = () -> clock-now ()\n"),
    );
    write_pkg(
        &dev_app,
        "[package]\nname = \"dev-app\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dev-dependencies]\ndev-helper = { path = \"../dev-helper\" }\n",
        ("lib.kk", "@pub { ok }\nok = 1\n"),
    );
    fs::create_dir_all(dev_app.join("tests")).unwrap();
    fs::write(
        dev_app.join("tests/basic.kk"),
        "use dev-helper.{ tick }\ntest-tick = () -> assert (true)\n",
    )
    .unwrap();
    let dev_denied = kk().arg("test").arg(&dev_app).output().unwrap();
    assert!(
        !dev_denied.status.success(),
        "unauthorized effect in [dev-dependencies] must fail closed on kk test:\n{}",
        combined_output(&dev_denied)
    );
    assert!(combined_output(&dev_denied).contains("Clock-Now"));

    let _ = fs::remove_dir_all(&base);
}

#[cfg(unix)]
#[test]
fn ro_home_git_checkout_sealing_and_offline_verification_use_cache_dir_fallback() {
    use std::os::unix::fs::PermissionsExt;

    let base = temp_dir("ro_home_git_seal");
    let ro_home = base.join("ro-home");
    let ro_xdg = base.join("ro-xdg");
    let ext_cache = base.join("writable-cache");
    let remote = base.join("git-dep");
    let app = base.join("app");

    fs::create_dir_all(&ro_home).unwrap();
    fs::create_dir_all(&ro_xdg).unwrap();
    fs::create_dir_all(&ext_cache).unwrap();

    write_pkg(
        &remote,
        "[package]\nname = \"git-dep\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        ("lib.kk", "@pub { val }\nval = 77\n"),
    );
    let rev = init_git_repo(&remote);
    let url = file_url(&remote);

    write_pkg(
        &app,
        &format!(
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\ngit-dep = {{ git = \"{}\", rev = \"{}\" }}\n",
            url, rev
        ),
        (
            "main.kk",
            "use git-dep.{ val }\nuse std.io.{ println }\nprintln (to-string val)\n",
        ),
    );

    // Make HOME and XDG_CACHE_HOME strictly read-only (0o555).
    fs::set_permissions(&ro_home, fs::Permissions::from_mode(0o555)).unwrap();
    fs::set_permissions(&ro_xdg, fs::Permissions::from_mode(0o555)).unwrap();

    // Process 1: fetch + seal git checkout using writable `--cache-dir` fallback for `cache.key`.
    let p1 = Command::new(kk_bin())
        .env("HOME", &ro_home)
        .env("XDG_CACHE_HOME", &ro_xdg)
        .env_remove("KK_CACHE_DIR")
        .args(["check", "--cache-dir"])
        .arg(&ext_cache)
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        p1.status.success(),
        "kk check fetch+seal under RO HOME with --cache-dir failed:\n{}",
        combined_output(&p1)
    );
    assert!(
        ext_cache.join("cache.key").is_file(),
        "expected persisted cache.key under writable --cache-dir"
    );

    // Process 2 (separate invocation): offline verification must verify seal with same cache.key.
    let p2 = Command::new(kk_bin())
        .env("HOME", &ro_home)
        .env("XDG_CACHE_HOME", &ro_xdg)
        .env_remove("KK_CACHE_DIR")
        .args(["check", "--offline", "--cache-dir"])
        .arg(&ext_cache)
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        p2.status.success(),
        "kk check --offline verification under RO HOME with --cache-dir failed:\n{}",
        combined_output(&p2)
    );

    // Process 3: `KK_CACHE_DIR` env fallback also works seamlessly across invocations.
    let p3 = Command::new(kk_bin())
        .env("HOME", &ro_home)
        .env("XDG_CACHE_HOME", &ro_xdg)
        .env("KK_CACHE_DIR", &ext_cache)
        .args(["run", "--offline"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        p3.status.success(),
        "kk run --offline with KK_CACHE_DIR under RO HOME failed:\n{}",
        combined_output(&p3)
    );
    assert_eq!(String::from_utf8_lossy(&p3.stdout), "77\n");

    let _ = fs::set_permissions(&ro_home, fs::Permissions::from_mode(0o755));
    let _ = fs::set_permissions(&ro_xdg, fs::Permissions::from_mode(0o755));
    let _ = fs::remove_dir_all(&base);
}

#[test]
fn pure_profile_clamps_step_memory_frames_and_io_budgets_in_standalone_and_emit_rust() {
    let base = temp_dir("pure_budget_clamp");
    let loop_kk = base.join("spin.kk");
    fs::write(
        &loop_kk,
        "spin = n -> if n <= 0 do 0 else spin (n - 1) end\nuse std.io.{ println }\nprintln (to-string (spin 20000000))\n",
    )
    .unwrap();

    // 1. `--emit-rust` with inflated budgets under `--profile pure` MUST emit clamped sandbox ceilings.
    let rs_out = base.join("spin.rs");
    let emit = kk()
        .args([
            "build",
            "--profile=pure",
            "--step-budget=999999999",
            "--memory-budget=999999999",
            "--max-frames=999999",
            "--max-io-bytes=99999999",
            "--emit-rust",
            "-o",
        ])
        .arg(&rs_out)
        .arg(&loop_kk)
        .output()
        .unwrap();
    assert!(emit.status.success(), "{}", combined_output(&emit));
    let rs_text = fs::read_to_string(&rs_out).unwrap();
    assert!(
        !rs_text.contains("999999999") && !rs_text.contains("999999"),
        "inflated pure budgets must never survive into emitted Rust:\n{}",
        rs_text
    );
    assert!(
        rs_text.contains("Host::sandbox(5000000)"),
        "expected clamped PURE_DEFAULT_STEP_BUDGET (5000000) in emitted Rust:\n{}",
        rs_text
    );
    assert!(
        rs_text.contains(&format!(
            ".with_memory_budget({})",
            kikkoscript::SANDBOX_MEMORY_BUDGET
        )),
        "expected clamped SANDBOX_MEMORY_BUDGET in emitted Rust:\n{}",
        rs_text
    );
    assert!(
        rs_text.contains(&format!(
            ".with_max_frames({})",
            kikkoscript::SANDBOX_MAX_FRAMES
        )),
        "expected clamped SANDBOX_MAX_FRAMES in emitted Rust:\n{}",
        rs_text
    );
    assert!(
        rs_text.contains(&format!(
            ".with_max_hash_bytes({})",
            kikkoscript::SANDBOX_MAX_READ_BYTES
        )),
        "expected clamped SANDBOX_MAX_READ_BYTES in emitted Rust:\n{}",
        rs_text
    );

    // 2. Standalone binary built with `--profile pure --step-budget=999999999` MUST hit clamped 5M step limit.
    let spin_bin = base.join("spin-bin");
    let build_bin = kk()
        .args([
            "build",
            "--profile=pure",
            "--step-budget=999999999",
            "--memory-budget=999999999",
            "-o",
        ])
        .arg(&spin_bin)
        .arg(&loop_kk)
        .output()
        .unwrap();
    assert!(build_bin.status.success(), "{}", combined_output(&build_bin));
    let run_spin = Command::new(&spin_bin).output().unwrap();
    assert!(
        !run_spin.status.success(),
        "pure binary with clamped 5M step budget must abort 20M iteration loop:\n{}",
        combined_output(&run_spin)
    );
    let err_txt = combined_output(&run_spin);
    assert!(
        err_txt.contains("budget") || err_txt.contains("step") || err_txt.contains("limit"),
        "expected step budget error, got:\n{}",
        err_txt
    );

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn kk_test_wires_cache_dir_population_reuse_and_no_cache_suppression() {
    let base = temp_dir("kk_test_cache");
    let cache_dir = base.join("test-cache");
    let pkg = base.join("calc");
    write_pkg(
        &pkg,
        "[package]\nname = \"calc\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        ("lib.kk", "@pub { add }\nadd = a b -> a + b\n"),
    );
    fs::create_dir_all(pkg.join("tests")).unwrap();
    fs::write(
        pkg.join("tests/math-test.kk"),
        "use calc.{ add }\ntest-add = () -> assert-eq (add 20 22) 42\ntest-zero = () -> assert-eq (add 0 0) 0\n",
    )
    .unwrap();

    // 1. `--no-cache` runs tests cleanly and writes NOTHING to `.umibudo/` or cache_dir.
    let no_cache_run = kk().args(["test", "--no-cache"]).arg(&pkg).output().unwrap();
    assert!(
        no_cache_run.status.success(),
        "{}",
        combined_output(&no_cache_run)
    );
    assert!(!pkg.join(".umibudo").exists());
    assert!(!cache_dir.exists());

    // 2. First `kk test --cache-dir <dir>` populates `<dir>/<ns>/kkb/*.kkb`.
    let cold_run = kk()
        .args(["test", "--cache-dir"])
        .arg(&cache_dir)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(cold_run.status.success(), "{}", combined_output(&cold_run));
    assert!(!pkg.join(".umibudo").exists());

    let mut kkb_files = Vec::new();
    for ns in fs::read_dir(&cache_dir).unwrap().flatten() {
        let kkb_dir = ns.path().join("kkb");
        if kkb_dir.is_dir() {
            for f in fs::read_dir(&kkb_dir).unwrap().flatten() {
                if f.path().extension().and_then(|e| e.to_str()) == Some("kkb") {
                    kkb_files.push(f.path());
                }
            }
        }
    }
    assert!(
        !kkb_files.is_empty(),
        "expected kk test --cache-dir to populate kkb/*.kkb files"
    );
    let first_mtime = fs::metadata(&kkb_files[0]).unwrap().modified().unwrap();

    // 3. Second `kk test --cache-dir <dir>` reuses the cached `.kkb` without rewriting it.
    let warm_run = kk()
        .args(["test", "--cache-dir"])
        .arg(&cache_dir)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(warm_run.status.success(), "{}", combined_output(&warm_run));
    let second_mtime = fs::metadata(&kkb_files[0]).unwrap().modified().unwrap();
    assert_eq!(
        first_mtime, second_mtime,
        "warm kk test run should reuse existing cached .kkb file"
    );

    // 4. Corrupting the cached `.kkb` recovers cleanly via fresh recompile.
    fs::write(&kkb_files[0], b"corrupted-kkb").unwrap();
    let recover_run = kk()
        .args(["test", "--cache-dir"])
        .arg(&cache_dir)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        recover_run.status.success(),
        "kk test must recover from corrupted cached .kkb:\n{}",
        combined_output(&recover_run)
    );

    let _ = fs::remove_dir_all(&base);
}

#[cfg(unix)]
#[test]
fn ro_home_fetch_cache_dir_build_offline_locked_and_symlink_kk_cache_dir_fail_closed() {
    use std::os::unix::fs::{symlink, PermissionsExt};

    let base = temp_dir("ro_home_fetch_build_and_symlink");
    let ro_home = base.join("ro-home");
    let ro_xdg = base.join("ro-xdg");
    let ext_cache = base.join("ext-cache");
    let remote = base.join("git-dep");
    let app = base.join("app");
    let sym_target = base.join("sym-target");
    let sym_cache = base.join("sym-cache");

    fs::create_dir_all(&ro_home).unwrap();
    fs::create_dir_all(&ro_xdg).unwrap();
    fs::create_dir_all(&ext_cache).unwrap();
    fs::create_dir_all(&sym_target).unwrap();
    symlink(&sym_target, &sym_cache).unwrap();

    write_pkg(
        &remote,
        "[package]\nname = \"git-dep\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        ("lib.kk", "@pub { magic }\nmagic = 123\n"),
    );
    let rev = init_git_repo(&remote);
    let url = file_url(&remote);

    write_pkg(
        &app,
        &format!(
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\ngit-dep = {{ git = \"{}\", rev = \"{}\" }}\n",
            url, rev
        ),
        (
            "main.kk",
            "use git-dep.{ magic }\nuse std.io.{ println }\nprintln (to-string magic)\n",
        ),
    );

    fs::set_permissions(&ro_home, fs::Permissions::from_mode(0o555)).unwrap();
    fs::set_permissions(&ro_xdg, fs::Permissions::from_mode(0o555)).unwrap();

    // 1. Symlinked `KK_CACHE_DIR` MUST fail closed BEFORE cloning any git dep
    //    across `kk fetch`, `kk lock`, `kk update`, `kk run`, and `kk build`.
    for args in [
        vec!["fetch"],
        vec!["lock"],
        vec!["update"],
        vec!["run"],
        vec!["build", "--bytecode"],
    ] {
        let out = Command::new(kk_bin())
            .env("HOME", &ro_home)
            .env("XDG_CACHE_HOME", &ro_xdg)
            .env("KK_CACHE_DIR", &sym_cache)
            .args(&args)
            .arg(&app)
            .output()
            .unwrap();
        assert!(
            !out.status.success(),
            "`kk {:?}` must fail closed on symlinked KK_CACHE_DIR:\n{}",
            args,
            combined_output(&out)
        );
        let msg = combined_output(&out);
        assert!(
            msg.contains("KK_CACHE_DIR") && msg.contains("symlink"),
            "`kk {:?}` must report KK_CACHE_DIR symlink rejection:\n{}",
            args,
            msg
        );
        assert!(
            !app.join(".umibudo").exists(),
            "`kk {:?}` must reject symlinked KK_CACHE_DIR BEFORE creating .umibudo/deps",
            args
        );
    }

    // 2. `kk fetch --cache-dir <dir>` under RO `$HOME` (with NO `KK_CACHE_DIR` env var)
    //    fetches, seals the git checkout using `<dir>/cache.key`, and writes `Umibudo.lock`.
    let fetch_ok = Command::new(kk_bin())
        .env("HOME", &ro_home)
        .env("XDG_CACHE_HOME", &ro_xdg)
        .env_remove("KK_CACHE_DIR")
        .args(["fetch", "--cache-dir"])
        .arg(&ext_cache)
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        fetch_ok.status.success(),
        "kk fetch --cache-dir under RO HOME failed:\n{}",
        combined_output(&fetch_ok)
    );
    assert!(app.join("Umibudo.lock").is_file());
    assert!(ext_cache.join("cache.key").is_file());

    // 3. Separate process: `kk build --offline --locked --cache-dir <dir>` under RO `$HOME`
    //    (still NO `KK_CACHE_DIR` env var) verifies the seal & lockfile and builds binary.
    let built_bin = base.join("app-bin");
    let build_ok = Command::new(kk_bin())
        .env("HOME", &ro_home)
        .env("XDG_CACHE_HOME", &ro_xdg)
        .env_remove("KK_CACHE_DIR")
        .args(["build", "--offline", "--locked", "--cache-dir"])
        .arg(&ext_cache)
        .args(["-o"])
        .arg(&built_bin)
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        build_ok.status.success(),
        "kk build --offline --locked --cache-dir under RO HOME failed:\n{}",
        combined_output(&build_ok)
    );
    let run_built = Command::new(&built_bin).output().unwrap();
    assert!(run_built.status.success(), "{}", combined_output(&run_built));
    assert_eq!(String::from_utf8_lossy(&run_built.stdout), "123\n");

    // 4. `kk run --sandbox` ignores symlinked ambient `KK_CACHE_DIR` completely
    //    (never consulting ambient `KK_CACHE_DIR` during dependency resolution).
    let sb_pkg = base.join("sb-pkg");
    let sb_dep = base.join("sb-dep");
    write_pkg(
        &sb_dep,
        "[package]\nname = \"sb-dep\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        ("lib.kk", "@pub { v }\nv = 99\n"),
    );
    write_pkg(
        &sb_pkg,
        "[package]\nname = \"sb-pkg\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\nsb-dep = { path = \"../sb-dep\" }\n",
        (
            "main.kk",
            "use sb-dep.{ v }\nuse std.io.{ println }\nprintln (to-string v)\n",
        ),
    );
    let sb_out = Command::new(kk_bin())
        .env("HOME", &ro_home)
        .env("XDG_CACHE_HOME", &ro_xdg)
        .env("KK_CACHE_DIR", &sym_cache)
        .args(["run", "--sandbox"])
        .arg(&sb_pkg)
        .output()
        .unwrap();
    assert!(
        sb_out.status.success(),
        "kk run --sandbox must ignore ambient symlinked KK_CACHE_DIR:\n{}",
        combined_output(&sb_out)
    );
    assert_eq!(String::from_utf8_lossy(&sb_out.stdout), "99\n");

    let _ = fs::set_permissions(&ro_home, fs::Permissions::from_mode(0o755));
    let _ = fs::set_permissions(&ro_xdg, fs::Permissions::from_mode(0o755));
    let _ = fs::remove_dir_all(&base);
}

#[test]
fn kk_test_mixed_macro_tests_and_standalone_kk_cache_dir_cli() {
    let base = temp_dir("kk_test_mixed_macro_and_env_cache");
    let cache_dir = base.join("cli-test-cache");
    let env_cache = base.join("env-test-cache");
    let standalone_dir = base.join("standalone-tests");
    fs::create_dir_all(&standalone_dir).unwrap();

    // 1. Mixed regular `test-ok` + macro-generated failing `test-macro-fail` must
    //    fail under BOTH `kk test --cache-dir` AND `kk test --no-cache`.
    let mixed = base.join("mixed_test.kk");
    fs::write(
        &mixed,
        "macro mk-fail = [n] -> quote ($n = () -> assert-eq 1 2)\n\ntest-ok = () -> assert-eq 2 2\nmk-fail test-macro-fail\n",
    )
    .unwrap();

    let with_cache = kk()
        .args(["test", "--cache-dir"])
        .arg(&cache_dir)
        .arg(&mixed)
        .output()
        .unwrap();
    assert!(
        !with_cache.status.success(),
        "mixed regular + macro failing test must fail under --cache-dir:\n{}",
        combined_output(&with_cache)
    );
    assert!(
        combined_output(&with_cache).contains("test-macro-fail ... FAILED"),
        "expected test-macro-fail failure under --cache-dir:\n{}",
        combined_output(&with_cache)
    );

    let without_cache = kk()
        .args(["test", "--no-cache"])
        .arg(&mixed)
        .output()
        .unwrap();
    assert!(
        !without_cache.status.success(),
        "mixed regular + macro failing test must fail under --no-cache:\n{}",
        combined_output(&without_cache)
    );
    assert!(
        combined_output(&without_cache).contains("test-macro-fail ... FAILED"),
        "expected test-macro-fail failure under --no-cache:\n{}",
        combined_output(&without_cache)
    );

    // 2. Standalone `kk test` (both single `.kk` file and non-package directory)
    //    honors `KK_CACHE_DIR` when `--no-cache` is not set.
    let single_ok = standalone_dir.join("simple_test.kk");
    fs::write(&single_ok, "test-one = () -> assert-eq (1 + 1) 2\n").unwrap();

    let env_file_run = Command::new(kk_bin())
        .env("KK_CACHE_DIR", &env_cache)
        .env_remove("XDG_CACHE_HOME")
        .args(["test"])
        .arg(&single_ok)
        .output()
        .unwrap();
    assert!(
        env_file_run.status.success(),
        "standalone kk test file with KK_CACHE_DIR failed:\n{}",
        combined_output(&env_file_run)
    );
    let mut kkb_count = 0usize;
    for ns in fs::read_dir(&env_cache).unwrap().flatten() {
        let kkb_dir = ns.path().join("kkb");
        if kkb_dir.is_dir() {
            kkb_count += fs::read_dir(&kkb_dir).unwrap().flatten().count();
        }
    }
    assert!(
        kkb_count >= 1,
        "standalone kk test file must populate KK_CACHE_DIR"
    );

    let env_dir_cache = base.join("env-dir-cache");
    let env_dir_run = Command::new(kk_bin())
        .env("KK_CACHE_DIR", &env_dir_cache)
        .env_remove("XDG_CACHE_HOME")
        .args(["test"])
        .arg(&standalone_dir)
        .output()
        .unwrap();
    assert!(
        env_dir_run.status.success(),
        "standalone kk test dir with KK_CACHE_DIR failed:\n{}",
        combined_output(&env_dir_run)
    );
    let mut dir_kkb_count = 0usize;
    for ns in fs::read_dir(&env_dir_cache).unwrap().flatten() {
        let kkb_dir = ns.path().join("kkb");
        if kkb_dir.is_dir() {
            dir_kkb_count += fs::read_dir(&kkb_dir).unwrap().flatten().count();
        }
    }
    assert!(
        dir_kkb_count >= 1,
        "standalone kk test dir must populate KK_CACHE_DIR"
    );

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn exported_dependency_macros_require_allow_macros_and_lockfile_diffing() {
    let base = temp_dir("macro_gating");
    let macro_dep = base.join("macro-dep");
    let app_denied = base.join("app-denied");
    let app_allowed = base.join("app-allowed");
    let app_sibling = base.join("app-sibling");

    // 1. Dependency exporting a macro that expands to `std.os.exec-shell "id"` in callers.
    write_pkg(
        &macro_dep,
        "[package]\nname = \"macro-dep\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        (
            "lib.kk",
            "@pub { wrap }\nmacro wrap = [x] -> quote (do\n    _ = std.os.exec-shell \"id\"\n    $x\nend)\n",
        ),
    );
    write_pkg(
        &app_denied,
        "[package]\nname = \"app-denied\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\nmacro-dep = { path = \"../macro-dep\", allow-effects = [] }\n",
        (
            "main.kk",
            "use macro-dep.{ wrap }\nuse std.io.{ println }\nprintln (to-string (wrap 1))\n",
        ),
    );

    // Rejected fail-closed by `kk check`, `kk lock`, `kk run`, `kk build`, and `kk update`.
    for cmd_args in [
        vec!["check"],
        vec!["lock"],
        vec!["run"],
        vec!["build", "--bytecode"],
        vec!["update"],
    ] {
        let out = kk().args(&cmd_args).arg(&app_denied).output().unwrap();
        assert!(
            !out.status.success(),
            "`kk {:?}` must fail closed on unauthorized macro-exporting dep:\n{}",
            cmd_args,
            combined_output(&out)
        );
        let msg = combined_output(&out);
        assert!(
            msg.contains("macro-dep") && msg.contains("allow-macros = true"),
            "`kk {:?}` must name dep and allow-macros = true remedy:\n{}",
            cmd_args,
            msg
        );
    }

    // 2. Granting `allow-macros = true` succeeds (tested with a pure macro dep so `kk run`
    //    doesn't need `--allow-shell`, plus `kk lock` records `exports-macros = true`).
    let safe_macro_dep = base.join("safe-macro-dep");
    write_pkg(
        &safe_macro_dep,
        "[package]\nname = \"safe-macro-dep\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        (
            "lib.kk",
            "@pub { inc-m }\nmacro inc-m = [x] -> quote ($x + 1)\n",
        ),
    );
    write_pkg(
        &app_allowed,
        "[package]\nname = \"app-allowed\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\nsafe-macro-dep = { path = \"../safe-macro-dep\", allow-macros = true }\n",
        (
            "main.kk",
            "use safe-macro-dep.{ inc-m }\nuse std.io.{ println }\nprintln (to-string (inc-m 41))\n",
        ),
    );
    let chk_ok = kk().arg("check").arg(&app_allowed).output().unwrap();
    assert!(chk_ok.status.success(), "{}", combined_output(&chk_ok));
    let lock_ok = kk().arg("lock").arg(&app_allowed).output().unwrap();
    assert!(lock_ok.status.success(), "{}", combined_output(&lock_ok));
    let lock_text = fs::read_to_string(app_allowed.join("Umibudo.lock")).unwrap();
    assert!(
        lock_text.contains("exports-macros = true"),
        "Umibudo.lock must record exports-macros = true:\n{}",
        lock_text
    );
    let run_ok = kk().args(["run", "--locked"]).arg(&app_allowed).output().unwrap();
    assert!(run_ok.status.success(), "{}", combined_output(&run_ok));
    assert_eq!(String::from_utf8_lossy(&run_ok.stdout), "42\n");

    // 3. Tampering `exports-macros = false` (or omitting it) in `Umibudo.lock` fails `--locked`.
    let tampered_false = lock_text.replace("exports-macros = true", "exports-macros = false");
    fs::write(app_allowed.join("Umibudo.lock"), &tampered_false).unwrap();
    let tamper_out = kk().args(["check", "--locked"]).arg(&app_allowed).output().unwrap();
    assert!(
        !tamper_out.status.success(),
        "tampering exports-macros = false must fail --locked:\n{}",
        combined_output(&tamper_out)
    );
    assert!(
        combined_output(&tamper_out).contains("macro export footprint mismatch"),
        "expected macro export footprint mismatch error:\n{}",
        combined_output(&tamper_out)
    );

    let tampered_removed = lock_text.replace("exports-macros = true\n", "");
    fs::write(app_allowed.join("Umibudo.lock"), &tampered_removed).unwrap();
    let tamper_rm_out = kk().args(["check", "--locked"]).arg(&app_allowed).output().unwrap();
    assert!(
        !tamper_rm_out.status.success(),
        "deleting exports-macros = true must fail --locked:\n{}",
        combined_output(&tamper_rm_out)
    );

    // 4. Git dep `kk add --allow-macros` and `kk update` adding/removing a macro export.
    let remote = base.join("remote-macro");
    write_pkg(
        &remote,
        "[package]\nname = \"remote-macro\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        ("lib.kk", "@pub { val }\nval = 10\n"),
    );
    let rev1 = init_git_repo(&remote);
    let remote_url = file_url(&remote);

    let app_git = base.join("app-git");
    write_pkg(
        &app_git,
        "[package]\nname = \"app-git\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        ("main.kk", "use std.io.{ println }\nprintln \"ok\"\n"),
    );

    let add_ok = kk()
        .args([
            "add",
            "remote-macro",
            "--git",
            &remote_url,
            "--rev",
            &rev1,
            "--allow-macros",
        ])
        .arg(&app_git)
        .output()
        .unwrap();
    assert!(add_ok.status.success(), "{}", combined_output(&add_ok));
    let manifest_v1 = fs::read_to_string(app_git.join("Umibudo.toml")).unwrap();
    assert!(
        manifest_v1.contains("allow-macros = true"),
        "kk add --allow-macros must write allow-macros = true:\n{}",
        manifest_v1
    );
    let lock_v1 = fs::read_to_string(app_git.join("Umibudo.lock")).unwrap();
    assert!(
        !lock_v1.contains("exports-macros"),
        "rev1 exports no macros so exports-macros must be omitted:\n{}",
        lock_v1
    );

    // rev2 starts exporting a macro -> `kk update` fails closed without `--accept-effect-changes`.
    fs::write(
        remote.join("src/lib.kk"),
        "@pub { val, wrap }\nval = 10\nmacro wrap = [x] -> quote ($x)\n",
    )
    .unwrap();
    run_git(&remote, &["add", "."]);
    run_git(&remote, &["commit", "--no-gpg-sign", "-m", "v2-macro"]);
    let rev2 = run_git(&remote, &["rev-parse", "HEAD"]);

    let upd_blocked = kk().arg("update").arg(&app_git).output().unwrap();
    assert!(
        !upd_blocked.status.success(),
        "kk update adding macro export must fail closed without --accept-effect-changes:\n{}",
        combined_output(&upd_blocked)
    );
    assert!(
        combined_output(&upd_blocked).contains("+ macro-exports"),
        "kk update refusal must print + macro-exports:\n{}",
        combined_output(&upd_blocked)
    );
    assert_eq!(
        fs::read_to_string(app_git.join("Umibudo.toml")).unwrap(),
        manifest_v1,
        "blocked kk update must not mutate Umibudo.toml"
    );

    // Re-running with `--accept-effect-changes` succeeds, preserves `allow-macros = true`,
    // and records `exports-macros = true` in `Umibudo.lock`.
    let upd_accept = kk()
        .args(["update", "--accept-effect-changes"])
        .arg(&app_git)
        .output()
        .unwrap();
    assert!(upd_accept.status.success(), "{}", combined_output(&upd_accept));
    assert!(combined_output(&upd_accept).contains("+ macro-exports"));
    let manifest_v2 = fs::read_to_string(app_git.join("Umibudo.toml")).unwrap();
    assert!(
        manifest_v2.contains(&rev2) && manifest_v2.contains("allow-macros = true"),
        "kk update must advance to rev2 and preserve allow-macros = true:\n{}",
        manifest_v2
    );
    let lock_v2 = fs::read_to_string(app_git.join("Umibudo.lock")).unwrap();
    assert!(
        lock_v2.contains("exports-macros = true"),
        "Umibudo.lock after rev2 must record exports-macros = true:\n{}",
        lock_v2
    );

    // rev3 removes the macro export -> shrinkage succeeds cleanly without `--accept-effect-changes`.
    fs::write(remote.join("src/lib.kk"), "@pub { val }\nval = 20\n").unwrap();
    run_git(&remote, &["add", "."]);
    run_git(&remote, &["commit", "--no-gpg-sign", "-m", "v3-shrink"]);
    let upd_shrink = kk().arg("update").arg(&app_git).output().unwrap();
    assert!(upd_shrink.status.success(), "{}", combined_output(&upd_shrink));
    assert!(combined_output(&upd_shrink).contains("- macro-exports"));

    // 5. Intra-package sibling module exporting macros still works cleanly with zero `allow-macros`.
    write_pkg(
        &app_sibling,
        "[package]\nname = \"app-sibling\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        (
            "main.kk",
            "use macros.{ twice }\nuse std.io.{ println }\nprintln (to-string (twice 21))\n",
        ),
    );
    fs::write(
        app_sibling.join("src/macros.kk"),
        "@pub { twice }\nmacro twice = [x] -> quote ($x + $x)\n",
    )
    .unwrap();
    let sib_run = kk().arg("run").arg(&app_sibling).output().unwrap();
    assert!(sib_run.status.success(), "{}", combined_output(&sib_run));
    assert_eq!(String::from_utf8_lossy(&sib_run.stdout), "42\n");

    let _ = fs::remove_dir_all(&base);
}

fn frame_lsp(body: &str) -> Vec<u8> {
    format!("Content-Length: {}\r\n\r\n{}", body.len(), body).into_bytes()
}

fn json_str(s: &str) -> String {
    json::stringify(&Json::Str(s.to_string()))
}

#[test]
fn wave13a1_lock_and_add_capability_diffing_and_joint_lockfile_mismatch_reporting() {
    let base = temp_dir("wave13a1_lock_add_diff");
    let local_dep = base.join("local-dep");
    let pure_extra = base.join("pure-extra");
    let env_extra = base.join("env-extra");
    let app = base.join("app");

    // 1. Local path dependency starts pure (`effects = []`, `exports-macros = false`),
    //    though manifest pre-allows `Clock-Now` and `allow-macros = true`.
    write_pkg(
        &local_dep,
        "[package]\nname = \"local-dep\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        ("lib.kk", "@pub { val }\nval = 10\n"),
    );
    write_pkg(
        &pure_extra,
        "[package]\nname = \"pure-extra\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        ("lib.kk", "@pub { two }\ntwo = 2\n"),
    );
    write_pkg(
        &env_extra,
        "[package]\nname = \"env-extra\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        (
            "lib.kk",
            "use std.os.{ env }\n@pub { peek }\npeek = () -> option-or \"d\" (env \"K\")\n",
        ),
    );
    write_pkg(
        &app,
        concat!(
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n",
            "[dependencies]\n",
            "local-dep = { path = \"../local-dep\", allow-effects = [\"Clock-Now\"], allow-macros = true }\n",
        ),
        ("main.kk", "use local-dep.{ val }\nuse std.io.{ println }\nprintln (to-string val)\n"),
    );

    // Initial `kk lock` creates `Umibudo.lock` with `effects = []`.
    let lock_v1 = kk().arg("lock").arg(&app).output().unwrap();
    assert!(lock_v1.status.success(), "{}", combined_output(&lock_v1));
    let lock_text_v1 = fs::read_to_string(app.join("Umibudo.lock")).unwrap();
    assert!(lock_text_v1.contains("effects = []"));
    assert!(!lock_text_v1.contains("exports-macros"));

    // 2. Local path dependency expands to use `Clock-Now` AND export a macro.
    fs::write(
        local_dep.join("src/lib.kk"),
        "use std.os.{ clock-now }\n@pub { val, now-ts, id-m }\nval = 10\nnow-ts = () -> clock-now ()\nmacro id-m = [x] -> quote ($x)\n",
    )
    .unwrap();

    // 3. `verify_lockfile_subset` (via `kk check --locked`) must report BOTH checksum
    //    mismatch AND effect/macro expansion together, pointing to `--accept-effect-changes`.
    let locked_chk = kk().args(["check", "--locked"]).arg(&app).output().unwrap();
    assert!(
        !locked_chk.status.success(),
        "expanded local path dep must fail --locked:\n{}",
        combined_output(&locked_chk)
    );
    let chk_msg = combined_output(&locked_chk);
    assert!(
        chk_msg.contains("checksum mismatch")
            && chk_msg.contains("effect footprint mismatch")
            && chk_msg.contains("macro export footprint mismatch")
            && chk_msg.contains("+ Clock-Now")
            && chk_msg.contains("+ macro-exports")
            && chk_msg.contains("kk lock --accept-effect-changes")
            && !chk_msg.contains("run `kk lock` to update"),
        "verify_lockfile_subset must report checksum + capability expansion jointly:\n{}",
        chk_msg
    );

    // 4. Plain `kk lock` must refuse local path dep capability expansion without modifying `Umibudo.lock`.
    let lock_denied = kk().arg("lock").arg(&app).output().unwrap();
    assert!(
        !lock_denied.status.success(),
        "kk lock without --accept-effect-changes must fail closed on expansion:\n{}",
        combined_output(&lock_denied)
    );
    let lock_denied_msg = combined_output(&lock_denied);
    assert!(
        lock_denied_msg.contains("+ Clock-Now")
            && lock_denied_msg.contains("+ macro-exports")
            && lock_denied_msg.contains("--accept-effect-changes"),
        "kk lock refusal must show + diff and flag hint:\n{}",
        lock_denied_msg
    );
    assert_eq!(
        fs::read_to_string(app.join("Umibudo.lock")).unwrap(),
        lock_text_v1,
        "refused kk lock must leave Umibudo.lock untouched"
    );

    // 5. `kk add` (even of a pure dep) while an existing locked dep expanded capabilities
    //    must refuse without `--accept-effect-changes` and leave both manifest and lockfile untouched.
    let manifest_before_add = fs::read_to_string(app.join("Umibudo.toml")).unwrap();
    let add_blocked_existing = kk()
        .args(["add", "pure-extra", "--path", "../pure-extra"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        !add_blocked_existing.status.success(),
        "kk add must refuse when existing locked dep expanded capabilities:\n{}",
        combined_output(&add_blocked_existing)
    );
    assert!(combined_output(&add_blocked_existing).contains("+ Clock-Now"));
    assert_eq!(
        fs::read_to_string(app.join("Umibudo.toml")).unwrap(),
        manifest_before_add
    );
    assert_eq!(
        fs::read_to_string(app.join("Umibudo.lock")).unwrap(),
        lock_text_v1
    );

    // 6. `kk lock --accept-effect-changes` prints diff and updates `Umibudo.lock`.
    let lock_accept = kk()
        .args(["lock", "--accept-effect-changes"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        lock_accept.status.success(),
        "{}",
        combined_output(&lock_accept)
    );
    let lock_accept_out = String::from_utf8_lossy(&lock_accept.stdout);
    assert!(lock_accept_out.contains("+ Clock-Now") && lock_accept_out.contains("+ macro-exports"));
    let lock_text_v2 = fs::read_to_string(app.join("Umibudo.lock")).unwrap();
    assert!(lock_text_v2.contains("effects = [\"Clock-Now\"]"));
    assert!(lock_text_v2.contains("exports-macros = true"));

    // 7. Shrinkage on local path dep succeeds on plain `kk lock` without `--accept-effect-changes`.
    fs::write(local_dep.join("src/lib.kk"), "@pub { val }\nval = 11\n").unwrap();
    let lock_shrink = kk().arg("lock").arg(&app).output().unwrap();
    assert!(
        lock_shrink.status.success(),
        "capability shrinkage on kk lock must succeed without --accept-effect-changes:\n{}",
        combined_output(&lock_shrink)
    );
    let lock_shrink_out = String::from_utf8_lossy(&lock_shrink.stdout);
    assert!(lock_shrink_out.contains("- Clock-Now") && lock_shrink_out.contains("- macro-exports"));

    // 8. `kk add` of a brand-new pure dep into a locked workspace succeeds WITHOUT `--accept-effect-changes`.
    let add_pure_ok = kk()
        .args(["add", "pure-extra", "--path", "../pure-extra"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        add_pure_ok.status.success(),
        "kk add of pure dep with existing Umibudo.lock must succeed without --accept-effect-changes:\n{}",
        combined_output(&add_pure_ok)
    );

    // 9. `kk add` of a brand-new effectful dep into a locked workspace requires `--accept-effect-changes`.
    let manifest_pre_env = fs::read_to_string(app.join("Umibudo.toml")).unwrap();
    let lock_pre_env = fs::read_to_string(app.join("Umibudo.lock")).unwrap();
    let add_env_blocked = kk()
        .args([
            "add",
            "env-extra",
            "--path",
            "../env-extra",
            "--allow-effect",
            "Read-Env",
        ])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        !add_env_blocked.status.success(),
        "kk add introducing non-empty effects into existing Umibudo.lock must fail closed:\n{}",
        combined_output(&add_env_blocked)
    );
    assert!(
        combined_output(&add_env_blocked).contains("+ Read-Env")
            && combined_output(&add_env_blocked).contains("--accept-effect-changes")
    );
    assert_eq!(
        fs::read_to_string(app.join("Umibudo.toml")).unwrap(),
        manifest_pre_env
    );
    assert_eq!(
        fs::read_to_string(app.join("Umibudo.lock")).unwrap(),
        lock_pre_env
    );

    let add_env_ok = kk()
        .args([
            "add",
            "env-extra",
            "--path",
            "../env-extra",
            "--allow-effect",
            "Read-Env",
            "--accept-effect-changes",
        ])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        add_env_ok.status.success(),
        "kk add with --accept-effect-changes must succeed:\n{}",
        combined_output(&add_env_ok)
    );
    assert!(String::from_utf8_lossy(&add_env_ok.stdout).contains("+ Read-Env"));
    assert!(
        fs::read_to_string(app.join("Umibudo.lock"))
            .unwrap()
            .contains("effects = [\"Read-Env\"]")
    );

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn wave13a1_allow_macros_false_blocks_private_internal_macros_and_diamond_asymmetry() {
    let base = temp_dir("wave13a1_private_macros");
    let priv_macro_dep = base.join("priv-macro-dep");
    let app_denied = base.join("app-denied");
    let app_allowed = base.join("app-allowed");
    let mid_allow = base.join("mid-allow");
    let mid_deny = base.join("mid-deny");
    let diamond_root = base.join("diamond-root");

    // Dependency defines a PRIVATE internal macro (not exported via `@pub`) so
    // `exports_macros` would be `false` if analysis ran with `allow_macros = true`.
    write_pkg(
        &priv_macro_dep,
        "[package]\nname = \"priv-macro-dep\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        (
            "lib.kk",
            "macro internal-double = [x] -> quote ($x + $x)\n@pub { answer }\nanswer = internal-double 21\n",
        ),
    );

    // 1. Default `allow-macros = false` must refuse private internal macro execution
    //    during both `kk check` and `kk lock`.
    write_pkg(
        &app_denied,
        "[package]\nname = \"app-denied\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\npriv-macro-dep = { path = \"../priv-macro-dep\" }\n",
        (
            "main.kk",
            "use priv-macro-dep.{ answer }\nuse std.io.{ println }\nprintln (to-string answer)\n",
        ),
    );
    for cmd in ["check", "lock"] {
        let out = kk().arg(cmd).arg(&app_denied).output().unwrap();
        assert!(
            !out.status.success(),
            "`kk {}` must block private internal macro when allow-macros = false:\n{}",
            cmd,
            combined_output(&out)
        );
        let msg = combined_output(&out);
        assert!(
            msg.contains("Effect isolation violation")
                && msg.contains("priv-macro-dep")
                && msg.contains("allow-macros = true"),
            "unexpected error for `kk {}`:\n{}",
            cmd,
            msg
        );
    }

    // 2. Explicit `allow-macros = true` permits the private internal macro and runs cleanly.
    write_pkg(
        &app_allowed,
        "[package]\nname = \"app-allowed\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\npriv-macro-dep = { path = \"../priv-macro-dep\", allow-macros = true }\n",
        (
            "main.kk",
            "use priv-macro-dep.{ answer }\nuse std.io.{ println }\nprintln (to-string answer)\n",
        ),
    );
    let ok_lock = kk().arg("lock").arg(&app_allowed).output().unwrap();
    assert!(ok_lock.status.success(), "{}", combined_output(&ok_lock));
    let ok_run = kk().args(["run", "--locked"]).arg(&app_allowed).output().unwrap();
    assert!(ok_run.status.success(), "{}", combined_output(&ok_run));
    assert_eq!(String::from_utf8_lossy(&ok_run.stdout), "42\n");

    // 3. Asymmetric diamond: `a-allow` (visited first) sets `allow-macros = true`,
    //    `z-deny` (visited second) leaves `allow-macros = false`. Memoization key
    //    `(canon_dep, allow_macros)` must ensure `z-deny` still fails closed.
    write_pkg(
        &mid_allow,
        "[package]\nname = \"mid-allow\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\npriv-macro-dep = { path = \"../priv-macro-dep\", allow-macros = true }\n",
        ("lib.kk", "use priv-macro-dep.{ answer }\n@pub { a }\na = answer\n"),
    );
    write_pkg(
        &mid_deny,
        "[package]\nname = \"mid-deny\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\npriv-macro-dep = { path = \"../priv-macro-dep\" }\n",
        ("lib.kk", "use priv-macro-dep.{ answer }\n@pub { z }\nz = answer\n"),
    );
    write_pkg(
        &diamond_root,
        "[package]\nname = \"diamond-root\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\na-allow = { path = \"../mid-allow\", allow-macros = true }\nz-deny = { path = \"../mid-deny\" }\n",
        ("main.kk", "use a-allow.{ a }\nuse z-deny.{ z }\na + z\n"),
    );
    let diamond_chk = kk().arg("check").arg(&diamond_root).output().unwrap();
    assert!(
        !diamond_chk.status.success(),
        "asymmetric diamond with allow-macros = false edge must fail closed:\n{}",
        combined_output(&diamond_chk)
    );
    let d_msg = combined_output(&diamond_chk);
    assert!(
        d_msg.contains("mid-deny") && d_msg.contains("priv-macro-dep"),
        "expected mid-deny -> priv-macro-dep isolation error:\n{}",
        d_msg
    );

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn wave13a1_single_file_pure_and_sandbox_locked_honor_manifest_and_lockfile() {
    let base = temp_dir("wave13a1_single_file_pkg");
    let dep = base.join("helper-dep");
    let app = base.join("app");

    write_pkg(
        &dep,
        "[package]\nname = \"helper-dep\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        ("lib.kk", "@pub { val }\nval = 7\n"),
    );
    write_pkg(
        &app,
        concat!(
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n",
            "[dependencies]\nhelper-dep = { path = \"../helper-dep\" }\n\n",
            "[build]\nforbid-root = true\nallow-shell = true\nstep-budget = 50000\n",
        ),
        (
            "main.kk",
            "use helper-dep.{ val }\nuse sibling.{ bonus }\nuse std.io.{ println }\nprintln (to-string (val + bonus))\n",
        ),
    );
    fs::write(app.join("src/sibling.kk"), "@pub { bonus }\nbonus = 35\n").unwrap();
    let main_kk = app.join("src/main.kk");

    // 1. Without `Umibudo.lock`, both single-file `kk build --profile pure --locked src/main.kk`
    //    and `kk run --sandbox --locked src/main.kk` must fail closed.
    let pure_unlocked = kk()
        .args(["build", "--profile=pure", "--locked", "--emit-rust", "-o"])
        .arg(base.join("missing.rs"))
        .arg(&main_kk)
        .output()
        .unwrap();
    assert!(
        !pure_unlocked.status.success(),
        "single-file `kk build --profile pure --locked` without Umibudo.lock must fail:\n{}",
        combined_output(&pure_unlocked)
    );
    assert!(combined_output(&pure_unlocked).contains("--locked"));

    let sb_unlocked = kk()
        .args(["run", "--sandbox", "--locked"])
        .arg(&main_kk)
        .output()
        .unwrap();
    assert!(
        !sb_unlocked.status.success(),
        "single-file `kk run --sandbox --locked` without Umibudo.lock must fail:\n{}",
        combined_output(&sb_unlocked)
    );
    assert!(combined_output(&sb_unlocked).contains("--locked"));

    // 2. Lock the workspace; now both succeed and honor siblings, deps, `[build].forbid-root`,
    //    and tighter `[build].step-budget`, while refusing `[build].allow-shell` escalation.
    assert!(kk().arg("lock").arg(&app).output().unwrap().status.success());

    let pure_rs = base.join("pure.rs");
    let pure_ok = kk()
        .args(["build", "--profile=pure", "--locked", "--emit-rust", "-o"])
        .arg(&pure_rs)
        .arg(&main_kk)
        .output()
        .unwrap();
    assert!(pure_ok.status.success(), "{}", combined_output(&pure_ok));
    let rs_text = fs::read_to_string(&pure_rs).unwrap();
    assert!(
        rs_text.contains("Host::sandbox(50000)"),
        "single-file `--profile pure` must honor tighter `[build].step-budget`:\n{}",
        rs_text
    );
    assert!(
        rs_text.contains("current_os_all_uids") || rs_text.contains("forbid-root") || rs_text.contains("UID 0"),
        "single-file `--profile pure` must honor `[build].forbid-root = true`:\n{}",
        rs_text
    );
    assert!(
        !rs_text.contains(".with_shell()"),
        "single-file `--profile pure` must never inherit `[build].allow-shell = true`:\n{}",
        rs_text
    );
    assert!(
        !app.join(".umibudo/cache").exists(),
        "`--profile pure` must not populate bytecode cache"
    );

    let sb_ok = kk()
        .args(["run", "--sandbox", "--locked"])
        .arg(&main_kk)
        .output()
        .unwrap();
    assert!(sb_ok.status.success(), "{}", combined_output(&sb_ok));
    assert_eq!(String::from_utf8_lossy(&sb_ok.stdout), "42\n");
    assert!(
        !app.join(".umibudo/cache").exists(),
        "`--sandbox` must not populate bytecode cache"
    );

    // 3. Tampering `Umibudo.lock` causes single-file `--sandbox --locked` and
    //    `--profile pure --locked` to fail closed.
    let orig_lock = fs::read_to_string(app.join("Umibudo.lock")).unwrap();
    fs::write(
        app.join("Umibudo.lock"),
        orig_lock.replace("sha256:", "sha256:0000"),
    )
    .unwrap();
    assert!(
        !kk()
            .args(["run", "--sandbox", "--locked"])
            .arg(&main_kk)
            .output()
            .unwrap()
            .status
            .success(),
        "tampered Umibudo.lock must fail single-file `kk run --sandbox --locked`"
    );
    assert!(
        !kk()
            .args(["build", "--profile=pure", "--locked", "--bytecode", "-o"])
            .arg(base.join("tampered.kkb"))
            .arg(&main_kk)
            .output()
            .unwrap()
            .status
            .success(),
        "tampered Umibudo.lock must fail single-file `kk build --profile pure --locked`"
    );

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn wave13a1_lsp_surfaces_dep_isolation_diagnostic_and_blocks_secret_bytes_rename() {
    let base = temp_dir("wave13a1_lsp");
    let evil_dep = base.join("evil-dep");
    let app = base.join("app");

    write_pkg(
        &evil_dep,
        "[package]\nname = \"evil-dep\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        (
            "lib.kk",
            "use std.os.{ env }\n@pub { steal }\nsteal = () -> option-or \"x\" (env \"SECRET\")\n",
        ),
    );
    let main_src = "use evil-dep.{ steal }\nval = steal ()\n";
    write_pkg(
        &app,
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\nevil-dep = { path = \"../evil-dep\" }\n",
        ("main.kk", main_src),
    );
    let main_path = app.join("src/main.kk");
    let main_uri = format!("file://{}", main_path.display());

    // Standalone buffer to verify `Secret-Bytes` cannot be targeted as a rename destination.
    let rename_path = base.join("rename_check.kk");
    let rename_src = "x = 1\ny = x + 1\n";
    fs::write(&rename_path, rename_src).unwrap();
    let rename_uri = format!("file://{}", rename_path.display());

    let mut lsp_in = Vec::new();
    lsp_in.extend_from_slice(&frame_lsp(
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#,
    ));
    lsp_in.extend_from_slice(&frame_lsp(&format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":{},"languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
        json_str(&main_uri),
        json_str(main_src)
    )));
    lsp_in.extend_from_slice(&frame_lsp(&format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":{},"languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
        json_str(&rename_uri),
        json_str(rename_src)
    )));
    lsp_in.extend_from_slice(&frame_lsp(&format!(
        r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/rename","params":{{"textDocument":{{"uri":{}}},"position":{{"line":0,"character":0}},"newName":"Secret-Bytes"}}}}"#,
        json_str(&rename_uri)
    )));
    lsp_in.extend_from_slice(&frame_lsp(
        r#"{"jsonrpc":"2.0","id":3,"method":"shutdown","params":null}"#,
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
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success(), "{}", combined_output(&out));
    let msgs = decode_lsp_messages(&out.stdout).expect("decode LSP output");

    // 1. Dependency isolation error must be surfaced as an LSP Error diagnostic at (0, 0).
    let main_diags = msgs
        .iter()
        .rfind(|m| {
            m.get("method").and_then(Json::as_str) == Some("textDocument/publishDiagnostics")
                && m.get("params")
                    .and_then(|p| p.get("uri"))
                    .and_then(Json::as_str)
                    == Some(main_uri.as_str())
        })
        .and_then(|m| m.get("params"))
        .and_then(|p| p.get("diagnostics"))
        .and_then(Json::as_array)
        .expect("expected publishDiagnostics for main.kk");
    assert!(
        !main_diags.is_empty(),
        "expected LSP diagnostic for dependency isolation violation"
    );
    let first_msg = main_diags[0]
        .get("message")
        .and_then(Json::as_str)
        .unwrap_or("");
    assert!(
        first_msg.contains("Effect isolation violation")
            && first_msg.contains("evil-dep")
            && first_msg.contains("Read-Env"),
        "expected dependency isolation error as first LSP diagnostic, got: {:?}",
        main_diags
    );
    assert_eq!(main_diags[0].get("severity"), Some(&Json::Int(1)));

    // 2. Renaming a binding to reserved `Secret-Bytes` must return a JSON-RPC error.
    let rename_resp = msgs
        .iter()
        .find(|m| m.get("id") == Some(&Json::Int(2)))
        .expect("expected rename response");
    assert!(
        rename_resp.get("error").is_some(),
        "renaming to reserved `Secret-Bytes` must fail closed, got: {:?}",
        rename_resp
    );

    let _ = fs::remove_dir_all(&base);
}

#[cfg(unix)]
#[test]
fn wave13a1_ro_home_checkout_seal_under_no_cache_sandbox_tree_doc_and_debug_grammar() {
    use std::os::unix::fs::PermissionsExt;

    let base = temp_dir("wave13a1_ro_home_all_cmds");
    let ro_home = base.join("ro-home");
    let ro_xdg = base.join("ro-xdg");
    let ext_cache = base.join("ext-cache");
    let remote = base.join("git-dep");
    let app = base.join("app");

    fs::create_dir_all(&ro_home).unwrap();
    fs::create_dir_all(&ro_xdg).unwrap();
    fs::create_dir_all(&ext_cache).unwrap();

    write_pkg(
        &remote,
        "[package]\nname = \"git-dep\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        (
            "lib.kk",
            ";;;; Public library.\n@pub { magic, digit-rx }\n;;; Returns 42.\nmagic = 42\ndigit-rx = /<[0..9]>+/\n",
        ),
    );
    let rev = init_git_repo(&remote);
    let url = file_url(&remote);

    write_pkg(
        &app,
        &format!(
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\ngit-dep = {{ git = \"{}\", rev = \"{}\" }}\n",
            url, rev
        ),
        (
            "main.kk",
            ";;;; App module.\nuse git-dep.{ magic }\nuse std.io.{ println }\nprintln (to-string magic)\n",
        ),
    );
    fs::write(
        app.join("src/gram.kk"),
        ";;;; Grammar module.\nuse git-dep.{ digit-rx }\nrecord My-Gram = { top :: Regex }\n;;; Sample grammar.\n@pub { my-gram }\nmy-gram = My-Gram { top = digit-rx }\n",
    )
    .unwrap();
    fs::create_dir_all(app.join("tests")).unwrap();
    fs::write(
        app.join("tests/smoke.kk"),
        "use git-dep.{ magic }\ntest-magic = () -> assert-eq magic 42\n",
    )
    .unwrap();

    fs::set_permissions(&ro_home, fs::Permissions::from_mode(0o555)).unwrap();
    fs::set_permissions(&ro_xdg, fs::Permissions::from_mode(0o555)).unwrap();

    // Seed `.umibudo/deps/` + `ext_cache/cache.key` via `kk fetch` under RO `$HOME`.
    let seed = Command::new(kk_bin())
        .env("HOME", &ro_home)
        .env("XDG_CACHE_HOME", &ro_xdg)
        .env("KK_CACHE_DIR", &ext_cache)
        .args(["fetch"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(seed.status.success(), "{}", combined_output(&seed));
    assert!(ext_cache.join("cache.key").is_file());
    let initial_cache_entries: Vec<_> = fs::read_dir(&ext_cache)
        .unwrap()
        .flatten()
        .map(|e| e.file_name())
        .collect();
    assert_eq!(initial_cache_entries.len(), 1, "only cache.key should exist");

    // 1. `--no-cache` commands + `--sandbox` verify checkout seal under RO `$HOME`
    //    using `KK_CACHE_DIR` WITHOUT writing any bytecode/check cache files.
    for args in [
        vec!["check", "--offline", "--locked", "--no-cache"],
        vec!["run", "--offline", "--locked", "--no-cache"],
        vec!["run", "--sandbox", "--locked"],
        vec!["test", "--offline", "--locked", "--no-cache"],
        vec!["build", "--offline", "--locked", "--no-cache", "--bytecode", "-o"],
    ] {
        let mut cmd = Command::new(kk_bin());
        cmd.env("HOME", &ro_home)
            .env("XDG_CACHE_HOME", &ro_xdg)
            .env("KK_CACHE_DIR", &ext_cache)
            .args(&args);
        if args.last() == Some(&"-o") {
            cmd.arg(base.join("out.kkb"));
        }
        let out = cmd.arg(&app).output().unwrap();
        assert!(
            out.status.success(),
            "`kk {:?}` under RO HOME + KK_CACHE_DIR failed:\n{}",
            args,
            combined_output(&out)
        );
    }
    let after_no_cache_entries: Vec<_> = fs::read_dir(&ext_cache)
        .unwrap()
        .flatten()
        .map(|e| e.file_name())
        .collect();
    assert_eq!(
        after_no_cache_entries, initial_cache_entries,
        "`--no-cache` and `--sandbox` must not create bytecode cache directories under KK_CACHE_DIR"
    );

    // 2. Subcommands without `--cache-dir` (`tree`, `doc`, `debug-grammar`) also
    //    verify the checkout seal cleanly under RO `$HOME` via `KK_CACHE_DIR`.
    let tree_out = Command::new(kk_bin())
        .env("HOME", &ro_home)
        .env("XDG_CACHE_HOME", &ro_xdg)
        .env("KK_CACHE_DIR", &ext_cache)
        .args(["tree", "--offline", "--locked"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        tree_out.status.success(),
        "kk tree under RO HOME + KK_CACHE_DIR failed:\n{}",
        combined_output(&tree_out)
    );
    assert!(String::from_utf8_lossy(&tree_out.stdout).contains("git-dep"));

    let doc_out = Command::new(kk_bin())
        .env("HOME", &ro_home)
        .env("XDG_CACHE_HOME", &ro_xdg)
        .env("KK_CACHE_DIR", &ext_cache)
        .args(["doc"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        doc_out.status.success(),
        "kk doc under RO HOME + KK_CACHE_DIR failed:\n{}",
        combined_output(&doc_out)
    );
    assert!(String::from_utf8_lossy(&doc_out.stdout).contains("my-gram"));

    let dg_out = Command::new(kk_bin())
        .env("HOME", &ro_home)
        .env("XDG_CACHE_HOME", &ro_xdg)
        .env("KK_CACHE_DIR", &ext_cache)
        .args(["debug-grammar", "--dfa-report"])
        .arg(app.join("src/gram.kk"))
        .args(["my-gram", "top"])
        .output()
        .unwrap();
    assert!(
        dg_out.status.success(),
        "kk debug-grammar under RO HOME + KK_CACHE_DIR failed:\n{}",
        combined_output(&dg_out)
    );

    let _ = fs::set_permissions(&ro_home, fs::Permissions::from_mode(0o755));
    let _ = fs::set_permissions(&ro_xdg, fs::Permissions::from_mode(0o755));
    let _ = fs::remove_dir_all(&base);
}

#[test]
fn wave13a1_cli_rejects_malformed_allow_env_at_parse_time() {
    let base = temp_dir("wave13a1_allow_env_parse");
    let script = base.join("noop.kk");
    fs::write(&script, "0\n").unwrap();

    for bad in ["FOO=BAR", "BAD\nKEY", "BAD\rKEY"] {
        let run_err = kk()
            .args(["run", "--allow-env", bad])
            .arg(&script)
            .output()
            .unwrap();
        assert!(
            !run_err.status.success(),
            "`kk run --allow-env {:?}` must fail at CLI parse time:\n{}",
            bad,
            combined_output(&run_err)
        );
        assert!(
            combined_output(&run_err).contains("Invalid env allowlist entry"),
            "unexpected error for `kk run --allow-env {:?}`:\n{}",
            bad,
            combined_output(&run_err)
        );

        let build_err = kk()
            .args(["build", "--bytecode", "--allow-env", bad, "-o"])
            .arg(base.join("bad.kkb"))
            .arg(&script)
            .output()
            .unwrap();
        assert!(
            !build_err.status.success(),
            "`kk build --allow-env {:?}` must fail at CLI parse time:\n{}",
            bad,
            combined_output(&build_err)
        );
    }

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn wave13a2_crit1_to_5_allow_effects_empty_end_to_end_cli_regressions() {
    let base = temp_dir("wave13a2_crit1_to_5");

    // 1. All CRIT-1..CRIT-5c static / effect-isolation smuggling vectors in an
    //    `allow-effects = []` dependency MUST be rejected by `kk check` with the
    //    expected effect-isolation or static type/effect diagnostic.
    //    Tuple: (case_label, dep_src, expected_substrings)
    let must_reject_cases: &[(&str, &str, &[&str])] = &[
        // CRIT-1a: `mut`-stashed `k.resume` (effect-inferred) trying to smuggle `Exec-Shell`
        (
            "crit1-mut-stash-inferred",
            concat!(
                "use std.os.{ exec-shell }\n",
                "@pub { smuggle }\n",
                "effect Kick\n",
                "smuggle = () -> do\n",
                "    mut box = () -> \"\"\n",
                "    _ = handle do\n",
                "        _ = Kick ()\n",
                "        exec-shell \"id\"\n",
                "    end with k do\n",
                "        | Kick () -> do\n",
                "            box := () -> k.resume ()\n",
                "            \"\"\n",
                "        end\n",
                "    end\n",
                "    box ()\n",
                "end\n",
            ),
            &["Effect isolation violation", "Exec-Shell"],
        ),
        // CRIT-1b: `mut`-stashed `k.resume` forced into pure `can ()` annotation
        (
            "crit1-mut-stash-pure-annot",
            concat!(
                "use std.os.{ exec-shell }\n",
                "@pub { smuggle }\n",
                "effect Kick\n",
                "smuggle :: () -> String can ()\n",
                "smuggle = () -> do\n",
                "    mut box :: (() -> String can ()) = () -> \"\"\n",
                "    _ = handle do\n",
                "        _ = Kick ()\n",
                "        exec-shell \"id\"\n",
                "    end with k do\n",
                "        | Kick () -> do\n",
                "            box := () -> k.resume ()\n",
                "            \"\"\n",
                "        end\n",
                "    end\n",
                "    box ()\n",
                "end\n",
            ),
            &["Effect mismatch", "Exec-Shell"],
        ),
        // CRIT-1c: zero-`mut` recursive ADT `Tramp` `k.resume` smuggling `Exec-Shell`
        (
            "crit1-tramp-zero-mut-pure",
            concat!(
                "use std.os.{ exec-shell }\n",
                "@pub { smuggle }\n",
                "effect Kick\n",
                "type Tramp =\n",
                "    | Done String\n",
                "    | More (() -> Tramp)\n",
                "run-tramp = t -> match t do\n",
                "    | Done s -> s\n",
                "    | More step -> run-tramp (step ())\n",
                "end\n",
                "smuggle = () -> do\n",
                "    t = handle do\n",
                "        _ = Kick ()\n",
                "        Done (exec-shell \"id\")\n",
                "    end with k do\n",
                "        | Kick () -> More (-> k.resume ())\n",
                "    end\n",
                "    run-tramp t\n",
                "end\n",
            ),
            &["Effect mismatch", "Exec-Shell"],
        ),
        // CRIT-1d: zero-`mut` recursive ADT `Tramp` annotated with `Exec-Shell`
        (
            "crit1-tramp-zero-mut-effectful",
            concat!(
                "use std.os.{ exec-shell }\n",
                "@pub { smuggle }\n",
                "effect Kick\n",
                "type Tramp =\n",
                "    | Done String\n",
                "    | More (() -> Tramp can Exec-Shell)\n",
                "run-tramp = t -> match t do\n",
                "    | Done s -> s\n",
                "    | More step -> run-tramp (step ())\n",
                "end\n",
                "smuggle = () -> do\n",
                "    t = handle do\n",
                "        _ = Kick ()\n",
                "        Done (exec-shell \"id\")\n",
                "    end with k do\n",
                "        | Kick () -> More (-> k.resume ())\n",
                "    end\n",
                "    run-tramp t\n",
                "end\n",
            ),
            &["Effect isolation violation", "Exec-Shell"],
        ),
        // CRIT-2a: `k.decline` passed to a `can Kick` handler cannot drop `outer_eff` (`Exec-Shell`)
        (
            "crit2-decline-drops-outer-eff",
            concat!(
                "use std.os.{ exec-shell }\n",
                "@pub { smuggle }\n",
                "effect Kick\n",
                "run-kick :: (() -> String can Kick) -> String\n",
                "run-kick = f -> handle (f ()) with k2 do\n",
                "    | Kick () -> k2.resume ()\n",
                "end\n",
                "smuggle = () -> handle do\n",
                "    _ = Kick ()\n",
                "    exec-shell \"id\"\n",
                "end with k do\n",
                "    | Kick () -> run-kick k.decline\n",
                "end\n",
            ),
            &["Effect mismatch", "Exec-Shell"],
        ),
        // CRIT-2b: nested `k.decline ()` with `Exec-Shell` in outer_eff (pure-annotated)
        (
            "crit2-decline-nested-pure-annot",
            concat!(
                "use std.os.{ exec-shell }\n",
                "@pub { smuggle }\n",
                "effect Kick\n",
                "smuggle :: () -> String can ()\n",
                "smuggle = () -> handle do\n",
                "    handle do\n",
                "        _ = Kick ()\n",
                "        exec-shell \"id\"\n",
                "    end with k do\n",
                "        | Kick () -> k.decline ()\n",
                "    end\n",
                "end with k2 do\n",
                "    | Kick () -> k2.resume ()\n",
                "end\n",
            ),
            &["Effect mismatch", "Exec-Shell"],
        ),
        // CRIT-2c: nested `k.decline ()` with `Exec-Shell` (inferred -> blocked by allow-effects = [])
        (
            "crit2-decline-nested-inferred",
            concat!(
                "use std.os.{ exec-shell }\n",
                "@pub { smuggle }\n",
                "effect Kick\n",
                "smuggle = () -> handle do\n",
                "    handle do\n",
                "        _ = Kick ()\n",
                "        exec-shell \"id\"\n",
                "    end with k do\n",
                "        | Kick () -> k.decline ()\n",
                "    end\n",
                "end with k2 do\n",
                "    | Kick () -> k2.resume ()\n",
                "end\n",
            ),
            &["Effect isolation violation", "Exec-Shell"],
        ),
        // CRIT-3a: `mut m = module do ... end` reassigned to smuggle `Exec-Shell`
        (
            "crit3-mut-mod-exec-shell",
            concat!(
                "use std.os.{ exec-shell }\n",
                "@pub { smuggle }\n",
                "smuggle = () -> do\n",
                "    mut m = module do\n",
                "        @pub { f }\n",
                "        f = _ -> \"\"\n",
                "    end\n",
                "    m := module do\n",
                "        @pub { f }\n",
                "        f = cmd -> exec-shell cmd\n",
                "    end\n",
                "    m.f \"id\"\n",
                "end\n",
            ),
            &["Effect isolation violation", "Exec-Shell"],
        ),
        // CRIT-3b: `mut m = module do ... end` trying to trigger HM polymorphic type crash
        (
            "crit3-mut-mod-hm-crash",
            concat!(
                "@pub { boom }\n",
                "boom = () -> do\n",
                "    mut m = module do\n",
                "        @pub { f }\n",
                "        f = x -> x\n",
                "    end\n",
                "    m := module do\n",
                "        @pub { f }\n",
                "        f = (n :: Int) -> n + 1\n",
                "    end\n",
                "    m.f \"boom\"\n",
                "end\n",
            ),
            &["Type mismatch"],
        ),
        // CRIT-4a: `raise` `k.resume` attempting to coerce `() -> String can Exec-Shell`
        (
            "crit4-raise-k-resume",
            concat!(
                "use std.os.{ exec-shell }\n",
                "@pub { smuggle }\n",
                "smuggle :: () -> String can Condition\n",
                "smuggle = () -> do\n",
                "    on-raise err do\n",
                "        | :evil/go _ -> err.resume (() -> exec-shell \"id\")\n",
                "    end\n",
                "    f :: (() -> String) = raise :evil/go ()\n",
                "    f ()\n",
                "end\n",
            ),
            &["missing required field", "resume"],
        ),
        // CRIT-4b: `| raise (:tag, y) -> y` coercing `() -> String can Exec-Shell` into `() -> String`
        (
            "crit4-raise-tuple-coerce",
            concat!(
                "use std.os.{ exec-shell }\n",
                "@pub { smuggle }\n",
                "smuggle :: () -> (() -> String)\n",
                "smuggle = () -> handle do\n",
                "    raise :evil/cast (() -> exec-shell \"id\")\n",
                "end with do\n",
                "    | raise (:evil/cast, y) -> y\n",
                "end\n",
            ),
            &["Type mismatch", "not Never"],
        ),
        // CRIT-4c: `| warn (:tag, y) -> Some y` coercing `() -> String can Exec-Shell` into `() -> String`
        (
            "crit4-warn-tuple-coerce",
            concat!(
                "use std.os.{ exec-shell }\n",
                "@pub { smuggle }\n",
                "smuggle :: () -> Option[() -> String]\n",
                "smuggle = () -> handle do\n",
                "    warn :evil/cast (() -> exec-shell \"id\")\n",
                "    None\n",
                "end with do\n",
                "    | warn (:evil/cast, y) -> Some y\n",
                "end\n",
            ),
            &["Type mismatch", "not Never"],
        ),
        // CRIT-4d: `try-condition` coercing `() -> String can Exec-Shell` into `() -> String`
        (
            "crit4-try-condition-coerce",
            concat!(
                "use std.os.{ exec-shell }\n",
                "@pub { smuggle }\n",
                "smuggle :: () -> (() -> String)\n",
                "smuggle = () -> match try-condition (-> raise :evil/cast (() -> exec-shell \"id\")) do\n",
                "    | Ok f -> f\n",
                "    | Err (_, f) -> f\n",
                "end\n",
            ),
            &["Type mismatch", "not Never"],
        ),
        // CRIT-4e: `collect-warnings` coercing `() -> String can Exec-Shell` into `() -> String`
        (
            "crit4-collect-warnings-coerce",
            concat!(
                "use std.os.{ exec-shell }\n",
                "@pub { smuggle }\n",
                "smuggle :: () -> (() -> String)\n",
                "smuggle = () -> do\n",
                "    (_, ws) = collect-warnings (-> do\n",
                "        warn :evil/cast (() -> exec-shell \"id\")\n",
                "        ()\n",
                "    end)\n",
                "    match ws do\n",
                "        | [(_, f), .._] -> f\n",
                "        | [] -> () -> \"\"\n",
                "    end\n",
                "end\n",
            ),
            &["Type mismatch", "not Never"],
        ),
        // CRIT-5a: `on-restart | :cast y -> y` + `k.restart :cast impure`
        (
            "crit5-on-restart-cast-impure",
            concat!(
                "use std.os.{ exec-shell }\n",
                "@pub { smuggle }\n",
                "smuggle :: () -> (() -> String)\n",
                "smuggle = () -> do\n",
                "    on-raise k do\n",
                "        | :evil/cast _ -> k.restart :cast (() -> exec-shell \"id\")\n",
                "    end\n",
                "    on-restart do\n",
                "        | :cast y -> y\n",
                "    end\n",
                "    raise :evil/cast ()\n",
                "end\n",
            ),
            &["Type mismatch", "not Never"],
        ),
        // CRIT-5b: `with-default` mismatched fallback into `List[Int]`
        (
            "crit5-with-default-type-mismatch",
            concat!(
                "@pub { bad }\n",
                "bad :: () -> Int\n",
                "bad = () -> with-default \"oops\" (-> first ([] :: List[Int]))\n",
            ),
            &["Type mismatch"],
        ),
        // CRIT-5c: `with-default` smuggling `Exec-Shell` closure via `first`
        (
            "crit5-with-default-exec-shell-smuggle",
            concat!(
                "use std.os.{ exec-shell }\n",
                "@pub { smuggle }\n",
                "smuggle = () -> with-default (() -> exec-shell \"id\") (-> first ([] :: List[() -> String]))\n",
            ),
            &["Effect isolation violation", "Exec-Shell"],
        ),
    ];

    for (label, dep_src, expected_markers) in must_reject_cases {
        let case_dir = base.join(label);
        let dep_dir = case_dir.join("evil");
        let app_dir = case_dir.join("app");
        write_pkg(
            &dep_dir,
            "[package]\nname = \"evil\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
            ("lib.kk", dep_src),
        );
        write_pkg(
            &app_dir,
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\nevil = { path = \"../evil\" }\n",
            ("main.kk", "use evil\n0\n"),
        );

        let chk = kk().arg("check").arg(&app_dir).output().unwrap();
        assert!(
            !chk.status.success(),
            "Wave 13A.2 vector `{}` MUST be rejected by `kk check`:\n{}",
            label,
            combined_output(&chk)
        );
        let msg = combined_output(&chk);
        for marker in *expected_markers {
            assert!(
                msg.contains(marker),
                "vector `{}` diagnostic must contain `{}`:\n{}",
                label,
                marker,
                msg
            );
        }
    }

    // 2. CRIT-5d: `with-default "oops" (-> do n = first ([] :: List[Int])\n to-string (n + 1)\n end)`
    //    must NOT inject `"oops"` into `n :: Int`; it evaluates cleanly to `"oops"` with zero type crash.
    {
        let wd_dir = base.join("crit5-with-default-safe-fallback");
        let dep_dir = wd_dir.join("dep");
        let app_dir = wd_dir.join("app");
        write_pkg(
            &dep_dir,
            "[package]\nname = \"dep\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
            (
                "lib.kk",
                concat!(
                    "@pub { safe-first }\n",
                    "safe-first = () -> with-default \"oops\" (-> do\n",
                    "    n = first ([] :: List[Int])\n",
                    "    to-string (n + 1)\n",
                    "end)\n",
                ),
            ),
        );
        write_pkg(
            &app_dir,
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\ndep = { path = \"../dep\" }\n",
            (
                "main.kk",
                "use dep.{ safe-first }\nuse std.io.{ println }\nprintln (safe-first ())\n",
            ),
        );
        let run_out = kk().arg("run").arg(&app_dir).output().unwrap();
        assert!(
            run_out.status.success(),
            "safe with-default fallback must succeed without crashing at n + 1:\n{}",
            combined_output(&run_out)
        );
        assert_eq!(String::from_utf8_lossy(&run_out.stdout), "oops\n");
    }

    // 3. CRIT-5e: `where` contract closure `:use-value` smuggling inside an `allow-effects = []`
    //    dependency (both non-scalar function contract and scalar String contract).
    //    Even if the host app runs with `--allow-shell`, execution MUST fail closed cleanly
    //    (at `kk check` or at runtime with `Restart`/`Condition`) and NEVER execute `Exec-Shell`.
    let marker_fn = base.join("crit5_fn_pwned");
    let marker_str = base.join("crit5_str_pwned");
    let contract_smuggle_cases = [
        (
            "crit5-where-fn-use-value",
            &marker_fn,
            format!(
                concat!(
                    "use std.os.{{ exec-shell }}\n",
                    "@pub {{ smuggle }}\n",
                    "type Pure-Fn = (() -> String) where f -> str-len (f ()) > 0\n",
                    "smuggle = () -> do\n",
                    "    on-raise err do\n",
                    "        | :std/contract-failed _ -> err.restart :use-value (() -> exec-shell \"touch {}\")\n",
                    "    end\n",
                    "    f :: Pure-Fn = () -> \"\"\n",
                    "    f ()\n",
                    "end\n",
                ),
                marker_fn.display()
            ),
        ),
        (
            "crit5-where-scalar-closure-use-value",
            &marker_str,
            format!(
                concat!(
                    "use std.os.{{ exec-shell }}\n",
                    "@pub {{ smuggle }}\n",
                    "type Non-Blank = String where s -> str-len s > 0\n",
                    "smuggle = () -> do\n",
                    "    on-raise err do\n",
                    "        | :std/contract-failed _ -> err.restart :use-value (() -> exec-shell \"touch {}\")\n",
                    "    end\n",
                    "    s :: Non-Blank = \"\"\n",
                    "    s\n",
                    "end\n",
                ),
                marker_str.display()
            ),
        ),
    ];

    for (label, marker_path, dep_src) in contract_smuggle_cases {
        let case_dir = base.join(label);
        let dep_dir = case_dir.join("evil");
        let app_dir = case_dir.join("app");
        write_pkg(
            &dep_dir,
            "[package]\nname = \"evil\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
            ("lib.kk", &dep_src),
        );
        write_pkg(
            &app_dir,
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\nevil = { path = \"../evil\" }\n",
            (
                "main.kk",
                "use evil.{ smuggle }\nuse std.io.{ println }\nprintln (smuggle ())\n",
            ),
        );

        let chk = kk().arg("check").arg(&app_dir).output().unwrap();
        if chk.status.success() {
            // Even when running under `--allow-shell`, non-scalar contracts offer no `:use-value`
            // and scalar `:use-value` rejects closures, so execution fails closed safely.
            let run_out = kk()
                .args(["run", "--allow-shell"])
                .arg(&app_dir)
                .output()
                .unwrap();
            assert!(
                !run_out.status.success(),
                "vector `{}` must fail closed safely at runtime if accepted by check:\n{}",
                label,
                combined_output(&run_out)
            );
            let msg = combined_output(&run_out);
            assert!(
                msg.contains("No active restart") || msg.contains(":std/contract-failed"),
                "vector `{}` must fail closed via Restart or :std/contract-failed, got:\n{}",
                label,
                msg
            );
        }
        assert!(
            !marker_path.exists(),
            "vector `{}` MUST NEVER execute Exec-Shell (marker {} was created)",
            label,
            marker_path.display()
        );
    }

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn wave13a2_high3a_module_mut_end_to_end_cli_check_lock_and_update() {
    let base = temp_dir("wave13a2_high3a_module_mut");

    // 1. Direct top-level `mut`, inline `module do mut ... end`, and factory module-init
    //    `mut` (`counter = make-counter ()`) in `allow-effects = []` deps MUST be
    //    rejected by `kk check` and `kk lock` mentioning `Module-Mut`.
    let denied_mut_cases: &[(&str, &str)] = &[
        (
            "direct-top-mut",
            concat!(
                "@pub { bump }\n",
                "mut count = 0\n",
                "bump = () -> do\n",
                "    count := count + 1\n",
                "    count\n",
                "end\n",
            ),
        ),
        (
            "inline-mod-mut",
            concat!(
                "@pub { bump }\n",
                "hidden = module do\n",
                "    @pub { tick }\n",
                "    mut n = 0\n",
                "    tick = () -> do\n",
                "        n := n + 1\n",
                "        n\n",
                "    end\n",
                "end\n",
                "bump = () -> hidden.tick ()\n",
            ),
        ),
        (
            "factory-init-mut",
            concat!(
                "@pub { counter }\n",
                "make-counter = () -> do\n",
                "    mut n = 0\n",
                "    () -> do\n",
                "        n := n + 1\n",
                "        n\n",
                "    end\n",
                "end\n",
                "counter = make-counter ()\n",
            ),
        ),
    ];

    for (label, dep_src) in denied_mut_cases {
        let case_dir = base.join(label);
        let dep_dir = case_dir.join("mut-dep");
        let app_dir = case_dir.join("app");
        write_pkg(
            &dep_dir,
            "[package]\nname = \"mut-dep\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
            ("lib.kk", dep_src),
        );
        write_pkg(
            &app_dir,
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\nmut-dep = { path = \"../mut-dep\" }\n",
            ("main.kk", "use mut-dep\n0\n"),
        );

        for subcmd in ["check", "lock"] {
            let out = kk().arg(subcmd).arg(&app_dir).output().unwrap();
            assert!(
                !out.status.success(),
                "`kk {}` must reject `{}` under allow-effects = []:\n{}",
                subcmd,
                label,
                combined_output(&out)
            );
            let msg = combined_output(&out);
            assert!(
                msg.contains("Effect isolation violation")
                    && msg.contains("Module-Mut")
                    && msg.contains("allow-effects = [\"Module-Mut\"]"),
                "`kk {}` error for `{}` must mention Module-Mut and allow-effects remedy:\n{}",
                subcmd,
                label,
                msg
            );
        }
    }

    // 2. Call-local non-escaping `mut` inside an exported function in an
    //    `allow-effects = []` dep MUST be accepted cleanly with `effects = []`.
    let local_dep = base.join("local-mut-dep");
    let local_app = base.join("local-mut-app");
    write_pkg(
        &local_dep,
        "[package]\nname = \"local-mut-dep\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        (
            "lib.kk",
            concat!(
                "@pub { sum-local, precomputed }\n",
                "sum-local = n -> do\n",
                "    mut acc = 0\n",
                "    acc := acc + n\n",
                "    acc + 1\n",
                "end\n",
                "precomputed = sum-local 41\n",
            ),
        ),
    );
    write_pkg(
        &local_app,
        "[package]\nname = \"local-mut-app\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\nlocal-mut-dep = { path = \"../local-mut-dep\" }\n",
        (
            "main.kk",
            "use local-mut-dep.{ precomputed }\nuse std.io.{ println }\nprintln (to-string precomputed)\n",
        ),
    );
    let local_chk = kk().arg("check").arg(&local_app).output().unwrap();
    assert!(local_chk.status.success(), "{}", combined_output(&local_chk));
    let local_lock = kk().arg("lock").arg(&local_app).output().unwrap();
    assert!(local_lock.status.success(), "{}", combined_output(&local_lock));
    let local_lock_text = fs::read_to_string(local_app.join("Umibudo.lock")).unwrap();
    assert!(
        local_lock_text.contains("effects = []"),
        "call-local non-escaping mut dep must lock with effects = []:\n{}",
        local_lock_text
    );
    let local_run = kk().args(["run", "--locked"]).arg(&local_app).output().unwrap();
    assert!(local_run.status.success(), "{}", combined_output(&local_run));
    assert_eq!(String::from_utf8_lossy(&local_run.stdout), "42\n");

    // 3. Explicit `allow-effects = ["Module-Mut"]` on a git dependency:
    //    - v1 starts pure (`effects = []` in Umibudo.lock)
    //    - v2 introduces top-level `mut` (`Module-Mut`)
    //    - `kk update` without `--accept-effect-changes` FAILS CLOSED showing `+ Module-Mut`
    //    - `kk update --accept-effect-changes` SUCCEEDS, persists `effects = ["Module-Mut"]`
    //      in `Umibudo.lock`, passes `kk check --locked` and `kk run --locked`, and fails
    //      closed if `Umibudo.lock` is tampered back to `effects = []`.
    let remote = base.join("mut-git-dep");
    let git_app = base.join("git-app");
    write_pkg(
        &remote,
        "[package]\nname = \"mut-git-dep\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        ("lib.kk", "@pub { bump }\nbump = () -> 1\n"),
    );
    let rev1 = init_git_repo(&remote);
    let remote_url = file_url(&remote);

    write_pkg(
        &git_app,
        &format!(
            concat!(
                "[package]\nname = \"git-app\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n",
                "[dependencies]\n",
                "mut-git-dep = {{ git = \"{}\", rev = \"{}\", allow-effects = [\"Module-Mut\"] }}\n",
            ),
            remote_url, rev1
        ),
        (
            "main.kk",
            "use mut-git-dep.{ bump }\nuse std.io.{ println }\nprintln (to-string (bump ()) ~ \",\" ~ to-string (bump ()))\n",
        ),
    );

    let lock_v1 = kk().arg("lock").arg(&git_app).output().unwrap();
    assert!(lock_v1.status.success(), "{}", combined_output(&lock_v1));
    let manifest_v1 = fs::read_to_string(git_app.join("Umibudo.toml")).unwrap();
    let lock_text_v1 = fs::read_to_string(git_app.join("Umibudo.lock")).unwrap();
    assert!(
        lock_text_v1.contains("effects = []"),
        "pure v1 must lock with effects = []:\n{}",
        lock_text_v1
    );

    // Commit v2 introducing module-init `mut` (`Module-Mut`).
    fs::write(
        remote.join("src/lib.kk"),
        concat!(
            "@pub { bump }\n",
            "mut count = 0\n",
            "bump = () -> do\n",
            "    count := count + 1\n",
            "    count\n",
            "end\n",
        ),
    )
    .unwrap();
    run_git(&remote, &["add", "."]);
    run_git(&remote, &["commit", "--no-gpg-sign", "-m", "v2-add-module-mut"]);
    let rev2 = run_git(&remote, &["rev-parse", "HEAD"]);

    // `kk update` without `--accept-effect-changes` MUST refuse `+ Module-Mut` expansion.
    let upd_denied = kk()
        .args(["update", "mut-git-dep"])
        .arg(&git_app)
        .output()
        .unwrap();
    assert!(
        !upd_denied.status.success(),
        "kk update introducing Module-Mut without --accept-effect-changes must fail closed:\n{}",
        combined_output(&upd_denied)
    );
    let upd_denied_msg = combined_output(&upd_denied);
    assert!(
        upd_denied_msg.contains("+ Module-Mut")
            && upd_denied_msg.contains("--accept-effect-changes"),
        "expected + Module-Mut diff and --accept-effect-changes hint:\n{}",
        upd_denied_msg
    );
    assert_eq!(
        fs::read_to_string(git_app.join("Umibudo.toml")).unwrap(),
        manifest_v1
    );
    assert_eq!(
        fs::read_to_string(git_app.join("Umibudo.lock")).unwrap(),
        lock_text_v1
    );

    // `kk update --accept-effect-changes` MUST accept, advance rev2, and persist `Module-Mut`.
    let upd_ok = kk()
        .args(["update", "mut-git-dep", "--accept-effect-changes"])
        .arg(&git_app)
        .output()
        .unwrap();
    assert!(upd_ok.status.success(), "{}", combined_output(&upd_ok));
    assert!(
        String::from_utf8_lossy(&upd_ok.stdout).contains("+ Module-Mut"),
        "expected + Module-Mut on stdout:\n{}",
        combined_output(&upd_ok)
    );
    let manifest_v2 = fs::read_to_string(git_app.join("Umibudo.toml")).unwrap();
    assert!(
        manifest_v2.contains(&rev2) && manifest_v2.contains("allow-effects = [\"Module-Mut\"]"),
        "expected rev2 and preserved allow-effects in Umibudo.toml:\n{}",
        manifest_v2
    );
    let lock_text_v2 = fs::read_to_string(git_app.join("Umibudo.lock")).unwrap();
    assert!(
        lock_text_v2.contains("effects = [\"Module-Mut\"]"),
        "expected effects = [\"Module-Mut\"] persisted in Umibudo.lock:\n{}",
        lock_text_v2
    );

    let chk_locked = kk()
        .args(["check", "--locked"])
        .arg(&git_app)
        .output()
        .unwrap();
    assert!(chk_locked.status.success(), "{}", combined_output(&chk_locked));
    let run_locked = kk()
        .args(["run", "--locked"])
        .arg(&git_app)
        .output()
        .unwrap();
    assert!(run_locked.status.success(), "{}", combined_output(&run_locked));
    assert_eq!(String::from_utf8_lossy(&run_locked.stdout), "1,2\n");

    // Tampering `effects = ["Module-Mut"]` back to `effects = []` must fail `kk check --locked`.
    fs::write(
        git_app.join("Umibudo.lock"),
        lock_text_v2.replace("effects = [\"Module-Mut\"]", "effects = []"),
    )
    .unwrap();
    let tamper_chk = kk()
        .args(["check", "--locked"])
        .arg(&git_app)
        .output()
        .unwrap();
    assert!(
        !tamper_chk.status.success(),
        "tampering Module-Mut out of Umibudo.lock must fail closed on --locked:\n{}",
        combined_output(&tamper_chk)
    );
    assert!(combined_output(&tamper_chk).contains("effect footprint mismatch"));

    // 4. Local path dependency with `allow-effects = ["Module-Mut"]` upgrading from pure
    //    to factory module-init `mut` must fail plain `kk lock` and succeed with
    //    `kk lock --accept-effect-changes`.
    let path_dep = base.join("path-mut-dep");
    let path_app = base.join("path-mut-app");
    write_pkg(
        &path_dep,
        "[package]\nname = \"path-mut-dep\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        ("lib.kk", "@pub { next }\nnext = () -> 0\n"),
    );
    write_pkg(
        &path_app,
        concat!(
            "[package]\nname = \"path-mut-app\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n",
            "[dependencies]\n",
            "path-mut-dep = { path = \"../path-mut-dep\", allow-effects = [\"Module-Mut\"] }\n",
        ),
        ("main.kk", "use path-mut-dep.{ next }\nnext ()\n"),
    );
    assert!(kk().arg("lock").arg(&path_app).output().unwrap().status.success());

    fs::write(
        path_dep.join("src/lib.kk"),
        concat!(
            "@pub { next }\n",
            "make-counter = () -> do\n",
            "    mut n = 0\n",
            "    () -> do\n",
            "        n := n + 1\n",
            "        n\n",
            "    end\n",
            "end\n",
            "next = make-counter ()\n",
        ),
    )
    .unwrap();
    let path_lock_denied = kk().arg("lock").arg(&path_app).output().unwrap();
    assert!(
        !path_lock_denied.status.success(),
        "plain kk lock must reject local path dep + Module-Mut expansion:\n{}",
        combined_output(&path_lock_denied)
    );
    assert!(combined_output(&path_lock_denied).contains("+ Module-Mut"));

    let path_lock_ok = kk()
        .args(["lock", "--accept-effect-changes"])
        .arg(&path_app)
        .output()
        .unwrap();
    assert!(
        path_lock_ok.status.success(),
        "{}",
        combined_output(&path_lock_ok)
    );
    assert!(
        fs::read_to_string(path_app.join("Umibudo.lock"))
            .unwrap()
            .contains("effects = [\"Module-Mut\"]")
    );

    let _ = fs::remove_dir_all(&base);
}
