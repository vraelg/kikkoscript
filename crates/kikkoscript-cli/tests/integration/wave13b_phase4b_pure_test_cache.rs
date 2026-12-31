use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

use kikkoscript::json::{self, JsonValue as Json};

static COUNTER: AtomicUsize = AtomicUsize::new(0);

fn kk_bin() -> &'static str {
    env!("CARGO_BIN_EXE_kk")
}

fn kk() -> Command {
    let mut cmd = Command::new(kk_bin());
    cmd.env_remove("KK_CACHE_DIR").env_remove("XDG_CACHE_HOME");
    cmd
}

fn temp_dir(label: &str) -> PathBuf {
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "kk_w13b_p4b_testcache_{}_{}_{}",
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

fn find_files_in_cache_subdir(cache_dir: &Path, subdir: &str, ext: &str) -> Vec<PathBuf> {
    let mut found = Vec::new();
    if let Ok(entries) = fs::read_dir(cache_dir) {
        for ns in entries.flatten() {
            let sub = ns.path().join(subdir);
            if sub.is_dir() {
                if let Ok(files) = fs::read_dir(&sub) {
                    for f in files.flatten() {
                        if f.path().extension().and_then(|e| e.to_str()) == Some(ext) {
                            found.push(f.path());
                        }
                    }
                }
            }
        }
    }
    found.sort();
    found
}

fn find_verdict_files(cache_dir: &Path) -> Vec<PathBuf> {
    find_files_in_cache_subdir(cache_dir, "test", "ii")
        .into_iter()
        .filter(|p| {
            p.file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| !n.starts_with("purity-"))
        })
        .collect()
}

fn parse_json_stdout(out: &Output) -> Json {
    json::parse(String::from_utf8_lossy(&out.stdout).trim()).unwrap_or_else(|e| {
        panic!(
            "expected valid JSON stdout, parse error: {}\n{}",
            e,
            combined_output(out)
        )
    })
}

fn find_test_case<'a>(parsed: &'a Json, suffix: &str) -> &'a Json {
    let Some(Json::Array(tests)) = parsed.get("tests") else {
        panic!("missing tests array in JSON: {:?}", parsed);
    };
    tests
        .iter()
        .find(|t| {
            matches!(
                t.get("name"),
                Some(Json::Str(n)) if n.ends_with(suffix)
            )
        })
        .unwrap_or_else(|| panic!("missing test `{}` in JSON: {:?}", suffix, parsed))
}

#[test]
fn pure_test_verdict_cache_skips_on_second_run_and_invalidates_on_dep_private_body_edit() {
    let base = temp_dir("skip_and_dep_edit");
    let pkg = base.join("pkg");
    let cache_dir = base.join("cache");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::create_dir_all(pkg.join("tests")).unwrap();

    fs::write(
        pkg.join("Umibudo.toml"),
        "[package]\nname = \"calc\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    )
    .unwrap();
    fs::write(
        pkg.join("src/math.kk"),
        "@pub { compute }\npriv-delta = 10\ncompute :: Int -> Int\ncompute = x -> x + priv-delta\n",
    )
    .unwrap();
    fs::write(
        pkg.join("src/lib.kk"),
        "@pub { entry }\nuse math.{ compute }\nentry :: Int -> Int\nentry = x -> compute x\n",
    )
    .unwrap();
    fs::write(
        pkg.join("tests/calc-test.kk"),
        r#"
use calc.{ entry }

test-pure-pass = () -> assert-eq (entry 32) 42
test-pure-cond = () -> assert-raises (-> first []) "empty list must raise"
"#,
    )
    .unwrap();

    // 1. Cold run executes both pure tests fresh (`cached: false`) and writes verdict cache.
    let run1 = kk()
        .args(["test", "--json", "--cache-dir"])
        .arg(&cache_dir)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(run1.status.success(), "{}", combined_output(&run1));
    let j1 = parse_json_stdout(&run1);
    assert_eq!(j1.get("passed"), Some(&Json::Int(2)));
    assert_eq!(j1.get("failed"), Some(&Json::Int(0)));
    assert_eq!(
        find_test_case(&j1, "::test-pure-pass").get("cached"),
        Some(&Json::Bool(false))
    );
    assert_eq!(
        find_test_case(&j1, "::test-pure-cond").get("cached"),
        Some(&Json::Bool(false))
    );

    let verdicts = find_verdict_files(&cache_dir);
    assert_eq!(
        verdicts.len(),
        1,
        "expected one authenticated verdict file under cache/test/"
    );
    let kkb_files = find_files_in_cache_subdir(&cache_dir, "kkb", "kkb");
    assert!(!kkb_files.is_empty(), "expected cached .kkb file");
    let kkb_mtime_1 = fs::metadata(&kkb_files[0]).unwrap().modified().unwrap();

    // 2. Second run skips both pure passing tests via verified HMAC cache (`cached: true`).
    let run2 = kk()
        .args(["test", "--json", "--cache-dir"])
        .arg(&cache_dir)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(run2.status.success(), "{}", combined_output(&run2));
    let j2 = parse_json_stdout(&run2);
    assert_eq!(j2.get("passed"), Some(&Json::Int(2)));
    assert_eq!(
        find_test_case(&j2, "::test-pure-pass").get("cached"),
        Some(&Json::Bool(true))
    );
    assert_eq!(
        find_test_case(&j2, "::test-pure-cond").get("cached"),
        Some(&Json::Bool(true))
    );
    let kkb_mtime_2 = fs::metadata(&kkb_files[0]).unwrap().modified().unwrap();
    assert_eq!(kkb_mtime_1, kkb_mtime_2);

    // Text output also indicates `(cached)` while keeping standard summary format.
    let run2_txt = kk()
        .args(["test", "--cache-dir"])
        .arg(&cache_dir)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(run2_txt.status.success(), "{}", combined_output(&run2_txt));
    let txt = String::from_utf8_lossy(&run2_txt.stdout);
    assert!(
        txt.contains("ok (cached)") && txt.contains("2 passed; 0 failed"),
        "expected cached text output, got:\n{}",
        txt
    );

    // 3. Edit ONLY the private body in `src/math.kk` (introducing a bug without
    //    changing `math`'s public interface or `InterfaceHash`). The test verdict
    //    cache is keyed on full transitive implementation content and MUST miss,
    //    re-run, and catch the bug.
    fs::write(
        pkg.join("src/math.kk"),
        "@pub { compute }\npriv-delta = 999\ncompute :: Int -> Int\ncompute = x -> x + priv-delta\n",
    )
    .unwrap();
    let run3 = kk()
        .args(["test", "--json", "--cache-dir"])
        .arg(&cache_dir)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        !run3.status.success(),
        "private dep body bug must invalidate test verdict cache and fail:\n{}",
        combined_output(&run3)
    );
    let j3 = parse_json_stdout(&run3);
    assert_eq!(j3.get("failed"), Some(&Json::Int(1)));
    assert_eq!(
        find_test_case(&j3, "::test-pure-pass").get("status"),
        Some(&Json::Str("failed".to_string()))
    );
    assert_eq!(
        find_test_case(&j3, "::test-pure-pass").get("cached"),
        Some(&Json::Bool(false))
    );

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn pure_test_verdict_cache_invalidates_on_budget_no_cache_and_tamper() {
    let base = temp_dir("budget_nocache_tamper");
    let cache_dir = base.join("cache");
    let test_file = base.join("pure-test.kk");
    fs::write(
        &test_file,
        r#"
loop-down :: Int -> Int -> Int
loop-down = acc n -> if n <= 0 do acc else loop-down (acc + 1) (n - 1) end

test-sum = () -> assert-eq (loop-down 0 400) 400
"#,
    )
    .unwrap();

    // 1. Cold run populates cache with default budgets.
    let r1 = kk()
        .args(["test", "--json", "--cache-dir"])
        .arg(&cache_dir)
        .arg(&test_file)
        .output()
        .unwrap();
    assert!(r1.status.success(), "{}", combined_output(&r1));
    assert_eq!(
        find_test_case(&parse_json_stdout(&r1), "::test-sum").get("cached"),
        Some(&Json::Bool(false))
    );

    // 2. Warm run with identical budgets hits cache.
    let r2 = kk()
        .args(["test", "--json", "--cache-dir"])
        .arg(&cache_dir)
        .arg(&test_file)
        .output()
        .unwrap();
    assert!(r2.status.success(), "{}", combined_output(&r2));
    assert_eq!(
        find_test_case(&parse_json_stdout(&r2), "::test-sum").get("cached"),
        Some(&Json::Bool(true))
    );

    // 3. Changing `--step-budget` invalidates the verdict key (tight budget fails fresh).
    let r_tight = kk()
        .args(["test", "--json", "--step-budget=2000", "--cache-dir"])
        .arg(&cache_dir)
        .arg(&test_file)
        .output()
        .unwrap();
    assert!(
        !r_tight.status.success(),
        "tight --step-budget must bypass cached verdict and fail:\n{}",
        combined_output(&r_tight)
    );
    assert_eq!(
        find_test_case(&parse_json_stdout(&r_tight), "::test-sum").get("cached"),
        Some(&Json::Bool(false))
    );

    // 4. Changing `--step-budget` to a different passing value runs fresh first, then caches.
    let r_budget_1 = kk()
        .args(["test", "--json", "--step-budget=500000", "--cache-dir"])
        .arg(&cache_dir)
        .arg(&test_file)
        .output()
        .unwrap();
    assert!(r_budget_1.status.success(), "{}", combined_output(&r_budget_1));
    assert_eq!(
        find_test_case(&parse_json_stdout(&r_budget_1), "::test-sum").get("cached"),
        Some(&Json::Bool(false))
    );
    let r_budget_2 = kk()
        .args(["test", "--json", "--step-budget=500000", "--cache-dir"])
        .arg(&cache_dir)
        .arg(&test_file)
        .output()
        .unwrap();
    assert!(r_budget_2.status.success(), "{}", combined_output(&r_budget_2));
    assert_eq!(
        find_test_case(&parse_json_stdout(&r_budget_2), "::test-sum").get("cached"),
        Some(&Json::Bool(true))
    );

    // 5. Changing `--max-frames` invalidates the verdict key.
    let r_frames = kk()
        .args(["test", "--json", "--max-frames=128", "--cache-dir"])
        .arg(&cache_dir)
        .arg(&test_file)
        .output()
        .unwrap();
    assert!(r_frames.status.success(), "{}", combined_output(&r_frames));
    assert_eq!(
        find_test_case(&parse_json_stdout(&r_frames), "::test-sum").get("cached"),
        Some(&Json::Bool(false))
    );

    // 6. `--no-cache` bypasses the verdict cache completely.
    let r_nocache = kk()
        .args(["test", "--json", "--no-cache"])
        .arg(&test_file)
        .output()
        .unwrap();
    assert!(r_nocache.status.success(), "{}", combined_output(&r_nocache));
    assert_eq!(
        find_test_case(&parse_json_stdout(&r_nocache), "::test-sum").get("cached"),
        Some(&Json::Bool(false))
    );

    // 7. Tampering with EVERY cached verdict file fails HMAC verification and
    //    falls back cleanly to re-running the test (`cached: false`).
    let verdict_files = find_verdict_files(&cache_dir);
    assert!(!verdict_files.is_empty(), "expected verdict cache files");
    for vf in &verdict_files {
        let mut raw = fs::read(vf).unwrap();
        let last = raw.len() - 1;
        raw[last] ^= 0x01;
        fs::write(vf, &raw).unwrap();
    }
    let r_tamper = kk()
        .args(["test", "--json", "--cache-dir"])
        .arg(&cache_dir)
        .arg(&test_file)
        .output()
        .unwrap();
    assert!(r_tamper.status.success(), "{}", combined_output(&r_tamper));
    assert_eq!(
        find_test_case(&parse_json_stdout(&r_tamper), "::test-sum").get("cached"),
        Some(&Json::Bool(false)),
        "tampered verdict HMAC must fail closed and re-run fresh"
    );

    // Next run after tamper recovery hits the freshly re-signed verdict file.
    let r_recovered = kk()
        .args(["test", "--json", "--cache-dir"])
        .arg(&cache_dir)
        .arg(&test_file)
        .output()
        .unwrap();
    assert!(
        r_recovered.status.success(),
        "{}",
        combined_output(&r_recovered)
    );
    assert_eq!(
        find_test_case(&parse_json_stdout(&r_recovered), "::test-sum").get("cached"),
        Some(&Json::Bool(true))
    );

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn effectful_mut_and_failing_tests_are_never_cached() {
    let base = temp_dir("impure_mut_fail");
    let cache_dir = base.join("cache");

    // 1. Mixed file: pure pass + effectful (`println` / `Write`, `eprintln` / `Write-Err`, `Choice`, `Show`) + failing pure test.
    let mixed = base.join("mixed-test.kk");
    fs::write(
        &mixed,
        r#"
use std.io.{ println, eprintln, flush }
effect Choice

test-pure-ok = () -> assert-eq (2 + 2) 4
test-write = () -> do
    println "side-effect"
    assert-eq 1 1
end
test-stderr = () -> do
    eprintln "stderr-effect"
    flush ()
    assert-eq 1 1
end
test-choice = () -> do
    v = Choice (true, 7, 9)
    assert-eq v 7
end
test-pure-fail = () -> assert-eq 1 2
"#,
    )
    .unwrap();

    // Run 1: all 5 run fresh (`cached: false`).
    let m1 = kk()
        .args(["test", "--json", "--cache-dir"])
        .arg(&cache_dir)
        .arg(&mixed)
        .output()
        .unwrap();
    assert!(!m1.status.success());
    let jm1 = parse_json_stdout(&m1);
    assert_eq!(jm1.get("passed"), Some(&Json::Int(4)));
    assert_eq!(jm1.get("failed"), Some(&Json::Int(1)));
    for name in [
        "::test-pure-ok",
        "::test-write",
        "::test-stderr",
        "::test-choice",
        "::test-pure-fail",
    ] {
        assert_eq!(
            find_test_case(&jm1, name).get("cached"),
            Some(&Json::Bool(false)),
            "cold run must not be cached for {}",
            name
        );
    }

    // Run 2: ONLY `test-pure-ok` is skipped via cache; effectful and failing tests ALWAYS re-run.
    let m2 = kk()
        .args(["test", "--json", "--cache-dir"])
        .arg(&cache_dir)
        .arg(&mixed)
        .output()
        .unwrap();
    assert!(!m2.status.success());
    let jm2 = parse_json_stdout(&m2);
    assert_eq!(
        find_test_case(&jm2, "::test-pure-ok").get("cached"),
        Some(&Json::Bool(true)),
        "pure passing test in mixed file should hit cache on second run"
    );
    for impure_or_fail in [
        "::test-write",
        "::test-stderr",
        "::test-choice",
        "::test-pure-fail",
    ] {
        assert_eq!(
            find_test_case(&jm2, impure_or_fail).get("cached"),
            Some(&Json::Bool(false)),
            "effectful or failing test `{}` must never be cached",
            impure_or_fail
        );
    }

    // 2. Test file with module-level `mut` (`Module-Mut`) is NEVER cached.
    let mut_file = base.join("mut-test.kk");
    fs::write(
        &mut_file,
        r#"
mut counter = 0

test-a = () -> do
    counter := counter + 1
    assert-eq counter 1
end

test-b = () -> do
    counter := counter + 1
    assert-eq counter 2
end
"#,
    )
    .unwrap();
    for run_idx in 0..2 {
        let out = kk()
            .args(["test", "--json", "--cache-dir"])
            .arg(&cache_dir)
            .arg(&mut_file)
            .output()
            .unwrap();
        assert!(out.status.success(), "run {}: {}", run_idx, combined_output(&out));
        let j = parse_json_stdout(&out);
        assert_eq!(
            find_test_case(&j, "::test-a").get("cached"),
            Some(&Json::Bool(false)),
            "module-level mut test-a must never be cached (run {})",
            run_idx
        );
        assert_eq!(
            find_test_case(&j, "::test-b").get("cached"),
            Some(&Json::Bool(false)),
            "module-level mut test-b must never be cached (run {})",
            run_idx
        );
    }

    // 3. Package test importing a sibling dependency with module-level `mut` is NEVER cached.
    let mut_pkg = base.join("mut-pkg");
    fs::create_dir_all(mut_pkg.join("src")).unwrap();
    fs::create_dir_all(mut_pkg.join("tests")).unwrap();
    fs::write(
        mut_pkg.join("Umibudo.toml"),
        "[package]\nname = \"mut-pkg\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    )
    .unwrap();
    fs::write(
        mut_pkg.join("src/lib.kk"),
        "@pub { next-id }\nmut id = 0\nnext-id = () -> do\n    id := id + 1\n    id\nend\n",
    )
    .unwrap();
    fs::write(
        mut_pkg.join("tests/id-test.kk"),
        "use mut-pkg.{ next-id }\ntest-first = () -> assert-eq (next-id ()) 1\n",
    )
    .unwrap();
    for run_idx in 0..2 {
        let out = kk()
            .args(["test", "--json", "--cache-dir"])
            .arg(&cache_dir)
            .arg(&mut_pkg)
            .output()
            .unwrap();
        assert!(out.status.success(), "run {}: {}", run_idx, combined_output(&out));
        let j = parse_json_stdout(&out);
        assert_eq!(
            find_test_case(&j, "::test-first").get("cached"),
            Some(&Json::Bool(false)),
            "test importing sibling Module-Mut dep must never be cached (run {})",
            run_idx
        );
    }

    // 4. Standalone pure assertion file caches and skips on second run;
    //    standalone effectful assertion file (`println`) never caches.
    let standalone_pure = base.join("standalone-pure.kk");
    fs::write(&standalone_pure, "assert-eq (6 * 7) 42\n").unwrap();
    let sp1 = kk()
        .args(["test", "--json", "--cache-dir"])
        .arg(&cache_dir)
        .arg(&standalone_pure)
        .output()
        .unwrap();
    assert!(sp1.status.success(), "{}", combined_output(&sp1));
    assert_eq!(
        find_test_case(&parse_json_stdout(&sp1), "standalone-pure.kk").get("cached"),
        Some(&Json::Bool(false))
    );
    let sp2 = kk()
        .args(["test", "--json", "--cache-dir"])
        .arg(&cache_dir)
        .arg(&standalone_pure)
        .output()
        .unwrap();
    assert!(sp2.status.success(), "{}", combined_output(&sp2));
    assert_eq!(
        find_test_case(&parse_json_stdout(&sp2), "standalone-pure.kk").get("cached"),
        Some(&Json::Bool(true))
    );

    let standalone_io = base.join("standalone-io.kk");
    fs::write(
        &standalone_io,
        "use std.io.{ println }\nprintln \"hi\"\nassert-eq 1 1\n",
    )
    .unwrap();
    for run_idx in 0..2 {
        let sio = kk()
            .args(["test", "--json", "--cache-dir"])
            .arg(&cache_dir)
            .arg(&standalone_io)
            .output()
            .unwrap();
        assert!(sio.status.success(), "run {}: {}", run_idx, combined_output(&sio));
        assert_eq!(
            find_test_case(&parse_json_stdout(&sio), "standalone-io.kk").get("cached"),
            Some(&Json::Bool(false)),
            "effectful standalone assertion file must never be cached"
        );
    }

    // 5. Test using `Read-Env` without handling fails and is never cached.
    let env_file = base.join("env-test.kk");
    fs::write(
        &env_file,
        "use std.os.{ env }\ntest-env = () -> do\n    _ = env \"PATH\"\n    assert-eq 1 1\nend\n",
    )
    .unwrap();
    for _ in 0..2 {
        let out = kk()
            .args(["test", "--json", "--cache-dir"])
            .arg(&cache_dir)
            .arg(&env_file)
            .output()
            .unwrap();
        assert!(!out.status.success());
        assert_eq!(
            find_test_case(&parse_json_stdout(&out), "::test-env").get("cached"),
            Some(&Json::Bool(false))
        );
    }

    let _ = fs::remove_dir_all(&base);
}
