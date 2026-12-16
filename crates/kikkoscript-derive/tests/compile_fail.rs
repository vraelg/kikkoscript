#![forbid(unsafe_code)]

use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

fn find_artifact(deps_dir: &Path, prefixes: &[&str], exts: &[&str]) -> PathBuf {
    let mut matches: Vec<(std::time::SystemTime, PathBuf)> = Vec::new();
    for entry in fs::read_dir(deps_dir).expect("read target deps dir") {
        let entry = entry.expect("dir entry");
        let path = entry.path();
        let Some(name) = path.file_name().and_then(|s| s.to_str()) else {
            continue;
        };
        if !prefixes.iter().any(|prefix| name.starts_with(prefix)) {
            continue;
        }
        if exts.iter().any(|ext| name.ends_with(ext)) {
            let mtime = entry
                .metadata()
                .and_then(|m| m.modified())
                .unwrap_or(std::time::SystemTime::UNIX_EPOCH);
            matches.push((mtime, path));
        }
    }
    matches.sort_by_key(|(t, _)| *t);
    matches
        .pop()
        .map(|(_, p)| p)
        .unwrap_or_else(|| panic!("could not locate {:?}* in {}", prefixes, deps_dir.display()))
}

fn run_compile_fail(fixture_name: &str, expected_stderr: &str) {
    // Ensure dev-dependency crates are linked into the test binary so their
    // artifacts exist in `target/.../deps`.
    let _ = core::any::type_name::<kikkoscript_common::Data>();

    let exe = env::current_exe().expect("current_exe");
    let deps_dir = exe.parent().expect("deps dir");
    let derive_prefix = format!("{}kikkoscript_derive", env::consts::DLL_PREFIX);
    let derive_dylib = find_artifact(
        deps_dir,
        &[
            derive_prefix.as_str(),
            "libkikkoscript_derive-",
            "kikkoscript_derive-",
        ],
        &[env::consts::DLL_SUFFIX, ".so", ".dylib", ".dll"],
    );
    let common_rlib = find_artifact(
        deps_dir,
        &["libkikkoscript_common-", "kikkoscript_common-"],
        &[".rlib"],
    );

    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("ui")
        .join(fixture_name);
    let out_dir = env::temp_dir().join(format!(
        "kk_derive_ui_{}_{}",
        fixture_name.trim_end_matches(".rs"),
        std::process::id()
    ));
    let _ = fs::create_dir_all(&out_dir);

    let rustc = env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let output = Command::new(rustc)
        .arg("--crate-type=lib")
        .arg("--edition=2021")
        .arg("--out-dir")
        .arg(&out_dir)
        .arg("-L")
        .arg(format!("dependency={}", deps_dir.display()))
        .arg("--extern")
        .arg(format!("kikkoscript_derive={}", derive_dylib.display()))
        .arg("--extern")
        .arg(format!("kikkoscript_common={}", common_rlib.display()))
        .arg(&fixture)
        .output()
        .expect("spawn rustc for compile-fail test");

    let _ = fs::remove_dir_all(&out_dir);

    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success(),
        "expected compile-fail for {}, but rustc succeeded",
        fixture_name
    );
    assert!(
        stderr.contains(expected_stderr),
        "compile-fail {} stderr did not contain {:?}.\nActual stderr:\n{}",
        fixture_name,
        expected_stderr,
        stderr
    );
}

#[test]
fn ui_compile_fail_diagnostics() {
    run_compile_fail("union_rejected.rs", "do not support Rust `union` types");
    run_compile_fail(
        "unknown_container_attr.rs",
        "Unknown `#[inject(...)]` option `crtae`",
    );
    run_compile_fail(
        "malformed_attr_eq.rs",
        "Expected `#[inject(key = value)]`",
    );
    run_compile_fail(
        "unknown_field_attr.rs",
        "Unknown `#[inject(...)]` option `bogus`",
    );
    run_compile_fail(
        "tuple_field_attr.rs",
        "not supported on positional tuple fields",
    );
    run_compile_fail(
        "bad_effect_attr.rs",
        "Unknown `#[effect(...)]` option `foo`",
    );
    run_compile_fail(
        "duplicate_crate_attr.rs",
        "Duplicate `crate` option",
    );
    run_compile_fail(
        "invalid_crate_path.rs",
        "Invalid Rust path in `#[inject(crate = ...)]`",
    );
}
