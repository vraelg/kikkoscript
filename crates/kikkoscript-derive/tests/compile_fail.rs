#![forbid(unsafe_code)]

use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

fn find_artifact(search_dirs: &[PathBuf], prefixes: &[&str], exts: &[&str]) -> PathBuf {
    let mut matches: Vec<(std::time::SystemTime, PathBuf)> = Vec::new();
    for dir in search_dirs {
        let Ok(read_dir) = fs::read_dir(dir) else {
            continue;
        };
        for entry in read_dir {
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
    }
    matches.sort_by_key(|(t, _)| *t);
    matches
        .pop()
        .map(|(_, p)| p)
        .unwrap_or_else(|| panic!("could not locate {:?}* in {:?}", prefixes, search_dirs))
}

fn candidate_deps_dirs(deps_dir: &Path) -> Vec<PathBuf> {
    let mut dirs = vec![deps_dir.to_path_buf()];
    // When built with `--target <triple>` (e.g. Nix `buildRustPackage`), test
    // binaries live under `target/<triple>/<profile>/deps`, whereas proc-macro
    // dynamic libraries are built for the host in `target/<profile>/deps`.
    if let Some(profile_dir) = deps_dir.parent() {
        if let Some(profile_name) = profile_dir.file_name() {
            if let Some(target_root) = profile_dir.parent().and_then(Path::parent) {
                let host_deps = target_root.join(profile_name).join("deps");
                if host_deps != deps_dir && host_deps.is_dir() {
                    dirs.push(host_deps);
                }
            }
        }
    }
    dirs
}

fn run_compile_fail(fixture_name: &str, expected_stderr: &str) {
    // Ensure dev-dependency crates are linked into the test binary so their
    // artifacts exist in `target/.../deps`.
    let _ = core::any::type_name::<kikkoscript_common::Data>();

    let exe = env::current_exe().expect("current_exe");
    let deps_dir = exe.parent().expect("deps dir");
    let search_dirs = candidate_deps_dirs(deps_dir);
    let derive_prefix = format!("{}kikkoscript_derive", env::consts::DLL_PREFIX);
    let derive_dylib = find_artifact(
        &search_dirs,
        &[
            derive_prefix.as_str(),
            "libkikkoscript_derive-",
            "kikkoscript_derive-",
        ],
        &[env::consts::DLL_SUFFIX, ".so", ".dylib", ".dll"],
    );
    let common_rlib = find_artifact(
        &search_dirs,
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
    let mut cmd = Command::new(rustc);
    cmd.arg("--crate-type=lib")
        .arg("--edition=2021")
        .arg("--out-dir")
        .arg(&out_dir);
    for dir in &search_dirs {
        cmd.arg("-L").arg(format!("dependency={}", dir.display()));
    }
    let output = cmd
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
    run_compile_fail(
        "invalid_nominal_attr.rs",
        "Invalid KikkoScript nominal type name `not-title-case`",
    );
}
