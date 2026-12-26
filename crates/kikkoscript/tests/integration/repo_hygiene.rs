//! Repository-wide filename and directory-name hygiene invariants.
//!
//! Enforces:
//! - strict lowercase ASCII `kebab-case` basenames for all `*.kk` files;
//! - zero-underscore basenames for all non-Rust repository files (excluding
//!   language/tooling exceptions `*.rs`, `*.clj`, and `*.java`);
//! - strict lowercase ASCII `kebab-case` names for every workspace directory
//!   (excluding skipped build/VCS directories, hidden dot-directories such as
//!   `.github`, and the single documented `cargo-fuzz`-hardcoded directory
//!   `fuzz/fuzz_targets`).

use std::{
    fs,
    path::{Path, PathBuf},
};

fn is_strict_kebab_segment(segment: &str) -> bool {
    if segment.is_empty()
        || segment.starts_with('-')
        || segment.ends_with('-')
        || segment.contains("--")
    {
        return false;
    }
    segment
        .bytes()
        .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
}

fn is_strict_kebab_kk_basename(name: &str) -> bool {
    name.strip_suffix(".kk").is_some_and(is_strict_kebab_segment)
}

fn is_strict_kebab_dir_name(name: &str) -> bool {
    is_strict_kebab_segment(name)
}

fn is_underscore_exempt_file(path: &Path) -> bool {
    matches!(
        path.extension().and_then(|ext| ext.to_str()),
        Some("rs" | "clj" | "java")
    )
}

fn should_skip_dir(rel: &Path, name: &str, fuzz_artifacts_rel: &Path) -> bool {
    matches!(name, ".git" | ".cargo" | "target" | "node_modules" | "dist")
        || (rel.parent() == Some(Path::new("")) && name.starts_with("result"))
        || rel == fuzz_artifacts_rel
}

fn is_exempt_dir_name(rel: &Path, name: &str, fuzz_targets_rel: &Path) -> bool {
    name.starts_with('.') || rel == fuzz_targets_rel
}

#[test]
fn repo_kebab_case_filename_invariant() {
    let fuzz_targets_rel = Path::new("fuzz").join("fuzz_targets");

    // Self-check `.kk` filename helper edge cases before walking the workspace.
    for valid in ["prelude.kk", "std-cli.kk", "kk-highlight.kk", "01-wave1-bools.kk", "a.kk"] {
        assert!(
            is_strict_kebab_kk_basename(valid),
            "expected `{}` to satisfy strict kebab-case .kk rule",
            valid
        );
    }
    for invalid in [
        ".kk",
        "std_cli.kk",
        "Std-Cli.kk",
        "foo.KK",
        "-leading.kk",
        "trailing-.kk",
        "double--hyphen.kk",
        "space name.kk",
    ] {
        assert!(
            !is_strict_kebab_kk_basename(invalid),
            "expected `{}` to be rejected by strict kebab-case .kk rule",
            invalid
        );
    }

    // Self-check directory-name helper edge cases and exemptions.
    for valid_dir in [
        "crates",
        "kikkoscript-cli",
        "fuzz-lex-read",
        "tree-sitter-kikkoscript",
        "v2",
        "a",
    ] {
        assert!(
            is_strict_kebab_dir_name(valid_dir),
            "expected directory `{}` to satisfy strict kebab-case rule",
            valid_dir
        );
    }
    for invalid_dir in [
        "",
        "fuzz_lex_read",
        "Fuzz-Lex",
        "CamelCase",
        "-leading",
        "trailing-",
        "double--hyphen",
        "space dir",
        "dir.name",
    ] {
        assert!(
            !is_strict_kebab_dir_name(invalid_dir),
            "expected directory `{}` to be rejected by strict kebab-case rule",
            invalid_dir
        );
    }
    assert!(is_exempt_dir_name(
        Path::new(".github"),
        ".github",
        &fuzz_targets_rel
    ));
    assert!(is_exempt_dir_name(
        &fuzz_targets_rel,
        "fuzz_targets",
        &fuzz_targets_rel
    ));
    assert!(!is_exempt_dir_name(
        Path::new("crates/fuzz_targets"),
        "fuzz_targets",
        &fuzz_targets_rel
    ));
    assert!(!is_exempt_dir_name(
        Path::new("fuzz/corpus/fuzz_lex_read"),
        "fuzz_lex_read",
        &fuzz_targets_rel
    ));

    let workspace_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root via CARGO_MANIFEST_DIR/../..");

    assert!(
        workspace_root.join("Cargo.toml").is_file() && workspace_root.join("crates").is_dir(),
        "expected workspace root `{}` to contain Cargo.toml and crates/",
        workspace_root.display()
    );

    let fuzz_artifacts_rel = Path::new("fuzz").join("artifacts");
    let mut stack: Vec<PathBuf> = vec![workspace_root.to_path_buf()];
    let mut violations: Vec<String> = Vec::new();
    let mut checked_dirs = 0usize;
    let mut checked_kk_files = 0usize;
    let mut checked_total_files = 0usize;

    while let Some(dir) = stack.pop() {
        let entries = fs::read_dir(&dir)
            .unwrap_or_else(|e| panic!("failed to read directory `{}`: {}", dir.display(), e));

        for entry_res in entries {
            let entry = entry_res
                .unwrap_or_else(|e| panic!("failed to read entry in `{}`: {}", dir.display(), e));
            let path = entry.path();
            let rel = path.strip_prefix(workspace_root).unwrap_or(&path);
            let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
                violations.push(format!("{}: non-UTF-8 path segment", rel.display()));
                continue;
            };

            let file_type = entry.file_type().unwrap_or_else(|e| {
                panic!("failed to inspect file type for `{}`: {}", path.display(), e)
            });

            if file_type.is_dir() {
                if !should_skip_dir(rel, name, &fuzz_artifacts_rel) {
                    if !is_exempt_dir_name(rel, name, &fuzz_targets_rel) {
                        checked_dirs += 1;
                        if !is_strict_kebab_dir_name(name) {
                            violations.push(format!(
                                "{}/: directory name must be strict lowercase ASCII kebab-case ([a-z0-9-]+, zero underscores, zero uppercase, no leading/trailing/double hyphens)",
                                rel.display()
                            ));
                        }
                    }
                    stack.push(path);
                }
                continue;
            }

            // Skip symlinks (e.g. Nix `result*` store links) and macOS Finder metadata.
            if file_type.is_symlink() || name == ".DS_Store" {
                continue;
            }

            if !file_type.is_file() {
                continue;
            }

            checked_total_files += 1;

            if name.to_ascii_lowercase().ends_with(".kk") {
                checked_kk_files += 1;
                if !is_strict_kebab_kk_basename(name) {
                    violations.push(format!(
                        "{}: .kk basename must be strict lowercase kebab-case ([a-z0-9-]+.kk, no leading/trailing/double hyphens)",
                        rel.display()
                    ));
                }
                continue;
            }

            if !is_underscore_exempt_file(&path) && name.contains('_') {
                violations.push(format!(
                    "{}: non-Rust file basename must use kebab-case with zero underscores",
                    rel.display()
                ));
            }
        }
    }

    assert!(
        checked_dirs >= 25,
        "expected at least 25 checked directories across the workspace, found {}",
        checked_dirs
    );
    assert!(
        checked_kk_files >= 25,
        "expected at least 25 .kk files across the workspace, found {}",
        checked_kk_files
    );
    assert!(
        checked_total_files >= 100,
        "expected at least 100 files across the workspace, found {}",
        checked_total_files
    );

    violations.sort();
    assert!(
        violations.is_empty(),
        "Repository kebab-case filename/directory invariant violated in {} path(s):\n{}",
        violations.len(),
        violations.join("\n")
    );
}
