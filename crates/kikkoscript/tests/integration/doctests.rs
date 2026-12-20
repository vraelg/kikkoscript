//! Executes all live KikkoScript doctests in repository documentation and
//! enforces the repository-wide no-exclamation-mark invariant across docs and
//! code comments.

use std::{fs, path::Path};

use kikkoscript::doctest::{run_markdown_doctests, DocTestOutcome};

#[test]
fn learn_kikkoscript_in_y_minutes_doctests_all_pass() {
    let md = include_str!("../../../../docs/learn-kikkoscript-in-y-minutes.md");
    let results = run_markdown_doctests("docs/learn-kikkoscript-in-y-minutes.md", md);
    assert!(
        results.len() >= 18,
        "expected full Learn KikkoScript in Y Minutes tutorial to contain >= 18 doctests, found {}",
        results.len()
    );

    let mut failures = Vec::new();
    for res in &results {
        if let DocTestOutcome::Failed(detail) = &res.outcome {
            failures.push(format!("{}:\n{}", res.name, detail));
        }
    }

    assert!(
        failures.is_empty(),
        "Learn KikkoScript in Y Minutes doctests failed ({}/{}):\n\n{}",
        failures.len(),
        results.len(),
        failures.join("\n\n---\n\n")
    );

    let spec_md = include_str!("../../../../docs/bidirectional-types.md");
    let spec_results = run_markdown_doctests("docs/bidirectional-types.md", spec_md);
    assert!(
        !spec_results.is_empty(),
        "docs/bidirectional-types.md must include at least one live doctest"
    );
    for res in &spec_results {
        assert!(
            res.is_passed(),
            "docs/bidirectional-types.md doctest failed: {:?}",
            res
        );
    }

    let ref_md = include_str!("../../../../docs/reference.md");
    let ref_results = run_markdown_doctests("docs/reference.md", ref_md);
    assert!(
        ref_results.len() >= 8,
        "docs/reference.md must include at least 8 live doctests, found {}",
        ref_results.len()
    );
    for res in &ref_results {
        assert!(
            res.is_passed(),
            "docs/reference.md doctest failed: {:?}",
            res
        );
    }

    let api_md = include_str!("../../../../docs/api.md");
    let api_results = run_markdown_doctests("docs/api.md", api_md);
    assert!(
        api_results.len() >= 8,
        "docs/api.md must include at least 8 live doctests, found {}",
        api_results.len()
    );
    for res in &api_results {
        assert!(
            res.is_passed(),
            "docs/api.md doctest failed: {:?}",
            res
        );
    }

    let ffi_md = include_str!("../../../../docs/learn-kikkoscript-rust-ffi-in-y-minutes.md");
    let ffi_results = run_markdown_doctests("docs/learn-kikkoscript-rust-ffi-in-y-minutes.md", ffi_md);
    assert!(
        !ffi_results.is_empty(),
        "docs/learn-kikkoscript-rust-ffi-in-y-minutes.md must include at least one live doctest"
    );
    for res in &ffi_results {
        assert!(
            res.is_passed(),
            "docs/learn-kikkoscript-rust-ffi-in-y-minutes.md doctest failed: {:?}",
            res
        );
    }
}

/// Returns `true` if `text` contains a natural-language exclamation mark
/// outside inline backtick code spans and code syntax tokens (`!=`, `#![`,
/// Rust macro calls `name!(`, and prefix boolean negation `!ident` / `!(...`).
fn has_prose_exclamation(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut in_backtick = false;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'`' {
            in_backtick = !in_backtick;
            i += 1;
            continue;
        }
        if !in_backtick && b == b'!' {
            let prev = if i > 0 { Some(bytes[i - 1]) } else { None };
            let next = bytes.get(i + 1).copied();
            let is_attr = prev == Some(b'#') && next == Some(b'[');
            let is_ne = next == Some(b'=');
            let is_macro = prev.is_some_and(|c| c.is_ascii_alphanumeric() || c == b'_')
                && matches!(next, Some(b'(' | b'[' | b'{'));
            let is_neg = !prev.is_some_and(|c| {
                c.is_ascii_alphanumeric() || matches!(c, b'_' | b')' | b'"' | b'\'' | b'`')
            }) && next.is_some_and(|c| c.is_ascii_alphabetic() || c == b'_' || c == b'(');
            if !is_attr && !is_ne && !is_macro && !is_neg {
                return true;
            }
        }
        i += 1;
    }
    false
}

fn check_markdown_no_exclamations(label: &str, text: &str, violations: &mut Vec<String>) {
    let mut in_fence = false;
    for (idx, line) in text.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.starts_with("```") || trimmed.starts_with("~~~") {
            in_fence = !in_fence;
            continue;
        }
        let target = if in_fence {
            let ls = line.trim_start();
            if ls.starts_with("; ") || ls.starts_with(";; ") || ls.starts_with("# ") || ls.starts_with("## ") || ls.starts_with("//") {
                Some(ls)
            } else {
                None
            }
        } else {
            Some(line)
        };
        if let Some(prose) = target {
            if has_prose_exclamation(prose) {
                violations.push(format!("{}:{}: {}", label, idx + 1, line.trim()));
            }
        }
    }
}

fn check_source_dir_comments(dir: &Path, violations: &mut Vec<String>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            check_source_dir_comments(&path, violations);
            continue;
        }
        let ext = path.extension().and_then(|e| e.to_str());
        if !matches!(ext, Some("rs" | "kk")) {
            continue;
        }
        let Ok(contents) = fs::read_to_string(&path) else {
            continue;
        };
        for (idx, line) in contents.lines().enumerate() {
            let comment: Option<&str> = if ext == Some("kk") {
                let ls = line.trim_start();
                ls.starts_with(';').then(|| ls.trim_start_matches(';'))
            } else {
                let ls = line.trim_start();
                if ls.starts_with("# ") || ls.starts_with("## ") {
                    Some(ls.trim_start_matches('#'))
                } else {
                    let bytes = line.as_bytes();
                    let mut in_str = false;
                    let mut esc = false;
                    let mut found = None;
                    let mut i = 0;
                    while i + 1 < bytes.len() {
                        let b = bytes[i];
                        if in_str {
                            if esc {
                                esc = false;
                            } else if b == b'\\' {
                                esc = true;
                            } else if b == b'"' {
                                in_str = false;
                            }
                        } else if b == b'"' {
                            in_str = true;
                        } else if b == b'/' && bytes[i + 1] == b'/' {
                            let rest = &line[i..];
                            found = Some(
                                rest.strip_prefix("//!")
                                    .or_else(|| rest.strip_prefix("///"))
                                    .unwrap_or(&rest[2..]),
                            );
                            break;
                        }
                        i += 1;
                    }
                    found
                }
            };
            if let Some(c) = comment {
                if has_prose_exclamation(c) {
                    violations.push(format!("{}:{}: {}", path.display(), idx + 1, line.trim()));
                }
            }
        }
    }
}

#[test]
fn invariant_no_exclamation_marks_in_docs_or_code_comments() {
    let mut violations = Vec::new();

    let tour = include_str!("../../../../docs/learn-kikkoscript-in-y-minutes.md");
    check_markdown_no_exclamations("docs/learn-kikkoscript-in-y-minutes.md", tour, &mut violations);

    let workspace_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root");

    for rel in [
        "ARCHITECTURE.md",
        "README.md",
        "TODO.md",
        "docs/api.md",
        "docs/style-guide.md",
        "docs/bidirectional-types.md",
        "docs/audits/16-round-rockstar-and-friends-audit.md",
        "docs/audits/2026-12-security-audit-tob-percival-tptacek.md",
        "docs/audits/2026-12-v2-1-16-round-sme-panel.md",
        "docs/audits/2026-12-v2-1-security-infra-audit.md",
        "docs/audits/2026-12-v2-2-security-infra-reaudit.md",
        "docs/audits/2026-12-v2-2-rust-critic-review.md",
        "docs/epics/0002-hardening-types-and-structured-concurrency.md",
        "docs/reference.md",
        "docs/embedding-rust.md",
        "docs/learn-kikkoscript-rust-ffi-in-y-minutes.md",
        "docs/benchmarks.md",
        "docs/roadmap-waves.md",
        "docs/stability.md",
        "editors/README.md",
        "fuzz/README.md",
        "SECURITY.md",
    ] {
        if let Ok(text) = fs::read_to_string(workspace_root.join(rel)) {
            check_markdown_no_exclamations(rel, &text, &mut violations);
        }
    }

    // Dynamically scan every Markdown file in `docs/logs/` so new wave logs
    // are always covered automatically.
    let logs_dir = workspace_root.join("docs/logs");
    if let Ok(entries) = fs::read_dir(&logs_dir) {
        let mut log_paths: Vec<std::path::PathBuf> = entries
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("md"))
            .collect();
        log_paths.sort();
        for path in log_paths {
            if let Ok(text) = fs::read_to_string(&path) {
                let rel = path
                    .strip_prefix(workspace_root)
                    .unwrap_or(&path)
                    .to_string_lossy();
                check_markdown_no_exclamations(&rel, &text, &mut violations);
            }
        }
    }

    check_source_dir_comments(&workspace_root.join("crates"), &mut violations);
    check_source_dir_comments(&workspace_root.join("examples"), &mut violations);

    assert!(
        violations.is_empty(),
        "No-exclamation-mark invariant violated in {} location(s):\n{}",
        violations.len(),
        violations.join("\n")
    );
}
