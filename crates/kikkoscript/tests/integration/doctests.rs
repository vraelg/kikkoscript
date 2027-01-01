//! Executes all live KikkoScript doctests in repository documentation and
//! enforces repository-wide style invariants across docs, `.kk` files, and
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

#[derive(Debug, Clone, PartialEq, Eq)]
enum KkMultilineState {
    /// Multi-quote string (`"""..."""`, `'''...'''`, or arbitrary `N >= 3` quotes).
    MultiQuote { quote: u8, count: usize },
    /// Single- or double-quoted string spanning lines.
    SingleQuote { quote: u8 },
}

/// Scans a KikkoScript (`.kk`) or inert data (`.ii`) source snippet for
/// prohibited single-`;` comments (both line-start `;` and trailing EOL
/// `; comment`), enforcing uniform `;;`/`;;;`/`;;;;` comments while allowing
/// inline `;` statement separators (`x = 1; y = 2`) in `.kk` files.
///
/// Tracks multi-quote strings (`"""..."""`, `'''...'''`, arbitrary `N >= 3`),
/// regular single/double-quoted strings, and Raku `<[...]>` character classes
/// so `;` inside string literals or character classes is never flagged as a
/// false positive.
fn check_kk_uniform_semicolon_comments(
    label: &str,
    src: &str,
    base_line: usize,
    is_ii: bool,
    violations: &mut Vec<String>,
) -> bool {
    let mut state: Option<KkMultilineState> = None;

    for (idx, raw_line) in src.lines().enumerate() {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);

        if state.is_none() {
            let trimmed = line.trim_start_matches([' ', '\t']);
            if trimmed.starts_with(';') && !trimmed.starts_with(";;") {
                violations.push(format!("{}:{}: {}", label, base_line + idx, trimmed));
                continue;
            }
            if trimmed.starts_with(";;") {
                continue;
            }
        }

        let bytes = line.as_bytes();
        let mut i = 0usize;

        while i < bytes.len() {
            match &state {
                Some(KkMultilineState::MultiQuote { quote, count }) => {
                    let (q, needed) = (*quote, *count);
                    if q == b'"' && bytes[i] == b'\\' {
                        i += 1;
                        if i < bytes.len() {
                            i += line[i..].chars().next().map_or(1, char::len_utf8);
                        }
                    } else if bytes[i] == q {
                        let start = i;
                        while i < bytes.len() && bytes[i] == q {
                            i += 1;
                        }
                        if i - start >= needed {
                            state = None;
                        }
                    } else {
                        i += 1;
                    }
                }
                Some(KkMultilineState::SingleQuote { quote }) => {
                    let q = *quote;
                    if bytes[i] == b'\\' {
                        i += 1;
                        if i < bytes.len() {
                            i += line[i..].chars().next().map_or(1, char::len_utf8);
                        }
                    } else if bytes[i] == q {
                        i += 1;
                        state = None;
                    } else {
                        i += 1;
                    }
                }
                None => {
                    let b = bytes[i];
                    if b == b';' {
                        if bytes.get(i + 1) == Some(&b';') {
                            // Uniform `;;` / `;;;` / `;;;;` comment: ignore remainder of line.
                            break;
                        }
                        // Single `;`: strictly forbidden in `.ii`; in `.kk`, allow only
                        // canonical inline statement separators (`stmt1; stmt2`), never
                        // space-preceded trailing `; comment` or trailing EOL `;`.
                        let preceded_by_ws =
                            i == 0 || matches!(bytes[i - 1], b' ' | b'\t');
                        let rest_blank = line[i + 1..].trim().is_empty();
                        if is_ii || preceded_by_ws || rest_blank {
                            violations.push(format!(
                                "{}:{}: {}",
                                label,
                                base_line + idx,
                                line.trim()
                            ));
                            break;
                        }
                        i += 1;
                        continue;
                    }
                    if b == b'\\' {
                        i += 1;
                        if i < bytes.len() {
                            i += line[i..].chars().next().map_or(1, char::len_utf8);
                        }
                        continue;
                    }
                    if !is_ii && b == b'<' {
                        let rest = &line[i..];
                        let cc_prefix = if rest.starts_with("<[") {
                            Some(2)
                        } else if rest.starts_with("<-[") || rest.starts_with("<+[") {
                            Some(3)
                        } else {
                            None
                        };
                        if let Some(skip) = cc_prefix {
                            i += skip;
                            while i < bytes.len() {
                                if bytes[i] == b'\\' {
                                    i += 1;
                                    if i < bytes.len() {
                                        i += line[i..].chars().next().map_or(1, char::len_utf8);
                                    }
                                } else if bytes[i] == b']' {
                                    i += 1;
                                    break;
                                } else {
                                    i += 1;
                                }
                            }
                            continue;
                        }
                    }
                    if b == b'"' || b == b'\'' {
                        let start = i;
                        while i < bytes.len() && bytes[i] == b {
                            i += 1;
                        }
                        let run_len = i - start;
                        if run_len >= 3 {
                            state = Some(KkMultilineState::MultiQuote {
                                quote: b,
                                count: run_len,
                            });
                        } else if run_len == 1 {
                            state = Some(KkMultilineState::SingleQuote { quote: b });
                        }
                        continue;
                    }
                    i += 1;
                }
            }
        }
    }

    state.is_none()
}

fn check_markdown_kk_fences_four_tier(label: &str, text: &str, violations: &mut Vec<String>) {
    enum FenceMode {
        None,
        NonKk {
            fence_char: u8,
            fence_len: usize,
        },
        Code {
            fence_char: u8,
            fence_len: usize,
            block_start_line: usize,
            compile_fail: bool,
            is_ii: bool,
        },
    }

    let mut mode = FenceMode::None;
    let mut block_buf = String::new();

    for (idx, raw_line) in text.lines().enumerate() {
        let line_no = idx + 1;
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        let trimmed = line.trim_start();

        match mode {
            FenceMode::None => {
                if let Some(first) = trimmed.bytes().next() {
                    if first == b'`' || first == b'~' {
                        let count = trimmed.bytes().take_while(|&b| b == first).count();
                        if count >= 3 {
                            let info = trimmed[count..].trim();
                            // CommonMark: backtick fence info strings cannot contain backticks.
                            if first == b'`' && info.contains('`') {
                                continue;
                            }
                            let mut tokens = info
                                .split(|c: char| c == ',' || c.is_ascii_whitespace())
                                .filter(|s| !s.is_empty());
                            let first_tok = tokens.next();
                            let is_kk = matches!(first_tok, Some("kk" | "kikkoscript"));
                            let is_ii = matches!(first_tok, Some("ii"));
                            if is_kk || is_ii {
                                let compile_fail = tokens
                                    .any(|t| matches!(t, "compile_fail" | "compile-fail"));
                                mode = FenceMode::Code {
                                    fence_char: first,
                                    fence_len: count,
                                    block_start_line: line_no + 1,
                                    compile_fail,
                                    is_ii,
                                };
                                block_buf.clear();
                            } else {
                                mode = FenceMode::NonKk {
                                    fence_char: first,
                                    fence_len: count,
                                };
                            }
                        }
                    }
                }
            }
            FenceMode::NonKk {
                fence_char,
                fence_len,
            } => {
                let trimmed_all = line.trim();
                let is_close = !trimmed_all.is_empty()
                    && trimmed_all.bytes().all(|b| b == fence_char)
                    && trimmed_all.len() >= fence_len;
                if is_close {
                    mode = FenceMode::None;
                }
            }
            FenceMode::Code {
                fence_char,
                fence_len,
                block_start_line,
                compile_fail,
                is_ii,
            } => {
                let trimmed_all = line.trim();
                let is_close = !trimmed_all.is_empty()
                    && trimmed_all.bytes().all(|b| b == fence_char)
                    && trimmed_all.len() >= fence_len;
                if is_close {
                    let balanced = check_kk_uniform_semicolon_comments(
                        label,
                        &block_buf,
                        block_start_line,
                        is_ii,
                        violations,
                    );
                    if !compile_fail && !balanced {
                        violations.push(format!(
                            "{}:{}: {} fence ended inside an unclosed string literal",
                            label,
                            block_start_line,
                            if is_ii { "ii" } else { "kk" }
                        ));
                    }
                    mode = FenceMode::None;
                    block_buf.clear();
                } else {
                    block_buf.push_str(line);
                    block_buf.push('\n');
                }
            }
        }
    }

    if let FenceMode::Code {
        block_start_line,
        compile_fail,
        is_ii,
        ..
    } = mode
    {
        let balanced = check_kk_uniform_semicolon_comments(
            label,
            &block_buf,
            block_start_line,
            is_ii,
            violations,
        );
        if !compile_fail && !balanced {
            violations.push(format!(
                "{}:{}: unclosed {} fence ended inside an unclosed string literal",
                label,
                block_start_line,
                if is_ii { "ii" } else { "kk" }
            ));
        }
    }
}

#[test]
fn invariant_clojure_four_tier_semicolon_comments_in_kk_files() {
    // Self-check scanner edge cases: enforces uniform `;;`/`;;;`/`;;;;`
    // comments across `.kk` and `.ii`, bans standalone, indented, and trailing
    // EOL single-`;` comments, permits inline `;` statement separators in `.kk`,
    // and tracks multi-quote strings (N >= 3), nested 3-quote inside 4-quote,
    // and Raku `<[...]>` char classes.
    let mut self_violations = Vec::new();
    let sample_ok = r#";;;; File header
;;; Decl doc
;; Standalone note
x = 1; y = 2 ;; trailing note
tok = /^ <-[;"]>* ';' $/
s3 = """
; inside triple double quotes
"""
s4 = ''''
; inside quad single quotes
'''
; still inside quad single quotes
'''
''''
"#;
    assert!(
        check_kk_uniform_semicolon_comments("<self-ok>", sample_ok, 1, false, &mut self_violations),
        "scanner must finish balanced on valid multi-line literals"
    );
    assert!(
        self_violations.is_empty(),
        "scanner raised false positives: {:?}",
        self_violations
    );

    let sample_bad = "x = 1\n; bad standalone\n    ; bad indented\ny = 2 ; bad trailing\nz = 3;\n";
    let mut bad_hits = Vec::new();
    check_kk_uniform_semicolon_comments("<self-bad>", sample_bad, 1, false, &mut bad_hits);
    assert_eq!(
        bad_hits.len(),
        4,
        "scanner must catch standalone, indented, space-preceded trailing, and EOL single-semicolon lines: {:?}",
        bad_hits
    );

    // Markdown fence self-checks: `.ii` fences must also reject single-`;`
    // comments (both standalone and inline), outer 4-backtick non-kk fences
    // enclosing a 3-backtick kk example must NOT toggle scanning, and an
    // unbalanced string inside a live (non-compile_fail) kk fence MUST fail.
    let mut ii_bad_hits = Vec::new();
    let ii_bad_md = "```ii\n; bad ii comment\n{ :a 1 ; bad inline }\n```\n";
    check_markdown_kk_fences_four_tier("<self-ii-bad>", ii_bad_md, &mut ii_bad_hits);
    assert_eq!(
        ii_bad_hits.len(),
        2,
        "ii fence scanner must reject all single-semicolon comments: {:?}",
        ii_bad_hits
    );

    let mut ii_ok_hits = Vec::new();
    let ii_ok_md = "```ii\n;; valid ii comment\n{ :a \"; ok in string\" } ;; trailing ok\n```\n";
    check_markdown_kk_fences_four_tier("<self-ii-ok>", ii_ok_md, &mut ii_ok_hits);
    assert!(
        ii_ok_hits.is_empty(),
        "valid ii fence with ;; comments raised false positives: {:?}",
        ii_ok_hits
    );

    let mut nested_md_hits = Vec::new();
    let nested_md = "````markdown\n```kk\n; example inside markdown fence\n```\n````\n";
    check_markdown_kk_fences_four_tier("<self-nested-md>", nested_md, &mut nested_md_hits);
    assert!(
        nested_md_hits.is_empty(),
        "nested ```kk inside outer ````markdown fence must not raise violations: {:?}",
        nested_md_hits
    );

    let mut unclosed_live_hits = Vec::new();
    let unclosed_live_md = "```kk\ns = \"\"\"\nunclosed\n```\n";
    check_markdown_kk_fences_four_tier("<self-unclosed-live>", unclosed_live_md, &mut unclosed_live_hits);
    assert_eq!(
        unclosed_live_hits.len(),
        1,
        "non-compile_fail kk fence with unbalanced string must record a violation: {:?}",
        unclosed_live_hits
    );

    let mut unclosed_cf_hits = Vec::new();
    let unclosed_cf_md = "```kk,compile_fail\ns = \"\"\"\nunclosed\n```\n";
    check_markdown_kk_fences_four_tier("<self-unclosed-cf>", unclosed_cf_md, &mut unclosed_cf_hits);
    assert!(
        unclosed_cf_hits.is_empty(),
        "compile_fail kk fence with intentionally unclosed literal must be tolerated: {:?}",
        unclosed_cf_hits
    );

    let workspace_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root");

    let mut violations = Vec::new();
    let mut kk_files = Vec::new();

    for dir_rel in ["crates/kikkoscript/src", "examples"] {
        let dir = workspace_root.join(dir_rel);
        let entries = fs::read_dir(&dir)
            .unwrap_or_else(|e| panic!("failed to read {}: {}", dir.display(), e));
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_file() && path.extension().and_then(|s| s.to_str()) == Some("kk") {
                kk_files.push(path);
            }
        }
    }
    kk_files.sort();
    assert!(
        kk_files.len() >= 20,
        "expected at least 20 .kk files across stdlib and examples, found {}",
        kk_files.len()
    );

    for path in &kk_files {
        let text = fs::read_to_string(path)
            .unwrap_or_else(|e| panic!("failed to read {}: {}", path.display(), e));
        let rel = path
            .strip_prefix(workspace_root)
            .unwrap_or(path)
            .to_string_lossy();
        let balanced = check_kk_uniform_semicolon_comments(&rel, &text, 1, false, &mut violations);
        assert!(
            balanced,
            "uniform semicolon comment scanner ended inside unclosed literal in {}",
            rel
        );
    }

    let mut md_files = vec![
        workspace_root.join("README.md"),
        workspace_root.join("ARCHITECTURE.md"),
    ];
    let docs_dir = workspace_root.join("docs");
    let doc_entries = fs::read_dir(&docs_dir)
        .unwrap_or_else(|e| panic!("failed to read {}: {}", docs_dir.display(), e));
    let mut top_docs: Vec<std::path::PathBuf> = doc_entries
        .flatten()
        .map(|e| e.path())
        .filter(|p| {
            p.is_file()
                && p.extension().and_then(|s| s.to_str()) == Some("md")
                && p.file_name().and_then(|n| n.to_str()) != Some("roadmap-waves.md")
        })
        .collect();
    top_docs.sort();
    md_files.extend(top_docs);

    for path in &md_files {
        if let Ok(text) = fs::read_to_string(path) {
            let rel = path
                .strip_prefix(workspace_root)
                .unwrap_or(path)
                .to_string_lossy();
            check_markdown_kk_fences_four_tier(&rel, &text, &mut violations);
        }
    }

    assert!(
        violations.is_empty(),
        "Uniform `;;`/`;;;`/`;;;;` semicolon comment invariant violated in {} location(s) (single `;` is a statement separator, never a comment):\n{}",
        violations.len(),
        violations.join("\n")
    );
}
