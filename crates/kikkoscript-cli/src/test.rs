use std::{
    collections::BTreeMap,
    fs,
    io::Write,
    path::{Path, PathBuf},
    sync::Arc,
};

use kikkoscript::{
    compile_module_with_prelude,
    compiler::{Lexer, Reader},
    construct::token::TokenTree,
    doctest::{
        format_condition_failure, run_kk_doctests, run_markdown_doctests, DocTestOutcome,
        DocTestResult,
    },
    kernel, typecheck_module_with_prelude, typecheck_with_prelude, Closure, Data, Fiber, Module,
    ResumeSignal, Session, Source, Step,
};

use crate::{
    doc::{load_candidate_sibling_modules, select_referenced_siblings},
    manifest::Manifest,
    SOURCE,
};

/// Outcome of a single discovered test or doctest case.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TestCaseResult {
    pub name: String,
    pub passed: bool,
    pub ignored: bool,
    pub detail: Option<String>,
}

/// Summary produced by running one or more KikkoScript test / doctest files.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TestRunSummary {
    pub cases: Vec<TestCaseResult>,
}

impl TestRunSummary {
    pub fn passed(&self) -> usize {
        self.cases.iter().filter(|c| c.passed && !c.ignored).count()
    }

    pub fn failed(&self) -> usize {
        self.cases
            .iter()
            .filter(|c| !c.passed && !c.ignored)
            .count()
    }

    pub fn ignored(&self) -> usize {
        self.cases.iter().filter(|c| c.ignored).count()
    }
}

fn doctest_to_case(dt: DocTestResult) -> TestCaseResult {
    match dt.outcome {
        DocTestOutcome::Passed => TestCaseResult {
            name: dt.name,
            passed: true,
            ignored: false,
            detail: None,
        },
        DocTestOutcome::Ignored => TestCaseResult {
            name: dt.name,
            passed: true,
            ignored: true,
            detail: None,
        },
        DocTestOutcome::Failed(detail) => TestCaseResult {
            name: dt.name,
            passed: false,
            ignored: false,
            detail: Some(detail),
        },
    }
}

/// Runs all fenced ```` ```kk ```` / ```` ```kikkoscript ```` doctests in a
/// Markdown document.
pub fn run_markdown_file(label: &str, markdown: &str) -> Vec<TestCaseResult> {
    run_markdown_doctests(label, markdown)
        .into_iter()
        .map(doctest_to_case)
        .collect()
}

/// Runs a single KikkoScript test [`Source`]:
/// 1. Statically type-checks the file with the standard prelude.
/// 2. Evaluates top-level definitions into a fresh prelude [`Session`].
/// 3. If top-level `test-*` / `test_*` functions were defined, executes each
///    test function independently; otherwise treats the file itself as a single
///    test case.
/// 4. Also executes any `;;;` / `;;;;` doc-comment ```` ```kk ```` doctests in the file.
pub fn run_test_source(label: &str, source: Arc<Source>) -> Vec<TestCaseResult> {
    if let Err(syntax) = typecheck_with_prelude(Arc::clone(&source)) {
        return vec![TestCaseResult {
            name: label.to_string(),
            passed: false,
            ignored: false,
            detail: Some(syntax.to_string()),
        }];
    }

    let mut session = match Session::with_prelude() {
        Ok(s) => s,
        Err(err) => {
            return vec![TestCaseResult {
                name: label.to_string(),
                passed: false,
                ignored: false,
                detail: Some(err.to_string()),
            }]
        }
    };

    let prelude_keys: Vec<String> = session.values().keys().cloned().collect();
    let mut captured_out = Vec::new();
    let eval_res = session.eval_source(Arc::clone(&source), |mut eff, _| {
        if let Some(res) = kernel::handle_io(&mut eff, &mut captured_out) {
            return res.map(ResumeSignal::Value).map_err(|e| e.to_string());
        }
        Err(format_condition_failure(&eff))
    });

    if let Err(err) = eval_res {
        return vec![TestCaseResult {
            name: label.to_string(),
            passed: false,
            ignored: false,
            detail: Some(err.to_string()),
        }];
    }

    // Collect newly defined top-level `test-*` / `test_*` closures.
    let mut test_fns = Vec::new();
    for (name, val) in session.values() {
        if prelude_keys.iter().any(|k| k == name) {
            continue;
        }
        if name.starts_with("test-") || name.starts_with("test_") {
            match val {
                Data::Closure(closure) => {
                    test_fns.push((name.clone(), (**closure).clone()));
                }
                Data::Lambda(lambda) if lambda.captures.is_empty() => {
                    test_fns.push((
                        name.clone(),
                        kikkoscript::common::closure::Closure::wrap(std::sync::Arc::clone(lambda)),
                    ));
                }
                _ => {}
            }
        }
    }

    test_fns.sort_by(|a, b| a.0.cmp(&b.0));

    let mut results = Vec::new();
    if test_fns.is_empty() {
        results.push(TestCaseResult {
            name: label.to_string(),
            passed: true,
            ignored: false,
            detail: None,
        });
    } else {
        let span = kikkoscript::common::Span::point(&source, 0);

        for (fn_name, closure) in test_fns {
            let case_name = format!("{}::{}", label, fn_name);
            let mut fiber = Fiber::init_call(closure, Data::Unit, span.clone())
                .with_step_budget(2_000_000)
                .with_max_frames(256);
            let mut out = Vec::new();
            let mut input: Option<ResumeSignal> = None;

            let outcome = loop {
                match fiber.resume_signal(input) {
                    Ok(Step::Done(_)) => break Ok(()),
                    Ok(Step::Effect(mut eff)) => {
                        if let Some(res) = kernel::handle_io(&mut eff, &mut out) {
                            match res {
                                Ok(val) => {
                                    input = Some(ResumeSignal::Value(val));
                                    continue;
                                }
                                Err(msg) => break Err(msg.to_string()),
                            }
                        }
                        break Err(format_condition_failure(&eff));
                    }
                    Err(trace) => break Err(trace.to_string()),
                    Ok(_) => break Err("unexpected VM fiber step".to_string()),
                }
            };

            match outcome {
                Ok(()) => results.push(TestCaseResult {
                    name: case_name,
                    passed: true,
                    ignored: false,
                    detail: None,
                }),
                Err(detail) => results.push(TestCaseResult {
                    name: case_name,
                    passed: false,
                    ignored: false,
                    detail: Some(detail),
                }),
            }
        }
    }

    // Also run any `;;;` / `;;;;` doc-comment doctests declared in this `.kk` file.
    for dt in run_kk_doctests(label, &source.contents) {
        results.push(doctest_to_case(dt));
    }

    results
}

/// Discovers top-level `test-*` / `test_*` binding names declared in `source`.
fn discover_top_level_test_names(source: &Arc<Source>) -> Vec<String> {
    let Ok(tokens) = Lexer::lex(Arc::clone(source)) else {
        return Vec::new();
    };
    let Ok(tree) = Reader::read(tokens) else {
        return Vec::new();
    };
    let mut names = Vec::new();
    if let TokenTree::Block(lines) = &tree.item {
        for line in lines {
            if line.item.len() >= 2 {
                if let TokenTree::Iden(name) = &line.item[0].item {
                    let is_test = name.starts_with("test-") || name.starts_with("test_");
                    let is_def = line.item[1..].iter().any(|t| {
                        matches!(&t.item, TokenTree::Op(op) if op == "=")
                    });
                    if is_test && is_def && !names.contains(name) {
                        names.push(name.clone());
                    }
                }
            }
        }
    }
    names.sort();
    names
}

fn run_test_closure(
    case_name: String,
    closure: Closure,
    span: kikkoscript::Span,
) -> TestCaseResult {
    let mut fiber = Fiber::init_call(closure, Data::Unit, span)
        .with_step_budget(2_000_000)
        .with_max_frames(256);
    let mut out = Vec::new();
    let mut input: Option<ResumeSignal> = None;

    let outcome = loop {
        match fiber.resume_signal(input) {
            Ok(Step::Done(_)) => break Ok(()),
            Ok(Step::Effect(mut eff)) => {
                if let Some(res) = kernel::handle_io(&mut eff, &mut out) {
                    match res {
                        Ok(val) => {
                            input = Some(ResumeSignal::Value(val));
                            continue;
                        }
                        Err(msg) => break Err(msg.to_string()),
                    }
                }
                break Err(format_condition_failure(&eff));
            }
            Err(trace) => break Err(trace.to_string()),
            Ok(_) => break Err("unexpected VM fiber step".to_string()),
        }
    };

    match outcome {
        Ok(()) => TestCaseResult {
            name: case_name,
            passed: true,
            ignored: false,
            detail: None,
        },
        Err(detail) => TestCaseResult {
            name: case_name,
            passed: false,
            ignored: false,
            detail: Some(detail),
        },
    }
}

fn run_test_source_with_siblings(
    label: &str,
    source: Arc<Source>,
    siblings: Vec<Module>,
) -> Vec<TestCaseResult> {
    if siblings.is_empty() {
        return run_test_source(label, source);
    }

    let test_mod = Module::from_parts(Arc::clone(&source), siblings.clone());
    if let Err(syntax) = typecheck_module_with_prelude(&test_mod) {
        return vec![TestCaseResult {
            name: label.to_string(),
            passed: false,
            ignored: false,
            detail: Some(syntax.to_string()),
        }];
    }

    let test_names = discover_top_level_test_names(&source);
    let mut results = Vec::new();
    let span = kikkoscript::Span::point(&source, 0);

    if test_names.is_empty() {
        let closure = match compile_module_with_prelude(&test_mod) {
            Ok(c) => c,
            Err(syntax) => {
                return vec![TestCaseResult {
                    name: label.to_string(),
                    passed: false,
                    ignored: false,
                    detail: Some(syntax.to_string()),
                }]
            }
        };
        let mut fiber = Fiber::init(closure)
            .with_step_budget(2_000_000)
            .with_max_frames(256);
        let mut out = Vec::new();
        let mut input: Option<ResumeSignal> = None;
        let outcome = loop {
            match fiber.resume_signal(input) {
                Ok(Step::Done(_)) => break Ok(()),
                Ok(Step::Effect(mut eff)) => {
                    if let Some(res) = kernel::handle_io(&mut eff, &mut out) {
                        match res {
                            Ok(val) => {
                                input = Some(ResumeSignal::Value(val));
                                continue;
                            }
                            Err(msg) => break Err(msg.to_string()),
                        }
                    }
                    break Err(format_condition_failure(&eff));
                }
                Err(trace) => break Err(trace.to_string()),
                Ok(_) => break Err("unexpected VM fiber step".to_string()),
            }
        };
        results.push(match outcome {
            Ok(()) => TestCaseResult {
                name: label.to_string(),
                passed: true,
                ignored: false,
                detail: None,
            },
            Err(detail) => TestCaseResult {
                name: label.to_string(),
                passed: false,
                ignored: false,
                detail: Some(detail),
            },
        });
    } else {
        let tail = if test_names.len() == 1 {
            test_names[0].clone()
        } else {
            format!("({})", test_names.join(", "))
        };
        let wrapped_contents = format!("{}\n{}\n", source.contents, tail);
        let wrapped_src = Source::named(&wrapped_contents, &source.path_display());
        let wrapped_mod = Module::from_parts(wrapped_src, siblings);
        let init_closure = match compile_module_with_prelude(&wrapped_mod) {
            Ok(c) => c,
            Err(syntax) => {
                return vec![TestCaseResult {
                    name: label.to_string(),
                    passed: false,
                    ignored: false,
                    detail: Some(syntax.to_string()),
                }]
            }
        };
        let mut fiber = Fiber::init(init_closure)
            .with_step_budget(2_000_000)
            .with_max_frames(256);
        let mut out = Vec::new();
        let mut input: Option<ResumeSignal> = None;
        let eval_res = loop {
            match fiber.resume_signal(input) {
                Ok(Step::Done(val)) => break Ok(val),
                Ok(Step::Effect(mut eff)) => {
                    if let Some(res) = kernel::handle_io(&mut eff, &mut out) {
                        match res {
                            Ok(val) => {
                                input = Some(ResumeSignal::Value(val));
                                continue;
                            }
                            Err(msg) => break Err(msg.to_string()),
                        }
                    }
                    break Err(format_condition_failure(&eff));
                }
                Err(trace) => break Err(trace.to_string()),
                Ok(_) => break Err("unexpected VM fiber step".to_string()),
            }
        };
        let collected = match eval_res {
            Ok(val) => {
                if test_names.len() == 1 {
                    vec![val]
                } else if let Data::Tuple(elems) = val {
                    elems.into_vec()
                } else {
                    vec![]
                }
            }
            Err(detail) => {
                return vec![TestCaseResult {
                    name: label.to_string(),
                    passed: false,
                    ignored: false,
                    detail: Some(detail),
                }]
            }
        };
        let mut ran_any = false;
        for (fn_name, val) in test_names.into_iter().zip(collected.into_iter()) {
            let closure = match val {
                Data::Closure(c) => Some((*c).clone()),
                Data::Lambda(l) if l.captures.is_empty() => Some(Closure::wrap(l)),
                _ => None,
            };
            if let Some(c) = closure {
                ran_any = true;
                results.push(run_test_closure(
                    format!("{}::{}", label, fn_name),
                    c,
                    span.clone(),
                ));
            }
        }
        if !ran_any {
            results.push(TestCaseResult {
                name: label.to_string(),
                passed: true,
                ignored: false,
                detail: None,
            });
        }
    }

    for dt in run_kk_doctests(label, &source.contents) {
        results.push(doctest_to_case(dt));
    }
    results
}

fn collect_files_with_ext(
    dir: &Path,
    ext: &str,
    suffix_filter: Option<&[&str]>,
    out: &mut Vec<PathBuf>,
) {
    collect_files_with_ext_depth(dir, ext, suffix_filter, out, 0);
}

fn collect_files_with_ext_depth(
    dir: &Path,
    ext: &str,
    suffix_filter: Option<&[&str]>,
    out: &mut Vec<PathBuf>,
    depth: usize,
) {
    const MAX_TEST_DIR_DEPTH: usize = 64;
    if depth > MAX_TEST_DIR_DEPTH {
        return;
    }
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();

    for path in paths {
        let Ok(meta) = fs::symlink_metadata(&path) else {
            continue;
        };
        if meta.file_type().is_symlink() {
            continue;
        }
        if meta.is_dir() {
            if let Some(name) = path.file_name().and_then(|n| n.to_str()) {
                if matches!(name, ".git" | ".umibudo" | "target" | "result" | "node_modules") {
                    continue;
                }
            }
            collect_files_with_ext_depth(&path, ext, suffix_filter, out, depth + 1);
        } else if meta.is_file() && path.extension().and_then(|e| e.to_str()) == Some(ext) {
            let matches_filter = match suffix_filter {
                None => true,
                Some(suffixes) => path
                    .file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|name| suffixes.iter().any(|suf| name.ends_with(suf))),
            };
            if matches_filter {
                out.push(path);
            }
        }
    }
}

fn is_markdown_path(path: &Path) -> bool {
    matches!(
        path.extension().and_then(|e| e.to_str()),
        Some("md" | "markdown")
    )
}

/// Discovers and runs KikkoScript tests & doctests for `path`:
/// - A single `.md` / `.markdown` file -> runs all fenced ```` ```kk ```` doctests.
/// - A single `.kk` file -> runs `test-*` functions / file assertions + `;;` doctests.
/// - A package directory -> runs `tests/**/*.kk`, `src/**/*-test.kk`, and `;;`
///   doctests across all `src/**/*.kk` modules.
/// - A documentation directory (no `Umibudo.toml` / `.kk` tests) -> runs `.md` doctests.
pub fn run_tests(path: &Path, out: &mut dyn Write) -> Result<TestRunSummary, String> {
    if !path.exists() {
        return Err(format!("Path '{}' does not exist", path.display()));
    }

    let mut test_kk_files = Vec::new();
    let mut doc_kk_files = Vec::new();
    let mut md_files = Vec::new();
    let display_base: PathBuf;
    let pkg_ctx: Option<(Manifest, PathBuf)>;

    if path.is_file() {
        display_base = path.parent().unwrap_or(Path::new("")).to_path_buf();
        pkg_ctx = path
            .parent()
            .and_then(|p| Manifest::package(p).ok())
            .map(|(m, r)| (m, r.to_path_buf()));
        if is_markdown_path(path) {
            md_files.push(path.to_path_buf());
        } else {
            test_kk_files.push(path.to_path_buf());
        }
    } else {
        pkg_ctx = Manifest::package(path)
            .ok()
            .map(|(m, r)| (m, r.to_path_buf()));
        let is_pkg = pkg_ctx.is_some();
        let root = match &pkg_ctx {
            Some((_, r)) => r.clone(),
            None => path.to_path_buf(),
        };
        display_base = root.clone();
        collect_files_with_ext(&root.join("tests"), "kk", None, &mut test_kk_files);
        collect_files_with_ext(
            &root.join(SOURCE),
            "kk",
            Some(&["-test.kk", "_test.kk"]),
            &mut test_kk_files,
        );

        // Collect `;;` doc-tests from all non-test `src/**/*.kk` source files.
        let mut all_src_kk = Vec::new();
        collect_files_with_ext(&root.join(SOURCE), "kk", None, &mut all_src_kk);
        for src_file in all_src_kk {
            if !test_kk_files.contains(&src_file) {
                doc_kk_files.push(src_file);
            }
        }

        // If invoked on a standalone directory (not a package with `tests/` or `src/`),
        // discover standalone `.kk` files as well as Markdown doctests.
        if !is_pkg && test_kk_files.is_empty() && doc_kk_files.is_empty() {
            collect_files_with_ext(&root, "kk", None, &mut test_kk_files);
            collect_files_with_ext(&root, "md", None, &mut md_files);
            collect_files_with_ext(&root, "markdown", None, &mut md_files);
        }
    }

    if test_kk_files.is_empty() && doc_kk_files.is_empty() && md_files.is_empty() {
        let _ = writeln!(out, "No KikkoScript test files found in '{}'", path.display());
        return Ok(TestRunSummary { cases: Vec::new() });
    }

    let empty_overrides = BTreeMap::new();
    let pkg_candidates = pkg_ctx.as_ref().map(|(manifest, root)| {
        load_candidate_sibling_modules(&root.join(SOURCE), Some((root, manifest)), &empty_overrides)
    });

    let mut all_cases = Vec::new();

    for file in test_kk_files {
        let source = Source::path(&file)
            .map_err(|_| format!("Could not read test file '{}'", file.display()))?;
        let label = file
            .strip_prefix(&display_base)
            .unwrap_or(&file)
            .display()
            .to_string();
        let siblings = if let Some(ref cands) = pkg_candidates {
            let self_stem = file.file_stem().and_then(|s| s.to_str());
            select_referenced_siblings(&source, self_stem, cands)
        } else {
            Vec::new()
        };
        all_cases.extend(run_test_source_with_siblings(&label, source, siblings));
    }

    for file in doc_kk_files {
        let contents = fs::read_to_string(&file)
            .map_err(|_| format!("Could not read source file '{}'", file.display()))?;
        let label = file
            .strip_prefix(&display_base)
            .unwrap_or(&file)
            .display()
            .to_string();
        for dt in run_kk_doctests(&label, &contents) {
            all_cases.push(doctest_to_case(dt));
        }
    }

    for file in md_files {
        let markdown = fs::read_to_string(&file)
            .map_err(|_| format!("Could not read Markdown file '{}'", file.display()))?;
        let label = file
            .strip_prefix(&display_base)
            .unwrap_or(&file)
            .display()
            .to_string();
        all_cases.extend(run_markdown_file(&label, &markdown));
    }

    if all_cases.is_empty() {
        let _ = writeln!(out, "No KikkoScript tests or doctests found in '{}'", path.display());
        return Ok(TestRunSummary { cases: Vec::new() });
    }

    let _ = writeln!(
        out,
        "running {} test{}",
        all_cases.len(),
        if all_cases.len() == 1 { "" } else { "s" }
    );
    for case in &all_cases {
        if case.ignored {
            let _ = writeln!(out, "test {} ... ignored", case.name);
        } else if case.passed {
            let _ = writeln!(out, "test {} ... ok", case.name);
        } else {
            let _ = writeln!(out, "test {} ... FAILED", case.name);
            if let Some(detail) = &case.detail {
                for line in detail.lines() {
                    let _ = writeln!(out, "  {}", line);
                }
            }
        }
    }

    let summary = TestRunSummary { cases: all_cases };
    let status = if summary.failed() == 0 {
        "ok"
    } else {
        "FAILED"
    };
    let _ = writeln!(
        out,
        "\ntest result: {}. {} passed; {} failed; {} ignored",
        status,
        summary.passed(),
        summary.failed(),
        summary.ignored(),
    );

    Ok(summary)
}

pub fn test(path: PathBuf) -> Result<(), String> {
    let mut stdout = std::io::stdout();
    let summary = run_tests(&path, &mut stdout)?;
    if summary.failed() > 0 {
        Err(format!("{} test(s) failed", summary.failed()))
    } else {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn runs_multiple_condition_powered_tests_and_formats_failures() {
        let src = Source::source(
            r#"
test-math = -> do
    assert-eq (2 + 2) 4
    assert (count [1, 2, 3] == 3) "count must be 3"
end

test-conditions = -> do
    assert-raises (-> first []) "empty first must raise"
    assert-eq (with-default 99 (-> first [])) 99
end

test-failing = -> do
    assert-eq (1 + 2) 4
end
"#,
        );

        let results = run_test_source("math.kk", src);
        assert_eq!(results.len(), 3);
        let summary = TestRunSummary { cases: results };
        assert_eq!(summary.passed(), 2);
        assert_eq!(summary.failed(), 1);
        assert_eq!(summary.ignored(), 0);

        let failing = summary
            .cases
            .iter()
            .find(|c| c.name == "math.kk::test-failing")
            .unwrap();
        assert!(!failing.passed);
        let detail = failing.detail.as_deref().unwrap();
        assert!(
            detail.contains("actual:   3") && detail.contains("expected: 4"),
            "unexpected failure detail:\n{}",
            detail
        );
    }

    #[test]
    fn standalone_assertion_file_and_type_errors_are_handled_cleanly() {
        let ok_src = Source::source("x :: Int = 40 + 2\nassert-eq x 42\n");
        let ok_res = run_test_source("smoke.kk", ok_src);
        assert_eq!(ok_res.len(), 1);
        assert!(ok_res[0].passed);

        let bad_ty = Source::source("test-bad = () -> 1 + \"oops\"\n");
        let bad_res = run_test_source("bad.kk", bad_ty);
        assert_eq!(bad_res.len(), 1);
        assert!(!bad_res[0].passed);
        assert!(bad_res[0].detail.as_deref().unwrap().contains("Type mismatch"));
    }

    #[test]
    fn markdown_and_kk_doc_comment_doctests_run_end_to_end() {
        let md = r#"
# Example Doc

```kk
assert-eq (inc 41) 42
```

```kk
val :: Int | String = if True then 10 else "ten"
assert (is-int val) "should be int"
```

```kk,compile_fail
1 + "nope"
```

```kk,should_fail
assert-eq 1 2
```

```kk,ignore
this is skipped intentionally
```
"#;
        let md_cases = run_markdown_file("example.md", md);
        let summary = TestRunSummary { cases: md_cases };
        assert_eq!(summary.passed(), 4);
        assert_eq!(summary.failed(), 0);
        assert_eq!(summary.ignored(), 1);

        let kk_with_docs = Source::source(
            r#"
;;; Adds 10 to `n`.
;;;
;;; ```kk
;;; assert-eq (add-ten 32) 42
;;; ```
add-ten = n -> n + 10

test-add-ten = () -> assert-eq (add-ten 0) 10
"#,
        );
        let kk_cases = run_test_source("lib.kk", kk_with_docs);
        let kk_summary = TestRunSummary { cases: kk_cases };
        assert_eq!(kk_summary.passed(), 2);
        assert_eq!(kk_summary.failed(), 0);
        assert!(kk_summary
            .cases
            .iter()
            .any(|c| c.name.contains("doctest line 4")));
    }

    #[test]
    fn kk_test_supports_multi_file_packages_skips_umibudo_and_rejects_missing_path() {
        let base = std::env::temp_dir().join(format!("kk_test_pkg_multi_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(base.join("src")).unwrap();
        fs::create_dir_all(base.join("tests")).unwrap();
        fs::create_dir_all(base.join(".umibudo/deps/broken/src")).unwrap();

        fs::write(
            base.join("Umibudo.toml"),
            "[package]\nname = \"demo-pkg\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        )
        .unwrap();
        fs::write(
            base.join("src/math.kk"),
            "@pub { add }\nadd :: Int -> Int -> Int\nadd = a b -> a + b\n",
        )
        .unwrap();
        fs::write(
            base.join("src/lib.kk"),
            "use math.{ add }\n@pub { add-ten }\nadd-ten :: Int -> Int\nadd-ten = x -> add 10 x\n",
        )
        .unwrap();
        fs::write(
            base.join("tests/math-test.kk"),
            "use math.{ add }\nuse demo-pkg.{ add-ten }\n\ntest-add = () -> assert-eq (add 20 22) 42\ntest-pkg = () -> assert-eq (add-ten 32) 42\n",
        )
        .unwrap();
        // Deliberately invalid file under `.umibudo/` must be ignored.
        fs::write(base.join(".umibudo/deps/broken/src/bad.kk"), "((( broken").unwrap();

        let mut out = Vec::new();
        let summary = run_tests(&base, &mut out).expect("multi-file package tests must run");
        assert_eq!(summary.passed(), 2, "cases: {:?}", summary.cases);
        assert_eq!(summary.failed(), 0, "cases: {:?}", summary.cases);

        // Missing explicit path inside an existing package must error, not silently fall back.
        let missing = base.join("does-not-exist.kk");
        let missing_err = run_tests(&missing, &mut out)
            .expect_err("nonexistent explicit path must error cleanly");
        assert!(missing_err.contains("does not exist"), "got: {}", missing_err);

        let _ = fs::remove_dir_all(&base);
    }
}
