use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
    sync::Arc,
};

use kikkoscript::{
    kernel, typecheck_with_prelude, Data, Fiber, RaisedEffect, ResumeSignal, Session, Source, Step,
};

use crate::{manifest::Manifest, SOURCE};

/// Outcome of a single discovered test case.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TestCaseResult {
    pub name: String,
    pub passed: bool,
    pub detail: Option<String>,
}

/// Summary produced by running one or more KikkoScript test files.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TestRunSummary {
    pub cases: Vec<TestCaseResult>,
}

impl TestRunSummary {
    pub fn passed(&self) -> usize {
        self.cases.iter().filter(|c| c.passed).count()
    }

    pub fn failed(&self) -> usize {
        self.cases.iter().filter(|c| !c.passed).count()
    }
}

/// Formats a rich failure message for unhandled test conditions (rendering
/// structured `actual` / `expected` diffs for `Assertion-Failed`).
fn format_test_condition(effect: &RaisedEffect) -> String {
    if let Some(Data::Label(lbl)) = effect.data() {
        let (tag, inner) = lbl.as_ref();
        if tag == "Assertion-Failed" {
            if let Data::Record(fields) = inner {
                let msg = fields
                    .get("message")
                    .map(|d| d.to_string())
                    .unwrap_or_else(|| "Assertion failed".to_string());
                if let (Some(actual), Some(expected)) =
                    (fields.get("actual"), fields.get("expected"))
                {
                    return format!("{}\n    actual:   {}\n    expected: {}", msg, actual, expected);
                }
                return msg;
            }
        }
    }
    effect.format_unhandled()
}

/// Runs a single KikkoScript test [`Source`]:
/// 1. Statically type-checks the file with the standard prelude.
/// 2. Evaluates top-level definitions into a fresh prelude [`Session`].
/// 3. If top-level `test-*` / `test_*` functions were defined, executes each
///    test function independently; otherwise treats the file itself as a single
///    test case.
pub fn run_test_source(label: &str, source: Arc<Source>) -> Vec<TestCaseResult> {
    if let Err(syntax) = typecheck_with_prelude(Arc::clone(&source)) {
        return vec![TestCaseResult {
            name: label.to_string(),
            passed: false,
            detail: Some(syntax.to_string()),
        }];
    }

    let mut session = match Session::with_prelude() {
        Ok(s) => s,
        Err(err) => {
            return vec![TestCaseResult {
                name: label.to_string(),
                passed: false,
                detail: Some(err.to_string()),
            }]
        }
    };

    let prelude_keys: Vec<String> = session.values().keys().cloned().collect();
    let mut captured_out = Vec::new();
    let eval_res = session.eval_source(Arc::clone(&source), |mut eff, _| {
        if let Some(res) = kernel::handle_io(&mut eff, &mut captured_out) {
            return res.map(ResumeSignal::Value);
        }
        Err(format_test_condition(&eff))
    });

    if let Err(err) = eval_res {
        return vec![TestCaseResult {
            name: label.to_string(),
            passed: false,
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
            if let Data::Closure(closure) = val {
                test_fns.push((name.clone(), (**closure).clone()));
            }
        }
    }

    if test_fns.is_empty() {
        return vec![TestCaseResult {
            name: label.to_string(),
            passed: true,
            detail: None,
        }];
    }

    let mut results = Vec::with_capacity(test_fns.len());
    let span = kikkoscript::common::Span::point(&source, 0);

    for (fn_name, closure) in test_fns {
        let case_name = format!("{}::{}", label, fn_name);
        let mut fiber = Fiber::init_call(closure, Data::Unit, span.clone());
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
                            Err(msg) => break Err(msg),
                        }
                    }
                    break Err(format_test_condition(&eff));
                }
                Err(trace) => break Err(trace.to_string()),
            }
        };

        match outcome {
            Ok(()) => results.push(TestCaseResult {
                name: case_name,
                passed: true,
                detail: None,
            }),
            Err(detail) => results.push(TestCaseResult {
                name: case_name,
                passed: false,
                detail: Some(detail),
            }),
        }
    }

    results
}

fn collect_kk_files(dir: &Path, suffix_filter: Option<&[&str]>, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();

    for path in paths {
        if path.is_dir() {
            collect_kk_files(&path, suffix_filter, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("kk") {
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

/// Discovers and runs KikkoScript test files for `path` (either a single `.kk`
/// file or a package directory containing `tests/*.kk` and/or `src/*-test.kk`).
pub fn run_tests(path: &Path, out: &mut dyn Write) -> Result<TestRunSummary, String> {
    let mut files = Vec::new();
    let display_base: PathBuf;

    if path.is_file() {
        display_base = path.parent().unwrap_or(Path::new("")).to_path_buf();
        files.push(path.to_path_buf());
    } else {
        let root = match Manifest::package(path) {
            Ok((_, r)) => r.to_path_buf(),
            Err(_) => path.to_path_buf(),
        };
        display_base = root.clone();
        collect_kk_files(&root.join("tests"), None, &mut files);
        collect_kk_files(
            &root.join(SOURCE),
            Some(&["-test.kk", "_test.kk"]),
            &mut files,
        );
    }

    if files.is_empty() {
        let _ = writeln!(out, "No KikkoScript test files found in '{}'", path.display());
        return Ok(TestRunSummary { cases: Vec::new() });
    }

    let mut all_cases = Vec::new();
    for file in files {
        let source = Source::path(&file)
            .map_err(|_| format!("Could not read test file '{}'", file.display()))?;
        let label = file
            .strip_prefix(&display_base)
            .unwrap_or(&file)
            .display()
            .to_string();
        all_cases.extend(run_test_source(&label, source));
    }

    let _ = writeln!(
        out,
        "running {} test{}",
        all_cases.len(),
        if all_cases.len() == 1 { "" } else { "s" }
    );
    for case in &all_cases {
        if case.passed {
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
        "\ntest result: {}. {} passed; {} failed",
        status,
        summary.passed(),
        summary.failed()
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
test-math = () -> {
    assert-eq (2 + 2, 4)
    assert (length [1, 2, 3] == 3, "length must be 3")
}

test-conditions = () -> {
    assert-raises (() -> head [], "empty head must raise")
    assert-eq (with-default (99, () -> head []), 99)
}

test-failing = () -> {
    assert-eq (1 + 2, 4)
}
"#,
        );

        let results = run_test_source("math.kk", src);
        assert_eq!(results.len(), 3);
        let summary = TestRunSummary { cases: results };
        assert_eq!(summary.passed(), 2);
        assert_eq!(summary.failed(), 1);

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
        let ok_src = Source::source("x: Int = 40 + 2\nassert-eq (x, 42)\n");
        let ok_res = run_test_source("smoke.kk", ok_src);
        assert_eq!(ok_res.len(), 1);
        assert!(ok_res[0].passed);

        let bad_ty = Source::source("test-bad = () -> 1 + \"oops\"\n");
        let bad_res = run_test_source("bad.kk", bad_ty);
        assert_eq!(bad_res.len(), 1);
        assert!(!bad_res[0].passed);
        assert!(bad_res[0].detail.as_deref().unwrap().contains("Type mismatch"));
    }
}
