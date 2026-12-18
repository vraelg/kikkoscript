use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
    sync::Arc,
};

use kikkoscript::{
    compile_module_with_prelude,
    doctest::{
        format_condition_failure, run_kk_doctests, run_markdown_doctests,
        try_discover_test_functions, DocTestOutcome, DocTestResult,
    },
    kernel, typecheck_module_with_prelude, typecheck_with_prelude, Closure, Data, Fiber, Module,
    ResumeSignal, Session, Source, Step,
};

use crate::{
    cli::TestOpts,
    deps::ResolveOptions,
    doc::{load_workspace_member_candidates, select_referenced_siblings},
    manifest::WorkspaceContext,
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
    pub filtered_out: usize,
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

fn matches_filter(name: &str, filter: Option<&str>) -> bool {
    match filter {
        None => true,
        Some(pat) => name.contains(pat),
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
#[cfg(test)]
pub fn run_test_source(label: &str, source: Arc<Source>) -> Vec<TestCaseResult> {
    let mut filtered_out = 0usize;
    run_test_source_filtered(label, source, None, &mut filtered_out)
}

fn run_test_source_filtered(
    label: &str,
    source: Arc<Source>,
    filter: Option<&str>,
    filtered_out: &mut usize,
) -> Vec<TestCaseResult> {
    // Fast-path filter check before evaluating a file whose test names + label
    // cannot match `filter` (never silently mask syntax/read errors).
    let discovered_names = match try_discover_test_functions(&source) {
        Ok(names) => names,
        Err(syntax) => {
            return vec![TestCaseResult {
                name: label.to_string(),
                passed: false,
                ignored: false,
                detail: Some(syntax.to_string()),
            }];
        }
    };
    let any_fn_matches = if discovered_names.is_empty() {
        matches_filter(label, filter)
    } else {
        discovered_names
            .iter()
            .any(|fn_name| matches_filter(&format!("{}::{}", label, fn_name), filter))
    };

    let mut results = Vec::new();
    if !any_fn_matches {
        *filtered_out += discovered_names.len().max(1);
    } else {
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
                            kikkoscript::common::Closure::wrap(std::sync::Arc::clone(lambda)),
                        ));
                    }
                    _ => {}
                }
            }
        }

        test_fns.sort_by(|a, b| a.0.cmp(&b.0));

        if test_fns.is_empty() {
            if matches_filter(label, filter) {
                results.push(TestCaseResult {
                    name: label.to_string(),
                    passed: true,
                    ignored: false,
                    detail: None,
                });
            } else {
                *filtered_out += 1;
            }
        } else {
            let span = kikkoscript::common::Span::point(&source, 0);

            for (fn_name, closure) in test_fns {
                let case_name = format!("{}::{}", label, fn_name);
                if !matches_filter(&case_name, filter) {
                    *filtered_out += 1;
                    continue;
                }
                results.push(run_test_closure(case_name, closure, span.clone()));
            }
        }
    }

    for dt in run_kk_doctests(label, &source.contents) {
        if matches_filter(&dt.name, filter) {
            results.push(doctest_to_case(dt));
        } else {
            *filtered_out += 1;
        }
    }

    results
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
    filter: Option<&str>,
    filtered_out: &mut usize,
) -> Vec<TestCaseResult> {
    if siblings.is_empty() {
        return run_test_source_filtered(label, source, filter, filtered_out);
    }

    let test_names = match try_discover_test_functions(&source) {
        Ok(names) => names,
        Err(syntax) => {
            return vec![TestCaseResult {
                name: label.to_string(),
                passed: false,
                ignored: false,
                detail: Some(syntax.to_string()),
            }];
        }
    };
    let any_fn_matches = if test_names.is_empty() {
        matches_filter(label, filter)
    } else {
        test_names
            .iter()
            .any(|fn_name| matches_filter(&format!("{}::{}", label, fn_name), filter))
    };

    let mut results = Vec::new();
    if !any_fn_matches {
        *filtered_out += test_names.len().max(1);
    } else {
        let test_mod = Module::from_parts(Arc::clone(&source), siblings.clone());
        if let Err(syntax) = typecheck_module_with_prelude(&test_mod) {
            return vec![TestCaseResult {
                name: label.to_string(),
                passed: false,
                ignored: false,
                detail: Some(syntax.to_string()),
            }];
        }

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
            let mut matched_any_closure = false;
            for (fn_name, val) in test_names.into_iter().zip(collected) {
                let closure = match val {
                    Data::Closure(c) => Some((*c).clone()),
                    Data::Lambda(l) if l.captures.is_empty() => Some(Closure::wrap(l)),
                    _ => None,
                };
                if let Some(c) = closure {
                    ran_any = true;
                    let case_name = format!("{}::{}", label, fn_name);
                    if !matches_filter(&case_name, filter) {
                        *filtered_out += 1;
                        continue;
                    }
                    matched_any_closure = true;
                    results.push(run_test_closure(case_name, c, span.clone()));
                }
            }
            if !ran_any && !matched_any_closure {
                if matches_filter(label, filter) {
                    results.push(TestCaseResult {
                        name: label.to_string(),
                        passed: true,
                        ignored: false,
                        detail: None,
                    });
                } else {
                    *filtered_out += 1;
                }
            }
        }
    }

    for dt in run_kk_doctests(label, &source.contents) {
        if matches_filter(&dt.name, filter) {
            results.push(doctest_to_case(dt));
        } else {
            *filtered_out += 1;
        }
    }
    results
}

fn collect_files_with_ext(
    dir: &Path,
    ext: &str,
    suffix_filter: Option<&[&str]>,
    reject_symlinks: bool,
    out: &mut Vec<PathBuf>,
) -> Result<(), String> {
    let clean_dir = crate::manifest::strip_trailing_slashes(dir);
    match fs::symlink_metadata(&clean_dir) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(e) => {
            return Err(format!(
                "Could not inspect directory '{}': {}",
                clean_dir.display(),
                e
            ))
        }
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!(
                    "Security error: `{}` cannot be a symlink",
                    clean_dir.display()
                ));
            }
            if !meta.is_dir() {
                return Err(format!("Expected directory at '{}'", clean_dir.display()));
            }
        }
    }
    collect_files_with_ext_depth(&clean_dir, ext, suffix_filter, reject_symlinks, out, 0)
}

fn collect_files_with_ext_depth(
    dir: &Path,
    ext: &str,
    suffix_filter: Option<&[&str]>,
    reject_symlinks: bool,
    out: &mut Vec<PathBuf>,
    depth: usize,
) -> Result<(), String> {
    const MAX_TEST_DIR_DEPTH: usize = 64;
    if depth > MAX_TEST_DIR_DEPTH {
        return Err(format!(
            "Directory recursion limit ({}) exceeded at '{}'",
            MAX_TEST_DIR_DEPTH,
            dir.display()
        ));
    }
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("Could not read directory '{}': {}", dir.display(), e))?;
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();

    for path in paths {
        let meta = fs::symlink_metadata(&path)
            .map_err(|e| format!("Could not inspect '{}': {}", path.display(), e))?;
        if meta.file_type().is_symlink() {
            if reject_symlinks {
                return Err(format!(
                    "Security error: `{}` cannot be a symlink",
                    path.display()
                ));
            }
            continue;
        }
        if meta.is_dir() {
            if let Some(name) = path.file_name().and_then(|n| n.to_str()) {
                if matches!(name, ".git" | ".umibudo" | "target" | "result" | "node_modules") {
                    continue;
                }
            }
            collect_files_with_ext_depth(&path, ext, suffix_filter, reject_symlinks, out, depth + 1)?;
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
    Ok(())
}

fn is_markdown_path(path: &Path) -> bool {
    matches!(
        path.extension().and_then(|e| e.to_str()),
        Some("md" | "markdown")
    )
}

/// Discovers and runs KikkoScript tests & doctests under [`TestOpts`]:
/// - A single `.md` / `.markdown` file -> runs all fenced ```` ```kk ```` doctests.
/// - A single `.kk` file -> runs `test-*` functions / file assertions + `;;` doctests.
/// - A package or workspace directory -> runs `tests/**/*.kk`, `src/**/*-test.kk`,
///   and `;;` doctests across selected workspace members with `[dev-dependencies]`
///   isolated to test targets.
/// - A documentation directory (no `Umibudo.toml` / `.kk` tests) -> runs `.md` doctests.
pub fn run_tests_with_opts(
    opts: &TestOpts,
    out: &mut dyn Write,
) -> Result<TestRunSummary, String> {
    let path = &opts.path;
    let clean_path = crate::manifest::strip_trailing_slashes(path);
    let path_meta = fs::symlink_metadata(&clean_path)
        .map_err(|_| format!("Path '{}' does not exist", path.display()))?;
    if path_meta.file_type().is_symlink() {
        return Err(format!(
            "Security error: refusing to run tests on symlink '{}'",
            path.display()
        ));
    }
    let filter = opts.filter.as_deref();
    let mut all_cases = Vec::new();
    let mut filtered_out = 0usize;
    let mut found_any_files = false;

    if path_meta.is_file() {
        if opts.package.is_some() {
            return Err(
                "`-p` / `--package` can only be used on a package or workspace directory"
                    .to_string(),
            );
        }
        found_any_files = true;
        let display_base = clean_path.parent().unwrap_or(Path::new(""));
        let label = clean_path
            .strip_prefix(display_base)
            .unwrap_or(&clean_path)
            .display()
            .to_string();
        if is_markdown_path(&clean_path) {
            let markdown = fs::read_to_string(&clean_path)
                .map_err(|_| format!("Could not read Markdown file '{}'", path.display()))?;
            for case in run_markdown_file(&label, &markdown) {
                if matches_filter(&case.name, filter) {
                    all_cases.push(case);
                } else {
                    filtered_out += 1;
                }
            }
        } else {
            let source = Source::path(&clean_path)
                .map_err(|_| format!("Could not read test file '{}'", path.display()))?;
            let siblings = if let Some(parent) = clean_path.parent() {
                let search_dir = if parent.as_os_str().is_empty() {
                    Path::new(".")
                } else {
                    parent
                };
                match WorkspaceContext::discover(search_dir) {
                    Ok(ws_ctx) => match ws_ctx.select_single_package(None, "kk test") {
                        Ok(member) => {
                            let resolve_opts = ResolveOptions {
                                lock_root: ws_ctx.lock_root.clone(),
                                allow_fetch: !opts.offline,
                                locked: opts.locked,
                                verify_lock_if_present: true,
                                include_dev: true,
                            };
                            let cands =
                                load_workspace_member_candidates(&ws_ctx, &member, &resolve_opts)?;
                            let self_stem = clean_path.file_stem().and_then(|s| s.to_str());
                            select_referenced_siblings(&source, self_stem, &cands)
                        }
                        Err(_) if !opts.locked && ws_ctx.current_manifest.is_virtual_workspace() => {
                            Vec::new()
                        }
                        Err(err) => return Err(err),
                    },
                    Err(err) if err == "The manifest file could not be found" => {
                        if opts.locked {
                            return Err(format!(
                                "`--locked` requires an Umibudo package with `Umibudo.lock` (none found for '{}')",
                                path.display()
                            ));
                        }
                        Vec::new()
                    }
                    Err(err) => return Err(err),
                }
            } else if opts.locked {
                return Err(format!(
                    "`--locked` requires an Umibudo package with `Umibudo.lock` (none found for '{}')",
                    path.display()
                ));
            } else {
                Vec::new()
            };
            all_cases.extend(run_test_source_with_siblings(
                &label,
                source,
                siblings,
                filter,
                &mut filtered_out,
            ));
        }
    } else {
        match WorkspaceContext::discover(&clean_path) {
            Ok(ws_ctx) => {
                let members = ws_ctx.select_packages(opts.package.as_deref())?;
                let resolve_opts = ResolveOptions {
                    lock_root: ws_ctx.lock_root.clone(),
                    allow_fetch: !opts.offline,
                    locked: opts.locked,
                    verify_lock_if_present: true,
                    include_dev: true,
                };
                let prefix_pkg_name = ws_ctx.is_workspace && members.len() > 1;

                for member in &members {
                    let mut test_kk_files = Vec::new();
                    let mut doc_kk_files = Vec::new();
                    collect_files_with_ext(
                        &member.root.join("tests"),
                        "kk",
                        None,
                        true,
                        &mut test_kk_files,
                    )?;
                    collect_files_with_ext(
                        &member.root.join(SOURCE),
                        "kk",
                        Some(&["-test.kk", "_test.kk"]),
                        true,
                        &mut test_kk_files,
                    )?;
                    let mut all_src_kk = Vec::new();
                    collect_files_with_ext(
                        &member.root.join(SOURCE),
                        "kk",
                        None,
                        true,
                        &mut all_src_kk,
                    )?;
                    for src_file in all_src_kk {
                        if !test_kk_files.contains(&src_file) {
                            doc_kk_files.push(src_file);
                        }
                    }

                    if !test_kk_files.is_empty() || !doc_kk_files.is_empty() {
                        found_any_files = true;
                    }

                    // Always resolve candidates (enforcing `--locked` and checksum checks).
                    let cands = load_workspace_member_candidates(&ws_ctx, member, &resolve_opts)?;

                    for file in test_kk_files {
                        let source = Source::path(&file)
                            .map_err(|_| format!("Could not read test file '{}'", file.display()))?;
                        let rel_label = file
                            .strip_prefix(&member.root)
                            .unwrap_or(&file)
                            .display()
                            .to_string();
                        let label = if prefix_pkg_name {
                            format!("{}::{}", member.name, rel_label)
                        } else {
                            rel_label
                        };
                        let self_stem = file.file_stem().and_then(|s| s.to_str());
                        let siblings = select_referenced_siblings(&source, self_stem, &cands);
                        all_cases.extend(run_test_source_with_siblings(
                            &label,
                            source,
                            siblings,
                            filter,
                            &mut filtered_out,
                        ));
                    }

                    for file in doc_kk_files {
                        let contents = fs::read_to_string(&file).map_err(|_| {
                            format!("Could not read source file '{}'", file.display())
                        })?;
                        let rel_label = file
                            .strip_prefix(&member.root)
                            .unwrap_or(&file)
                            .display()
                            .to_string();
                        let label = if prefix_pkg_name {
                            format!("{}::{}", member.name, rel_label)
                        } else {
                            rel_label
                        };
                        for dt in run_kk_doctests(&label, &contents) {
                            if matches_filter(&dt.name, filter) {
                                all_cases.push(doctest_to_case(dt));
                            } else {
                                filtered_out += 1;
                            }
                        }
                    }
                }
            }
            Err(err) if err == "The manifest file could not be found" => {
                if opts.package.is_some() {
                    return Err(format!(
                        "No `Umibudo.toml` manifest found at '{}' for `-p` / `--package`",
                        path.display()
                    ));
                }
                if opts.locked {
                    return Err(format!(
                        "`--locked` requires an Umibudo package with `Umibudo.lock` (none found at '{}')",
                        path.display()
                    ));
                }
                let mut test_kk_files = Vec::new();
                let mut md_files = Vec::new();
                collect_files_with_ext(&clean_path, "kk", None, false, &mut test_kk_files)?;
                collect_files_with_ext(&clean_path, "md", None, false, &mut md_files)?;
                collect_files_with_ext(&clean_path, "markdown", None, false, &mut md_files)?;
                if !test_kk_files.is_empty() || !md_files.is_empty() {
                    found_any_files = true;
                }
                for file in test_kk_files {
                    let source = Source::path(&file)
                        .map_err(|_| format!("Could not read test file '{}'", file.display()))?;
                    let label = file
                        .strip_prefix(&clean_path)
                        .unwrap_or(&file)
                        .display()
                        .to_string();
                    all_cases.extend(run_test_source_filtered(
                        &label,
                        source,
                        filter,
                        &mut filtered_out,
                    ));
                }
                for file in md_files {
                    let markdown = fs::read_to_string(&file).map_err(|_| {
                        format!("Could not read Markdown file '{}'", file.display())
                    })?;
                    let label = file
                        .strip_prefix(&clean_path)
                        .unwrap_or(&file)
                        .display()
                        .to_string();
                    for case in run_markdown_file(&label, &markdown) {
                        if matches_filter(&case.name, filter) {
                            all_cases.push(case);
                        } else {
                            filtered_out += 1;
                        }
                    }
                }
            }
            Err(err) => return Err(err),
        }
    }

    if !found_any_files {
        let _ = writeln!(out, "No KikkoScript test files found in '{}'", path.display());
        return Ok(TestRunSummary {
            cases: Vec::new(),
            filtered_out,
        });
    }

    if all_cases.is_empty() && filtered_out == 0 {
        let _ = writeln!(out, "No KikkoScript tests or doctests found in '{}'", path.display());
        return Ok(TestRunSummary {
            cases: Vec::new(),
            filtered_out: 0,
        });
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

    let summary = TestRunSummary {
        cases: all_cases,
        filtered_out,
    };
    let status = if summary.failed() == 0 {
        "ok"
    } else {
        "FAILED"
    };
    if summary.filtered_out > 0 {
        let _ = writeln!(
            out,
            "\ntest result: {}. {} passed; {} failed; {} ignored; {} filtered out",
            status,
            summary.passed(),
            summary.failed(),
            summary.ignored(),
            summary.filtered_out,
        );
    } else {
        let _ = writeln!(
            out,
            "\ntest result: {}. {} passed; {} failed; {} ignored",
            status,
            summary.passed(),
            summary.failed(),
            summary.ignored(),
        );
    }

    Ok(summary)
}

#[cfg(test)]
pub fn run_tests(path: &Path, out: &mut dyn Write) -> Result<TestRunSummary, String> {
    run_tests_with_opts(
        &TestOpts {
            path: path.to_path_buf(),
            ..TestOpts::default()
        },
        out,
    )
}

pub fn test_with_opts(opts: TestOpts) -> Result<(), String> {
    let mut stdout = std::io::stdout();
    let summary = run_tests_with_opts(&opts, &mut stdout)?;
    if summary.failed() > 0 {
        Err(format!("{} test(s) failed", summary.failed()))
    } else {
        Ok(())
    }
}

#[cfg(test)]
pub fn test(path: PathBuf) -> Result<(), String> {
    test_with_opts(TestOpts {
        path,
        ..TestOpts::default()
    })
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
        let summary = TestRunSummary {
            cases: results,
            filtered_out: 0,
        };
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
val :: Int | String = if true then 10 else "ten"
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
        let summary = TestRunSummary {
            cases: md_cases,
            filtered_out: 0,
        };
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
        let kk_summary = TestRunSummary {
            cases: kk_cases,
            filtered_out: 0,
        };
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
