use std::{
    collections::BTreeSet,
    io::{self, Write},
    path::{Path, PathBuf},
    sync::Arc,
};

use kikkoscript::{
    common::effect::{FLUSH_EFFECT_ID, WRITE_ERR_EFFECT_ID},
    doctest::{
        format_condition_failure, run_kk_doctests, run_markdown_doctests,
        try_discover_test_functions, DocTestOutcome, DocTestResult,
    },
    json::escape_string as json_escape,
    kernel, typecheck_with_prelude, Closure, Data, Edition, Fiber, Host, InferredType, Module,
    RaisedEffect, ResumeSignal, Scheme, Session, Source, Step, Ty, VarKind,
};

use crate::{
    cache::{PersistentCache, TestPurityCacheEntry, TestVerdictCacheEntry},
    cli::TestOpts,
    deps::{KeyBasePolicy, ResolveOptions},
    doc::{
        discover_single_file_package_context, load_workspace_member_candidates,
        select_referenced_siblings,
    },
    error::CliError,
    fs_walk::{collect_optional_dir_files, WalkOptions, TEST_SKIP_DIRS},
    manifest::WorkspaceContext,
    SOURCE,
};

const DEFAULT_TEST_STEP_BUDGET: usize = 2_000_000;
const DEFAULT_TEST_MAX_FRAMES: usize = 256;
const DEFAULT_TEST_MEMORY_BUDGET: usize = 128 * 1024 * 1024;
const MAX_TEST_CAPTURE_BYTES: usize = 4 * 1024 * 1024;

#[derive(Debug, Clone, Copy)]
struct TestLimits {
    step_budget: usize,
    max_frames: usize,
    memory_budget: usize,
}

impl Default for TestLimits {
    fn default() -> Self {
        Self {
            step_budget: DEFAULT_TEST_STEP_BUDGET,
            max_frames: DEFAULT_TEST_MAX_FRAMES,
            memory_budget: DEFAULT_TEST_MEMORY_BUDGET,
        }
    }
}

impl TestLimits {
    fn from_opts(opts: &TestOpts) -> Result<Self, String> {
        if let Some(0) = opts.step_budget {
            return Err("`--step-budget` must be greater than 0".to_string());
        }
        if let Some(0) = opts.max_frames {
            return Err("`--max-frames` must be greater than 0".to_string());
        }
        Ok(Self {
            step_budget: opts.step_budget.unwrap_or(DEFAULT_TEST_STEP_BUDGET),
            max_frames: opts.max_frames.unwrap_or(DEFAULT_TEST_MAX_FRAMES),
            memory_budget: DEFAULT_TEST_MEMORY_BUDGET,
        })
    }
}

struct BoundedTestSink {
    buf: Vec<u8>,
    limit: usize,
}

impl BoundedTestSink {
    fn new(limit: usize) -> Self {
        Self {
            buf: Vec::new(),
            limit,
        }
    }
}

impl Write for BoundedTestSink {
    fn write(&mut self, data: &[u8]) -> io::Result<usize> {
        let remaining = self.limit.saturating_sub(self.buf.len());
        if remaining > 0 {
            self.buf.extend_from_slice(&data[..data.len().min(remaining)]);
        }
        Ok(data.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// Handles standard output, stderr (`Write-Err`), flush (`Flush`), and
/// standard kernel effects (`Write`, `Show`, `Choice`, warnings) inside `kk test`.
fn handle_test_effect(
    eff: &mut RaisedEffect,
    out: &mut BoundedTestSink,
) -> Option<Result<Data, String>> {
    if eff.matches_builtin::<kernel::Flush>(FLUSH_EFFECT_ID).is_some() {
        return Some(Ok(Data::Unit));
    }
    if let Some(kernel::WriteErr(data)) =
        eff.matches_builtin::<kernel::WriteErr>(WRITE_ERR_EFFECT_ID)
    {
        return Some(match data.format_bounded(kernel::MAX_EXEC_OUTPUT_BYTES) {
            Ok(rendered) => out
                .write_all(rendered.as_bytes())
                .map(|()| Data::Unit)
                .map_err(|e| format!("Write-Err IO error: {}", e)),
            Err(()) => Err(format!(
                "Write-Err output exceeded maximum limit of {} bytes",
                kernel::MAX_EXEC_OUTPUT_BYTES
            )),
        });
    }
    kernel::handle_io(eff, out).map(|res| res.map_err(|e| e.to_string()))
}

const STANDALONE_VERDICT_KEY: &str = "<file>";

/// Outcome of a single discovered test or doctest case.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TestCaseResult {
    pub name: String,
    pub passed: bool,
    pub ignored: bool,
    pub cached: bool,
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
            cached: false,
            detail: None,
        },
        DocTestOutcome::Ignored => TestCaseResult {
            name: dt.name,
            passed: true,
            ignored: true,
            cached: false,
            detail: None,
        },
        DocTestOutcome::Failed(detail) => TestCaseResult {
            name: dt.name,
            passed: false,
            ignored: false,
            cached: false,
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
    run_test_source_filtered(label, source, None, TestLimits::default(), &mut filtered_out)
}

fn run_test_source_filtered(
    label: &str,
    source: Arc<Source>,
    filter: Option<&str>,
    limits: TestLimits,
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
                cached: false,
                detail: Some(syntax.to_string()),
            }];
        }
    };
    let may_have_macro_tests = source.contents.contains("macro");
    let any_fn_matches = if may_have_macro_tests {
        true
    } else if discovered_names.is_empty() {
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
                cached: false,
                detail: Some(syntax.to_string()),
            }];
        }

        let mut session = match Session::with_prelude() {
            Ok(s) => s
                .with_step_budget(limits.step_budget)
                .with_max_frames(limits.max_frames)
                .with_memory_budget(limits.memory_budget),
            Err(err) => {
                return vec![TestCaseResult {
                    name: label.to_string(),
                    passed: false,
                    ignored: false,
                    cached: false,
                    detail: Some(err.to_string()),
                }]
            }
        };

        let prelude_keys: Vec<String> = session.values().keys().cloned().collect();
        let mut captured_out = BoundedTestSink::new(MAX_TEST_CAPTURE_BYTES);
        let eval_res = session.eval_source(Arc::clone(&source), |mut eff, _| {
            if let Some(res) = handle_test_effect(&mut eff, &mut captured_out) {
                return res.map(ResumeSignal::Value);
            }
            Err(format_condition_failure(&eff))
        });

        if let Err(err) = eval_res {
            return vec![TestCaseResult {
                name: label.to_string(),
                passed: false,
                ignored: false,
                cached: false,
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
                    cached: false,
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
                results.push(run_test_closure(case_name, closure, span.clone(), limits));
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

/// Runs a test fiber under `limits`, returning `(value, saw_host_effect)` where
/// `saw_host_effect` is `true` if any non-`Warning` host effect (`Write`,
/// `Write-Err`, `Flush`, `Show`, `Choice`, etc.) was handled during execution.
fn run_test_fiber(fiber: Fiber, limits: TestLimits) -> Result<(Data, bool), String> {
    let mut fiber = fiber
        .with_step_budget(limits.step_budget)
        .with_max_frames(limits.max_frames)
        .with_memory_budget(limits.memory_budget);
    let mut out = BoundedTestSink::new(MAX_TEST_CAPTURE_BYTES);
    let mut input: Option<ResumeSignal> = None;
    let mut saw_host_effect = false;
    loop {
        match fiber.resume_signal(input) {
            Ok(Step::Done(val)) => return Ok((val, saw_host_effect)),
            Ok(Step::Effect(mut eff)) => {
                let is_warning = eff.is_warning();
                if let Some(res) = handle_test_effect(&mut eff, &mut out) {
                    if !is_warning {
                        saw_host_effect = true;
                    }
                    input = Some(ResumeSignal::Value(res?));
                    continue;
                }
                return Err(format_condition_failure(&eff));
            }
            Err(trace) => return Err(trace.to_string()),
            Ok(_) => return Err("unexpected VM fiber step".to_string()),
        }
    }
}

fn outcome_to_case(name: String, outcome: Result<(), String>) -> TestCaseResult {
    match outcome {
        Ok(()) => TestCaseResult {
            name,
            passed: true,
            ignored: false,
            cached: false,
            detail: None,
        },
        Err(detail) => TestCaseResult {
            name,
            passed: false,
            ignored: false,
            cached: false,
            detail: Some(detail),
        },
    }
}

fn run_test_closure(
    case_name: String,
    closure: Closure,
    span: kikkoscript::Span,
    limits: TestLimits,
) -> TestCaseResult {
    let outcome = run_test_fiber(Fiber::init_call(closure, Data::Unit, span), limits).map(|_| ());
    outcome_to_case(case_name, outcome)
}

/// Returns `true` iff `ty` is a zero-arg (`()` or unconstrained polymorphic)
/// test function whose concrete effect row contains at most deterministic
/// `Condition` and `Warning` tags.
fn is_pure_test_fn_ty(ty: &Ty, scheme: &Scheme) -> bool {
    if !scheme.trait_bounds.is_empty() {
        return false;
    }
    let Ty::Function { arg, ret: _, effect } = ty else {
        return false;
    };
    let arg_ok = match arg.as_ref() {
        Ty::Unit => true,
        Ty::Var(v) => {
            let is_any = scheme
                .ty_vars
                .iter()
                .any(|(id, kind)| id == v && *kind == VarKind::Any);
            let has_rc = scheme.record_constraints.iter().any(|(id, _)| id == v);
            is_any && !has_rc
        }
        _ => false,
    };
    if !arg_ok {
        return false;
    }
    let (tags, _tail) = effect.flatten();
    tags.iter().all(|t| t.is_condition() || t.is_warning())
}

/// Extracts static purity metadata from the single-pass compile result of a
/// test module (`has_module_init_mut`, top-level `inferred.effects`, and each
/// discovered `test-*` function's signature).
fn extract_test_purity(
    inferred: &InferredType,
    has_module_init_mut: bool,
    test_names: &[String],
) -> TestPurityCacheEntry {
    let init_pure = !has_module_init_mut
        && inferred
            .effects
            .iter()
            .all(|t| t.is_condition() || t.is_warning());
    let mut pure_fns = BTreeSet::new();
    if init_pure {
        if test_names.is_empty() {
            pure_fns.insert(STANDALONE_VERDICT_KEY.to_string());
        } else if test_names.len() == 1 {
            if is_pure_test_fn_ty(&inferred.scheme.ty, &inferred.scheme) {
                pure_fns.insert(test_names[0].clone());
            }
        } else if let Ty::Tuple(elems) = &inferred.scheme.ty {
            if elems.len() == test_names.len() {
                for (name, elem_ty) in test_names.iter().zip(elems) {
                    if is_pure_test_fn_ty(elem_ty, &inferred.scheme) {
                        pure_fns.insert(name.clone());
                    }
                }
            }
        }
    }
    TestPurityCacheEntry {
        init_pure,
        pure_fns,
    }
}

fn compile_test_module_with_cache(
    target_mod: &Module,
    edition: Edition,
    harness_fp: &str,
    test_names: &[String],
    cache: Option<&PersistentCache>,
) -> Result<(Closure, Option<TestPurityCacheEntry>), String> {
    let keys = cache.map(|_| {
        (
            PersistentCache::compute_module_tree_key(target_mod, edition, true, harness_fp.as_bytes()),
            PersistentCache::compute_test_purity_key(target_mod, edition, harness_fp),
        )
    });
    if let (Some(c), Some((kkb_key, purity_key))) = (cache, keys) {
        if let Some(bc) = c.load_bytecode(kkb_key, false) {
            let purity = c.load_test_purity(purity_key);
            return Ok((Closure::wrap(Arc::clone(bc.lambda())), purity));
        }
    }
    let (bc, inferred_opt, has_module_init_mut) = Host::new()
        .with_typecheck(true)
        .with_edition(edition)
        .compile_module_bytecode_with_purity(target_mod)
        .map_err(|e| e.to_string())?;
    let purity = inferred_opt
        .as_ref()
        .map(|inf| extract_test_purity(inf, has_module_init_mut, test_names));
    if let (Some(c), Some((kkb_key, purity_key))) = (cache, keys) {
        let _ = c.store_bytecode(kkb_key, &bc);
        if let Some(ref p) = purity {
            let _ = c.store_test_purity(purity_key, p);
        }
    }
    Ok((Closure::wrap(Arc::clone(bc.lambda())), purity))
}

#[allow(clippy::too_many_arguments)]
fn run_test_source_with_siblings(
    label: &str,
    source: Arc<Source>,
    siblings: Vec<Module>,
    edition: Edition,
    filter: Option<&str>,
    limits: TestLimits,
    cache: Option<&PersistentCache>,
    filtered_out: &mut usize,
) -> Vec<TestCaseResult> {
    let test_names = match try_discover_test_functions(&source) {
        Ok(names) => names,
        Err(syntax) => {
            return vec![TestCaseResult {
                name: label.to_string(),
                passed: false,
                ignored: false,
                cached: false,
                detail: Some(syntax.to_string()),
            }];
        }
    };

    // Preserve `Session` evaluation for sibling-free test files that may
    // synthesize `test-*` functions via user macros (even when regular `test-*`
    // functions are also present), or when caching is off and there are no siblings.
    let may_have_macro_tests = source.contents.contains("macro");
    if siblings.is_empty() && (cache.is_none() || may_have_macro_tests) {
        return run_test_source_filtered(label, source, filter, limits, filtered_out);
    }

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
        let span = kikkoscript::Span::point(&source, 0);

        if test_names.is_empty() {
            let test_mod = Module::from_parts(Arc::clone(&source), siblings);
            let harness_fp = "test:v1;harness=";
            let verdict_key = cache.map(|_| {
                PersistentCache::compute_test_verdict_key(
                    &test_mod,
                    edition,
                    harness_fp,
                    limits.step_budget,
                    limits.max_frames,
                    limits.memory_budget,
                )
            });
            if let (Some(c), Some(vk)) = (cache, verdict_key) {
                if c.load_test_verdicts(vk)
                    .is_some_and(|v| v.passed.contains(STANDALONE_VERDICT_KEY))
                {
                    results.push(TestCaseResult {
                        name: label.to_string(),
                        passed: true,
                        ignored: false,
                        cached: true,
                        detail: None,
                    });
                }
            }
            if results.is_empty() {
                let (closure, purity) = match compile_test_module_with_cache(
                    &test_mod,
                    edition,
                    harness_fp,
                    &[],
                    cache,
                ) {
                    Ok(pair) => pair,
                    Err(detail) => {
                        return vec![TestCaseResult {
                            name: label.to_string(),
                            passed: false,
                            ignored: false,
                            cached: false,
                            detail: Some(detail),
                        }]
                    }
                };
                match run_test_fiber(Fiber::init(closure), limits) {
                    Ok((_, saw_host_effect)) => {
                        if !saw_host_effect
                            && purity.as_ref().is_some_and(|p| {
                                p.init_pure && p.pure_fns.contains(STANDALONE_VERDICT_KEY)
                            })
                        {
                            if let (Some(c), Some(vk)) = (cache, verdict_key) {
                                let mut passed = BTreeSet::new();
                                passed.insert(STANDALONE_VERDICT_KEY.to_string());
                                let entry = TestVerdictCacheEntry {
                                    passed,
                                    callable: BTreeSet::new(),
                                };
                                let _ = c.store_test_verdicts(vk, &entry);
                            }
                        }
                        results.push(outcome_to_case(label.to_string(), Ok(())));
                    }
                    Err(detail) => {
                        results.push(outcome_to_case(label.to_string(), Err(detail)));
                    }
                }
            }
        } else {
            let tail = if test_names.len() == 1 {
                test_names[0].clone()
            } else {
                format!("({})", test_names.join(", "))
            };
            let wrapped_contents = format!("{}\n{}\n", source.contents, tail);
            let wrapped_src = Source::named(&wrapped_contents, &source.path_display());
            let wrapped_mod = Module::from_parts(wrapped_src, siblings);
            let harness_fp = format!("test:v1;harness={}", test_names.join(","));
            let verdict_key = cache.map(|_| {
                PersistentCache::compute_test_verdict_key(
                    &wrapped_mod,
                    edition,
                    &harness_fp,
                    limits.step_budget,
                    limits.max_frames,
                    limits.memory_budget,
                )
            });
            let cached_entry = match (cache, verdict_key) {
                (Some(c), Some(vk)) => c.load_test_verdicts(vk),
                _ => None,
            };
            let (cached_passed, cached_callable) = match cached_entry {
                Some(entry) => (entry.passed, Some(entry.callable)),
                None => (BTreeSet::new(), None),
            };

            let all_matching_cached = !cached_passed.is_empty()
                && cached_callable.as_ref().is_some_and(|callable| {
                    !callable.is_empty()
                        && callable.iter().all(|fn_name| {
                            let case_name = format!("{}::{}", label, fn_name);
                            !matches_filter(&case_name, filter) || cached_passed.contains(fn_name)
                        })
                });

            if all_matching_cached {
                let callable = cached_callable.as_ref().unwrap();
                for fn_name in test_names {
                    if !callable.contains(&fn_name) {
                        continue;
                    }
                    let case_name = format!("{}::{}", label, fn_name);
                    if !matches_filter(&case_name, filter) {
                        *filtered_out += 1;
                        continue;
                    }
                    results.push(TestCaseResult {
                        name: case_name,
                        passed: true,
                        ignored: false,
                        cached: true,
                        detail: None,
                    });
                }
            } else {
                let (init_closure, purity) = match compile_test_module_with_cache(
                    &wrapped_mod,
                    edition,
                    &harness_fp,
                    &test_names,
                    cache,
                ) {
                    Ok(pair) => pair,
                    Err(detail) => {
                        return vec![TestCaseResult {
                            name: label.to_string(),
                            passed: false,
                            ignored: false,
                            cached: false,
                            detail: Some(detail),
                        }]
                    }
                };
                let (collected, init_saw_host_effect) =
                    match run_test_fiber(Fiber::init(init_closure), limits) {
                        Ok((val, saw_host_effect)) => {
                            let vals = if test_names.len() == 1 {
                                vec![val]
                            } else if let Data::Tuple(elems) = val {
                                elems.into_vec()
                            } else {
                                vec![]
                            };
                            (vals, saw_host_effect)
                        }
                        Err(detail) => {
                            return vec![TestCaseResult {
                                name: label.to_string(),
                                passed: false,
                                ignored: false,
                                cached: false,
                                detail: Some(detail),
                            }]
                        }
                    };
                let mut new_passed = cached_passed.clone();
                let mut callable_names = BTreeSet::new();
                let mut updated_verdicts = false;
                let mut ran_any = false;
                let mut matched_any_closure = false;
                for (fn_name, val) in test_names.into_iter().zip(collected) {
                    let closure = match val {
                        Data::Closure(c) => Some((*c).clone()),
                        Data::Lambda(l) if l.captures.is_empty() => Some(Closure::wrap(l)),
                        _ => None,
                    };
                    if let Some(c) = closure {
                        callable_names.insert(fn_name.clone());
                        ran_any = true;
                        let case_name = format!("{}::{}", label, fn_name);
                        if !matches_filter(&case_name, filter) {
                            *filtered_out += 1;
                            continue;
                        }
                        matched_any_closure = true;
                        if cached_passed.contains(&fn_name) {
                            results.push(TestCaseResult {
                                name: case_name,
                                passed: true,
                                ignored: false,
                                cached: true,
                                detail: None,
                            });
                            continue;
                        }
                        match run_test_fiber(Fiber::init_call(c, Data::Unit, span.clone()), limits)
                        {
                            Ok((_, fn_saw_host_effect)) => {
                                if !init_saw_host_effect
                                    && !fn_saw_host_effect
                                    && purity.as_ref().is_some_and(|p| {
                                        p.init_pure && p.pure_fns.contains(&fn_name)
                                    })
                                    && new_passed.insert(fn_name.clone())
                                {
                                    updated_verdicts = true;
                                }
                                results.push(outcome_to_case(case_name, Ok(())));
                            }
                            Err(detail) => {
                                results.push(outcome_to_case(case_name, Err(detail)));
                            }
                        }
                    }
                }
                if updated_verdicts {
                    if let (Some(c), Some(vk)) = (cache, verdict_key) {
                        let entry = TestVerdictCacheEntry {
                            passed: new_passed,
                            callable: callable_names,
                        };
                        let _ = c.store_test_verdicts(vk, &entry);
                    }
                }
                if !ran_any && !matched_any_closure {
                    if matches_filter(label, filter) {
                        results.push(TestCaseResult {
                            name: label.to_string(),
                            passed: true,
                            ignored: false,
                            cached: false,
                            detail: None,
                        });
                    } else {
                        *filtered_out += 1;
                    }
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
    collect_optional_dir_files(
        dir,
        &WalkOptions {
            extensions: &[ext],
            suffixes: suffix_filter,
            skip_dirs: TEST_SKIP_DIRS,
            skip_hidden_dirs: false,
            reject_symlinks,
            ignore_stat_errors: false,
        },
        out,
    )
}

fn is_markdown_path(path: &Path) -> bool {
    matches!(
        path.extension().and_then(|e| e.to_str()),
        Some("md" | "markdown")
    )
}

fn format_test_json_summary(summary: &TestRunSummary) -> String {
    let ok = summary.failed() == 0;
    let mut tests = String::from("[");
    for (idx, case) in summary.cases.iter().enumerate() {
        if idx > 0 {
            tests.push(',');
        }
        let status = if case.ignored {
            "ignored"
        } else if case.passed {
            "ok"
        } else {
            "failed"
        };
        let err_json = match &case.detail {
            Some(detail) => json_escape(detail),
            None => "null".to_string(),
        };
        tests.push_str(&format!(
            "{{\"name\":{},\"status\":{},\"cached\":{},\"error\":{}}}",
            json_escape(&case.name),
            json_escape(status),
            case.cached,
            err_json,
        ));
    }
    tests.push(']');
    format!(
        "{{\"ok\":{},\"passed\":{},\"failed\":{},\"ignored\":{},\"filtered_out\":{},\"tests\":{}}}",
        ok,
        summary.passed(),
        summary.failed(),
        summary.ignored(),
        summary.filtered_out,
        tests,
    )
}

fn format_test_json_error(msg: &str) -> String {
    format!(
        "{{\"ok\":false,\"passed\":0,\"failed\":0,\"ignored\":0,\"filtered_out\":0,\"tests\":[],\"error\":{}}}",
        json_escape(msg),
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
    if opts.no_cache && opts.cache_dir.is_some() {
        return Err("Cannot combine `--cache-dir` with `--no-cache` on `kk test`".to_string());
    }
    if !opts.no_cache {
        crate::cache::resolve_explicit_key_base(opts.cache_dir.as_deref(), true)?;
    }
    let key_base_policy = if opts.no_cache {
        KeyBasePolicy::BestEffortEnv
    } else {
        KeyBasePolicy::Strict
    };
    let limits = TestLimits::from_opts(opts)?;

    let path = &opts.path;
    let clean_path = crate::manifest::strip_trailing_slashes(path);
    let is_file = crate::manifest::classify_cli_target_path(path)?;
    let filter = opts.filter.as_deref();
    let mut all_cases = Vec::new();
    let mut filtered_out = 0usize;
    let mut found_any_files = false;

    if is_file {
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
            let markdown = crate::manifest::read_regular_utf8_nofollow_bounded(
                &clean_path,
                crate::manifest::MAX_SOURCE_FILE_BYTES,
            )?;
            for case in run_markdown_file(&label, &markdown) {
                if matches_filter(&case.name, filter) {
                    all_cases.push(case);
                } else {
                    filtered_out += 1;
                }
            }
        } else {
            let source = crate::manifest::read_source_nofollow_bounded(&clean_path)?;
            let (edition, siblings, cache) = match discover_single_file_package_context(
                &clean_path,
                &source,
                None,
                None,
                "kk test",
                !opts.offline,
                opts.locked,
                true,
                opts.cache_dir.as_deref(),
                key_base_policy,
                false,
            )? {
                Some(pkg_ctx) => {
                    let cache = crate::cache::resolve_persistent_cache(
                        opts.cache_dir.as_deref(),
                        opts.no_cache,
                        &pkg_ctx.ws_ctx.lock_root,
                    )?;
                    (pkg_ctx.edition, pkg_ctx.siblings, cache)
                }
                None => {
                    let has_explicit_cache = opts.cache_dir.is_some()
                        || std::env::var_os("KK_CACHE_DIR").is_some_and(|v| !v.is_empty());
                    let cache = if has_explicit_cache {
                        let base = clean_path
                            .parent()
                            .filter(|p| !p.as_os_str().is_empty())
                            .unwrap_or_else(|| Path::new("."));
                        crate::cache::resolve_persistent_cache(
                            opts.cache_dir.as_deref(),
                            opts.no_cache,
                            base,
                        )?
                    } else {
                        None
                    };
                    (Edition::default(), Vec::new(), cache)
                }
            };
            all_cases.extend(run_test_source_with_siblings(
                &label,
                source,
                siblings,
                edition,
                filter,
                limits,
                cache.as_ref(),
                &mut filtered_out,
            ));
        }
    } else {
        match WorkspaceContext::discover(&clean_path) {
            Ok(ws_ctx) => {
                let members = ws_ctx.select_packages(opts.package.as_deref())?;
                let cache = crate::cache::resolve_persistent_cache(
                    opts.cache_dir.as_deref(),
                    opts.no_cache,
                    &ws_ctx.lock_root,
                )?;
                let resolve_opts = ResolveOptions {
                    lock_root: ws_ctx.lock_root.clone(),
                    allow_fetch: !opts.offline,
                    locked: opts.locked,
                    verify_lock_if_present: true,
                    include_dev: true,
                    cache_dir: opts.cache_dir.clone(),
                    key_base_policy,
                };
                let prefix_pkg_name = ws_ctx.is_workspace && members.len() > 1;

                for member in &members {
                    let edition = match member.manifest.pkg()?.edition.as_deref() {
                        Some(ed) => Edition::parse(ed).map_err(|e| e.to_string())?,
                        None => Edition::default(),
                    };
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
                        let source = crate::manifest::read_source_nofollow_bounded(&file)?;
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
                        // `cands` is built exclusively from non-test `src/`
                        // modules and dependencies, so pass `None` for `exclude_name`
                        // (allowing `tests/foo.kk` in package `foo` to import `use foo`).
                        let siblings = select_referenced_siblings(&source, None, &cands);
                        all_cases.extend(run_test_source_with_siblings(
                            &label,
                            source,
                            siblings,
                            edition,
                            filter,
                            limits,
                            cache.as_ref(),
                            &mut filtered_out,
                        ));
                    }

                    for file in doc_kk_files {
                        let contents = crate::manifest::read_regular_utf8_nofollow_bounded(
                            &file,
                            crate::manifest::MAX_SOURCE_FILE_BYTES,
                        )?;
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
                collect_files_with_ext(&clean_path, "kk", None, true, &mut test_kk_files)?;
                collect_files_with_ext(&clean_path, "md", None, true, &mut md_files)?;
                collect_files_with_ext(&clean_path, "markdown", None, true, &mut md_files)?;
                if !test_kk_files.is_empty() || !md_files.is_empty() {
                    found_any_files = true;
                }
                let has_explicit_cache = opts.cache_dir.is_some()
                    || std::env::var_os("KK_CACHE_DIR").is_some_and(|v| !v.is_empty());
                let dir_cache = if has_explicit_cache {
                    crate::cache::resolve_persistent_cache(
                        opts.cache_dir.as_deref(),
                        opts.no_cache,
                        &clean_path,
                    )?
                } else {
                    None
                };
                for file in test_kk_files {
                    let source = crate::manifest::read_source_nofollow_bounded(&file)?;
                    let label = file
                        .strip_prefix(&clean_path)
                        .unwrap_or(&file)
                        .display()
                        .to_string();
                    all_cases.extend(run_test_source_with_siblings(
                        &label,
                        source,
                        Vec::new(),
                        Edition::default(),
                        filter,
                        limits,
                        dir_cache.as_ref(),
                        &mut filtered_out,
                    ));
                }
                for file in md_files {
                    let markdown = crate::manifest::read_regular_utf8_nofollow_bounded(
                        &file,
                        crate::manifest::MAX_SOURCE_FILE_BYTES,
                    )?;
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

    let summary = TestRunSummary {
        cases: all_cases,
        filtered_out,
    };

    if opts.json {
        let _ = writeln!(out, "{}", format_test_json_summary(&summary));
        return Ok(summary);
    }

    if !found_any_files {
        let _ = writeln!(out, "No KikkoScript test files found in '{}'", path.display());
        return Ok(summary);
    }

    if summary.cases.is_empty() && summary.filtered_out == 0 {
        let _ = writeln!(
            out,
            "No KikkoScript tests or doctests found in '{}'",
            path.display()
        );
        return Ok(summary);
    }

    let _ = writeln!(
        out,
        "running {} test{}",
        summary.cases.len(),
        if summary.cases.len() == 1 { "" } else { "s" }
    );
    for case in &summary.cases {
        if case.ignored {
            let _ = writeln!(out, "test {} ... ignored", case.name);
        } else if case.passed {
            if case.cached {
                let _ = writeln!(out, "test {} ... ok (cached)", case.name);
            } else {
                let _ = writeln!(out, "test {} ... ok", case.name);
            }
        } else {
            let _ = writeln!(out, "test {} ... FAILED", case.name);
            if let Some(detail) = &case.detail {
                for line in detail.lines() {
                    let _ = writeln!(out, "  {}", line);
                }
            }
        }
    }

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

pub fn test_with_opts(opts: TestOpts) -> Result<(), CliError> {
    let mut stdout = std::io::stdout();
    match run_tests_with_opts(&opts, &mut stdout) {
        Ok(summary) => {
            if summary.failed() > 0 {
                if opts.json {
                    Err(CliError::SilentExit(1))
                } else {
                    Err(CliError::Message(format!(
                        "{} test(s) failed",
                        summary.failed()
                    )))
                }
            } else {
                Ok(())
            }
        }
        Err(msg) => {
            if opts.json {
                println!("{}", format_test_json_error(&msg));
                Err(CliError::SilentExit(1))
            } else {
                Err(CliError::Message(msg))
            }
        }
    }
}

#[cfg(test)]
pub fn test(path: PathBuf) -> Result<(), String> {
    test_with_opts(TestOpts {
        path,
        ..TestOpts::default()
    })
    .map_err(|e| e.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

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
val :: Int | String = if true do 10 else "ten" end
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

    #[test]
    fn mixed_regular_and_macro_synthesized_tests_fail_with_cache_dir_and_no_cache() {
        let base = std::env::temp_dir().join(format!(
            "kk_test_mixed_macro_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(&base).unwrap();

        let cache_dir = base.join("cache");
        let test_file = base.join("mixed_macro_test.kk");
        fs::write(
            &test_file,
            r#"
macro def-failing-test = [name] -> quote ($name = () -> assert-eq 1 2)

test-ok = () -> assert-eq 2 2
def-failing-test test-macro-fail
"#,
        )
        .unwrap();

        // 1. With `--cache-dir` enabled (default caching path), macro-generated
        //    `test-macro-fail` must NOT be silently skipped even though `test-ok` exists.
        let mut out_cached = Vec::new();
        let cached_summary = run_tests_with_opts(
            &TestOpts {
                path: test_file.clone(),
                cache_dir: Some(cache_dir.clone()),
                no_cache: false,
                ..TestOpts::default()
            },
            &mut out_cached,
        )
        .expect("runner should return summary");
        assert_eq!(
            cached_summary.passed(),
            1,
            "expected test-ok to pass under --cache-dir: {:?}",
            cached_summary.cases
        );
        assert_eq!(
            cached_summary.failed(),
            1,
            "expected macro-generated test-macro-fail to fail under --cache-dir: {:?}",
            cached_summary.cases
        );
        assert!(
            cached_summary
                .cases
                .iter()
                .any(|c| c.name.ends_with("::test-macro-fail") && !c.passed),
            "missing failing test-macro-fail case: {:?}",
            cached_summary.cases
        );

        // 2. With `--no-cache`, identical result: 1 passed, 1 failed.
        let mut out_nocache = Vec::new();
        let nocache_summary = run_tests_with_opts(
            &TestOpts {
                path: test_file.clone(),
                cache_dir: None,
                no_cache: true,
                ..TestOpts::default()
            },
            &mut out_nocache,
        )
        .expect("runner should return summary");
        assert_eq!(nocache_summary.passed(), 1, "cases: {:?}", nocache_summary.cases);
        assert_eq!(nocache_summary.failed(), 1, "cases: {:?}", nocache_summary.cases);
        assert!(
            nocache_summary
                .cases
                .iter()
                .any(|c| c.name.ends_with("::test-macro-fail") && !c.passed),
            "missing failing test-macro-fail case under --no-cache: {:?}",
            nocache_summary.cases
        );

        // 3. Cached single-pass typecheck still catches type errors in wrapped multi-test files.
        let bad_file = base.join("bad_cached_test.kk");
        fs::write(
            &bad_file,
            "test-good = () -> assert-eq 1 1\ntest-bad = () -> 1 + \"oops\"\n",
        )
        .unwrap();
        let mut out_bad = Vec::new();
        let bad_summary = run_tests_with_opts(
            &TestOpts {
                path: bad_file,
                cache_dir: Some(cache_dir),
                no_cache: false,
                ..TestOpts::default()
            },
            &mut out_bad,
        )
        .expect("runner should report type error case");
        assert_eq!(bad_summary.failed(), 1, "cases: {:?}", bad_summary.cases);
        assert!(
            bad_summary.cases[0]
                .detail
                .as_deref()
                .unwrap_or("")
                .contains("Type mismatch"),
            "expected Type mismatch detail, got: {:?}",
            bad_summary.cases
        );

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn audit_r1_cached_filtered_out_skips_non_callable_test_bindings_and_rejects_conflicting_cache_flags()
    {
        let base = std::env::temp_dir().join(format!(
            "kk_test_audit_r1_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base);
        let cache_dir = base.join("cache");
        let standalone_dir = base.join("plain_dir");
        fs::create_dir_all(&cache_dir).unwrap();
        fs::create_dir_all(&standalone_dir).unwrap();

        // [A-LOW-4] File with a non-callable `test-fixture = 42` plus callable `test-alpha`:
        // cold (`--no-cache`), first cached, and warm cached `-k alpha` runs must all report
        // `filtered_out == 0`.
        let file_one = standalone_dir.join("fixture_only_alpha.kk");
        fs::write(
            &file_one,
            "test-fixture = 42\ntest-alpha = () -> assert-eq 1 1\n",
        )
        .unwrap();

        let mut out_cold = Vec::new();
        let cold = run_tests_with_opts(
            &TestOpts {
                path: file_one.clone(),
                filter: Some("alpha".to_string()),
                no_cache: true,
                cache_dir: None,
                ..TestOpts::default()
            },
            &mut out_cold,
        )
        .expect("cold filtered test run");
        assert_eq!(cold.passed(), 1);
        assert_eq!(cold.filtered_out, 0);

        let mut out_fill = Vec::new();
        let fill = run_tests_with_opts(
            &TestOpts {
                path: file_one.clone(),
                filter: Some("alpha".to_string()),
                no_cache: false,
                cache_dir: Some(cache_dir.clone()),
                ..TestOpts::default()
            },
            &mut out_fill,
        )
        .expect("cache-populating filtered test run");
        assert_eq!(fill.passed(), 1);
        assert_eq!(fill.filtered_out, 0);

        let mut out_warm = Vec::new();
        let warm = run_tests_with_opts(
            &TestOpts {
                path: file_one.clone(),
                filter: Some("alpha".to_string()),
                no_cache: false,
                cache_dir: Some(cache_dir.clone()),
                ..TestOpts::default()
            },
            &mut out_warm,
        )
        .expect("warm cached filtered test run");
        assert_eq!(warm.passed(), 1);
        assert_eq!(
            warm.cases.iter().filter(|c| c.cached).count(),
            1,
            "expected warm run to hit verdict cache"
        );
        assert_eq!(
            warm.filtered_out, cold.filtered_out,
            "warm cached filtered_out must match cold run (0, ignoring non-callable test-fixture)"
        );

        // Also verify when a second callable test IS filtered out alongside a non-callable fixture:
        // both cold and warm runs report filtered_out == 1 (counting test-beta, not test-fixture).
        let file_two = standalone_dir.join("fixture_plus_two.kk");
        fs::write(
            &file_two,
            "test-fixture = 42\ntest-alpha = () -> assert-eq 1 1\ntest-beta = () -> assert-eq 2 2\n",
        )
        .unwrap();

        let mut out_two_cold = Vec::new();
        let two_cold = run_tests_with_opts(
            &TestOpts {
                path: file_two.clone(),
                filter: Some("alpha".to_string()),
                no_cache: true,
                cache_dir: None,
                ..TestOpts::default()
            },
            &mut out_two_cold,
        )
        .expect("cold two-test run");
        assert_eq!(two_cold.passed(), 1);
        assert_eq!(two_cold.filtered_out, 1);

        let mut out_two_fill = Vec::new();
        let _ = run_tests_with_opts(
            &TestOpts {
                path: file_two.clone(),
                filter: Some("alpha".to_string()),
                no_cache: false,
                cache_dir: Some(cache_dir.clone()),
                ..TestOpts::default()
            },
            &mut out_two_fill,
        )
        .expect("fill two-test run");

        let mut out_two_warm = Vec::new();
        let two_warm = run_tests_with_opts(
            &TestOpts {
                path: file_two.clone(),
                filter: Some("alpha".to_string()),
                no_cache: false,
                cache_dir: Some(cache_dir.clone()),
                ..TestOpts::default()
            },
            &mut out_two_warm,
        )
        .expect("warm two-test run");
        assert_eq!(two_warm.passed(), 1);
        assert_eq!(two_warm.cases.iter().filter(|c| c.cached).count(), 1);
        assert_eq!(two_warm.filtered_out, two_cold.filtered_out);

        // [A-LOW-5] `test_with_opts` must fail closed on `no_cache: true` + `cache_dir: Some(...)`
        // for both a standalone file and a non-package directory.
        for (label, target) in [
            ("standalone file", file_one.clone()),
            ("non-package dir", standalone_dir.clone()),
        ] {
            let err = test_with_opts(TestOpts {
                path: target,
                no_cache: true,
                cache_dir: Some(cache_dir.clone()),
                ..TestOpts::default()
            })
            .expect_err(&format!(
                "A-LOW-5 `{}` must reject conflicting no_cache + cache_dir",
                label
            ))
            .to_string();
            assert!(
                err.contains("Cannot combine `--cache-dir` with `--no-cache`"),
                "unexpected conflict error for `{}`: {}",
                label,
                err
            );
        }

        let _ = fs::remove_dir_all(&base);
    }
}
