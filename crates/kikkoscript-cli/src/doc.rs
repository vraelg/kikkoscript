//! `kk doc` — Markdown API documentation generator for KikkoScript files and
//! packages.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    sync::Arc,
};

use kikkoscript::{
    extract_module_doc, extract_module_doc_in_module, extract_referenced_modules,
    render_module_markdown, render_package_markdown, Edition, Module, ModuleDoc, Source,
};

use crate::{
    cli::DocOpts,
    deps::{self, KeyBasePolicy, ResolveOptions},
    manifest::{Manifest, WorkspaceContext, WorkspaceMember},
    SOURCE,
};

/// Extracts module names referenced by `source` via `use <mod>...` or
/// `<mod>.<member>` (excluding built-in `std`).
pub(crate) fn referenced_module_names(source: &Arc<Source>) -> BTreeSet<String> {
    extract_referenced_modules(source)
}

fn collect_module_referenced_names(m: &Module, out: &mut BTreeSet<String>) {
    out.extend(referenced_module_names(m.source()));
    if !m.is_isolated_scope() {
        for child in m.children() {
            if !child.is_isolated_scope() {
                collect_module_referenced_names(child, out);
            }
        }
    }
}

/// Selects the transitive closure of sibling/dependency modules referenced by
/// `target_source` from `candidates` (excluding `exclude_name` to prevent
/// self-import cycles).
///
/// `[dev-dependencies]` (`is_root_only()`) are only selected when directly
/// referenced by `target_source`, never transitively through `lib` or `src/`
/// sibling modules. External dependencies (`is_isolated_scope()`) already carry
/// their own resolved transitive child graph inside `m.children()` and never
/// pull consumer-local siblings into scope.
pub(crate) fn select_referenced_siblings(
    target_source: &Arc<Source>,
    exclude_name: Option<&str>,
    candidates: &BTreeMap<String, Module>,
) -> Vec<Module> {
    let mut selected: BTreeSet<String> = BTreeSet::new();
    let mut queue: Vec<(String, bool)> = referenced_module_names(target_source)
        .into_iter()
        .map(|name| (name, true))
        .collect();
    while let Some((name, is_direct)) = queue.pop() {
        if exclude_name == Some(name.as_str()) {
            continue;
        }
        let Some(m) = candidates.get(&name) else {
            continue;
        };
        if m.is_root_only() && !is_direct {
            continue;
        }
        if !selected.insert(name) {
            continue;
        }
        if !m.is_isolated_scope() {
            let mut nested_refs = BTreeSet::new();
            collect_module_referenced_names(m, &mut nested_refs);
            for dep in nested_refs {
                if !selected.contains(&dep) && exclude_name != Some(dep.as_str()) {
                    queue.push((dep, false));
                }
            }
        }
    }
    selected
        .into_iter()
        .filter_map(|name| candidates.get(&name).cloned())
        .collect()
}

/// Returns `true` when `file_path` is a test or example source file inside
/// `pkg_root` (`tests/**`, `examples/**`, or `*-test.kk` / `*_test.kk`) that
/// may directly import `[dev-dependencies]`.
pub(crate) fn is_dev_target_file(pkg_root: &Path, file_path: &Path) -> bool {
    if file_path
        .file_stem()
        .and_then(|s| s.to_str())
        .is_some_and(|stem| stem.ends_with("-test") || stem.ends_with("_test"))
    {
        return true;
    }
    let canon_root = fs::canonicalize(pkg_root).unwrap_or_else(|_| pkg_root.to_path_buf());
    let canon_file = fs::canonicalize(file_path).unwrap_or_else(|_| file_path.to_path_buf());
    let Ok(rel) = canon_file.strip_prefix(&canon_root) else {
        return false;
    };
    matches!(
        rel.components().next(),
        Some(std::path::Component::Normal(seg))
            if seg == std::ffi::OsStr::new("tests") || seg == std::ffi::OsStr::new("examples")
    )
}

/// Loads candidate sibling modules (recursively across `src/`, matching
/// `deps::load_target_module` for companion dirs, `mod.kk` dirs, and nested
/// namespace dirs like `src/lib/policy.kk`), `src/lib.kk` (under `"lib"` and
/// package name), `[dependencies]`, and (when `opts.include_dev` is `true`)
/// direct `[dev-dependencies]` for `member`, returning any dependency or lock
/// error.
pub(crate) fn load_workspace_member_candidates(
    ws_ctx: &WorkspaceContext,
    member: &WorkspaceMember,
    opts: &ResolveOptions,
) -> Result<BTreeMap<String, Module>, String> {
    let empty = BTreeMap::new();
    load_workspace_member_candidates_with_overrides(ws_ctx, member, opts, &empty, None)
}

/// Like [`load_workspace_member_candidates`], overlaying in-memory unsaved
/// buffer `overrides` (for `kk lsp`) and optionally excluding `exclude_path`
/// from the scanned `src/` tree to prevent self-import cycles.
pub(crate) fn load_workspace_member_candidates_with_overrides(
    ws_ctx: &WorkspaceContext,
    member: &WorkspaceMember,
    opts: &ResolveOptions,
    overrides: &BTreeMap<PathBuf, Arc<Source>>,
    exclude_path: Option<&Path>,
) -> Result<BTreeMap<String, Module>, String> {
    let mut candidates: BTreeMap<String, Module> = BTreeMap::new();
    let pkg = member.manifest.pkg()?;

    // Always resolve package `[dependencies]` and (when requested) direct
    // `[dev-dependencies]`, even for multi-bin, test-only, or `src/mod.kk`
    // packages without `src/main.kk`/`src/lib.kk`, so `--locked` and checksum
    // verification are unconditionally enforced.
    let (runtime_deps, dev_deps) = deps::resolve_member_dep_modules(ws_ctx, member, opts)?;
    for dep in &runtime_deps {
        if let Some(name) = dep.name() {
            candidates.insert(name, dep.clone());
        }
    }

    // Recursively load hierarchical `src/` modules (companion dirs, `mod.kk`,
    // nested namespace subdirs like `src/lib/policy.kk`, skipping `src/bin/`
    // and test files, rejecting symlinks).
    let (lib_base_opt, src_siblings) =
        deps::load_src_sibling_modules_with_overrides(&member.root, overrides, exclude_path)?;

    if let Some(lib_base) = lib_base_opt {
        let mut lib_children: Vec<Module> = lib_base.children().to_vec();
        let mut seen: BTreeSet<String> = lib_children.iter().filter_map(|c| c.name()).collect();
        for dep in &runtime_deps {
            if let Some(name) = dep.name() {
                if seen.insert(name) {
                    lib_children.push(dep.clone());
                }
            }
        }
        let lib_mod = Module::from_parts(Arc::clone(lib_base.source()), lib_children);
        candidates.insert("lib".to_string(), lib_mod.clone().with_name("lib"));
        let dep_uses_pkg_name = member.manifest.dependencies.contains_key(&pkg.name)
            || (opts.include_dev && member.manifest.dev_dependencies.contains_key(&pkg.name));
        if !dep_uses_pkg_name && pkg.name != "lib" && !candidates.contains_key(&pkg.name) {
            candidates.insert(pkg.name.clone(), lib_mod.with_name(pkg.name.clone()));
        }
    }

    for sib in src_siblings {
        if let Some(name) = sib.name() {
            candidates.entry(name).or_insert(sib);
        }
    }

    if opts.include_dev {
        for dep in dev_deps {
            if let Some(name) = dep.name() {
                candidates.insert(name, dep);
            }
        }
    }

    Ok(candidates)
}

/// Discovered enclosing Umibudo package context for a single `.kk` file
/// (`kk check`, `kk run`, `kk build`, and `kk check --in-package <dir>`).
pub(crate) struct SingleFilePackageContext {
    pub ws_ctx: WorkspaceContext,
    pub member: WorkspaceMember,
    pub edition: Edition,
    pub siblings: Vec<Module>,
}

fn is_package_member_source_file(member: &WorkspaceMember, clean_file: &Path) -> bool {
    let canon_root = fs::canonicalize(&member.root).unwrap_or_else(|_| member.root.clone());
    let canon_file = fs::canonicalize(clean_file).unwrap_or_else(|_| clean_file.to_path_buf());
    if let Ok(rel) = canon_file.strip_prefix(&canon_root) {
        if matches!(
            rel.components().next(),
            Some(std::path::Component::Normal(seg))
                if seg == std::ffi::OsStr::new(SOURCE)
                    || seg == std::ffi::OsStr::new("tests")
                    || seg == std::ffi::OsStr::new("examples")
        ) {
            return true;
        }
    }
    member.manifest.bins.iter().any(|b| {
        let bin_path = member.root.join(&b.path);
        fs::canonicalize(&bin_path)
            .ok()
            .is_some_and(|canon_bin| canon_bin == canon_file)
    })
}

/// Discovers an enclosing Umibudo package for `file_path` (or uses
/// `explicit_pkg_dir` when `--in-package <dir>` is supplied), resolves its
/// sibling `src/` modules + `[dependencies]` (+ `[dev-dependencies]` for test
/// or example files), and returns `Ok(None)` cleanly when no `Umibudo.toml`
/// exists (unless `locked` or `explicit_pkg_dir` is set).
///
/// When `require_member_layout` is `true` (used under `--sandbox` and
/// `--profile pure` when `--locked` is not set), stray standalone files
/// outside `src/`, `tests/`, `examples/`, and declared `[[bin]]` targets do
/// not bind to an unrelated ancestor `Umibudo.toml`, while actual package
/// source files (and any `--locked` invocation) always enforce the enclosing
/// package manifest and lockfile.
#[allow(clippy::too_many_arguments)]
pub(crate) fn discover_single_file_package_context(
    file_path: &Path,
    source: &Arc<Source>,
    explicit_pkg_dir: Option<&Path>,
    package_filter: Option<&str>,
    action: &str,
    allow_fetch: bool,
    locked: bool,
    force_include_dev: bool,
    cache_dir: Option<&Path>,
    key_base_policy: KeyBasePolicy,
    require_member_layout: bool,
) -> Result<Option<SingleFilePackageContext>, String> {
    let clean_file = crate::manifest::strip_trailing_slashes(file_path);
    let ws_ctx = if let Some(pkg_dir) = explicit_pkg_dir {
        let canon_pkg = crate::run::validate_cli_dir("--in-package", pkg_dir)?;
        WorkspaceContext::discover(&canon_pkg)?
    } else {
        let search_dir = clean_file
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        match WorkspaceContext::discover(search_dir) {
            Ok(ws) => ws,
            Err(err) if err == "The manifest file could not be found" => {
                if locked {
                    return Err(format!(
                        "`--locked` requires an Umibudo package with `Umibudo.lock` (none found for '{}')",
                        file_path.display()
                    ));
                }
                return Ok(None);
            }
            Err(err) => return Err(err),
        }
    };

    let member = match ws_ctx.select_single_package(package_filter, action) {
        Ok(m) => m,
        Err(_)
            if explicit_pkg_dir.is_none()
                && package_filter.is_none()
                && !locked
                && ws_ctx.current_manifest.is_virtual_workspace() =>
        {
            return Ok(None);
        }
        Err(err) => return Err(err),
    };

    if require_member_layout
        && explicit_pkg_dir.is_none()
        && !locked
        && !is_package_member_source_file(&member, &clean_file)
    {
        return Ok(None);
    }

    let edition = match member.manifest.pkg()?.edition.as_deref() {
        Some(ed) => Edition::parse(ed).map_err(|e| e.to_string())?,
        None => Edition::default(),
    };
    let include_dev = force_include_dev
        || (explicit_pkg_dir.is_none() && is_dev_target_file(&member.root, &clean_file));
    let resolve_opts = ResolveOptions {
        lock_root: ws_ctx.lock_root.clone(),
        allow_fetch,
        locked,
        verify_lock_if_present: true,
        include_dev,
        cache_dir: cache_dir.map(Path::to_path_buf),
        key_base_policy,
    };

    let empty = BTreeMap::new();
    let exclude_self = Some(clean_file.as_path());
    let mut candidates = load_workspace_member_candidates_with_overrides(
        &ws_ctx,
        &member,
        &resolve_opts,
        &empty,
        exclude_self,
    )?;

    // Also include direct local sibling `.kk` files next to `file_path` when
    // `file_path` lives inside `member.root` outside `src/` (e.g.
    // `src/bin/beta/main.kk` + `src/bin/beta/helper.kk`, `src/lib/policy.kk`
    // + `src/lib/util.kk`, or bare `kk check main.kk` run from CWD).
    if explicit_pkg_dir.is_none() {
        let parent_dir = clean_file
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        let canon_member =
            fs::canonicalize(&member.root).unwrap_or_else(|_| member.root.clone());
        let canon_parent =
            fs::canonicalize(parent_dir).unwrap_or_else(|_| parent_dir.to_path_buf());
        let canon_src = fs::canonicalize(member.root.join(SOURCE))
            .unwrap_or_else(|_| member.root.join(SOURCE));
        if canon_parent.starts_with(&canon_member) && canon_parent != canon_src {
            let local = load_candidate_sibling_modules(parent_dir, None, &empty, exclude_self);
            for (name, m) in local {
                candidates.entry(name).or_insert(m);
            }
        }
    }

    // Path-based self-exclusion (`exclude_self`) already excluded `clean_file`
    // from both `src/` and local sibling candidates, so pass `None` for
    // `exclude_name` to allow e.g. `src/bin/foo.kk`, `examples/foo.kk`, or
    // `tests/foo.kk` in package `foo` to import `use foo.{ ... }`.
    let siblings = select_referenced_siblings(source, None, &candidates);

    Ok(Some(SingleFilePackageContext {
        ws_ctx,
        member,
        edition,
        siblings,
    }))
}

const MAX_DOC_SOURCE_BYTES: usize = 4 * 1024 * 1024;
const MAX_SIBLING_DIR_ENTRIES: usize = 512;
const MAX_SIBLING_KK_FILES: usize = 64;

fn canonicalize_path_for_exclude(path: &Path) -> PathBuf {
    let clean = crate::manifest::strip_trailing_slashes(path);
    if let Ok(canon) = fs::canonicalize(&clean) {
        return canon;
    }
    if let (Some(parent), Some(name)) = (clean.parent(), clean.file_name()) {
        let parent_dir = if parent.as_os_str().is_empty() {
            Path::new(".")
        } else {
            parent
        };
        if let Ok(canon_parent) = fs::canonicalize(parent_dir) {
            return canon_parent.join(name);
        }
    }
    clean
}

/// Loads available sibling modules in `dir` (non-symlink `.kk` files, capped in
/// entry scan count, loaded file count, and per-file bytes) plus any offline
/// Umibudo package `src/` modules and `[dependencies]` when `pkg_context` is
/// provided (supporting multi-bin packages without `src/main.kk`/`src/lib.kk`
/// and nested `src/<subdir>/*.kk` modules).
///
/// When `exclude_file` is `Some(path)`, any disk or in-memory override file
/// whose canonical path matches `path` is excluded to prevent self-import
/// cycles without blocking same-stem package imports such as `src/bin/foo.kk`
/// importing package `foo` (`src/lib.kk`).
pub(crate) fn load_candidate_sibling_modules(
    dir: &Path,
    pkg_context: Option<(&Path, &Manifest)>,
    overrides: &BTreeMap<PathBuf, Arc<Source>>,
    exclude_file: Option<&Path>,
) -> BTreeMap<String, Module> {
    let mut candidates: BTreeMap<String, Module> = BTreeMap::new();
    let canon_exclude: Option<PathBuf> = exclude_file.map(canonicalize_path_for_exclude);
    let is_excluded = |p: &Path| -> bool {
        let Some(ref ex) = canon_exclude else {
            return false;
        };
        canonicalize_path_for_exclude(p) == *ex
    };

    if let Some((root, manifest)) = pkg_context {
        if let Ok(pkg) = manifest.pkg() {
            let member = WorkspaceMember {
                name: pkg.name.clone(),
                root: root.to_path_buf(),
                manifest: manifest.clone(),
            };
            let ws_ctx = WorkspaceContext {
                lock_root: root.to_path_buf(),
                current_root: root.to_path_buf(),
                current_manifest: manifest.clone(),
                is_workspace: false,
                members: vec![member.clone()],
            };
            let resolve_opts = ResolveOptions {
                lock_root: root.to_path_buf(),
                allow_fetch: false,
                locked: false,
                verify_lock_if_present: true,
                include_dev: false,
                cache_dir: None,
                key_base_policy: KeyBasePolicy::Strict,
            };
            if let Ok(ws_cands) = load_workspace_member_candidates_with_overrides(
                &ws_ctx,
                &member,
                &resolve_opts,
                overrides,
                exclude_file,
            ) {
                candidates.extend(ws_cands);
            } else if let Ok((lib_opt, src_sibs)) =
                deps::load_src_sibling_modules_with_overrides(root, overrides, exclude_file)
            {
                if let Some(lib_mod) = lib_opt {
                    candidates.insert("lib".to_string(), lib_mod.clone().with_name("lib"));
                    if pkg.name != "lib" {
                        candidates.insert(pkg.name.clone(), lib_mod.with_name(pkg.name.clone()));
                    }
                }
                for sib in src_sibs {
                    if let Some(name) = sib.name() {
                        candidates.entry(name).or_insert(sib);
                    }
                }
            }
        }
    }

    if let Ok(entries) = fs::read_dir(dir) {
        let mut paths: Vec<PathBuf> = entries
            .take(MAX_SIBLING_DIR_ENTRIES)
            .flatten()
            .map(|e| e.path())
            .collect();
        paths.sort();
        let mut loaded_count = 0usize;
        for p in paths {
            if loaded_count >= MAX_SIBLING_KK_FILES {
                break;
            }
            if p.extension().and_then(|e| e.to_str()) != Some("kk") {
                continue;
            }
            if is_excluded(&p) {
                continue;
            }
            let Some(stem) = p.file_stem().and_then(|s| s.to_str()) else {
                continue;
            };
            if stem == "main" || stem.ends_with("-test") || stem.ends_with("_test") {
                continue;
            }
            let src = if let Some(ov) = overrides.get(&p) {
                Arc::clone(ov)
            } else if let Ok(contents) = crate::manifest::read_regular_utf8_nofollow_bounded(
                &p,
                MAX_DOC_SOURCE_BYTES,
            ) {
                Source::named(&contents, &p.display().to_string())
            } else {
                continue;
            };
            loaded_count += 1;
            candidates
                .entry(stem.to_string())
                .or_insert_with(|| Module::from_parts(src, Vec::new()).with_name(stem));
        }
    }

    // Apply in-memory overrides directly in `dir` (not already folded into `src/`).
    let norm_dir = if dir.as_os_str().is_empty() {
        Path::new(".")
    } else {
        dir
    };
    for (p, src) in overrides {
        if is_excluded(p) {
            continue;
        }
        let p_parent = p
            .parent()
            .filter(|parent| !parent.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        if p_parent == norm_dir {
            if let Some(stem) = p.file_stem().and_then(|s| s.to_str()) {
                if stem != "main" {
                    candidates
                        .entry(stem.to_string())
                        .and_modify(|existing| {
                            if existing.children().is_empty() {
                                *existing =
                                    Module::from_parts(Arc::clone(src), Vec::new()).with_name(stem);
                            }
                        })
                        .or_insert_with(|| {
                            Module::from_parts(Arc::clone(src), Vec::new()).with_name(stem)
                        });
                }
            }
        }
    }

    candidates
}

/// Collects `.kk` source files from `target` (either a single file or a
/// directory tree, skipping symlinks, hidden directories, `target`, and
/// `result` directories).
fn collect_kk_files(target: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    crate::fs_walk::collect_target_files(
        target,
        "document",
        &crate::fs_walk::WalkOptions {
            extensions: &["kk"],
            suffixes: None,
            skip_dirs: &["target", "result"],
            skip_hidden_dirs: true,
            reject_symlinks: false,
            ignore_stat_errors: true,
        },
        out,
    )
}

fn render_manifest_metadata_markdown(manifest: &Manifest) -> String {
    let mut out = String::new();
    if let Some(ref host) = manifest.host {
        out.push_str("## Host Crate Integration (`[host]`)\n\n");
        out.push_str(&format!("- Rust crate: `{}`\n", host.crate_name));
        if let Some(ref ver) = host.version {
            out.push_str(&format!("- Version: `{}`\n", ver));
        }
        if let Some(ref feat) = host.feature {
            out.push_str(&format!("- Cargo feature: `{}`\n", feat));
        }
        if let Some(ref shim) = host.shim {
            out.push_str(&format!("- Shim entrypoint: `{}`\n", shim));
        }
        out.push('\n');
    }
    if let Some(ref eff) = manifest.effects {
        if !eff.requires.is_empty() || !eff.provides.is_empty() {
            out.push_str("## Declared Effects (`[effects]`)\n\n");
            if !eff.requires.is_empty() {
                let reqs: Vec<String> = eff.requires.iter().map(|e| format!("`{}`", e)).collect();
                out.push_str(&format!("- Requires: {}\n", reqs.join(", ")));
            }
            if !eff.provides.is_empty() {
                let provs: Vec<String> = eff.provides.iter().map(|e| format!("`{}`", e)).collect();
                out.push_str(&format!("- Provides: {}\n", provs.join(", ")));
            }
            out.push('\n');
        }
    }
    out
}

/// Generates Markdown documentation for `path` (a single `.kk` file or a
/// package/directory) and returns the rendered Markdown string.
#[cfg(test)]
pub fn generate_markdown(path: &Path) -> Result<String, String> {
    generate_markdown_with_package(path, None)
}

pub fn generate_markdown_with_package(
    path: &Path,
    package: Option<&str>,
) -> Result<String, String> {
    let clean_path = crate::manifest::strip_trailing_slashes(path);
    let path_meta = fs::symlink_metadata(&clean_path)
        .map_err(|_| format!("Path '{}' does not exist", path.display()))?;
    if path_meta.file_type().is_symlink() {
        return Err(format!(
            "Refusing to document symlink '{}' directly",
            path.display()
        ));
    }

    let resolved_pkg: Option<(WorkspaceContext, WorkspaceMember)> = if path_meta.is_dir() {
        match WorkspaceContext::discover(&clean_path) {
            Ok(ws_ctx) => {
                let member = ws_ctx.select_single_package(package, "kk doc")?;
                Some((ws_ctx, member))
            }
            Err(err) if package.is_none() && err == "The manifest file could not be found" => None,
            Err(err) => return Err(err),
        }
    } else {
        if package.is_some() {
            return Err(
                "`-p` / `--package` can only be used on a package or workspace directory"
                    .to_string(),
            );
        }
        let parent = clean_path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        match WorkspaceContext::discover(parent) {
            Ok(ws_ctx) => match ws_ctx.select_single_package(None, "kk doc") {
                Ok(member) => Some((ws_ctx, member)),
                Err(_) => None,
            },
            Err(err) if err == "The manifest file could not be found" => None,
            Err(err) => return Err(err),
        }
    };

    let (target_path, resolved_manifest, pkg_candidates) =
        if let Some((ref ws_ctx, ref member)) = resolved_pkg {
            let doc_resolve_opts = ResolveOptions {
                lock_root: ws_ctx.lock_root.clone(),
                allow_fetch: false,
                locked: false,
                verify_lock_if_present: true,
                include_dev: false,
                cache_dir: None,
                key_base_policy: KeyBasePolicy::Strict,
            };
            let empty_overrides = BTreeMap::new();
            let cands = if path_meta.is_dir() {
                load_workspace_member_candidates(ws_ctx, member, &doc_resolve_opts)?
            } else {
                load_workspace_member_candidates_with_overrides(
                    ws_ctx,
                    member,
                    &doc_resolve_opts,
                    &empty_overrides,
                    Some(&clean_path),
                )?
            };
            let doc_target = if path_meta.is_dir() {
                member.root.join(SOURCE)
            } else {
                clean_path.clone()
            };
            (doc_target, Some(member.manifest.clone()), Some(cands))
        } else {
            (clean_path.clone(), None, None)
        };

    let mut files = Vec::new();
    collect_kk_files(&target_path, &mut files)?;
    if path_meta.is_dir() && resolved_pkg.is_some() {
        files.retain(|f| {
            f.file_stem()
                .and_then(|s| s.to_str())
                .is_none_or(|stem| !stem.ends_with("-test") && !stem.ends_with("_test"))
        });
    }
    if files.is_empty() {
        return Err(format!(
            "No `.kk` source files found under '{}'",
            target_path.display()
        ));
    }

    let empty_overrides = BTreeMap::new();
    let mut dir_cache: BTreeMap<PathBuf, BTreeMap<String, Module>> = BTreeMap::new();

    let mut modules: Vec<ModuleDoc> = Vec::with_capacity(files.len());
    for file in &files {
        let contents =
            crate::manifest::read_regular_utf8_nofollow_bounded(file, MAX_DOC_SOURCE_BYTES)
                .map_err(|e| format!("Could not read '{}': {}", file.display(), e))?;
        let display_path = file.display().to_string();
        let src = Source::named(&contents, &display_path);
        let parent_dir = file
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."))
            .to_path_buf();
        let is_under_src_bin = resolved_pkg.as_ref().is_some_and(|(_, m)| {
            let src_bin = m.root.join(SOURCE).join("bin");
            let canon_bin = fs::canonicalize(&src_bin).unwrap_or(src_bin);
            let canon_f = fs::canonicalize(file).unwrap_or_else(|_| file.clone());
            canon_f.starts_with(&canon_bin)
        });
        let siblings = if !path_meta.is_dir() || is_under_src_bin {
            let mut merged = pkg_candidates.clone().unwrap_or_default();
            for (k, v) in load_candidate_sibling_modules(
                &parent_dir,
                None,
                &empty_overrides,
                Some(file),
            ) {
                merged.entry(k).or_insert(v);
            }
            select_referenced_siblings(&src, None, &merged)
        } else {
            let candidates = dir_cache.entry(parent_dir.clone()).or_insert_with(|| {
                let mut merged = pkg_candidates.clone().unwrap_or_default();
                for (k, v) in
                    load_candidate_sibling_modules(&parent_dir, None, &empty_overrides, None)
                {
                    merged.entry(k).or_insert(v);
                }
                merged
            });
            let self_stem = file.file_stem().and_then(|s| s.to_str());
            select_referenced_siblings(&src, self_stem, candidates)
        };
        let doc = if siblings.is_empty() {
            extract_module_doc(src)
        } else {
            let mod_tree = Module::from_parts(src, siblings);
            extract_module_doc_in_module(&mod_tree)
        };
        if !doc.diagnostics.is_empty() {
            let first = &doc.diagnostics[0];
            return Err(format!(
                "Static error in '{}' at {}:{}: {}",
                display_path,
                first.range.start_line.saturating_add(1),
                first.range.start_col.saturating_add(1),
                first.message
            ));
        }
        modules.push(doc);
    }

    let mut body = if modules.len() == 1 {
        render_module_markdown(&modules[0])
    } else {
        let pkg_title = resolved_manifest
            .as_ref()
            .and_then(|m| m.package.as_ref().map(|p| p.name.as_str()))
            .or_else(|| {
                target_path
                    .file_name()
                    .and_then(|n| n.to_str())
                    .filter(|s| !s.is_empty())
            })
            .unwrap_or("KikkoScript Package");
        render_package_markdown(pkg_title, &modules)
    };

    if let Some(ref m) = resolved_manifest {
        let meta_md = render_manifest_metadata_markdown(m);
        if !meta_md.is_empty() {
            if !body.ends_with('\n') {
                body.push('\n');
            }
            body.push('\n');
            body.push_str(&meta_md);
        }
    }

    Ok(body)
}

/// CLI entrypoint for `kk doc [-p PKG] [--output FILE] [PATH]`.
pub fn doc_with_opts(opts: DocOpts) -> Result<(), String> {
    let markdown = generate_markdown_with_package(&opts.path, opts.package.as_deref())?;
    match opts.output {
        Some(out_path) => {
            if let Some(parent) = out_path.parent() {
                if !parent.as_os_str().is_empty() {
                    fs::create_dir_all(parent).map_err(|e| {
                        format!(
                            "Could not create output directory '{}': {}",
                            parent.display(),
                            e
                        )
                    })?;
                }
            }
            crate::manifest::write_bytes_atomic_excl(&out_path, markdown.as_bytes(), false)?;
            Ok(())
        }
        None => {
            let rendered = kikkoscript::docgen::render_markdown_ansi(
                &markdown,
                crate::status::stdout_color_enabled(),
            );
            print!("{}", rendered);
            Ok(())
        }
    }
}

/// Legacy single-path helper used by unit tests.
#[cfg(test)]
pub fn doc(path: PathBuf, output: Option<PathBuf>) -> Result<(), String> {
    doc_with_opts(DocOpts {
        path,
        output,
        package: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use kikkoscript::doctest::run_markdown_doctests;

    #[test]
    fn generates_markdown_with_doc_comments_signatures_and_modules() {
        let src = r#";;;; Networking helpers for validated TCP ports.

;; Regular Lisp line comment (must NOT appear as doc text).

;;; Algebraic effect for reading configuration keys.
effect Ask-Config

;;; Renderable values.
trait Show[a] = do
    show :: a -> String
end

;;; Validated TCP port module.
net = module do
    @pub { Port, make, raw }
    ;;; Validated TCP port in `1..=65535`.
    opaque record Port = { value :: Int } where p -> p.value >= 1 and p.value <= 65535

    ;;; Constructs a validated `Port`.
    make :: Int -> Port can Condition
    make = n -> Port { value = n }

    ;;; Unwraps a validated `Port` back to `Int`.
    raw :: Port -> Int can ()
    raw = p -> p.value
end

;;; Doubles an integer.
;;;
;;; ```kk
;;; assert-eq (21 * 2) 42
;;; ```
double = n -> n * 2
"#;
        let mod_doc = extract_module_doc(Source::named(src, "src/net.kk"));
        assert!(
            mod_doc.diagnostics.is_empty(),
            "expected zero diagnostics, got {:?}",
            mod_doc.diagnostics
        );
        let md = render_module_markdown(&mod_doc);
        assert!(md.contains("# net"), "missing module title:\n{}", md);
        assert!(
            md.contains("Networking helpers for validated TCP ports."),
            "missing module intro:\n{}",
            md
        );
        assert!(
            md.contains("| `double` | Function | `Int -> Int` |"),
            "missing inferred signature table row:\n{}",
            md
        );
        assert!(
            md.contains("### `net`") && md.contains("#### `net.make`"),
            "missing nested module docs:\n{}",
            md
        );
        assert!(
            md.contains("opaque record Port") && !md.contains("value :: Int"),
            "opaque record must render only its public header without leaking private fields:\n{}",
            md
        );
        assert!(
            md.contains("Constructs a validated `Port`."),
            "missing attached member doc comment:\n{}",
            md
        );
        assert!(
            md.contains("net.raw :: Port -> Int"),
            "missing pure Design 3 signature:\n{}",
            md
        );
        assert!(
            md.contains("net.make :: Int -> Port can Condition"),
            "missing effectful Design 3 signature:\n{}",
            md
        );
        assert!(
            !md.contains('!'),
            "generated Markdown must not contain exclamation marks:\n{}",
            md
        );

        // Fenced `kk` examples preserved in generated Markdown execute cleanly via doctests.
        let results = run_markdown_doctests("net.md", &md);
        let ran: Vec<_> = results.iter().filter(|r| !r.is_ignored()).collect();
        assert_eq!(ran.len(), 1, "expected 1 executed doctest: {:?}", results);
        assert!(
            ran[0].is_passed(),
            "expected doctest in generated markdown to pass: {:?}",
            results
        );
    }

    #[test]
    fn generates_docs_for_directory_and_writes_output_file() {
        let base = std::env::temp_dir().join(format!(
            "kk_doc_test_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(base.join("src")).unwrap();
        fs::write(
            base.join("src/a.kk"),
            ";;;; Alpha helpers.\n\n;;; Adds one.\nadd-one = n -> n + 1\n",
        )
        .unwrap();
        fs::write(
            base.join("src/b.kk"),
            ";;;; Beta helpers.\n\n;;; Greets a name.\ngreet = name -> \"hi \" ~ name\n",
        )
        .unwrap();

        let out_file = base.join("docs/out.md");
        doc(base.join("src"), Some(out_file.clone())).unwrap();
        let written = fs::read_to_string(&out_file).unwrap();
        assert!(written.contains("## Module `a`"), "got:\n{}", written);
        assert!(written.contains("## Module `b`"), "got:\n{}", written);
        assert!(written.contains("add-one :: Int -> Int"), "got:\n{}", written);
        assert!(written.contains("greet :: String -> String"), "got:\n{}", written);

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn smoke_test_kk_doc_output_runs_cleanly_through_kk_test_and_skips_symlinks() {
        let base = std::env::temp_dir().join(format!(
            "kk_doc_smoke_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base);
        let src_dir = base.join("pkg/src");
        fs::create_dir_all(&src_dir).unwrap();

        let outside_file = base.join("secret_outside.kk");
        fs::write(&outside_file, "secret-leak = 999\n").unwrap();

        fs::write(
            src_dir.join("ports.kk"),
            r#";;;; Port validation utilities.

;;; Algebraic config lookup effect.
effect Ask-Config

;;; Validated port module.
net = module do
    ;;; TCP port in 1..65535.
    opaque record Port = { value :: Int } where p -> p.value >= 1 and p.value <= 65535

    @pub { Port, make, raw }

    ;;; Constructs a validated `Port`.
    make :: Int -> Port can Condition
    make = n -> Port { value = n }

    ;;; Extracts the raw integer port.
    raw :: Port -> Int can ()
    raw = p -> p.value
end

;;; Computes a fallback port from a default offset.
;;;
;;; ```kk
;;; assert-eq (8000 + 80) 8080
;;; ```
;;;
;;; Adding a string to an integer fails statically:
;;;
;;; ```kk,compile_fail
;;; 8000 + "nope"
;;; ```
offset-port = base delta -> base + delta
"#,
        )
        .unwrap();

        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;
            // Symlinked file pointing outside the package and cyclic directory symlink.
            symlink(&outside_file, src_dir.join("linked_secret.kk")).unwrap();
            symlink(&src_dir, src_dir.join("loop_dir")).unwrap();

            // Direct symlink target must be rejected cleanly.
            let direct_err = doc(src_dir.join("linked_secret.kk"), None);
            assert!(
                direct_err.is_err(),
                "expected direct symlink to be refused, got {:?}",
                direct_err
            );
        }

        // 1. Run real `kk doc --output <md> <dir>` entrypoint.
        let out_md = base.join("generated/api.md");
        doc(base.join("pkg"), Some(out_md.clone())).unwrap();
        let md = fs::read_to_string(&out_md).unwrap();

        assert!(md.contains("```kk,ignore"), "expected kk,ignore signature fences:\n{}", md);
        assert!(
            md.contains("offset-port :: Num[a] => a -> a -> a"),
            "expected polymorphic inferred signature, got:\n{}",
            md
        );
        assert!(md.contains("net.raw :: Port -> Int"), "got:\n{}", md);
        assert!(md.contains("net.make :: Int -> Port can Condition"), "got:\n{}", md);
        assert!(
            !md.contains("__contract_") && !md.contains("__impl_"),
            "synthetic compiler fields must not leak into kk doc output:\n{}",
            md
        );
        assert!(
            !md.contains("secret-leak"),
            "symlinked outside file must be skipped:\n{}",
            md
        );

        // 2. Run real `kk test <generated.md>` entrypoint directly on the generated Markdown.
        crate::test::test(out_md.clone()).expect("kk test must pass on kk doc generated Markdown");

        // 3. Also verify exact executed vs. ignored doctest counts.
        let results = run_markdown_doctests("api.md", &md);
        let ignored_count = results.iter().filter(|r| r.is_ignored()).count();
        let executed: Vec<_> = results.iter().filter(|r| !r.is_ignored()).collect();
        assert!(
            ignored_count >= 4,
            "expected signature fences to be marked kk,ignore, got {:?}",
            results
        );
        assert_eq!(
            executed.len(),
            2,
            "expected 2 live doctests (normal + compile_fail), got {:?}",
            results
        );
        assert!(
            executed.iter().all(|r| r.is_passed()),
            "expected all live doctests to pass, got {:?}",
            executed
        );

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn doc_respects_pub_visibility_and_resolves_multi_file_siblings() {
        let base = std::env::temp_dir().join(format!("kk_doc_pub_multi_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let src_dir = base.join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            base.join("Umibudo.toml"),
            "[package]\nname = \"doc-demo\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        )
        .unwrap();
        fs::write(
            src_dir.join("util.kk"),
            ";;;; Utility module.\n\n@pub { twice }\n\nsecret-util = x -> x * 99\n\n;;; Doubles an integer.\ntwice :: Int -> Int\ntwice = x -> x * 2\n",
        )
        .unwrap();
        fs::write(
            src_dir.join("math.kk"),
            ";;;; Math module.\n\nuse util.{ twice }\n\n@pub { quad, ops }\n\ninternal-quad = x -> twice (twice x)\n\n;;; Multiplies by four.\nquad :: Int -> Int\nquad = x -> internal-quad x\n\n;;; Nested module with @pub.\nops = module do\n    @pub { bump }\n    hidden-inc = n -> n + 1\n    ;;; Increments `n`.\n    bump :: Int -> Int\n    bump = n -> hidden-inc n\nend\n",
        )
        .unwrap();

        let md = generate_markdown(&base).expect("multi-file kk doc must succeed");
        assert!(md.contains("twice :: Int -> Int"), "missing twice:\n{}", md);
        assert!(md.contains("quad :: Int -> Int"), "missing quad:\n{}", md);
        assert!(md.contains("ops.bump :: Int -> Int"), "missing ops.bump:\n{}", md);
        assert!(!md.contains("secret-util"), "private util leaked:\n{}", md);
        assert!(!md.contains("internal-quad"), "private math fn leaked:\n{}", md);
        assert!(!md.contains("hidden-inc"), "private mod member leaked:\n{}", md);

        let _ = fs::remove_dir_all(&base);
    }
}
