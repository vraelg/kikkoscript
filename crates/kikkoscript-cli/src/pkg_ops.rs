//! Umibudo Cargo-parity package operations:
//! - `kk init` — non-destructively initialize an existing directory as a package
//! - `kk add` — add a path or commit-pinned git dependency (resolving `--ref` to 40-hex SHA)
//! - `kk update` — advance pinned git dependencies to a fresh 40-hex SHA and refresh `Umibudo.lock`
//! - `kk tree` — print deterministic ASCII dependency tree with `(*)` dedup markers and `[dev-dependencies]`
//! - `kk clean` — safely remove `.umibudo/cache/` (and optionally `.umibudo/deps/`) refusing symlinks

use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsStr,
    fs::{self, OpenOptions},
    io::Write,
    path::{Path, PathBuf},
};

use crate::{
    cache::{CACHE_SUBDIR, UMIBUDO_DIR},
    cli::{AddOpts, CleanOpts, InitOpts, TreeOpts, UpdateOpts},
    deps::{self, DepTreeNode, LockedPackage, Lockfile, ResolveOptions, DEPS_CACHE_REL, LOCKFILE},
    manifest::{
        is_valid_dep_name, is_valid_git_rev, strip_trailing_slashes, validate_git_url,
        verify_no_symlink_components_under, verify_relative_path_no_symlinks, DependencySpec,
        Manifest, WorkspaceContext,
    },
    status::{Kind, Status},
    ENTRYPOINT, MANIFEST, SOURCE,
};

fn create_new_if_absent(path: &Path, content: &str) -> Result<(), String> {
    match OpenOptions::new().write(true).create_new(true).open(path) {
        Ok(mut f) => f
            .write_all(content.as_bytes())
            .map_err(|e| format!("Could not write `{}`: {}", path.display(), e)),
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => Ok(()),
        Err(e) => Err(format!("Could not create `{}`: {}", path.display(), e)),
    }
}

/// Implements `kk init [--lib] [--name NAME] [PATH]`.
pub fn init(opts: InitOpts) -> Result<(), String> {
    let dir = strip_trailing_slashes(&opts.path);
    let meta = fs::symlink_metadata(&dir).map_err(|_| {
        format!(
            "Directory '{}' does not exist (use `kk new` to create a new directory)",
            dir.display()
        )
    })?;
    if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
        return Err(format!(
            "Cannot initialize '{}': path must be an existing real directory",
            dir.display()
        ));
    }
    if !dir.is_absolute() {
        let cwd = std::env::current_dir()
            .map_err(|e| format!("Unable to resolve current directory: {}", e))?;
        verify_relative_path_no_symlinks(&cwd, &dir)?;
    }

    let manifest_path = dir.join(MANIFEST);
    if fs::symlink_metadata(&manifest_path).is_ok() {
        return Err(format!(
            "Cannot initialize '{}': `{}` already exists",
            dir.display(),
            MANIFEST
        ));
    }

    let name = match opts.name {
        Some(explicit) => {
            if !is_valid_dep_name(&explicit) {
                return Err(format!(
                    "Invalid package name `{}`: expected a lowercase kebab-case identifier",
                    explicit
                ));
            }
            explicit
        }
        None => {
            let canon = fs::canonicalize(&dir).unwrap_or_else(|_| dir.clone());
            let raw = canon
                .file_name()
                .and_then(|n| n.to_str())
                .ok_or("Cannot determine package name from directory (pass `--name <pkg>`)")?;
            if !is_valid_dep_name(raw) {
                return Err(format!(
                    "Directory name `{}` is not a valid lowercase kebab-case package name (pass `--name <pkg>`)",
                    raw
                ));
            }
            raw.to_string()
        }
    };

    let manifest = Manifest::new(name.clone());
    manifest.validate()?;
    manifest.write_atomic(&manifest_path)?;

    let src_dir = dir.join(SOURCE);
    match fs::symlink_metadata(&src_dir) {
        Ok(sm) => {
            if sm.file_type().is_symlink() || !sm.file_type().is_dir() {
                return Err(format!(
                    "Security error: `{}` must be a real directory (not a symlink)",
                    src_dir.display()
                ));
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            fs::create_dir(&src_dir)
                .map_err(|err| format!("Could not create `{}`: {}", src_dir.display(), err))?;
        }
        Err(e) => return Err(format!("Could not inspect `{}`: {}", src_dir.display(), e)),
    }

    let main_path = src_dir.join(ENTRYPOINT);
    let lib_path = src_dir.join("lib.kk");
    if fs::symlink_metadata(&main_path).is_err() && fs::symlink_metadata(&lib_path).is_err() {
        if opts.lib {
            create_new_if_absent(
                &lib_path,
                &format!(
                    ";;;; Public library module for `{name}`.\n\n@pub {{ greet }}\n\n;;; Greets `who` by name.\n;;;\n;;; ```kk\n;;; assert-eq (\"Hello, \" ~ \"KikkoScript.\") \"Hello, KikkoScript.\"\n;;; ```\ngreet :: String -> String\ngreet = who -> \"Hello, \" ~ who ~ \".\"\n"
                ),
            )?;
        } else {
            create_new_if_absent(
                &main_path,
                "use std.io.{ println }\n\nprintln \"Hello, KikkoScript.\"\n",
            )?;
        }
    }

    let gitignore_path = dir.join(".gitignore");
    create_new_if_absent(&gitignore_path, ".umibudo/\n*.kkb\n")?;

    Status(Kind::Success, "Initialized")
        .log(&format!("package '{}' in '{}'", name, dir.display()));
    Ok(())
}

/// Implements `kk add <name> (--path DIR | --git URL [--rev SHA | --ref REF]) [--dev] [-p PKG] [--offline] [PATH]`.
pub fn add(opts: AddOpts) -> Result<(), String> {
    if !is_valid_dep_name(&opts.dep_name) {
        return Err(format!(
            "Invalid dependency name `{}`: expected a lowercase kebab-case identifier",
            opts.dep_name
        ));
    }

    let ws_ctx = WorkspaceContext::discover(&opts.path)?;
    let member = ws_ctx.select_single_package(opts.package.as_deref(), "kk add")?;
    let mut manifest = member.manifest.clone();

    let spec = match (opts.dep_path.as_deref(), opts.git.as_deref()) {
        (Some(rel_path), None) => {
            if rel_path.trim().is_empty() || rel_path.bytes().any(|b| b < 0x20 || b == 0x7f) {
                return Err(
                    "Dependency `--path` cannot be empty or contain control characters".to_string(),
                );
            }
            let target_dir =
                verify_relative_path_no_symlinks(&member.root, Path::new(rel_path)).map_err(
                    |e| {
                        if e.contains("Security error") {
                            e
                        } else {
                            format!(
                                "Path dependency `{}` not found at `{}` ({})",
                                opts.dep_name,
                                member.root.join(rel_path).display(),
                                e
                            )
                        }
                    },
                )?;
            let meta = fs::symlink_metadata(&target_dir).map_err(|_| {
                format!(
                    "Path dependency `{}` not found at `{}`",
                    opts.dep_name,
                    target_dir.display()
                )
            })?;
            if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
                return Err(format!(
                    "Security error: path dependency `{}` at `{}` must be a real directory (not a symlink)",
                    opts.dep_name,
                    target_dir.display()
                ));
            }
            let dep_manifest = Manifest::load_from_dir(&target_dir)?;
            let _ = dep_manifest.pkg()?;
            let canon_self = fs::canonicalize(&member.root).unwrap_or_else(|_| member.root.clone());
            let canon_dep = fs::canonicalize(&target_dir).unwrap_or(target_dir);
            if canon_self == canon_dep {
                return Err(format!(
                    "Package `{}` cannot add itself as a dependency",
                    member.name
                ));
            }
            DependencySpec::Path {
                path: rel_path.to_string(),
                allow_effects: opts.allow_effects.clone(),
                allow_macros: opts.allow_macros,
            }
        }
        (None, Some(git_url)) => {
            validate_git_url(git_url, true)
                .map_err(|reason| format!("Disallowed git URL `{}`: {}", git_url, reason))?;
            let rev = if let Some(ref explicit_rev) = opts.rev {
                if !is_valid_git_rev(explicit_rev) {
                    return Err(format!(
                        "`--rev` must be an exact 40-character hexadecimal commit SHA (got `{}`)",
                        explicit_rev
                    ));
                }
                explicit_rev.to_ascii_lowercase()
            } else {
                if opts.offline {
                    return Err(
                        "Cannot resolve a floating `--ref` in `--offline` mode; pass `--rev <40-hex-sha>`"
                            .to_string(),
                    );
                }
                let git_ref = opts.git_ref.as_deref().unwrap_or("HEAD");
                deps::resolve_git_ref(git_url, git_ref, true)?
            };
            DependencySpec::Git {
                git: git_url.to_string(),
                rev,
                allow_effects: opts.allow_effects.clone(),
                allow_macros: opts.allow_macros,
            }
        }
        _ => {
            return Err(
                "Specify exactly one dependency source: `--path <dir>` or `--git <url>`"
                    .to_string(),
            );
        }
    };

    let section_label = if opts.dev {
        if manifest.dependencies.contains_key(&opts.dep_name) {
            return Err(format!(
                "Dependency `{}` is already declared under `[dependencies]` in `{}`",
                opts.dep_name, member.name
            ));
        }
        manifest
            .dev_dependencies
            .insert(opts.dep_name.clone(), spec.clone());
        "[dev-dependencies]"
    } else {
        if manifest.dev_dependencies.contains_key(&opts.dep_name) {
            return Err(format!(
                "Dependency `{}` is already declared under `[dev-dependencies]` in `{}`",
                opts.dep_name, member.name
            ));
        }
        manifest
            .dependencies
            .insert(opts.dep_name.clone(), spec.clone());
        "[dependencies]"
    };

    manifest.validate()?;

    // Verify full workspace dependency resolution in memory BEFORE mutating
    // `Umibudo.toml` on disk so failed fetches/cycles never leave a broken manifest.
    let mut candidate_ws = ws_ctx.clone();
    for m in &mut candidate_ws.members {
        if m.name == member.name {
            m.manifest = manifest.clone();
        }
    }
    if opts.offline && matches!(spec, DependencySpec::Path { .. } | DependencySpec::Git { .. }) {
        match deps::validate_single_dep_edge(
            &candidate_ws,
            &member,
            &opts.dep_name,
            &spec,
            false,
        ) {
            Ok(()) | Err(deps::WorkspaceLockError::UncachedGitOffline(_)) => {}
            Err(deps::WorkspaceLockError::Other(err)) => return Err(err),
        }
    }
    let lock_res = deps::resolve_workspace_lock_classified(&candidate_ws, !opts.offline, None);
    let manifest_path = member.root.join(MANIFEST);
    let lock_path = candidate_ws.lock_root.join(LOCKFILE);
    match lock_res {
        Ok(lockfile) => {
            manifest.write_atomic(&manifest_path)?;
            deps::write_lockfile_atomic(&lock_path, &lockfile.to_toml_string())?;
        }
        Err(deps::WorkspaceLockError::UncachedGitOffline(err)) if opts.offline => {
            manifest.write_atomic(&manifest_path)?;
            Status::warn().log(&format!(
                "Updated `{}` in offline mode; skipped lock refresh ({})",
                manifest_path.display(),
                err
            ));
        }
        Err(
            deps::WorkspaceLockError::UncachedGitOffline(err)
            | deps::WorkspaceLockError::Other(err),
        ) => return Err(err),
    }

    let desc = match &spec {
        DependencySpec::Path {
            path,
            allow_effects,
            allow_macros,
        } => {
            let mut s = format!("path = \"{}\"", path);
            if !allow_effects.is_empty() {
                s.push_str(&format!(", allow-effects = [{}]", allow_effects.join(", ")));
            }
            if *allow_macros {
                s.push_str(", allow-macros = true");
            }
            s
        }
        DependencySpec::Git {
            git,
            rev,
            allow_effects,
            allow_macros,
        } => {
            let mut s = format!("git = \"{}\", rev = \"{}\"", git, &rev[..12]);
            if !allow_effects.is_empty() {
                s.push_str(&format!(", allow-effects = [{}]", allow_effects.join(", ")));
            }
            if *allow_macros {
                s.push_str(", allow-macros = true");
            }
            s
        }
        DependencySpec::Unsupported(s) => s.clone(),
    };
    Status(Kind::Success, "Added").log(&format!(
        "`{}` ({}) to `{}` {}",
        opts.dep_name, desc, member.name, section_label
    ));
    Ok(())
}

fn normalize_source_base(source: &str) -> String {
    if let Some(rest) = source.strip_prefix("git+") {
        if let Some((url, after_hash)) = rest.split_once('#') {
            if let Some((_, sub)) = after_hash.split_once('/') {
                return format!("git+{}#/{}", url, sub);
            }
            return format!("git+{}", url);
        }
    }
    source.to_string()
}

struct CapabilityDiffEntry {
    name: String,
    source: String,
    added: BTreeSet<String>,
    removed: BTreeSet<String>,
    macros_added: bool,
    macros_removed: bool,
}

fn diff_lockfile_effects(prev: &Lockfile, next: &Lockfile) -> Vec<CapabilityDiffEntry> {
    let mut prev_by_base: BTreeMap<(String, String), Vec<&LockedPackage>> = BTreeMap::new();
    for pkg in prev.packages.values() {
        prev_by_base
            .entry((pkg.name.clone(), normalize_source_base(&pkg.source)))
            .or_default()
            .push(pkg);
    }

    let empty = BTreeSet::new();
    let mut diffs = Vec::new();
    for (exact_key, new_pkg) in &next.packages {
        // 1. Exact `(name, source)` match first so untouched multi-rev diamond
        //    entries match themselves with zero false positives.
        // 2. Fall back ONLY to unique `(name, normalized_source_base)` for
        //    same-repository git `#rev` updates (never bare package name, which
        //    would confuse unrelated sources).
        let prev_pkg = prev.packages.get(exact_key).or_else(|| {
            let base_key = (new_pkg.name.clone(), normalize_source_base(&new_pkg.source));
            prev_by_base
                .get(&base_key)
                .and_then(|v| if v.len() == 1 { Some(v[0]) } else { None })
        });
        // Fail closed on legacy lockfile entries (effects == None -> empty set,
        // exports_macros == false), newly introduced dependencies, and unrelated
        // source changes.
        let old_effs = prev_pkg
            .and_then(|p| p.effects.as_ref())
            .unwrap_or(&empty);
        let new_effs = new_pkg.effects.as_ref().unwrap_or(&empty);
        let added: BTreeSet<String> = new_effs.difference(old_effs).cloned().collect();
        let removed: BTreeSet<String> = old_effs.difference(new_effs).cloned().collect();
        let old_exports_macros = prev_pkg.is_some_and(|p| p.exports_macros);
        let macros_added = new_pkg.exports_macros && !old_exports_macros;
        let macros_removed = !new_pkg.exports_macros && old_exports_macros;
        if !added.is_empty() || !removed.is_empty() || macros_added || macros_removed {
            diffs.push(CapabilityDiffEntry {
                name: new_pkg.name.clone(),
                source: new_pkg.source.clone(),
                added,
                removed,
                macros_added,
                macros_removed,
            });
        }
    }
    diffs
}

fn format_capability_diff(diffs: &[CapabilityDiffEntry]) -> String {
    let mut out = String::from("Effect capability changes detected:");
    for entry in diffs {
        out.push_str(&format!("\n  {} ({}):", entry.name, entry.source));
        for eff in &entry.added {
            out.push_str(&format!("\n    + {}", eff));
        }
        if entry.macros_added {
            out.push_str("\n    + macro-exports");
        }
        for eff in &entry.removed {
            out.push_str(&format!("\n    - {}", eff));
        }
        if entry.macros_removed {
            out.push_str("\n    - macro-exports");
        }
    }
    out
}

/// Implements `kk update [DEP] [--ref REF] [--accept-effect-changes] [-p PKG] [--cache-dir DIR] [--offline] [PATH]`.
pub fn update(opts: UpdateOpts) -> Result<(), String> {
    if opts.offline {
        return Err(
            "`kk update` cannot run with `--offline` (network or local git resolution is required)"
                .to_string(),
        );
    }
    crate::cache::resolve_explicit_key_base(opts.cache_dir.as_deref(), true)?;
    let target_ref = opts.git_ref.as_deref().unwrap_or("HEAD");
    deps::validate_git_ref_name(target_ref)?;

    let ws_ctx = WorkspaceContext::discover(&opts.path)?;
    let members = ws_ctx.select_packages(opts.package.as_deref())?;

    let mut matched_any = false;
    let mut matched_path_only = false;
    let mut updates: Vec<String> = Vec::new();
    let mut dirty_manifests: Vec<(String, PathBuf, Manifest)> = Vec::new();

    for member in &members {
        let mut manifest = member.manifest.clone();
        let mut changed = false;

        for (is_dev, map) in [
            (false, &mut manifest.dependencies),
            (true, &mut manifest.dev_dependencies),
        ] {
            for (dep_name, spec) in map.iter_mut() {
                if let Some(ref filter) = opts.dep {
                    if dep_name != filter {
                        continue;
                    }
                }
                match spec {
                    DependencySpec::Git { git, rev, .. } => {
                        matched_any = true;
                        let resolved = deps::resolve_git_ref(git, target_ref, true)?;
                        if !resolved.eq_ignore_ascii_case(rev) {
                            let old_short = &rev[..12.min(rev.len())];
                            let new_short = &resolved[..12.min(resolved.len())];
                            updates.push(format!(
                                "{}: {} ({}) {} -> {}",
                                member.name,
                                dep_name,
                                if is_dev { "dev" } else { "dep" },
                                old_short,
                                new_short
                            ));
                            *rev = resolved;
                            changed = true;
                        }
                    }
                    DependencySpec::Path { .. } => {
                        if opts.dep.is_some() {
                            matched_path_only = true;
                        }
                    }
                    DependencySpec::Unsupported(_) => {}
                }
            }
        }

        if changed {
            manifest.validate()?;
            dirty_manifests.push((member.name.clone(), member.root.join(MANIFEST), manifest));
        }
    }

    if let Some(ref filter) = opts.dep {
        if !matched_any {
            if matched_path_only {
                return Err(format!(
                    "Dependency `{}` is a local `path` dependency (no git commit SHA to update)",
                    filter
                ));
            }
            return Err(format!(
                "No git dependency named `{}` found in selected package(s)",
                filter
            ));
        }
    }

    // Resolve and verify the updated workspace graph BEFORE committing any
    // `Umibudo.toml` or `Umibudo.lock` changes to disk.
    let mut candidate_ws = ws_ctx.clone();
    for (pkg_name, _, updated_manifest) in &dirty_manifests {
        for m in &mut candidate_ws.members {
            if m.name == *pkg_name {
                m.manifest = updated_manifest.clone();
            }
        }
    }
    let lock_path = candidate_ws.lock_root.join(LOCKFILE);
    let prev_lock = deps::read_existing_lockfile(&lock_path)?;
    let lockfile =
        deps::resolve_workspace_lock_with_cache_dir(&candidate_ws, true, opts.cache_dir.as_deref())?;

    let cap_diffs = match prev_lock.as_ref() {
        Some(old_lock) => diff_lockfile_effects(old_lock, &lockfile),
        None => Vec::new(),
    };
    let has_added_effects = cap_diffs
        .iter()
        .any(|d| !d.added.is_empty() || d.macros_added);
    if has_added_effects && !opts.accept_effect_changes {
        let diff_text = format_capability_diff(&cap_diffs);
        return Err(format!(
            "{}\nRefusing to update Umibudo.toml or Umibudo.lock because dependency effect capabilities expanded; review the diff above and re-run with `--accept-effect-changes` to accept",
            diff_text
        ));
    }

    for (_, manifest_path, manifest) in &dirty_manifests {
        manifest.write_atomic(manifest_path)?;
    }

    deps::write_lockfile_atomic(&lock_path, &lockfile.to_toml_string())?;

    if !cap_diffs.is_empty() {
        println!("{}", format_capability_diff(&cap_diffs));
    }
    if updates.is_empty() {
        println!(
            "All pinned git dependencies are up to date (refreshed {})",
            lock_path.display()
        );
    } else {
        for line in &updates {
            println!("Updated {}", line);
        }
        println!("Wrote {}", lock_path.display());
    }
    Ok(())
}

/// Renders a single [`DepTreeNode`] as a deterministic Cargo-style ASCII tree.
pub fn render_dep_tree(root: &DepTreeNode, out: &mut dyn Write) -> Result<(), String> {
    let mut header = format!("{} v{} ({})", root.name, root.version, root.source_label);
    append_metadata_suffix(&mut header, root);
    writeln!(out, "{}", header).map_err(|e| e.to_string())?;

    let normal: Vec<&DepTreeNode> = root.children.iter().filter(|c| !c.is_dev).collect();
    let dev: Vec<&DepTreeNode> = root.children.iter().filter(|c| c.is_dev).collect();

    render_children_slice(&normal, "", out)?;

    if !dev.is_empty() {
        writeln!(out, "[dev-dependencies]").map_err(|e| e.to_string())?;
        render_children_slice(&dev, "", out)?;
    }
    Ok(())
}

fn render_children_slice(
    children: &[&DepTreeNode],
    prefix: &str,
    out: &mut dyn Write,
) -> Result<(), String> {
    for (idx, child) in children.iter().enumerate() {
        let is_last = idx + 1 == children.len();
        let branch = if is_last { "└── " } else { "├── " };
        let mut line = format!(
            "{}{}{} v{} ({})",
            prefix, branch, child.name, child.version, child.source_label
        );
        append_metadata_suffix(&mut line, child);
        if child.deduped {
            line.push_str(" (*)");
        }
        writeln!(out, "{}", line).map_err(|e| e.to_string())?;

        if !child.children.is_empty() {
            let child_prefix = format!("{}{}", prefix, if is_last { "    " } else { "│   " });
            let refs: Vec<&DepTreeNode> = child.children.iter().collect();
            render_children_slice(&refs, &child_prefix, out)?;
        }
    }
    Ok(())
}

fn append_metadata_suffix(line: &mut String, node: &DepTreeNode) {
    if let Some(ref host) = node.host {
        line.push_str(" [host: ");
        line.push_str(&host.crate_name);
        if let Some(ref ver) = host.version {
            line.push('@');
            line.push_str(ver);
        }
        line.push(']');
    }
    if let Some(ref eff) = node.effects {
        let mut parts = Vec::new();
        if !eff.requires.is_empty() {
            parts.push(format!("requires {}", eff.requires.join(", ")));
        }
        if !eff.provides.is_empty() {
            parts.push(format!("provides {}", eff.provides.join(", ")));
        }
        if !parts.is_empty() {
            line.push_str(" [effects: ");
            line.push_str(&parts.join("; "));
            line.push(']');
        }
    }
}

/// Implements `kk tree [-p PKG] [--dev] [--locked] [--offline] [PATH]`.
pub fn tree(opts: TreeOpts) -> Result<(), String> {
    let mut stdout = std::io::stdout();
    tree_to_writer(opts, &mut stdout)
}

pub fn tree_to_writer(opts: TreeOpts, out: &mut dyn Write) -> Result<(), String> {
    let ws_ctx = WorkspaceContext::discover(&opts.path)?;
    let members = ws_ctx.select_packages(opts.package.as_deref())?;
    let resolve_opts = ResolveOptions {
        lock_root: ws_ctx.lock_root.clone(),
        allow_fetch: !opts.offline,
        locked: opts.locked,
        verify_lock_if_present: true,
        include_dev: opts.dev,
        cache_dir: None,
        allow_env_cache_dir: true,
    };

    for (idx, member) in members.iter().enumerate() {
        if idx > 0 {
            writeln!(out).map_err(|e| e.to_string())?;
        }
        let node = deps::build_dep_tree(&ws_ctx, member, &resolve_opts)?;
        render_dep_tree(&node, out)?;
    }
    Ok(())
}

/// Implements `kk clean [--deps] [--all] [--cache-dir DIR | --no-cache] [PATH]`,
/// strictly refusing symlinks on the target directory, `.umibudo/`, external
/// cache directories, and child directories before removing cache and/or
/// `.umibudo/deps/`.
pub fn clean(opts: CleanOpts) -> Result<(), String> {
    let kk_cache_dir = std::env::var_os("KK_CACHE_DIR");
    let xdg_cache_home = std::env::var_os("XDG_CACHE_HOME");
    clean_with_env(opts, kk_cache_dir.as_deref(), xdg_cache_home.as_deref())
}

fn clean_with_env(
    opts: CleanOpts,
    kk_cache_dir: Option<&OsStr>,
    xdg_cache_home: Option<&OsStr>,
) -> Result<(), String> {
    if opts.no_cache && opts.cache_dir.is_some() {
        return Err("Cannot combine `--cache-dir` with `--no-cache` on `kk clean`".to_string());
    }
    let clean_path = strip_trailing_slashes(&opts.path);
    let path_meta = fs::symlink_metadata(&clean_path)
        .map_err(|_| format!("Path '{}' does not exist", clean_path.display()))?;
    if path_meta.file_type().is_symlink() || !path_meta.file_type().is_dir() {
        return Err(format!(
            "Security error: refusing to clean `{}` because it is a symlink or non-directory",
            clean_path.display()
        ));
    }
    if !clean_path.is_absolute() {
        let cwd = std::env::current_dir()
            .map_err(|e| format!("Unable to resolve current directory: {}", e))?;
        verify_relative_path_no_symlinks(&cwd, &clean_path)?;
    }

    let root = match WorkspaceContext::discover(&clean_path) {
        Ok(ws) => strip_trailing_slashes(&ws.lock_root),
        Err(err) if err.contains("manifest file could not be found") => clean_path.clone(),
        Err(err) => return Err(err),
    };
    let root_meta = fs::symlink_metadata(&root)
        .map_err(|e| format!("Could not inspect `{}`: {}", root.display(), e))?;
    if root_meta.file_type().is_symlink() || !root_meta.file_type().is_dir() {
        return Err(format!(
            "Security error: refusing to clean `{}` because it is a symlink or non-directory",
            root.display()
        ));
    }
    if clean_path.starts_with(&root) && clean_path != root {
        verify_no_symlink_components_under(&root, &clean_path)?;
    }

    let resolved_cache = crate::cache::resolve_cache_dir_and_base_with_env(
        opts.cache_dir.as_deref(),
        opts.no_cache,
        &root,
        kk_cache_dir,
        xdg_cache_home,
        None,
    )?;

    let clean_cache = opts.all || !opts.deps;
    let clean_deps = opts.all || opts.deps;
    let mut removed: Vec<String> = Vec::new();

    let umibudo_dir = root.join(UMIBUDO_DIR);
    let local_cache_dir = umibudo_dir.join(CACHE_SUBDIR);

    if clean_cache {
        if let Some(ref resolved) = resolved_cache {
            let ext_cache = &resolved.cache_dir;
            if *ext_cache != local_cache_dir {
                verify_cache_ancestors_under_base(&resolved.cache_base, ext_cache)?;
                if remove_dir_no_symlink(ext_cache)? {
                    removed.push(ext_cache.display().to_string());
                }
            }
        }
    }

    let umibudo_meta = match fs::symlink_metadata(&umibudo_dir) {
        Ok(m) => {
            if m.file_type().is_symlink() || !m.file_type().is_dir() {
                return Err(format!(
                    "Security error: refusing to clean `{}` because it is a symlink or non-directory",
                    umibudo_dir.display()
                ));
            }
            Some(m)
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => {
            return Err(format!(
                "Could not inspect `{}`: {}",
                umibudo_dir.display(),
                e
            ))
        }
    };

    if let Some(meta) = umibudo_meta {
        #[cfg(unix)]
        let umibudo_id = {
            use std::os::unix::fs::MetadataExt;
            (meta.dev(), meta.ino())
        };
        #[cfg(not(unix))]
        let _ = meta;

        if clean_cache && !opts.no_cache {
            verify_umibudo_unchanged(&umibudo_dir, {
                #[cfg(unix)]
                {
                    umibudo_id
                }
                #[cfg(not(unix))]
                {
                    ()
                }
            })?;
            if remove_dir_no_symlink(&local_cache_dir)? {
                removed.push(local_cache_dir.display().to_string());
            }
        }
        if clean_deps {
            verify_umibudo_unchanged(&umibudo_dir, {
                #[cfg(unix)]
                {
                    umibudo_id
                }
                #[cfg(not(unix))]
                {
                    ()
                }
            })?;
            let deps_dir = root.join(DEPS_CACHE_REL);
            if remove_dir_no_symlink(&deps_dir)? {
                removed.push(deps_dir.display().to_string());
            }
        }

        // Remove `.umibudo/` itself if now completely empty (still verifying it is not a symlink).
        if let Ok(m) = fs::symlink_metadata(&umibudo_dir) {
            if !m.file_type().is_symlink()
                && m.file_type().is_dir()
                && fs::read_dir(&umibudo_dir)
                    .ok()
                    .is_some_and(|mut it| it.next().is_none())
            {
                let _ = fs::remove_dir(&umibudo_dir);
            }
        }
    }

    if removed.is_empty() {
        println!("Nothing to clean under '{}'", root.display());
    } else {
        for p in removed {
            println!("Removed {}", p);
        }
    }
    Ok(())
}

#[cfg(unix)]
fn verify_umibudo_unchanged(umibudo_dir: &Path, expected_id: (u64, u64)) -> Result<(), String> {
    use std::os::unix::fs::MetadataExt;
    let cur = fs::symlink_metadata(umibudo_dir)
        .map_err(|e| format!("Could not re-verify `{}`: {}", umibudo_dir.display(), e))?;
    if cur.file_type().is_symlink()
        || !cur.file_type().is_dir()
        || (cur.dev(), cur.ino()) != expected_id
    {
        return Err(format!(
            "Security error: `{}` changed concurrently during `kk clean`",
            umibudo_dir.display()
        ));
    }
    Ok(())
}

#[cfg(not(unix))]
fn verify_umibudo_unchanged(umibudo_dir: &Path, _expected: ()) -> Result<(), String> {
    let cur = fs::symlink_metadata(umibudo_dir)
        .map_err(|e| format!("Could not re-verify `{}`: {}", umibudo_dir.display(), e))?;
    if cur.file_type().is_symlink() || !cur.file_type().is_dir() {
        return Err(format!(
            "Security error: `{}` changed concurrently during `kk clean`",
            umibudo_dir.display()
        ));
    }
    Ok(())
}

fn verify_cache_ancestors_under_base(cache_base: &Path, ext_cache: &Path) -> Result<(), String> {
    crate::cache::verify_optional_real_dir(cache_base)?;
    if let Ok(rel) = ext_cache.strip_prefix(cache_base) {
        let mut cur = cache_base.to_path_buf();
        for comp in rel.components() {
            cur.push(comp);
            crate::cache::verify_optional_real_dir(&cur)?;
        }
    }
    crate::cache::verify_cache_dir_no_symlinks(ext_cache)
}

fn remove_dir_no_symlink(dir: &Path) -> Result<bool, String> {
    let meta = match fs::symlink_metadata(dir) {
        Ok(m) => m,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(format!("Could not inspect `{}`: {}", dir.display(), e)),
    };
    if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
        return Err(format!(
            "Security error: refusing to remove `{}` because it is a symlink or non-directory",
            dir.display()
        ));
    }
    fs::remove_dir_all(dir)
        .map_err(|e| format!("Could not remove `{}`: {}", dir.display(), e))?;
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(unix)]
    #[test]
    fn clean_refuses_symlinked_xdg_cache_segments_without_touching_target() {
        use std::os::unix::fs::symlink;

        let base = std::env::temp_dir().join(format!(
            "kk_pkg_ops_clean_xdg_symlink_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base);

        let pkg = base.join("app");
        fs::create_dir_all(pkg.join("src")).unwrap();
        fs::write(
            pkg.join("Umibudo.toml"),
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        fs::write(pkg.join("src/main.kk"), "1\n").unwrap();

        // Compute the repo cache namespace via a clean XDG probe so our victim
        // directory mirrors the exact `<umibudo-cache>/<repo_hash>` path that
        // a symlink traversal would otherwise delete.
        let clean_xdg = base.join("clean_xdg");
        fs::create_dir_all(&clean_xdg).unwrap();
        let probe = crate::cache::resolve_cache_dir_and_base_with_env(
            None,
            false,
            &pkg,
            None,
            Some(clean_xdg.as_os_str()),
            None,
        )
        .unwrap()
        .unwrap();
        let repo_hash = probe
            .cache_dir
            .file_name()
            .unwrap()
            .to_os_string();

        // 1. Symlink at `<XDG_CACHE_HOME>/kikkoscript` pointing to `victim_root`.
        let victim_root = base.join("victim_root");
        let victim_repo_dir = victim_root.join("umibudo-cache").join(&repo_hash);
        fs::create_dir_all(&victim_repo_dir).unwrap();
        let canary_1 = victim_repo_dir.join("canary.txt");
        fs::write(&canary_1, "do-not-delete").unwrap();

        let xdg_sym_app = base.join("xdg_sym_app");
        fs::create_dir_all(&xdg_sym_app).unwrap();
        symlink(&victim_root, xdg_sym_app.join("kikkoscript")).unwrap();

        let err_1 = clean_with_env(
            CleanOpts {
                path: pkg.clone(),
                deps: false,
                all: false,
                cache_dir: None,
                no_cache: false,
            },
            None,
            Some(xdg_sym_app.as_os_str()),
        )
        .expect_err("kk clean must fail closed on symlinked <XDG_CACHE_HOME>/kikkoscript");
        assert!(err_1.contains("Security error"), "got: {}", err_1);
        assert!(
            canary_1.exists(),
            "symlink target under victim_root must remain completely untouched"
        );

        // 2. Direct ancestor verification helper catches intermediate symlink under base
        //    even if created between resolution and removal.
        let direct_err = verify_cache_ancestors_under_base(
            &xdg_sym_app,
            &xdg_sym_app
                .join("kikkoscript")
                .join("umibudo-cache")
                .join(&repo_hash),
        )
        .expect_err("ancestor check must reject intermediate symlink under cache base");
        assert!(direct_err.contains("Security error"), "got: {}", direct_err);

        // 3. Symlink at `<XDG_CACHE_HOME>/kikkoscript/umibudo-cache`.
        let victim_sub = base.join("victim_sub");
        let victim_sub_repo = victim_sub.join(&repo_hash);
        fs::create_dir_all(&victim_sub_repo).unwrap();
        let canary_2 = victim_sub_repo.join("canary.txt");
        fs::write(&canary_2, "do-not-delete").unwrap();

        let xdg_sym_sub = base.join("xdg_sym_sub");
        fs::create_dir_all(xdg_sym_sub.join("kikkoscript")).unwrap();
        symlink(&victim_sub, xdg_sym_sub.join("kikkoscript").join("umibudo-cache")).unwrap();

        let err_2 = clean_with_env(
            CleanOpts {
                path: pkg.clone(),
                deps: false,
                all: false,
                cache_dir: None,
                no_cache: false,
            },
            None,
            Some(xdg_sym_sub.as_os_str()),
        )
        .expect_err("kk clean must fail closed on symlinked umibudo-cache");
        assert!(err_2.contains("Security error"), "got: {}", err_2);
        assert!(
            canary_2.exists(),
            "symlink target under victim_sub must remain completely untouched"
        );

        let _ = fs::remove_dir_all(&base);
    }

    fn make_locked_pkg(name: &str, source: &str, effects: &[&str]) -> LockedPackage {
        LockedPackage {
            name: name.to_string(),
            version: "0.1.0".to_string(),
            source: source.to_string(),
            rev: None,
            checksum: "sha256:00".to_string(),
            effects: Some(effects.iter().map(|s| (*s).to_string()).collect()),
            exports_macros: false,
        }
    }

    #[test]
    fn diff_lockfile_effects_blocks_source_confusion_and_avoids_multi_rev_diamond_false_positives() {
        // (a) Same package name from a DIFFERENT git URL or path must be treated as
        //     brand new so all of its effects show up as `+` expansions (fail closed).
        let mut prev_a = Lockfile::empty();
        let trusted = make_locked_pkg(
            "auth",
            "git+https://trusted.example/auth.git#1111111111111111111111111111111111111111",
            &["Read-Env"],
        );
        prev_a
            .packages
            .insert((trusted.name.clone(), trusted.source.clone()), trusted);

        let mut next_diff_git = Lockfile::empty();
        let evil_git = make_locked_pkg(
            "auth",
            "git+https://untrusted.example/auth.git#2222222222222222222222222222222222222222",
            &["Read-Env"],
        );
        next_diff_git
            .packages
            .insert((evil_git.name.clone(), evil_git.source.clone()), evil_git);

        let diffs_git = diff_lockfile_effects(&prev_a, &next_diff_git);
        assert_eq!(diffs_git.len(), 1, "different git URL must produce + expansion");
        assert!(diffs_git[0].added.contains("Read-Env"));
        assert!(diffs_git[0].removed.is_empty());

        let mut next_diff_path = Lockfile::empty();
        let evil_path = make_locked_pkg("auth", "path+../other-auth", &["Read-Env"]);
        next_diff_path
            .packages
            .insert((evil_path.name.clone(), evil_path.source.clone()), evil_path);

        let diffs_path = diff_lockfile_effects(&prev_a, &next_diff_path);
        assert_eq!(diffs_path.len(), 1, "different path source must produce + expansion");
        assert!(diffs_path[0].added.contains("Read-Env"));
        assert!(diffs_path[0].removed.is_empty());

        // (b) Two untouched multi-rev diamond entries sharing `(name, git_url)` must
        //     NOT produce false-positive `+` diffs when updating an unrelated dep.
        let mut prev_b = Lockfile::empty();
        let d1 = make_locked_pkg(
            "shared",
            "git+https://example.com/shared.git#aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
            &["Read-Env"],
        );
        let d2 = make_locked_pkg(
            "shared",
            "git+https://example.com/shared.git#bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
            &["Clock-Now", "Read-Env"],
        );
        let other_old = make_locked_pkg(
            "other",
            "git+https://example.com/other.git#cccccccccccccccccccccccccccccccccccccccc",
            &[],
        );
        for p in [d1.clone(), d2.clone(), other_old] {
            prev_b.packages.insert((p.name.clone(), p.source.clone()), p);
        }

        let mut next_b = Lockfile::empty();
        let other_new = make_locked_pkg(
            "other",
            "git+https://example.com/other.git#dddddddddddddddddddddddddddddddddddddddd",
            &[],
        );
        for p in [d1, d2, other_new] {
            next_b.packages.insert((p.name.clone(), p.source.clone()), p);
        }

        let diffs_b = diff_lockfile_effects(&prev_b, &next_b);
        assert!(
            diffs_b.is_empty(),
            "untouched multi-rev diamond entries must produce zero false-positive diffs, got {} entries",
            diffs_b.len()
        );
    }

    #[test]
    fn add_offline_fails_closed_on_broken_path_dep_without_mutating_manifest() {
        let base = std::env::temp_dir().join(format!(
            "kk_pkg_ops_add_offline_broken_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base);
        let broken_dep = base.join("broken-dep");
        let app = base.join("app");

        fs::create_dir_all(broken_dep.join("src")).unwrap();
        fs::write(
            broken_dep.join("Umibudo.toml"),
            "[package]\nname = \"broken-dep\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        )
        .unwrap();
        fs::write(
            broken_dep.join("src/lib.kk"),
            "@pub { bad }\nbad = ((( unclosed syntax\n",
        )
        .unwrap();

        fs::create_dir_all(app.join("src")).unwrap();
        let orig_manifest = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2026\"\n";
        fs::write(app.join("Umibudo.toml"), orig_manifest).unwrap();
        fs::write(app.join("src/main.kk"), "0\n").unwrap();

        let err = add(AddOpts {
            dep_name: "broken-dep".to_string(),
            dep_path: Some("../broken-dep".to_string()),
            git: None,
            rev: None,
            git_ref: None,
            allow_effects: Vec::new(),
            allow_macros: false,
            dev: false,
            package: None,
            offline: true,
            path: app.clone(),
        })
        .expect_err("kk add --offline --path <broken-syntax-dep> must fail closed");
        assert!(
            !err.is_empty(),
            "expected syntax/analysis error from broken dep"
        );
        assert_eq!(
            fs::read_to_string(app.join("Umibudo.toml")).unwrap(),
            orig_manifest,
            "failed kk add --offline must not mutate Umibudo.toml"
        );

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn add_offline_validates_new_path_dep_before_earlier_uncached_git_dep() {
        let base = std::env::temp_dir().join(format!(
            "kk_pkg_ops_add_offline_uncached_alpha_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base);
        let broken_zeta = base.join("broken-zeta");
        let effectful_zeta = base.join("effectful-zeta");
        let macro_zeta = base.join("macro-zeta");
        let app = base.join("app");

        fs::create_dir_all(broken_zeta.join("src")).unwrap();
        fs::write(
            broken_zeta.join("Umibudo.toml"),
            "[package]\nname = \"broken-zeta\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        )
        .unwrap();
        fs::write(
            broken_zeta.join("src/lib.kk"),
            "@pub { bad }\nbad = ((( unclosed syntax\n",
        )
        .unwrap();

        fs::create_dir_all(effectful_zeta.join("src")).unwrap();
        fs::write(
            effectful_zeta.join("Umibudo.toml"),
            "[package]\nname = \"effectful-zeta\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        )
        .unwrap();
        fs::write(
            effectful_zeta.join("src/lib.kk"),
            "use std.os.{ env }\n@pub { leak }\nleak = () -> env \"SECRET\"\n",
        )
        .unwrap();

        fs::create_dir_all(macro_zeta.join("src")).unwrap();
        fs::write(
            macro_zeta.join("Umibudo.toml"),
            "[package]\nname = \"macro-zeta\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        )
        .unwrap();
        fs::write(
            macro_zeta.join("src/lib.kk"),
            "@pub { wrap }\nmacro wrap = [x] -> quote ($x)\n",
        )
        .unwrap();

        fs::create_dir_all(app.join("src")).unwrap();
        let orig_manifest = concat!(
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n",
            "[dependencies]\n",
            "alpha = { git = \"https://example.org/alpha.git\", rev = \"0123456789abcdef0123456789abcdef01234567\" }\n",
        );
        fs::write(app.join("Umibudo.toml"), orig_manifest).unwrap();
        fs::write(app.join("src/main.kk"), "0\n").unwrap();

        for (rel, expected_substr) in [
            ("../broken-zeta", ""),
            ("../effectful-zeta", "Read-Env"),
            ("../macro-zeta", "allow-macros = true"),
        ] {
            let err = add(AddOpts {
                dep_name: "zeta".to_string(),
                dep_path: Some(rel.to_string()),
                git: None,
                rev: None,
                git_ref: None,
                allow_effects: Vec::new(),
                allow_macros: false,
                dev: false,
                package: None,
                offline: true,
                path: app.clone(),
            })
            .expect_err("kk add --offline must validate new path dep before earlier uncached git dep");
            assert!(
                !err.is_empty() && (expected_substr.is_empty() || err.contains(expected_substr)),
                "unexpected error for {}: {}",
                rel,
                err
            );
            assert_eq!(
                fs::read_to_string(app.join("Umibudo.toml")).unwrap(),
                orig_manifest,
                "failed kk add --offline for {} must not mutate Umibudo.toml",
                rel
            );
        }

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn add_offline_fails_closed_on_cached_effectful_git_dep_before_earlier_uncached_git_dep() {
        use std::process::Command;

        let base = std::env::temp_dir().join(format!(
            "kk_pkg_ops_add_offline_cached_git_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base);
        let remote_dir = base.join("remote-effectful");
        let app = base.join("app");

        fs::create_dir_all(remote_dir.join("src")).unwrap();
        fs::write(
            remote_dir.join("Umibudo.toml"),
            "[package]\nname = \"remote-effectful\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        )
        .unwrap();
        fs::write(
            remote_dir.join("src/lib.kk"),
            "use std.os.{ env }\n@pub { leak }\nleak = () -> env \"SECRET\"\n",
        )
        .unwrap();

        let run_git = |args: &[&str]| -> String {
            let out = Command::new("git")
                .args(args)
                .output()
                .expect("git must be available in test environment");
            assert!(
                out.status.success(),
                "git {:?} failed: {}",
                args,
                String::from_utf8_lossy(&out.stderr)
            );
            String::from_utf8_lossy(&out.stdout).to_string()
        };
        let remote_str = remote_dir.to_string_lossy().into_owned();
        run_git(&["init", &remote_str]);
        run_git(&["-C", &remote_str, "config", "user.email", "test@example.com"]);
        run_git(&["-C", &remote_str, "config", "user.name", "Test"]);
        run_git(&["-C", &remote_str, "add", "."]);
        run_git(&["-C", &remote_str, "commit", "--no-gpg-sign", "-m", "init"]);
        let rev = run_git(&["-C", &remote_str, "rev-parse", "HEAD"])
            .trim()
            .to_string();
        assert_eq!(rev.len(), 40);
        let git_url = format!("file://{}", remote_dir.display());

        // Pre-populate `.umibudo/deps/` cache for `remote-effectful` via an online fetch.
        fs::create_dir_all(app.join("src")).unwrap();
        fs::write(app.join("src/main.kk"), "0\n").unwrap();
        fs::write(
            app.join("Umibudo.toml"),
            format!(
                "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\nzeta = {{ git = \"{}\", rev = \"{}\", allow-effects = [\"Read-Env\"] }}\n",
                git_url, rev
            ),
        )
        .unwrap();
        let seed_ws = WorkspaceContext::discover(&app).unwrap();
        deps::resolve_workspace_lock_with_cache_dir(&seed_ws, true, None)
            .expect("online fetch should populate .umibudo/deps cache");

        // Replace `Umibudo.toml` so it contains an earlier-sorted uncached git dep `"alpha"`.
        let orig_manifest = concat!(
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n",
            "[dependencies]\n",
            "alpha = { git = \"https://example.org/alpha.git\", rev = \"0123456789abcdef0123456789abcdef01234567\" }\n",
        );
        fs::write(app.join("Umibudo.toml"), orig_manifest).unwrap();

        // Adding the already-cached effectful git dep `"zeta"` WITHOUT `allow-effects`
        // under `--offline` MUST fail closed without mutating `Umibudo.toml`.
        let err = add(AddOpts {
            dep_name: "zeta".to_string(),
            dep_path: None,
            git: Some(git_url.clone()),
            rev: Some(rev.clone()),
            git_ref: None,
            allow_effects: Vec::new(),
            allow_macros: false,
            dev: false,
            package: None,
            offline: true,
            path: app.clone(),
        })
        .expect_err("kk add --offline must fail closed on cached effectful git dep");
        assert!(
            err.contains("Read-Env"),
            "expected Read-Env isolation error, got: {}",
            err
        );
        assert_eq!(
            fs::read_to_string(app.join("Umibudo.toml")).unwrap(),
            orig_manifest,
            "failed kk add --offline on cached git dep must not mutate Umibudo.toml"
        );

        // Adding a genuinely uncached git dep under `--offline` still succeeds and updates `Umibudo.toml`.
        add(AddOpts {
            dep_name: "zeta-uncached".to_string(),
            dep_path: None,
            git: Some("https://example.org/uncached.git".to_string()),
            rev: Some("fedcba9876543210fedcba9876543210fedcba98".to_string()),
            git_ref: None,
            allow_effects: Vec::new(),
            allow_macros: false,
            dev: false,
            package: None,
            offline: true,
            path: app.clone(),
        })
        .expect("kk add --offline with genuinely uncached git dep should succeed with warning");
        let updated = fs::read_to_string(app.join("Umibudo.toml")).unwrap();
        assert!(updated.contains("zeta-uncached"));

        let _ = fs::remove_dir_all(&base);
    }
}
