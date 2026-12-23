//! Shared bounded, symlink-aware recursive file discovery helpers for CLI
//! subcommands (`fmt`, `doc`, `test`, `check`).

use std::{
    fs, io,
    path::{Path, PathBuf},
};

pub(crate) const MAX_WALK_DEPTH: usize = 64;
pub(crate) const DEFAULT_SKIP_DIRS: &[&str] = &[".git", ".umibudo", "target", "result"];
pub(crate) const TEST_SKIP_DIRS: &[&str] =
    &[".git", ".umibudo", "target", "result", "node_modules"];

pub(crate) struct WalkOptions<'a> {
    pub extensions: &'a [&'a str],
    pub suffixes: Option<&'a [&'a str]>,
    pub skip_dirs: &'a [&'a str],
    pub skip_hidden_dirs: bool,
    pub reject_symlinks: bool,
    pub ignore_stat_errors: bool,
}

/// Collects matching files from `target` (either a single regular file or a
/// directory tree), refusing a direct symlink at the root using `action`
/// (e.g. `"format"` or `"document"`).
pub(crate) fn collect_target_files(
    target: &Path,
    action: &str,
    opts: &WalkOptions<'_>,
    out: &mut Vec<PathBuf>,
) -> Result<(), String> {
    let meta = fs::symlink_metadata(target)
        .map_err(|_| format!("Path '{}' does not exist", target.display()))?;
    if meta.file_type().is_symlink() {
        return Err(format!(
            "Refusing to {} symlink '{}' directly",
            action,
            target.display()
        ));
    }
    if meta.is_file() {
        out.push(target.to_path_buf());
        return Ok(());
    }
    if !meta.is_dir() {
        return Err(format!(
            "Path '{}' is not a file or directory",
            target.display()
        ));
    }
    walk_dir(target, opts, out, 0)
}

/// Collects matching files under an optional directory `dir` (returning
/// `Ok(())` when `dir` does not exist), rejecting a symlinked or non-directory
/// root.
pub(crate) fn collect_optional_dir_files(
    dir: &Path,
    opts: &WalkOptions<'_>,
    out: &mut Vec<PathBuf>,
) -> Result<(), String> {
    let clean_dir = crate::manifest::strip_trailing_slashes(dir);
    match fs::symlink_metadata(&clean_dir) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(e) => {
            return Err(format!(
                "Could not inspect '{}': {}",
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
    walk_dir(&clean_dir, opts, out, 0)
}

fn walk_dir(
    dir: &Path,
    opts: &WalkOptions<'_>,
    out: &mut Vec<PathBuf>,
    depth: usize,
) -> Result<(), String> {
    if depth > MAX_WALK_DEPTH {
        return Err(format!(
            "Directory recursion limit ({}) exceeded at '{}'",
            MAX_WALK_DEPTH,
            dir.display()
        ));
    }
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .map_err(|e| format!("Could not read directory '{}': {}", dir.display(), e))?
        .filter_map(|e| e.ok().map(|entry| entry.path()))
        .collect();
    entries.sort();

    for entry in entries {
        let meta = match fs::symlink_metadata(&entry) {
            Ok(m) => m,
            Err(_) if opts.ignore_stat_errors => continue,
            Err(e) => return Err(format!("Could not inspect '{}': {}", entry.display(), e)),
        };
        if meta.file_type().is_symlink() {
            if opts.reject_symlinks {
                return Err(format!(
                    "Security error: `{}` cannot be a symlink",
                    entry.display()
                ));
            }
            continue;
        }
        if meta.is_dir() {
            if let Some(name) = entry.file_name().and_then(|n| n.to_str()) {
                if (opts.skip_hidden_dirs && name.starts_with('.'))
                    || opts.skip_dirs.contains(&name)
                {
                    continue;
                }
            }
            walk_dir(&entry, opts, out, depth + 1)?;
        } else if meta.is_file()
            && entry
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|ext| opts.extensions.contains(&ext))
        {
            let matches_suffix = match opts.suffixes {
                None => true,
                Some(sufs) => entry
                    .file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|name| sufs.iter().any(|s| name.ends_with(s))),
            };
            if matches_suffix {
                out.push(entry);
            }
        }
    }
    Ok(())
}
