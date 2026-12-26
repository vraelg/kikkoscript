//! Shared bounded, symlink-aware recursive file discovery helpers for CLI
//! subcommands (`fmt`, `doc`, `test`, `check`).

use std::{
    fs, io,
    path::{Path, PathBuf},
};

pub(crate) const MAX_WALK_DEPTH: usize = 64;
pub(crate) const MAX_WALK_ENTRIES: usize = 65_536;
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
    if target.as_os_str().is_empty() {
        return Err("Path '' does not exist".to_string());
    }
    let clean_target = crate::manifest::strip_trailing_slashes(target);
    let meta = fs::symlink_metadata(&clean_target)
        .map_err(|_| format!("Path '{}' does not exist", clean_target.display()))?;
    if meta.file_type().is_symlink() {
        return Err(format!(
            "Refusing to {} symlink '{}' directly",
            action,
            clean_target.display()
        ));
    }
    if meta.is_file() {
        out.push(clean_target);
        return Ok(());
    }
    if !meta.is_dir() {
        return Err(format!(
            "Path '{}' is not a file or directory",
            clean_target.display()
        ));
    }
    let mut visited = 0usize;
    walk_dir(&clean_target, opts, out, 0, &mut visited)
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
    let mut visited = 0usize;
    walk_dir(&clean_dir, opts, out, 0, &mut visited)
}

fn walk_dir(
    dir: &Path,
    opts: &WalkOptions<'_>,
    out: &mut Vec<PathBuf>,
    depth: usize,
    visited: &mut usize,
) -> Result<(), String> {
    walk_dir_with_limit(dir, opts, out, depth, visited, MAX_WALK_ENTRIES)
}

fn walk_dir_with_limit(
    dir: &Path,
    opts: &WalkOptions<'_>,
    out: &mut Vec<PathBuf>,
    depth: usize,
    visited: &mut usize,
    max_entries: usize,
) -> Result<(), String> {
    if depth > MAX_WALK_DEPTH {
        return Err(format!(
            "Directory recursion limit ({}) exceeded at '{}'",
            MAX_WALK_DEPTH,
            dir.display()
        ));
    }
    let rd = fs::read_dir(dir)
        .map_err(|e| format!("Could not read directory '{}': {}", dir.display(), e))?;
    let mut entries: Vec<PathBuf> = Vec::new();
    for item in rd {
        let entry = match item {
            Ok(e) => e,
            Err(_) if opts.ignore_stat_errors => continue,
            Err(e) => {
                return Err(format!(
                    "Could not read directory entry in '{}': {}",
                    dir.display(),
                    e
                ))
            }
        };
        *visited = visited.saturating_add(1);
        if *visited > max_entries {
            return Err(format!(
                "Directory walk limit ({} entries) exceeded at '{}'",
                max_entries,
                dir.display()
            ));
        }
        entries.push(entry.path());
    }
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
            walk_dir_with_limit(&entry, opts, out, depth + 1, visited, max_entries)?;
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

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(unix)]
    #[test]
    fn collect_target_files_rejects_trailing_slash_directory_symlink() {
        use std::os::unix::fs::symlink;

        let base = std::env::temp_dir().join(format!(
            "kk_fs_walk_trailing_slash_symlink_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base);
        let real_dir = base.join("real_dir");
        fs::create_dir_all(&real_dir).unwrap();
        fs::write(real_dir.join("a.kk"), "x = 1\n").unwrap();

        let link_dir = base.join("link_to_dir");
        symlink(&real_dir, &link_dir).unwrap();

        let opts = WalkOptions {
            extensions: &["kk"],
            suffixes: None,
            skip_dirs: DEFAULT_SKIP_DIRS,
            skip_hidden_dirs: true,
            reject_symlinks: false,
            ignore_stat_errors: true,
        };

        for raw in [
            PathBuf::from(format!("{}/", link_dir.display())),
            PathBuf::from(format!("{}///", link_dir.display())),
            link_dir.clone(),
        ] {
            let mut out = Vec::new();
            let err = collect_target_files(&raw, "format", &opts, &mut out)
                .expect_err("trailing-slash directory symlink must be rejected");
            assert!(
                err.contains("Refusing to format symlink"),
                "unexpected error for {}: {}",
                raw.display(),
                err
            );
            assert!(out.is_empty());
        }

        // A real directory with a trailing slash remains accepted.
        let mut out = Vec::new();
        let real_with_slash = PathBuf::from(format!("{}/", real_dir.display()));
        collect_target_files(&real_with_slash, "format", &opts, &mut out)
            .expect("real directory with trailing slash must succeed");
        assert_eq!(out, vec![real_dir.join("a.kk")]);

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn walk_dir_enforces_cumulative_entry_limit() {
        let base = std::env::temp_dir().join(format!(
            "kk_fs_walk_entry_cap_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base);
        let sub_a = base.join("a");
        let sub_b = base.join("b");
        fs::create_dir_all(&sub_a).unwrap();
        fs::create_dir_all(&sub_b).unwrap();
        for i in 0..4 {
            fs::write(sub_a.join(format!("f{}.kk", i)), "1\n").unwrap();
            fs::write(sub_b.join(format!("g{}.kk", i)), "2\n").unwrap();
        }

        let opts = WalkOptions {
            extensions: &["kk"],
            suffixes: None,
            skip_dirs: DEFAULT_SKIP_DIRS,
            skip_hidden_dirs: true,
            reject_symlinks: false,
            ignore_stat_errors: true,
        };

        // Total entries across base + sub_a + sub_b is 2 dirs + 8 files = 10.
        let mut out_ok = Vec::new();
        let mut visited_ok = 0usize;
        walk_dir_with_limit(&base, &opts, &mut out_ok, 0, &mut visited_ok, 10)
            .expect("walk at exact limit must succeed");
        assert_eq!(out_ok.len(), 8);
        assert_eq!(visited_ok, 10);

        // Tighter cap (9) must fail closed before collecting everything.
        let mut out_err = Vec::new();
        let mut visited_err = 0usize;
        let err = walk_dir_with_limit(&base, &opts, &mut out_err, 0, &mut visited_err, 9)
            .expect_err("walk exceeding cumulative entry cap must fail closed");
        assert!(
            err.contains("Directory walk limit (9 entries) exceeded"),
            "unexpected error: {}",
            err
        );

        let _ = fs::remove_dir_all(&base);
    }

    #[cfg(unix)]
    #[test]
    fn walk_dir_surfaces_read_dir_errors_when_ignore_stat_errors_is_false() {
        use std::os::unix::fs::PermissionsExt;

        let is_root = kikkoscript::host::current_os_all_uids()
            .map(|u| u.contains(&0))
            .unwrap_or(false);
        if is_root {
            return;
        }

        let base = std::env::temp_dir().join(format!(
            "kk_fs_walk_io_err_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base);
        let locked_sub = base.join("unreadable");
        fs::create_dir_all(&locked_sub).unwrap();
        fs::write(locked_sub.join("a.kk"), "1\n").unwrap();
        fs::set_permissions(&locked_sub, fs::Permissions::from_mode(0o000)).unwrap();

        let strict_opts = WalkOptions {
            extensions: &["kk"],
            suffixes: None,
            skip_dirs: DEFAULT_SKIP_DIRS,
            skip_hidden_dirs: false,
            reject_symlinks: true,
            ignore_stat_errors: false,
        };
        let mut out_strict = Vec::new();
        let mut visited_strict = 0usize;
        let err = walk_dir(&base, &strict_opts, &mut out_strict, 0, &mut visited_strict)
            .expect_err("unreadable subdir must surface error");
        assert!(
            err.contains("Could not read directory"),
            "unexpected error: {}",
            err
        );

        fs::set_permissions(&locked_sub, fs::Permissions::from_mode(0o700)).unwrap();
        let mut out_ok = Vec::new();
        let mut visited_ok = 0usize;
        walk_dir(&base, &strict_opts, &mut out_ok, 0, &mut visited_ok)
            .expect("readable subdir must succeed");
        assert_eq!(out_ok, vec![locked_sub.join("a.kk")]);

        let _ = fs::remove_dir_all(&base);
    }
}
