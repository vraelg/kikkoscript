use std::{
    fs,
    path::{Path, PathBuf},
};

use kikkoscript::format_source;

/// Collects `.kk` source files from `target` (either a single file or a
/// directory tree, skipping symlinks, `.git`, `.umibudo`, `target`, and `result` directories).
fn collect_kk_files(target: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    collect_kk_files_depth(target, out, 0)
}

fn collect_kk_files_depth(
    target: &Path,
    out: &mut Vec<PathBuf>,
    depth: usize,
) -> Result<(), String> {
    const MAX_FMT_DIR_DEPTH: usize = 64;
    if depth > MAX_FMT_DIR_DEPTH {
        return Err(format!(
            "Directory recursion limit ({}) exceeded at '{}'",
            MAX_FMT_DIR_DEPTH,
            target.display()
        ));
    }
    let meta = fs::symlink_metadata(target)
        .map_err(|_| format!("Path '{}' does not exist", target.display()))?;
    if meta.file_type().is_symlink() {
        // Refuse symlinks during directory traversal (and external symlink overwrites).
        if depth > 0 {
            return Ok(());
        }
        return Err(format!(
            "Refusing to format symlink '{}' directly",
            target.display()
        ));
    }
    if meta.is_file() {
        out.push(target.to_path_buf());
        return Ok(());
    }
    if !meta.is_dir() {
        return Err(format!("Path '{}' is not a file or directory", target.display()));
    }

    let mut entries: Vec<PathBuf> = fs::read_dir(target)
        .map_err(|e| format!("Could not read directory '{}': {}", target.display(), e))?
        .filter_map(|e| e.ok().map(|entry| entry.path()))
        .collect();
    entries.sort();

    for entry in entries {
        let Ok(entry_meta) = fs::symlink_metadata(&entry) else {
            continue;
        };
        if entry_meta.file_type().is_symlink() {
            continue;
        }
        if entry_meta.is_dir() {
            if let Some(name) = entry.file_name().and_then(|n| n.to_str()) {
                if matches!(name, ".git" | ".umibudo" | "target" | "result") {
                    continue;
                }
            }
            collect_kk_files_depth(&entry, out, depth + 1)?;
        } else if entry_meta.is_file()
            && matches!(
                entry.extension().and_then(|e| e.to_str()),
                Some("kk" | "ii")
            )
        {
            out.push(entry);
        }
    }
    Ok(())
}

/// Formats one `.kk`/`.ii` file or every `.kk` and `.ii` file under `path`.
///
/// When `check` is `true`, verifies files are already formatted without writing
/// changes and returns an error listing any unformatted files.
pub fn fmt(path: PathBuf, check: bool) -> Result<(), String> {
    let mut files = Vec::new();
    collect_kk_files(&path, &mut files)?;
    if files.is_empty() {
        return Err(format!(
            "No `.kk` or `.ii` files found under '{}'",
            path.display()
        ));
    }

    let mut unformatted = Vec::new();
    let mut changed_count = 0usize;

    for file in &files {
        let original = crate::manifest::read_regular_utf8_nofollow_bounded(
            file,
            crate::manifest::MAX_SOURCE_FILE_BYTES,
        )
        .map_err(|e| format!("Could not read '{}': {}", file.display(), e))?;
        let is_ii = file.extension().and_then(|e| e.to_str()) == Some("ii");
        let formatted = if is_ii {
            kikkoscript::ii::format(&original)
                .map_err(|e| format!("Failed to format '{}':\n{}", file.display(), e))?
        } else {
            format_source(&original)
                .map_err(|e| format!("Failed to format '{}':\n{}", file.display(), e))?
        };

        if original != formatted {
            if check {
                unformatted.push(file.display().to_string());
            } else {
                crate::manifest::write_bytes_atomic_excl(file, formatted.as_bytes(), false)
                    .map_err(|e| format!("Could not write '{}': {}", file.display(), e))?;
                println!("formatted {}", file.display());
                changed_count += 1;
            }
        }
    }

    if check {
        if !unformatted.is_empty() {
            return Err(format!(
                "{} file(s) need formatting (run `kk fmt`):\n  {}",
                unformatted.len(),
                unformatted.join("\n  ")
            ));
        }
        println!("ok: {} file(s) formatted cleanly", files.len());
    } else if changed_count == 0 {
        println!("ok: {} file(s) already formatted", files.len());
    } else {
        println!(
            "formatted {} of {} file(s)",
            changed_count,
            files.len()
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    fn unique_temp_dir(prefix: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("kikkoscript-fmt-{}-{}", prefix, nanos));
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn fmt_check_and_write_roundtrip() {
        let dir = unique_temp_dir("roundtrip");
        let file = dir.join("sample.kk");
        fs::write(&file, "add=(a,b)->do\na+b\nend\n").unwrap();

        // --check fails on unformatted file
        let err = fmt(file.clone(), true).unwrap_err();
        assert!(err.contains("need formatting"));

        // write mode formats in place
        fmt(file.clone(), false).unwrap();
        let after = fs::read_to_string(&file).unwrap();
        assert_eq!(after, "add = (a, b) -> do\n    a + b\nend\n");

        // --check now passes
        fmt(file.clone(), true).unwrap();

        // `.umibudo/` directories must be skipped by `kk fmt`.
        let umibudo_bad = dir.join(".umibudo/deps/dep/src/unformatted.kk");
        fs::create_dir_all(umibudo_bad.parent().unwrap()).unwrap();
        fs::write(&umibudo_bad, "x=1+2\n").unwrap();
        fmt(dir.clone(), true).expect("kk fmt --check must skip .umibudo/");

        // `.ii` files are formatted in canonical style while preserving comments.
        let ii_file = dir.join("config.ii");
        fs::write(
            &ii_file,
            "; config\n#:db{\n:host \"127.0.0.1\",\n:cfg Server-Cfg {port=5432}\n}\n",
        )
        .unwrap();
        assert!(fmt(ii_file.clone(), true).is_err());
        fmt(dir.clone(), false).unwrap();
        let ii_after = fs::read_to_string(&ii_file).unwrap();
        assert_eq!(
            ii_after,
            "; config\n#:db{\n    :host \"127.0.0.1\",\n    :cfg Server-Cfg { port = 5432 }\n}\n"
        );
        fmt(dir.clone(), true).unwrap();

        let _ = fs::remove_dir_all(&dir);
    }
}
