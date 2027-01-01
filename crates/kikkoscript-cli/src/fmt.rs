use std::collections::HashMap;
use std::path::{Path, PathBuf};

use kikkoscript::{format_source_with_options, FormatOptions};

use crate::{
    fs_walk::{collect_target_files, WalkOptions, DEFAULT_SKIP_DIRS},
    manifest::Manifest,
};

/// Collects `.kk` and `.ii` source files from `target` (either a single file or
/// a directory tree, skipping symlinks, `.git`, `.umibudo`, `target`, and `result` directories).
fn collect_kk_files(target: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    collect_target_files(
        target,
        "format",
        &WalkOptions {
            extensions: &["kk", "ii"],
            suffixes: None,
            skip_dirs: DEFAULT_SKIP_DIRS,
            skip_hidden_dirs: false,
            reject_symlinks: false,
            ignore_stat_errors: true,
        },
        out,
    )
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
    let mut fmt_opts_cache: HashMap<PathBuf, FormatOptions> = HashMap::new();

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
            let parent_key = file
                .parent()
                .map(Path::to_path_buf)
                .unwrap_or_else(|| PathBuf::from("."));
            let opts = match fmt_opts_cache.get(&parent_key) {
                Some(&cached) => cached,
                None => {
                    let resolved = Manifest::resolve_format_options_for_path(file).map_err(|e| {
                        format!(
                            "Invalid `Umibudo.toml` while formatting '{}': {}",
                            file.display(),
                            e
                        )
                    })?;
                    fmt_opts_cache.insert(parent_key, resolved);
                    resolved
                }
            };
            format_source_with_options(&original, opts)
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
    use std::fs;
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
            ";; config\n{\n:db/host \"127.0.0.1\",\n:db/cfg Server-Cfg {port=5432}\n}\n",
        )
        .unwrap();
        assert!(fmt(ii_file.clone(), true).is_err());
        fmt(dir.clone(), false).unwrap();
        let ii_after = fs::read_to_string(&ii_file).unwrap();
        assert_eq!(
            ii_after,
            ";; config\n{\n    :db/host \"127.0.0.1\",\n    :db/cfg Server-Cfg { port = 5432 }\n}\n"
        );
        fmt(dir.clone(), true).unwrap();

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn fmt_respects_manifest_multi_recite_name_option_and_surfaces_invalid_manifest() {
        let dir = unique_temp_dir("manifest-fmt");
        let src_dir = dir.join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            dir.join("Umibudo.toml"),
            "[package]\nname = \"recite-demo\"\nversion = \"0.1.0\"\n\n[fmt]\nmulti-recite-name = true\n",
        )
        .unwrap();

        let file = src_dir.join("main.kk");
        fs::write(
            &file,
            "tier-port :: multi\n    | :http\n    | :dev -> 80\n    | :prod -> 443\n",
        )
        .unwrap();

        // --check flags omitted-name layout when `[fmt].multi-recite-name = true`.
        assert!(fmt(file.clone(), true).is_err());

        // write mode converts to recited style and passes --check.
        fmt(dir.clone(), false).unwrap();
        let after = fs::read_to_string(&file).unwrap();
        assert_eq!(
            after,
            "tier-port :: multi\ntier-port | :http\n    | :dev -> 80\ntier-port | :prod -> 443\n"
        );
        fmt(dir.clone(), true).unwrap();

        // Invalid `[fmt]` key in `Umibudo.toml` surfaces a clear error.
        fs::write(
            dir.join("Umibudo.toml"),
            "[package]\nname = \"recite-demo\"\nversion = \"0.1.0\"\n\n[fmt]\nbogus = true\n",
        )
        .unwrap();
        let err = fmt(file.clone(), true).unwrap_err();
        assert!(err.contains("unknown `[fmt]` key"), "got: {err}");

        let _ = fs::remove_dir_all(&dir);
    }
}
