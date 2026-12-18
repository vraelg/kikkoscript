use std::{fs, path::PathBuf, sync::Arc};

use kikkoscript::{
    analyze_document,
    inspect::{lint_module_with_prelude, DiagnosticInfo},
    typecheck_module_with_prelude, typecheck_with_prelude, Edition, Module, Source, Syntax,
};

use crate::{
    cache::{CheckCacheEntry, PersistentCache},
    cli::CheckOpts,
    deps::{self, ResolveOptions},
    doc::{load_workspace_member_candidates, select_referenced_siblings},
    manifest::{discover_bins, discover_examples, ResolvedTarget, TargetKind, WorkspaceContext},
    SOURCE,
};

enum CheckFailure {
    Syntax(Syntax),
    Io(String),
}

struct CheckSuccess {
    rendered_type: String,
    warnings: Vec<(String, DiagnosticInfo)>,
}

fn check_module_with_cache(
    module: &Module,
    edition: Edition,
    cache: &PersistentCache,
    strict_effects: bool,
) -> Result<CheckSuccess, CheckFailure> {
    let key = PersistentCache::compute_module_tree_key(module, edition, true, b"check");
    let entry = if let Some(hit) = cache.load_check(key) {
        hit
    } else {
        let inf = typecheck_module_with_prelude(module).map_err(CheckFailure::Syntax)?;
        let ws = lint_module_with_prelude(module);
        let unhandled_effects: Vec<String> = inf
            .effects
            .iter()
            .filter(|t| !t.is_condition() && !t.is_warning())
            .map(|t| t.name.clone())
            .collect();
        let fresh = CheckCacheEntry {
            rendered_type: inf.to_string(),
            unhandled_effects,
            warnings: ws,
        };
        let _ = cache.store_check(key, &fresh);
        fresh
    };

    if strict_effects && !entry.unhandled_effects.is_empty() {
        return Err(CheckFailure::Syntax(Syntax::error(
            &format!(
                "Strict effects check failed: unhandled top-level effect(s): {}",
                entry.unhandled_effects.join(", ")
            ),
            &kikkoscript::common::Span::point(module.source(), 0),
        )));
    }

    Ok(CheckSuccess {
        rendered_type: entry.rendered_type,
        warnings: entry.warnings,
    })
}

fn collect_test_kk_files_for_check(
    dir: &std::path::Path,
    suffix: Option<&[&str]>,
    out: &mut Vec<PathBuf>,
) -> Result<(), String> {
    fn walk(
        dir: &std::path::Path,
        suffix: Option<&[&str]>,
        out: &mut Vec<PathBuf>,
        depth: usize,
    ) -> Result<(), String> {
        if depth > 64 {
            return Err(format!(
                "Directory recursion limit exceeded while scanning '{}'",
                dir.display()
            ));
        }
        let rd = fs::read_dir(dir)
            .map_err(|e| format!("Could not read directory '{}': {}", dir.display(), e))?;
        let mut paths: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
        paths.sort();
        for p in paths {
            let meta = fs::symlink_metadata(&p)
                .map_err(|e| format!("Could not inspect '{}': {}", p.display(), e))?;
            if meta.file_type().is_symlink() {
                return Err(format!(
                    "Security error: `{}` cannot be a symlink",
                    p.display()
                ));
            }
            if meta.is_dir() {
                if let Some(name) = p.file_name().and_then(|n| n.to_str()) {
                    if matches!(name, ".git" | ".umibudo" | "target" | "result") {
                        continue;
                    }
                }
                walk(&p, suffix, out, depth + 1)?;
            } else if meta.is_file() && p.extension().and_then(|e| e.to_str()) == Some("kk") {
                let ok = match suffix {
                    None => true,
                    Some(sufs) => p
                        .file_name()
                        .and_then(|n| n.to_str())
                        .is_some_and(|n| sufs.iter().any(|s| n.ends_with(s))),
                };
                if ok {
                    out.push(p);
                }
            }
        }
        Ok(())
    }

    let clean_dir = crate::manifest::strip_trailing_slashes(dir);
    match fs::symlink_metadata(&clean_dir) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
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
    walk(&clean_dir, suffix, out, 0)
}

fn run_check_opts(opts: &CheckOpts) -> Result<CheckSuccess, CheckFailure> {
    let path = &opts.path;
    if !path.exists() {
        return Err(CheckFailure::Io(format!(
            "Path '{}' does not exist",
            path.display()
        )));
    }

    if path.is_file() {
        if opts.package.is_some() {
            return Err(CheckFailure::Io(
                "`-p` / `--package` can only be used on a package or workspace directory"
                    .to_string(),
            ));
        }
        if opts.locked {
            return Err(CheckFailure::Io(
                "`--locked` can only be used on an Umibudo package or workspace directory"
                    .to_string(),
            ));
        }
        let source = Source::path(path).map_err(|_| {
            CheckFailure::Io(format!("Could not find source file '{}'", path.display()))
        })?;
        let inf = typecheck_with_prelude(Arc::clone(&source)).map_err(CheckFailure::Syntax)?;
        let analysis = analyze_document(Arc::clone(&source));
        let display_path = source.path_display();
        let ws = analysis
            .warnings
            .into_iter()
            .map(|w| (display_path.clone(), w))
            .collect();
        if opts.strict_effects {
            let unhandled: Vec<&str> = inf
                .effects
                .iter()
                .filter(|t| !t.is_condition() && !t.is_warning())
                .map(|t| t.name.as_str())
                .collect();
            if !unhandled.is_empty() {
                return Err(CheckFailure::Syntax(Syntax::error(
                    &format!(
                        "Strict effects check failed: unhandled top-level effect(s): {}",
                        unhandled.join(", ")
                    ),
                    &kikkoscript::common::Span::point(&source, 0),
                )));
            }
        }
        return Ok(CheckSuccess {
            rendered_type: inf.to_string(),
            warnings: ws,
        });
    }

    let ws_ctx = WorkspaceContext::discover(path).map_err(CheckFailure::Io)?;
    let members = ws_ctx
        .select_packages(opts.package.as_deref())
        .map_err(CheckFailure::Io)?;
    let cache = PersistentCache::new(ws_ctx.lock_root.clone());

    let mut all_warnings: Vec<(String, DiagnosticInfo)> = Vec::new();
    let mut rendered_summaries: Vec<String> = Vec::new();
    let single_target_mode = members.len() == 1 && !opts.tests;

    for member in &members {
        let pkg = member.manifest.pkg().map_err(CheckFailure::Io)?;
        let edition = match pkg.edition.as_deref() {
            Some(ed) => Edition::parse(ed).map_err(|e| CheckFailure::Io(e.to_string()))?,
            None => Edition::default(),
        };
        let base_resolve = ResolveOptions {
            lock_root: ws_ctx.lock_root.clone(),
            allow_fetch: !opts.offline,
            locked: opts.locked,
            verify_lock_if_present: true,
            include_dev: false,
        };

        let mut targets: Vec<ResolvedTarget> = Vec::new();
        let lib_kk = member.root.join(SOURCE).join("lib.kk");
        if let Ok(lm) = fs::symlink_metadata(&lib_kk) {
            if lm.file_type().is_symlink() {
                return Err(CheckFailure::Io(format!(
                    "Security error: `{}` cannot be a symlink",
                    lib_kk.display()
                )));
            }
            if lm.file_type().is_file() {
                targets.push(ResolvedTarget {
                    name: format!("{}:lib", pkg.name),
                    path: lib_kk,
                    kind: TargetKind::Lib,
                });
            }
        }
        let bins = discover_bins(&member.root, &member.manifest).map_err(CheckFailure::Io)?;
        targets.extend(bins);

        if targets.is_empty() {
            // Fall back to default package module (e.g., `src/mod.kk`).
            let module = deps::load_target_module(&ws_ctx, member, None, &base_resolve)
                .map_err(CheckFailure::Io)?;
            let res = check_module_with_cache(&module, edition, &cache, opts.strict_effects)?;
            all_warnings.extend(res.warnings);
            rendered_summaries.push(res.rendered_type);
        } else {
            let multi_in_pkg = targets.len() > 1 || !single_target_mode;
            for target in &targets {
                let module = deps::load_target_module(&ws_ctx, member, Some(target), &base_resolve)
                    .map_err(CheckFailure::Io)?;
                let res = check_module_with_cache(&module, edition, &cache, opts.strict_effects)?;
                all_warnings.extend(res.warnings);
                if multi_in_pkg {
                    rendered_summaries.push(format!("{}: {}", target.name, res.rendered_type));
                } else {
                    rendered_summaries.push(res.rendered_type);
                }
            }
        }

        if opts.tests {
            let mut dev_resolve = base_resolve.clone();
            dev_resolve.include_dev = true;

            let examples = discover_examples(&member.root).map_err(CheckFailure::Io)?;
            for ex in &examples {
                let module = deps::load_target_module(&ws_ctx, member, Some(ex), &dev_resolve)
                    .map_err(CheckFailure::Io)?;
                let res = check_module_with_cache(&module, edition, &cache, opts.strict_effects)?;
                all_warnings.extend(res.warnings);
                rendered_summaries.push(format!("example:{}: {}", ex.name, res.rendered_type));
            }

            let mut test_files = Vec::new();
            collect_test_kk_files_for_check(&member.root.join("tests"), None, &mut test_files)
                .map_err(CheckFailure::Io)?;
            collect_test_kk_files_for_check(
                &member.root.join(SOURCE),
                Some(&["-test.kk", "_test.kk"]),
                &mut test_files,
            )
            .map_err(CheckFailure::Io)?;
            if !test_files.is_empty() {
                let candidates =
                    load_workspace_member_candidates(&ws_ctx, member, &dev_resolve)
                        .map_err(CheckFailure::Io)?;
                for tf in &test_files {
                    let src = Source::path(tf).map_err(|_| {
                        CheckFailure::Io(format!("Could not read test file '{}'", tf.display()))
                    })?;
                    let self_stem = tf.file_stem().and_then(|s| s.to_str());
                    let siblings = select_referenced_siblings(&src, self_stem, &candidates);
                    let test_mod = Module::from_parts(src, siblings);
                    let res =
                        check_module_with_cache(&test_mod, edition, &cache, opts.strict_effects)?;
                    all_warnings.extend(res.warnings);
                    let label = tf
                        .strip_prefix(&member.root)
                        .unwrap_or(tf)
                        .display()
                        .to_string();
                    rendered_summaries.push(format!("test:{}: {}", label, res.rendered_type));
                }
            }
        }
    }

    let rendered_type = if rendered_summaries.len() == 1 {
        rendered_summaries.remove(0)
    } else {
        rendered_summaries.join(", ")
    };

    Ok(CheckSuccess {
        rendered_type,
        warnings: all_warnings,
    })
}

#[cfg(test)]
fn run_check(path: &std::path::Path, strict_effects: bool) -> Result<CheckSuccess, CheckFailure> {
    run_check_opts(&CheckOpts {
        path: path.to_path_buf(),
        strict_effects,
        ..CheckOpts::default()
    })
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn format_json_ok(checker: &str, ty: &str) -> String {
    format!(
        "{{\"ok\":true,\"checker\":{},\"type\":{}}}",
        json_escape(checker),
        json_escape(ty)
    )
}

fn format_json_ok_with_warnings(
    checker: &str,
    ty: &str,
    warnings: &[(String, DiagnosticInfo)],
) -> String {
    if warnings.is_empty() {
        return format_json_ok(checker, ty);
    }
    let mut items = String::from("[");
    for (idx, (file, w)) in warnings.iter().enumerate() {
        if idx > 0 {
            items.push(',');
        }
        let hint_json = match &w.hint {
            Some(h) => json_escape(h),
            None => "null".to_string(),
        };
        items.push_str(&format!(
            "{{\"file\":{},\"line\":{},\"col\":{},\"end_line\":{},\"end_col\":{},\"message\":{},\"hint\":{}}}",
            json_escape(file),
            w.range.start_line.saturating_add(1),
            w.range.start_col.saturating_add(1),
            w.range.end_line.saturating_add(1),
            w.range.end_col.saturating_add(1),
            json_escape(&w.message),
            hint_json
        ));
    }
    items.push(']');
    format!(
        "{{\"ok\":true,\"checker\":{},\"type\":{},\"warnings\":{}}}",
        json_escape(checker),
        json_escape(ty),
        items
    )
}

fn format_json_err(checker: &str, failure: &CheckFailure) -> String {
    match failure {
        CheckFailure::Io(msg) => format!(
            "{{\"ok\":false,\"checker\":{},\"error\":{{\"reason\":{},\"formatted\":{},\"notes\":[]}}}}",
            json_escape(checker),
            json_escape(msg),
            json_escape(msg)
        ),
        CheckFailure::Syntax(syn) => {
            let mut notes = String::from("[");
            for (idx, note) in syn.notes().iter().enumerate() {
                if idx > 0 {
                    notes.push(',');
                }
                let f = note.span.format();
                let hint_json = match &note.hint {
                    Some(h) => json_escape(h),
                    None => "null".to_string(),
                };
                let mut trace_json = String::from("[");
                for (tidx, (mname, cs)) in note.span.macro_trace().into_iter().enumerate() {
                    if tidx > 0 {
                        trace_json.push(',');
                    }
                    let csf = cs.format();
                    trace_json.push_str(&format!(
                        "{{\"macro\":{},\"file\":{},\"line\":{},\"col\":{}}}",
                        json_escape(&mname),
                        json_escape(&csf.path),
                        csf.start.saturating_add(1),
                        csf.start_col.saturating_add(1)
                    ));
                }
                trace_json.push(']');
                notes.push_str(&format!(
                    "{{\"file\":{},\"line\":{},\"col\":{},\"end_line\":{},\"end_col\":{},\"hint\":{},\"macro_trace\":{}}}",
                    json_escape(&f.path),
                    f.start.saturating_add(1),
                    f.start_col.saturating_add(1),
                    f.end(),
                    f.end_col.saturating_add(1),
                    hint_json,
                    trace_json
                ));
            }
            notes.push(']');
            format!(
                "{{\"ok\":false,\"checker\":{},\"error\":{{\"reason\":{},\"formatted\":{},\"notes\":{}}}}}",
                json_escape(checker),
                json_escape(syn.reason()),
                json_escape(&syn.to_string()),
                notes
            )
        }
    }
}

/// Runs static type checking on a `.kk` file, Umibudo package, or workspace
/// and prints its inferred type.
pub fn check_with_opts(opts: CheckOpts) -> Result<(), crate::error::CliError> {
    let checker = "hybrid";
    match run_check_opts(&opts) {
        Ok(ok) => {
            if opts.json {
                println!(
                    "{}",
                    format_json_ok_with_warnings(checker, &ok.rendered_type, &ok.warnings)
                );
            } else {
                for (file, w) in &ok.warnings {
                    eprintln!(
                        "warning: {}:{}:{}: {}",
                        file,
                        w.range.start_line.saturating_add(1),
                        w.range.start_col.saturating_add(1),
                        w.message
                    );
                    if let Some(ref hint) = w.hint {
                        eprintln!("  hint: {}", hint);
                    }
                }
                println!("ok: {}", ok.rendered_type);
            }
            Ok(())
        }
        Err(failure) => {
            if opts.json {
                println!("{}", format_json_err(checker, &failure));
                Err(crate::error::CliError::SilentExit(1))
            } else {
                match failure {
                    CheckFailure::Syntax(syn) => {
                        Err(crate::error::CliError::Message(syn.to_string()))
                    }
                    CheckFailure::Io(msg) => Err(crate::error::CliError::Message(msg)),
                }
            }
        }
    }
}

#[cfg(test)]
pub fn check(
    path: PathBuf,
    json: bool,
    strict_effects: bool,
) -> Result<(), crate::error::CliError> {
    check_with_opts(CheckOpts {
        path,
        json,
        strict_effects,
        ..CheckOpts::default()
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn json_escape_handles_special_chars() {
        assert_eq!(json_escape("a\"b\\c\nd\te"), "\"a\\\"b\\\\c\\nd\\te\"");
    }

    #[test]
    fn json_output_formats_ok_and_syntax_error() {
        let ok_json = format_json_ok("hybrid", "Int -> Int");
        assert_eq!(
            ok_json,
            "{\"ok\":true,\"checker\":\"hybrid\",\"type\":\"Int -> Int\"}"
        );

        let src = Source::source("1 + \"oops\"");
        let err = typecheck_with_prelude(src).unwrap_err();
        let err_json = format_json_err("hybrid", &CheckFailure::Syntax(err));
        assert!(err_json.starts_with("{\"ok\":false,\"checker\":\"hybrid\",\"error\":{"));
        assert!(err_json.contains("\"notes\":[{\"file\":"));
        assert!(err_json.contains("\"line\":1"));
        assert!(err_json.contains("\"macro_trace\":[]"));

        let mac_src = Source::source("macro bad = [x] -> quote do $x + \"nope\" end\nbad 1\n");
        let mac_err = typecheck_with_prelude(mac_src).unwrap_err();
        let mac_json = format_json_err("hybrid", &CheckFailure::Syntax(mac_err));
        assert!(
            mac_json.contains("\"macro_trace\":[{\"macro\":\"bad\""),
            "expected macro_trace in JSON diagnostic:\n{}",
            mac_json
        );
    }

    #[test]
    fn strict_effects_flag_rejects_unhandled_top_level_effects() {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("kk_strict_eff_{}", nanos));
        std::fs::create_dir_all(&dir).unwrap();
        let eff_file = dir.join("eff.kk");
        std::fs::write(&eff_file, "effect Unhandled-Io\nUnhandled-Io ()\n").unwrap();
        let pure_file = dir.join("pure.kk");
        std::fs::write(&pure_file, "f :: Int -> Int\nf = x -> x + 1\nf 41\n").unwrap();

        assert!(run_check(&eff_file, false).is_ok());
        assert!(run_check(&eff_file, true).is_err());
        assert!(run_check(&pure_file, true).is_ok());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn unused_variable_warnings_surface_in_check_and_json() {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("kk_unused_warn_{}", nanos));
        std::fs::create_dir_all(&dir).unwrap();

        let warn_file = dir.join("warn.kk");
        std::fs::write(
            &warn_file,
            "record Secret-Cfg = { secret :: String, host :: String }\n\
             host-of = cfg -> match cfg do\n\
                 | Secret-Cfg { secret, host } -> host\n\
             end\n\
             host-of (Secret-Cfg { secret = 'pw', host = 'db' })\n",
        )
        .unwrap();
        let res = run_check(&warn_file, false).unwrap_or_else(|_| panic!("expected ok"));
        assert_eq!(res.warnings.len(), 1, "expected 1 warning: {:?}", res.warnings);
        assert!(res.warnings[0].1.message.contains("`secret`"));
        assert!(res.warnings[0]
            .1
            .hint
            .as_deref()
            .is_some_and(|h| h.contains("secret = _")));
        let json = format_json_ok_with_warnings("hybrid", &res.rendered_type, &res.warnings);
        assert!(json.contains("\"warnings\":[{"), "got:\n{}", json);
        assert!(json.contains("Unused variable `secret`"), "got:\n{}", json);

        let clean_file = dir.join("clean.kk");
        std::fs::write(
            &clean_file,
            "record Secret-Cfg = { secret :: String, host :: String }\n\
             host-of = cfg -> match cfg do\n\
                 | Secret-Cfg { secret = _, host } -> host\n\
             end\n\
             host-of (Secret-Cfg { secret = 'pw', host = 'db' })\n",
        )
        .unwrap();
        let clean = run_check(&clean_file, false).unwrap_or_else(|_| panic!("expected ok"));
        assert!(clean.warnings.is_empty(), "expected 0 warnings: {:?}", clean.warnings);

        let _ = std::fs::remove_dir_all(&dir);
    }
}
