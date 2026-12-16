use std::path::PathBuf;

use kikkoscript::{
    analyze_document,
    compiler::syntax::Syntax,
    inspect::{lint_module_with_prelude, DiagnosticInfo},
    typecheck_module_with_prelude, typecheck_with_prelude, Source,
};

use crate::{deps, manifest::Manifest};

enum CheckFailure {
    Syntax(Syntax),
    Io(String),
}

struct CheckSuccess {
    rendered_type: String,
    warnings: Vec<(String, DiagnosticInfo)>,
}

fn run_check(path: &PathBuf, strict_effects: bool) -> Result<CheckSuccess, CheckFailure> {
    if !path.exists() {
        return Err(CheckFailure::Io(format!(
            "Path '{}' does not exist",
            path.display()
        )));
    }
    let (inferred, source_for_err, warnings) = if path.is_file() {
        let source = Source::path(path).map_err(|_| {
            CheckFailure::Io(format!("Could not find source file '{}'", path.display()))
        })?;
        let inf = typecheck_with_prelude(std::sync::Arc::clone(&source))
            .map_err(CheckFailure::Syntax)?;
        let analysis = analyze_document(std::sync::Arc::clone(&source));
        let display_path = source.path_display();
        let ws = analysis
            .warnings
            .into_iter()
            .map(|w| (display_path.clone(), w))
            .collect();
        (inf, source, ws)
    } else {
        let (manifest, root) = Manifest::package(path).map_err(CheckFailure::Io)?;
        let module = deps::load_package_module(root, &manifest, false).map_err(CheckFailure::Io)?;
        let inf = typecheck_module_with_prelude(&module).map_err(CheckFailure::Syntax)?;
        let ws = lint_module_with_prelude(&module);
        (inf, std::sync::Arc::clone(module.source()), ws)
    };
    if strict_effects {
        let unhandled: Vec<&str> = inferred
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
                &kikkoscript::common::span::Span::point(&source_for_err, 0),
            )));
        }
    }
    Ok(CheckSuccess {
        rendered_type: inferred.to_string(),
        warnings,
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
            w.range.start_line + 1,
            w.range.start_col + 1,
            w.range.end_line + 1,
            w.range.end_col + 1,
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
                        csf.start + 1,
                        csf.start_col + 1
                    ));
                }
                trace_json.push(']');
                notes.push_str(&format!(
                    "{{\"file\":{},\"line\":{},\"col\":{},\"end_line\":{},\"end_col\":{},\"hint\":{},\"macro_trace\":{}}}",
                    json_escape(&f.path),
                    f.start + 1,
                    f.start_col + 1,
                    f.end(),
                    f.end_col + 1,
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

/// Runs static type checking on a single `.kk` file or Umibudo package and
/// prints its inferred type.
/// When `json` is `true`, prints structured JSON diagnostics to stdout and
/// returns `Err(CliError::SilentExit(1))` on failure so `main` exits non-zero
/// without duplicating diagnostics.
pub fn check(
    path: PathBuf,
    json: bool,
    strict_effects: bool,
) -> Result<(), crate::error::CliError> {
    let checker = "hybrid";
    match run_check(&path, strict_effects) {
        Ok(ok) => {
            if json {
                println!(
                    "{}",
                    format_json_ok_with_warnings(checker, &ok.rendered_type, &ok.warnings)
                );
            } else {
                for (file, w) in &ok.warnings {
                    eprintln!(
                        "warning: {}:{}:{}: {}",
                        file,
                        w.range.start_line + 1,
                        w.range.start_col + 1,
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
            if json {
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
