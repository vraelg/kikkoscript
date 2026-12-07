use std::path::PathBuf;

use kikkoscript::{
    compiler::syntax::Syntax, typecheck_module_with_prelude, typecheck_module_with_prelude_hybrid,
    typecheck_module_with_prelude_union, typecheck_module_with_prelude_union_strict,
    typecheck_with_prelude, typecheck_with_prelude_hybrid, typecheck_with_prelude_union,
    typecheck_with_prelude_union_strict, Module, Source,
};

use crate::{cli::TypeSystem, manifest::Manifest, SOURCE};

enum CheckFailure {
    Syntax(Syntax),
    Io(String),
}

fn checker_name(types: TypeSystem, strict_exports: bool) -> &'static str {
    match (types, strict_exports) {
        (TypeSystem::Hm, _) => "hm",
        (TypeSystem::Union, false) => "union",
        (TypeSystem::Union, true) => "union-strict",
        (TypeSystem::Hybrid, _) => "hybrid",
    }
}

fn run_check(
    path: &PathBuf,
    types: TypeSystem,
    strict_exports: bool,
) -> Result<String, CheckFailure> {
    match types {
        TypeSystem::Hm => {
            let inferred = if path.is_file() {
                let source = Source::path(path).map_err(|_| {
                    CheckFailure::Io(format!("Could not find source file '{}'", path.display()))
                })?;
                typecheck_with_prelude(source).map_err(CheckFailure::Syntax)?
            } else {
                let (_manifest, root) = Manifest::package(path).map_err(CheckFailure::Io)?;
                let module =
                    Module::new_from_dir(&root.join(SOURCE)).map_err(CheckFailure::Io)?;
                typecheck_module_with_prelude(&module).map_err(CheckFailure::Syntax)?
            };
            Ok(inferred.to_string())
        }
        TypeSystem::Hybrid => {
            let inferred = if path.is_file() {
                let source = Source::path(path).map_err(|_| {
                    CheckFailure::Io(format!("Could not find source file '{}'", path.display()))
                })?;
                typecheck_with_prelude_hybrid(source).map_err(CheckFailure::Syntax)?
            } else {
                let (_manifest, root) = Manifest::package(path).map_err(CheckFailure::Io)?;
                let module =
                    Module::new_from_dir(&root.join(SOURCE)).map_err(CheckFailure::Io)?;
                typecheck_module_with_prelude_hybrid(&module).map_err(CheckFailure::Syntax)?
            };
            Ok(inferred.to_string())
        }
        TypeSystem::Union => {
            let inferred = if path.is_file() {
                let source = Source::path(path).map_err(|_| {
                    CheckFailure::Io(format!("Could not find source file '{}'", path.display()))
                })?;
                if strict_exports {
                    typecheck_with_prelude_union_strict(source).map_err(CheckFailure::Syntax)?
                } else {
                    typecheck_with_prelude_union(source).map_err(CheckFailure::Syntax)?
                }
            } else {
                let (_manifest, root) = Manifest::package(path).map_err(CheckFailure::Io)?;
                let module =
                    Module::new_from_dir(&root.join(SOURCE)).map_err(CheckFailure::Io)?;
                if strict_exports {
                    typecheck_module_with_prelude_union_strict(&module)
                        .map_err(CheckFailure::Syntax)?
                } else {
                    typecheck_module_with_prelude_union(&module).map_err(CheckFailure::Syntax)?
                }
            };
            Ok(inferred.to_string())
        }
    }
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
            for (idx, note) in syn.notes.iter().enumerate() {
                if idx > 0 {
                    notes.push(',');
                }
                let f = note.span.format();
                let hint_json = match &note.hint {
                    Some(h) => json_escape(h),
                    None => "null".to_string(),
                };
                notes.push_str(&format!(
                    "{{\"file\":{},\"line\":{},\"col\":{},\"end_line\":{},\"end_col\":{},\"hint\":{}}}",
                    json_escape(&f.path),
                    f.start + 1,
                    f.start_col + 1,
                    f.end(),
                    f.end_col + 1,
                    hint_json
                ));
            }
            notes.push(']');
            format!(
                "{{\"ok\":false,\"checker\":{},\"error\":{{\"reason\":{},\"formatted\":{},\"notes\":{}}}}}",
                json_escape(checker),
                json_escape(&syn.reason),
                json_escape(&syn.to_string()),
                notes
            )
        }
    }
}

/// Runs static type checking on a single `.kk` file or Umibudo package and
/// prints its inferred type (`--types=hm`, `--types=union`, or `--types=hybrid`).
/// When `json` is `true`, prints structured JSON diagnostics to stdout and
/// returns `Err(String::new())` on failure so `main` exits non-zero silently.
pub fn check(
    path: PathBuf,
    types: TypeSystem,
    strict_exports: bool,
    json: bool,
) -> Result<(), String> {
    let checker = checker_name(types, strict_exports);
    match run_check(&path, types, strict_exports) {
        Ok(rendered) => {
            if json {
                println!("{}", format_json_ok(checker, &rendered));
            } else {
                println!("ok: {}", rendered);
            }
            Ok(())
        }
        Err(failure) => {
            if json {
                println!("{}", format_json_err(checker, &failure));
                Err(String::new())
            } else {
                match failure {
                    CheckFailure::Syntax(syn) => Err(syn.to_string()),
                    CheckFailure::Io(msg) => Err(msg),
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
        let ok_json = format_json_ok("hm", "Int -> Int");
        assert_eq!(ok_json, "{\"ok\":true,\"checker\":\"hm\",\"type\":\"Int -> Int\"}");

        let src = Source::source("1 + \"oops\"");
        let err = typecheck_with_prelude(src).unwrap_err();
        let err_json = format_json_err("hm", &CheckFailure::Syntax(err));
        assert!(err_json.starts_with("{\"ok\":false,\"checker\":\"hm\",\"error\":{"));
        assert!(err_json.contains("\"notes\":[{\"file\":"));
        assert!(err_json.contains("\"line\":1"));
    }
}
