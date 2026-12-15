//! `kk doc` — Markdown API documentation generator for KikkoScript files and
//! packages.

use std::{
    fs,
    path::{Path, PathBuf},
};

use kikkoscript::{
    extract_module_doc, render_module_markdown, render_package_markdown, ModuleDoc, Source,
};

/// Collects `.kk` source files from `target` (either a single file or a
/// directory tree, skipping symlinks, `.git`, `.umibudo`, `target`, and
/// `result` directories).
fn collect_kk_files(target: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    collect_kk_files_depth(target, out, 0)
}

fn collect_kk_files_depth(
    target: &Path,
    out: &mut Vec<PathBuf>,
    depth: usize,
) -> Result<(), String> {
    const MAX_DOC_DIR_DEPTH: usize = 64;
    if depth > MAX_DOC_DIR_DEPTH {
        return Err(format!(
            "Directory recursion limit ({}) exceeded at '{}'",
            MAX_DOC_DIR_DEPTH,
            target.display()
        ));
    }
    let meta = fs::symlink_metadata(target)
        .map_err(|_| format!("Path '{}' does not exist", target.display()))?;
    if meta.file_type().is_symlink() {
        if depth > 0 {
            return Ok(());
        }
        return Err(format!(
            "Refusing to document symlink '{}' directly",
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
                if name.starts_with('.') || matches!(name, "target" | "result") {
                    continue;
                }
            }
            collect_kk_files_depth(&entry, out, depth + 1)?;
        } else if entry_meta.is_file()
            && entry.extension().and_then(|e| e.to_str()) == Some("kk")
        {
            out.push(entry);
        }
    }
    Ok(())
}

/// Generates Markdown documentation for `path` (a single `.kk` file or a
/// package/directory) and returns the rendered Markdown string.
pub fn generate_markdown(path: &Path) -> Result<String, String> {
    let mut files = Vec::new();
    collect_kk_files(path, &mut files)?;
    if files.is_empty() {
        return Err(format!(
            "No `.kk` source files found under '{}'",
            path.display()
        ));
    }

    let mut modules: Vec<ModuleDoc> = Vec::with_capacity(files.len());
    for file in &files {
        let contents = fs::read_to_string(file)
            .map_err(|e| format!("Could not read '{}': {}", file.display(), e))?;
        let display_path = file.display().to_string();
        let src = Source::named(&contents, &display_path);
        let doc = extract_module_doc(src);
        if !doc.diagnostics.is_empty() {
            let first = &doc.diagnostics[0];
            return Err(format!(
                "Static error in '{}' at {}:{}: {}",
                display_path,
                first.range.start_line + 1,
                first.range.start_col + 1,
                first.message
            ));
        }
        modules.push(doc);
    }

    if modules.len() == 1 {
        Ok(render_module_markdown(&modules[0]))
    } else {
        let pkg_title = path
            .file_name()
            .and_then(|n| n.to_str())
            .filter(|s| !s.is_empty())
            .unwrap_or("KikkoScript Package");
        Ok(render_package_markdown(pkg_title, &modules))
    }
}

/// CLI entrypoint for `kk doc [--output FILE] [PATH]`.
pub fn doc(path: PathBuf, output: Option<PathBuf>) -> Result<(), String> {
    let markdown = generate_markdown(&path)?;
    match output {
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
            fs::write(&out_path, markdown)
                .map_err(|e| format!("Could not write '{}': {}", out_path.display(), e))?;
            Ok(())
        }
        None => {
            print!("{}", markdown);
            Ok(())
        }
    }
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
trait Show a = do
    show :: a -> String
end

;;; Validated TCP port module.
net = mod do
    ;;; Validated TCP port in `1..=65535`.
    opaque type Port = Int where n -> n >= 1 and n <= 65535

    ;;; Constructs a validated `Port`.
    make :: Int -> Port can Condition
    make = n -> n

    ;;; Unwraps a validated `Port` back to `Int`.
    raw :: Port -> Int can ()
    raw = p -> p + 0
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
            md.contains("opaque type Port = Int where"),
            "missing opaque type signature:\n{}",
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
            ";;;; Beta helpers.\n\n;;; Greets a name.\ngreet = name -> \"hi \" + name\n",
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
net = mod do
    ;;; TCP port in 1..65535.
    opaque type Port = Int where n -> n >= 1 and n <= 65535

    ;;; Constructs a validated `Port`.
    make :: Int -> Port can Condition
    make = n -> n

    ;;; Extracts the raw integer port.
    raw :: Port -> Int can ()
    raw = p -> p + 0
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
            md.contains("offset-port :: Add a => a -> a -> a"),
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
}
