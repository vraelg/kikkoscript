//! Pure-Rust golden snapshot tests (zero external dependencies).
//!
//! Run with `UPDATE_EXPECT=1 cargo test -p kikkoscript --test integration snapshots`
//! to regenerate checked-in `.snap` files under `tests/snapshots/`.

use std::{fs, path::Path};

use kikkoscript::{
    compile_source_checked, format_token_stream, typecheck_source, Source,
};

fn expect_snapshot(actual: &str, snap_name: &str) {
    let snap_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("snapshots");
    let snap_path = snap_dir.join(snap_name);
    let normalized = actual.replace("\r\n", "\n");

    if std::env::var_os("UPDATE_EXPECT").is_some() {
        fs::create_dir_all(&snap_dir).expect("create tests/snapshots dir");
        fs::write(&snap_path, &normalized).expect("write golden snapshot");
        return;
    }

    let expected = fs::read_to_string(&snap_path)
        .unwrap_or_else(|e| {
            panic!(
                "missing golden snapshot `{}` ({}); run with UPDATE_EXPECT=1 to generate",
                snap_path.display(),
                e
            )
        })
        .replace("\r\n", "\n");

    if normalized != expected {
        panic!(
            "golden snapshot mismatch for `{}`\n\n--- expected ---\n{}\n--- actual ---\n{}\n\nRun with UPDATE_EXPECT=1 to accept changes.",
            snap_name, expected, normalized
        );
    }
}

#[test]
fn snapshot_lex_token_stream() {
    let src = r#"
;; sample tokens
add :: (Int, Int) -> Int
add = (a, b) -> a + b
greeting = "hi ${name}"
pat = /<digit>+/
tag = :ok
"#;
    let rendered = format_token_stream(Source::named(src, "lex_sample.kk"))
        .expect("sample source should lex");
    expect_snapshot(&rendered, "lex-token-stream.snap");
}

#[test]
fn snapshot_multibyte_utf8_caret_diagnostic() {
    let src = "αβγ = \"héllo\"\nδ = αβγ + 42\n";
    let err = typecheck_source(Source::named(src, "utf8_sample.kk"))
        .expect_err("String + Int must produce a caret diagnostic");
    expect_snapshot(&err.to_string(), "utf8-caret-diagnostic.snap");
}

#[test]
fn snapshot_nested_macro_provenance_diagnostic() {
    let src = r#"
macro inner-bad = [x] -> quote do
    $x + "nope"
end
macro outer-wrap = [y] -> quote do
    inner-bad ($y)
end
outer-wrap 42
"#;
    let err = typecheck_source(Source::named(src, "macro_trace.kk"))
        .expect_err("nested macro type mismatch must render provenance frames");
    expect_snapshot(&err.to_string(), "macro-provenance-diagnostic.snap");
}

#[test]
fn snapshot_bytecode_disassembly() {
    let src = r#"
sum-to = n acc -> if n == 0 do acc else sum-to (n - 1) (acc + n) end
sum-to 10 0
"#;
    let (lambda, _) = compile_source_checked(Source::named(src, "sum_to.kk"))
        .expect("sum-to must compile");
    expect_snapshot(&format!("{}", lambda), "bytecode-disassembly.snap");
}
