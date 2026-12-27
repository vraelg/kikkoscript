//! End-to-end CLI integration tests for Wave 6 `kk debug-grammar` flags,
//! Raku S05 `~` FAILGOAL diagnostics, `&`/`&&` conjunction tracing, and
//! `@jnthn`-style conditional breakpoints & interactive stepping.

use std::{
    fs,
    io::Write,
    path::PathBuf,
    process::{Command, Stdio},
    time::{SystemTime, UNIX_EPOCH},
};

fn kk_bin() -> &'static str {
    env!("CARGO_BIN_EXE_kk")
}

fn temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "kikko_wave6_{}_{}_{}",
        tag,
        std::process::id(),
        nanos
    ));
    fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn cli_debug_grammar_reports_goal_failure_why_json_and_interactive_breakpoints() {
    let dir = temp_dir("dbg");
    let grammar_path = dir.join("lang.kk");
    fs::write(
        &grammar_path,
        r#"
grammar Lang do
    rule top { ^ <stmt>+ $ }
    rule stmt { <kw-let> | <paren> }
    rule kw-let { [ <ident> & 'let' ] :: <ident> '=' <digit>+ }
    rule paren { '(' ~ ')' <ident>+ }
end
"#,
    )
    .unwrap();

    // 1. `--why` surfaces exact committed FAILGOAL expected-closer diagnostic.
    let out_why = Command::new(kk_bin())
        .args([
            "debug-grammar",
            "--why",
            grammar_path.to_str().unwrap(),
            "Lang",
            "top",
            "let x = 1\n( foo bar",
        ])
        .output()
        .unwrap();
    assert!(
        out_why.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_why.stderr)
    );
    let why_text = String::from_utf8(out_why.stdout).unwrap();
    assert!(why_text.contains("[committed]"), "got:\n{}", why_text);
    assert!(
        why_text.contains("Expected closing ')' (to match '(' at line 2:1)"),
        "got:\n{}",
        why_text
    );

    // 2. `--json` includes `committed: true`, `message`, `goals`, `cuts`, `conj`.
    let out_json = Command::new(kk_bin())
        .args([
            "debug-grammar",
            "--json",
            grammar_path.to_str().unwrap(),
            "Lang",
            "top",
            "let x = 1\n( foo bar",
        ])
        .output()
        .unwrap();
    assert!(out_json.status.success());
    let json_text = String::from_utf8(out_json.stdout).unwrap();
    assert!(json_text.contains("\"matched\": false"));
    assert!(json_text.contains("\"committed\": true"));
    assert!(json_text.contains("Expected closing ')'"));
    assert!(json_text.contains("\"goals\":"));
    assert!(json_text.contains("\"cuts\":"));
    assert!(json_text.contains("\"conj\":"));

    // 3. Interactive mode with CLI `--break`, `--ignore`, `rg`, `l`, `g`, `c`.
    let mut child = Command::new(kk_bin())
        .args([
            "debug-grammar",
            "--break",
            "paren if fail",
            "--ignore",
            "ws",
            "--max-steps=200000",
            grammar_path.to_str().unwrap(),
            "Lang",
            "top",
            "let x = 1\n( foo bar",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(b"bp list\nc\nl\ng\nw\nc\nc\n")
        .unwrap();
    let out_tui = child.wait_with_output().unwrap();
    assert!(
        out_tui.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_tui.stderr)
    );
    let tui_text = String::from_utf8(out_tui.stdout).unwrap();
    assert!(tui_text.contains("#1 paren if fail"), "got:\n{}", tui_text);
    assert!(tui_text.contains("GOAL FAIL paren"), "got:\n{}", tui_text);
    assert!(tui_text.contains("Input Context around byte"), "got:\n{}", tui_text);
    assert!(tui_text.contains("Goal-Matching Events (`~`):"), "got:\n{}", tui_text);
    assert!(tui_text.contains("NO MATCH"), "got:\n{}", tui_text);

    // 4. Malformed `--break` fails cleanly before running.
    let bad_bp = Command::new(kk_bin())
        .args([
            "debug-grammar",
            "--break",
            "paren if nonexistent",
            grammar_path.to_str().unwrap(),
            "Lang",
            "top",
            "let x = 1",
        ])
        .output()
        .unwrap();
    assert!(!bad_bp.status.success());
    let bad_err = String::from_utf8_lossy(&bad_bp.stderr);
    assert!(bad_err.contains("Invalid `--break`"), "got:\n{}", bad_err);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_debug_grammar_supports_multifile_sibling_use_and_pub_exports() {
    let dir = temp_dir("multifile");

    // Transitive sibling leaf module exporting base lexer rules via `@pub`.
    fs::write(
        dir.join("atoms.kk"),
        r#"
@pub { Atom-Tokens }

secret-token = /'private'/

grammar Atom-Tokens do
    flags #{:a}
    token ws { \s* }
    token ident { <alpha + [_]> <alnum + [_ -]>* }
    token num { <digit>+ }
end
"#,
    )
    .unwrap();

    // Intermediate sibling module importing from `atoms` and exporting a composed grammar.
    fs::write(
        dir.join("tokens.kk"),
        r#"
use atoms.{ Atom-Tokens }

@pub { Base-Tokens }

grammar Base-Tokens do
    flags #{:a}
    ..Atom-Tokens
    token semi { ';' }
end
"#,
    )
    .unwrap();

    // Target grammar file importing sibling `tokens` and also declaring `@pub`.
    let main_path = dir.join("config.kk");
    fs::write(
        &main_path,
        r#"
use tokens.{ Base-Tokens }

@pub { Config-Lang }

grammar Config-Lang do
    flags #{:a}
    ..Base-Tokens
    rule top { ^ <pair>+ $ }
    rule pair { $<k>=<ident> '=' :: $<v>=<num> <semi> }
end
"#,
    )
    .unwrap();

    // 1. Multi-file grammar with sibling `use` and `@pub` exports succeeds cleanly.
    let out_ok = Command::new(kk_bin())
        .args([
            "debug-grammar",
            "--json",
            main_path.to_str().unwrap(),
            "Config-Lang",
            "top",
            "port = 8080; workers = 4;",
        ])
        .output()
        .unwrap();
    assert!(
        out_ok.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_ok.stderr)
    );
    let ok_json = String::from_utf8(out_ok.stdout).unwrap();
    assert!(ok_json.contains("\"matched\": true"), "got:\n{}", ok_json);
    assert!(ok_json.contains("\"rule\": \"pair\""), "got:\n{}", ok_json);
    assert!(ok_json.contains("\"cuts\": 2"), "got:\n{}", ok_json);

    // 2. Private binding not listed in `@pub { ... }` is still rejected by module compilation.
    let private_path = dir.join("bad_private.kk");
    fs::write(
        &private_path,
        r#"
use atoms.{ secret-token }

grammar Bad do
    rule top { 'x' }
end
"#,
    )
    .unwrap();
    let out_priv = Command::new(kk_bin())
        .args([
            "debug-grammar",
            "--json",
            private_path.to_str().unwrap(),
            "Bad",
            "top",
            "x",
        ])
        .output()
        .unwrap();
    assert!(
        !out_priv.status.success(),
        "importing private sibling binding must fail"
    );

    // 3. Standalone single-file script without `@pub` or `use` continues to work identically.
    let single_path = dir.join("standalone.kk");
    fs::write(
        &single_path,
        r#"
grammar Standalone do
    rule top { <ident> '=' <digit>+ }
end
"#,
    )
    .unwrap();
    let out_single = Command::new(kk_bin())
        .args([
            "debug-grammar",
            "--json",
            single_path.to_str().unwrap(),
            "Standalone",
            "top",
            "x = 42",
        ])
        .output()
        .unwrap();
    assert!(
        out_single.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_single.stderr)
    );
    let single_json = String::from_utf8(out_single.stdout).unwrap();
    assert!(
        single_json.contains("\"matched\": true"),
        "got:\n{}",
        single_json
    );

    let _ = fs::remove_dir_all(&dir);
}
