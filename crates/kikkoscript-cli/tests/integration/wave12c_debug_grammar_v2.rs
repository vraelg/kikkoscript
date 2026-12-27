//! End-to-end CLI integration tests for Wave 12C `kk debug-grammar` 2.0:
//! `--dfa-report`, `--explain-dfa`, `--verify-dfa`, `--flamegraph`,
//! `--profile --sort steps|alloc|backtracks|calls`, `--highlight`, `--json`,
//! `NO_COLOR`, and interactive 2.0 commands (`dfa`, `why-fallback`, `diff-dfa`,
//! `bench`, `heatmap`, `disasm`, `watch`, live `Goal`/`Cut` provenance).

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
        "kikko_wave12c_dbg2_{}_{}_{}",
        tag,
        std::process::id(),
        nanos
    ));
    fs::create_dir_all(&dir).unwrap();
    dir
}

const SAMPLE_GRAMMAR: &str = r#"
grammar DemoLang do
    flags #{:a}
    rule top { ^ <stmt>+ $ }
    rule stmt { <kw-stmt> | <paren> | <cut-tag> }
    rule kw-stmt { <tok> '=' <num> }
    rule paren { '(' ~ ')' <ident>+ }
    rule cut-tag { '#' :: <num> | '@' <num> }

    proto token tok { <*> }
    multi token tok:sym<let> { <sym> >> }
    multi token tok:sym<var> { <sym> >> }
    multi token tok:sym<ident> { <alpha + [_]> <alnum + [_]>* }
    multi token tok:sym<num> { <digit>+ }
    multi token tok:sym<ws> { <space>+ }

    token ident { <alpha + [_]> <alnum + [_]>* }
    token num { <digit>+ }
end
"#;

#[test]
fn cli_debug_grammar_v2_dfa_report_explain_verify_flamegraph_profile_highlight_and_json() {
    let dir = temp_dir("reports");
    let grammar_path = dir.join("demo.kk");
    fs::write(&grammar_path, SAMPLE_GRAMMAR).unwrap();
    let gpath = grammar_path.to_str().unwrap();
    let sample_input = "let = 10 var = 20 ( foo bar ) #42";

    // 1. `--dfa-report` works without positional input and prints compiled + rejected sites.
    let out_dfa = Command::new(kk_bin())
        .env("NO_COLOR", "1")
        .args(["debug-grammar", "--dfa-report", gpath, "DemoLang", "top"])
        .output()
        .unwrap();
    assert!(
        out_dfa.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_dfa.stderr)
    );
    let dfa_text = String::from_utf8(out_dfa.stdout).unwrap();
    assert!(dfa_text.contains("Compiled Grammar LTM-DFA Report:"), "got:\n{}", dfa_text);
    assert!(dfa_text.contains("COMPILED"), "got:\n{}", dfa_text);
    assert!(dfa_text.contains("REJECTED"), "got:\n{}", dfa_text);
    assert!(dfa_text.contains("cut barrier"), "got:\n{}", dfa_text);
    assert!(dfa_text.contains("right-wb"), "got:\n{}", dfa_text);
    assert!(!dfa_text.contains('\x1b'), "NO_COLOR must suppress ANSI escapes");

    // 2. `--dfa-report --json` emits valid RFC 8259 JSON.
    let out_dfa_json = Command::new(kk_bin())
        .args([
            "debug-grammar",
            "--dfa-report",
            "--json",
            gpath,
            "DemoLang",
            "top",
        ])
        .output()
        .unwrap();
    assert!(
        out_dfa_json.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_dfa_json.stderr)
    );
    let dfa_json = String::from_utf8(out_dfa_json.stdout).unwrap();
    kikkoscript::json::parse_strict(&dfa_json)
        .unwrap_or_else(|e| panic!("invalid JSON ({}):\n{}", e, dfa_json));
    assert!(dfa_json.contains("\"dfaReport\""));
    assert!(dfa_json.contains("\"dfaSites\""));

    // 3. `--explain-dfa` text and `--json`.
    let out_explain = Command::new(kk_bin())
        .env("NO_COLOR", "1")
        .args([
            "debug-grammar",
            "--explain-dfa",
            gpath,
            "DemoLang",
            "top",
            sample_input,
        ])
        .output()
        .unwrap();
    assert!(
        out_explain.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_explain.stderr)
    );
    let explain_text = String::from_utf8(out_explain.stdout).unwrap();
    assert!(explain_text.contains("LTM-DFA Runtime Telemetry"), "got:\n{}", explain_text);
    assert!(explain_text.contains("dfa_attempts:"), "got:\n{}", explain_text);
    assert!(explain_text.contains("Fallback Attribution by Reason:"), "got:\n{}", explain_text);

    let out_explain_json = Command::new(kk_bin())
        .args([
            "debug-grammar",
            "--explain-dfa",
            "--json",
            gpath,
            "DemoLang",
            "top",
            sample_input,
        ])
        .output()
        .unwrap();
    assert!(out_explain_json.status.success());
    let explain_json = String::from_utf8(out_explain_json.stdout).unwrap();
    kikkoscript::json::parse_strict(&explain_json)
        .unwrap_or_else(|e| panic!("invalid JSON ({}):\n{}", e, explain_json));
    assert!(explain_json.contains("\"explainDfa\""));
    assert!(explain_json.contains("\"dfaAttempts\""));

    // 4. `--verify-dfa` text and `--json`.
    let out_verify = Command::new(kk_bin())
        .env("NO_COLOR", "1")
        .args([
            "debug-grammar",
            "--verify-dfa",
            gpath,
            "DemoLang",
            "top",
            sample_input,
        ])
        .output()
        .unwrap();
    assert!(
        out_verify.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_verify.stderr)
    );
    let verify_text = String::from_utf8(out_verify.stdout).unwrap();
    assert!(verify_text.contains("LTM-DFA vs VM Parity Verification:"), "got:\n{}", verify_text);
    assert!(verify_text.contains("OK"), "got:\n{}", verify_text);
    assert!(verify_text.contains("dfa_steps:"), "got:\n{}", verify_text);

    let out_verify_json = Command::new(kk_bin())
        .args([
            "debug-grammar",
            "--verify-dfa",
            "--json",
            gpath,
            "DemoLang",
            "top",
            sample_input,
        ])
        .output()
        .unwrap();
    assert!(out_verify_json.status.success());
    let verify_json = String::from_utf8(out_verify_json.stdout).unwrap();
    kikkoscript::json::parse_strict(&verify_json)
        .unwrap_or_else(|e| panic!("invalid JSON ({}):\n{}", e, verify_json));
    assert!(verify_json.contains("\"verifyDfa\""));
    assert!(verify_json.contains("\"parity\": true"));

    // 5. `--flamegraph` emits pure folded stack lines (`stack <steps>`).
    let out_fg = Command::new(kk_bin())
        .args([
            "debug-grammar",
            "--flamegraph",
            gpath,
            "DemoLang",
            "top",
            sample_input,
        ])
        .output()
        .unwrap();
    assert!(
        out_fg.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_fg.stderr)
    );
    let fg_text = String::from_utf8(out_fg.stdout).unwrap();
    let fg_lines: Vec<&str> = fg_text.lines().collect();
    assert!(!fg_lines.is_empty(), "expected non-empty folded stack output");
    for line in &fg_lines {
        let (stack, count_str) = line
            .rsplit_once(' ')
            .unwrap_or_else(|| panic!("malformed folded stack line: {:?}", line));
        assert!(!stack.is_empty());
        let count: usize = count_str
            .parse()
            .unwrap_or_else(|_| panic!("non-numeric folded count in line: {:?}", line));
        assert!(count >= 1);
    }
    assert!(fg_text.contains("top;"), "expected nested call stack in flamegraph:\n{}", fg_text);

    // 6. `--profile --sort steps` (and `alloc`).
    let out_prof = Command::new(kk_bin())
        .env("NO_COLOR", "1")
        .args([
            "debug-grammar",
            "--profile",
            "--sort",
            "steps",
            gpath,
            "DemoLang",
            "top",
            sample_input,
        ])
        .output()
        .unwrap();
    assert!(out_prof.status.success());
    let prof_text = String::from_utf8(out_prof.stdout).unwrap();
    assert!(prof_text.contains("Rule & Backtrack Profile: [sort: steps]"), "got:\n{}", prof_text);
    assert!(prof_text.contains("steps(excl/incl)"), "got:\n{}", prof_text);
    assert!(prof_text.contains("alloc(delta/peak)"), "got:\n{}", prof_text);

    // 7. `--highlight <token-rule>` text (with NO_COLOR) and `--json`.
    let hl_input = "let foo 42 ??? var";
    let out_hl = Command::new(kk_bin())
        .env("NO_COLOR", "1")
        .args([
            "debug-grammar",
            "--highlight",
            "tok",
            gpath,
            "DemoLang",
            "top",
            hl_input,
        ])
        .output()
        .unwrap();
    assert!(
        out_hl.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_hl.stderr)
    );
    let hl_text = String::from_utf8(out_hl.stdout).unwrap();
    assert!(hl_text.contains("Highlight Scan (<tok>"), "got:\n{}", hl_text);
    assert!(hl_text.contains("Legend:"), "got:\n{}", hl_text);
    assert!(hl_text.contains("Skipped Gaps:"), "got:\n{}", hl_text);
    assert!(hl_text.contains("???"), "expected skipped gap `???`, got:\n{}", hl_text);
    assert!(!hl_text.contains('\x1b'), "NO_COLOR must suppress ANSI escapes");

    let out_hl_json = Command::new(kk_bin())
        .args([
            "debug-grammar",
            "--highlight=tok",
            "--json",
            gpath,
            "DemoLang",
            "top",
            hl_input,
        ])
        .output()
        .unwrap();
    assert!(out_hl_json.status.success());
    let hl_json = String::from_utf8(out_hl_json.stdout).unwrap();
    kikkoscript::json::parse_strict(&hl_json)
        .unwrap_or_else(|e| panic!("invalid JSON ({}):\n{}", e, hl_json));
    assert!(hl_json.contains("\"highlight\""));
    assert!(hl_json.contains("\"tokenRule\": \"tok\""));
    assert!(hl_json.contains("\"skipped\":"));

    // 8. Unknown highlight token rule fails cleanly with non-zero exit status.
    let out_bad_hl = Command::new(kk_bin())
        .args([
            "debug-grammar",
            "--highlight",
            "does_not_exist",
            gpath,
            "DemoLang",
            "top",
            hl_input,
        ])
        .output()
        .unwrap();
    assert!(!out_bad_hl.status.success());
    let bad_hl_err = String::from_utf8_lossy(&out_bad_hl.stderr);
    assert!(bad_hl_err.contains("Unknown highlight token rule"), "got:\n{}", bad_hl_err);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_debug_grammar_v2_interactive_commands_and_watchpoints() {
    let dir = temp_dir("repl");
    let grammar_path = dir.join("demo.kk");
    fs::write(&grammar_path, SAMPLE_GRAMMAR).unwrap();
    let gpath = grammar_path.to_str().unwrap();

    let mut child = Command::new(kk_bin())
        .env("NO_COLOR", "1")
        .args([
            "debug-grammar",
            gpath,
            "DemoLang",
            "top",
            "let = 10\n( foo bar",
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
        .write_all(
            concat!(
                "dfa tok\n",
                "why-fallback\n",
                "diff-dfa\n",
                "bench 4\n",
                "disasm paren\n",
                "profile --sort alloc\n",
                "heatmap\n",
                "watch furthest_pos >= 8\n",
                "watch list\n",
                "c\n",
                "i\n",
                "rg\n",
                "g\n",
                "t\n",
                "watch rm 1\n",
                "q\n"
            )
            .as_bytes(),
        )
        .unwrap();

    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(text.contains("Compiled Grammar LTM-DFA Report:"), "got:\n{}", text);
    assert!(text.contains("LTM-DFA Runtime Telemetry"), "got:\n{}", text);
    assert!(text.contains("LTM-DFA vs VM Parity Verification:"), "got:\n{}", text);
    assert!(text.contains("LTM-DFA vs VM Benchmark:"), "got:\n{}", text);
    assert!(text.contains("rule <paren>"), "got:\n{}", text);
    assert!(text.contains("[sort: alloc]"), "got:\n{}", text);
    assert!(text.contains("Input Backtrack & Step Heatmap"), "got:\n{}", text);
    assert!(text.contains("[watchpoint #1] furthest_pos >= 8 transitioned"), "got:\n{}", text);
    assert!(text.contains("Active Open Goals:"), "got:\n{}", text);
    assert!(text.contains("watchpoint #1 removed"), "got:\n{}", text);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_debug_grammar_wave12d_p2_max_depth_and_scaled_max_steps() {
    let dir = temp_dir("w12d_p2");
    let grammar_path = dir.join("deep.kk");
    fs::write(
        &grammar_path,
        r#"
grammar DeepParen do
    flags #{:a}
    rule top { '(' <top> ')' | 'x' }
end
"#,
    )
    .unwrap();
    let gpath = grammar_path.to_str().unwrap();
    let deep_input = format!("{}x{}", "(".repeat(200), ")".repeat(200));

    // 1. `--max-depth 512 --verify-dfa --json` emits valid JSON containing `"maxDepth": 512`
    //    and succeeds on 200-deep nesting (which exceeds the default 96 depth).
    let out_verify = Command::new(kk_bin())
        .env("NO_COLOR", "1")
        .args([
            "debug-grammar",
            "--max-depth",
            "512",
            "--max-steps",
            "15000000",
            "--verify-dfa",
            "--json",
            gpath,
            "DeepParen",
            "top",
            &deep_input,
        ])
        .output()
        .unwrap();
    assert!(
        out_verify.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_verify.stderr)
    );
    let verify_json = String::from_utf8(out_verify.stdout).unwrap();
    kikkoscript::json::parse_strict(&verify_json)
        .unwrap_or_else(|e| panic!("invalid JSON ({}):\n{}", e, verify_json));
    assert!(
        verify_json.contains("\"maxDepth\": 512") || verify_json.contains("\"maxDepth\":512"),
        "expected maxDepth 512 in JSON:\n{}",
        verify_json
    );
    assert!(
        verify_json.contains("\"parity\": true") || verify_json.contains("\"parity\":true"),
        "expected parity true in JSON:\n{}",
        verify_json
    );

    // 2. `--max-depth 512 --max-steps 15000000 --trace` parses 200-deep input cleanly.
    let out_trace = Command::new(kk_bin())
        .env("NO_COLOR", "1")
        .args([
            "debug-grammar",
            "--max-depth",
            "512",
            "--max-steps",
            "15000000",
            "--trace",
            gpath,
            "DeepParen",
            "top",
            &deep_input,
        ])
        .output()
        .unwrap();
    assert!(
        out_trace.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_trace.stderr)
    );
    let trace_text = String::from_utf8(out_trace.stdout).unwrap();
    assert!(
        trace_text.contains("OK top [0..401]"),
        "expected full-span OK top [0..401] in trace output, got:\n{}",
        trace_text
    );

    // 3. Invalid `--max-depth 0` and `--max-depth 9999` fail cleanly with non-zero exit.
    for bad_depth in ["0", "9999"] {
        let out_bad = Command::new(kk_bin())
            .args([
                "debug-grammar",
                "--max-depth",
                bad_depth,
                gpath,
                "DeepParen",
                "top",
                "x",
            ])
            .output()
            .unwrap();
        assert!(
            !out_bad.status.success(),
            "expected failure for --max-depth {}",
            bad_depth
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
