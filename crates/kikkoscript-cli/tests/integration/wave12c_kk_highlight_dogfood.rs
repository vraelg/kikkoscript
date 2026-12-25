//! Wave 12C Stage 2B-2 integration tests for canonical KK-in-KK highlight
//! grammar dogfooding across `kk lsp` (`textDocument/semanticTokens/range` and
//! resilient broken-buffer highlighting), `kk repl`, and `kk doc`.

#![forbid(unsafe_code)]

use std::{
    fs,
    io::Write,
    path::PathBuf,
    process::{Command, Stdio},
    time::{SystemTime, UNIX_EPOCH},
};

use kikkoscript::{
    docgen::{highlight_kk_ansi, highlight_kk_html, render_markdown_ansi},
    inspect::SEMANTIC_TOKEN_TYPES,
    json::JsonValue as Json,
};
use kikkoscript_cli::{decode_lsp_messages, run_lsp_stream_in_memory};

fn kk_bin() -> &'static str {
    env!("CARGO_BIN_EXE_kk")
}

fn temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "kikko_wave12c_hl_{}_{}_{}",
        tag,
        std::process::id(),
        nanos
    ));
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn frame(body: &str) -> Vec<u8> {
    format!("Content-Length: {}\r\n\r\n{}", body.len(), body).into_bytes()
}

fn json_str(s: &str) -> String {
    kikkoscript::json::stringify(&Json::Str(s.to_string()))
}

fn json_i64(v: &Json) -> Option<i64> {
    match v {
        Json::Int(n) => Some(*n),
        _ => None,
    }
}

fn response_by_id(msgs: &[Json], id: i64) -> &Json {
    msgs.iter()
        .find(|m| m.get("id").and_then(json_i64) == Some(id))
        .unwrap_or_else(|| panic!("missing JSON-RPC response for id {}", id))
}

fn decode_semantic_tokens(data: &[Json]) -> Vec<(u32, u32, u32, &'static str, u32)> {
    assert_eq!(
        data.len() % 5,
        0,
        "LSP semantic token data length must be a multiple of 5, got {}",
        data.len()
    );
    let mut out = Vec::with_capacity(data.len() / 5);
    let mut line = 0u32;
    let mut col = 0u32;
    for chunk in data.chunks_exact(5) {
        let dl = json_i64(&chunk[0]).unwrap() as u32;
        let dc = json_i64(&chunk[1]).unwrap() as u32;
        let len = json_i64(&chunk[2]).unwrap() as u32;
        let ty_idx = json_i64(&chunk[3]).unwrap() as usize;
        let mods = json_i64(&chunk[4]).unwrap() as u32;
        if dl == 0 {
            col += dc;
        } else {
            line += dl;
            col = dc;
        }
        out.push((line, col, len, SEMANTIC_TOKEN_TYPES[ty_idx], mods));
    }
    out
}

fn strip_ansi(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let bytes = s.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == 0x1b && i + 1 < bytes.len() && bytes[i + 1] == b'[' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'm' {
                i += 1;
            }
            if i < bytes.len() {
                i += 1;
            }
        } else {
            let ch = s[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

#[test]
fn lsp_semantic_tokens_range_advertised_and_handles_clean_broken_and_did_change_buffers() {
    let uri = "file:///mem/dogfood_hl.kk";
    let clean_doc = "\
record Point = { x :: Int, y :: Int }
double = n -> n * 2
msg = \"hello\"
answer = double 21
";

    let broken_with_heredoc = "\
record Point = { x :: Int }
doc = \"\"\"
  if true do 999 end
\"\"\"
broken = \"unclosed string mid-edit
after = 0xDEAD_BEEF
";

    let broken_unclosed_heredoc = "\
record Point = { x :: Int }
doc = \"\"\"
  if true do 999 end
  still inside heredoc
broken = \"now inside heredoc
after = 0xDEAD_BEEF
";

    let repaired_doc = "\
record Point = { x :: Int }
doc = \"\"\"
  if true do 999 end
\"\"\"
fixed = \"closed\"
after = 0xDEAD_BEEF
";

    let mut stream = Vec::new();
    stream.extend_from_slice(&frame(
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#,
    ));
    stream.extend_from_slice(&frame(
        r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#,
    ));
    // 1. Open clean document and query `semanticTokens/range` on lines 1..=2.
    stream.extend_from_slice(&frame(&format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":{},"languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
        json_str(uri),
        json_str(clean_doc),
    )));
    stream.extend_from_slice(&frame(&format!(
        r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/semanticTokens/range","params":{{"textDocument":{{"uri":{}}},"range":{{"start":{{"line":1,"character":0}},"end":{{"line":2,"character":20}}}}}}}}"#,
        json_str(uri),
    )));
    // Out-of-bounds, multi-line reversed, and same-line reversed ranges must return empty data cleanly.
    stream.extend_from_slice(&frame(&format!(
        r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/semanticTokens/range","params":{{"textDocument":{{"uri":{}}},"range":{{"start":{{"line":99,"character":0}},"end":{{"line":120,"character":0}}}}}}}}"#,
        json_str(uri),
    )));
    stream.extend_from_slice(&frame(&format!(
        r#"{{"jsonrpc":"2.0","id":4,"method":"textDocument/semanticTokens/range","params":{{"textDocument":{{"uri":{}}},"range":{{"start":{{"line":3,"character":0}},"end":{{"line":1,"character":0}}}}}}}}"#,
        json_str(uri),
    )));
    stream.extend_from_slice(&frame(&format!(
        r#"{{"jsonrpc":"2.0","id":10,"method":"textDocument/semanticTokens/range","params":{{"textDocument":{{"uri":{}}},"range":{{"start":{{"line":1,"character":12}},"end":{{"line":1,"character":4}}}}}}}}"#,
        json_str(uri),
    )));

    // 2. Edit to lex-broken buffer (heredoc + unclosed quote on line 4).
    stream.extend_from_slice(&frame(&format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didChange","params":{{"textDocument":{{"uri":{},"version":2}},"contentChanges":[{{"text":{}}}]}}}}"#,
        json_str(uri),
        json_str(broken_with_heredoc),
    )));
    stream.extend_from_slice(&frame(&format!(
        r#"{{"jsonrpc":"2.0","id":5,"method":"textDocument/semanticTokens/full","params":{{"textDocument":{{"uri":{}}}}}}}"#,
        json_str(uri),
    )));
    stream.extend_from_slice(&frame(&format!(
        r#"{{"jsonrpc":"2.0","id":6,"method":"textDocument/semanticTokens/range","params":{{"textDocument":{{"uri":{}}},"range":{{"start":{{"line":2,"character":0}},"end":{{"line":5,"character":40}}}}}}}}"#,
        json_str(uri),
    )));

    // 3. Edit line 3 to remove closing `"""`, leaving heredoc unclosed through lines 4..=5.
    stream.extend_from_slice(&frame(&format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didChange","params":{{"textDocument":{{"uri":{},"version":3}},"contentChanges":[{{"text":{}}}]}}}}"#,
        json_str(uri),
        json_str(broken_unclosed_heredoc),
    )));
    stream.extend_from_slice(&frame(&format!(
        r#"{{"jsonrpc":"2.0","id":7,"method":"textDocument/semanticTokens/range","params":{{"textDocument":{{"uri":{}}},"range":{{"start":{{"line":4,"character":0}},"end":{{"line":5,"character":40}}}}}}}}"#,
        json_str(uri),
    )));

    // 4. Repair buffer and confirm clean semantic tokens resume.
    stream.extend_from_slice(&frame(&format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didChange","params":{{"textDocument":{{"uri":{},"version":4}},"contentChanges":[{{"text":{}}}]}}}}"#,
        json_str(uri),
        json_str(repaired_doc),
    )));
    stream.extend_from_slice(&frame(&format!(
        r#"{{"jsonrpc":"2.0","id":8,"method":"textDocument/semanticTokens/range","params":{{"textDocument":{{"uri":{}}},"range":{{"start":{{"line":4,"character":0}},"end":{{"line":5,"character":40}}}}}}}}"#,
        json_str(uri),
    )));

    stream.extend_from_slice(&frame(
        r#"{"jsonrpc":"2.0","id":9,"method":"shutdown","params":null}"#,
    ));
    stream.extend_from_slice(&frame(
        r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
    ));

    let (clean_exit, out) = run_lsp_stream_in_memory(&stream).expect("LSP session must succeed");
    assert!(clean_exit, "LSP session must exit cleanly after shutdown");
    let msgs = decode_lsp_messages(&out).expect("LSP output must decode");

    // Verify `initialize` advertises `semanticTokensProvider.range == true` and `full == true`.
    let init = response_by_id(&msgs, 1);
    let stp = init
        .get("result")
        .and_then(|r| r.get("capabilities"))
        .and_then(|c| c.get("semanticTokensProvider"))
        .expect("semanticTokensProvider capability must exist");
    assert_eq!(stp.get("full"), Some(&Json::Bool(true)));
    assert_eq!(stp.get("range"), Some(&Json::Bool(true)));

    // Clean buffer `semanticTokens/range` on lines 1..=2.
    let clean_range_data = response_by_id(&msgs, 2)
        .get("result")
        .and_then(|r| r.get("data"))
        .and_then(Json::as_array)
        .expect("clean range data");
    let clean_range = decode_semantic_tokens(clean_range_data);
    assert!(!clean_range.is_empty(), "expected non-empty clean range tokens");
    assert!(
        clean_range.iter().all(|(line, ..)| *line >= 1 && *line <= 2),
        "clean range tokens leaked outside 1..=2: {:?}",
        clean_range
    );
    assert!(clean_range.iter().any(|(l, _, _, ty, _)| *l == 1 && *ty == "function"));
    assert!(clean_range.iter().any(|(l, _, _, ty, _)| *l == 2 && *ty == "string"));

    // Out-of-bounds, multi-line reversed, and same-line reversed ranges return empty data arrays.
    for id in [3, 4, 10] {
        let data = response_by_id(&msgs, id)
            .get("result")
            .and_then(|r| r.get("data"))
            .and_then(Json::as_array)
            .expect("empty range data");
        assert!(data.is_empty(), "id {} expected empty range data, got {:?}", id, data);
    }

    // Lex-broken buffer: verify lex diagnostic is preserved AND `full` tokens are populated.
    let diag_notifications: Vec<&Json> = msgs
        .iter()
        .filter(|m| m.get("method").and_then(Json::as_str) == Some("textDocument/publishDiagnostics"))
        .collect();
    assert!(diag_notifications.len() >= 4, "expected 4 diagnostic notifications");
    let broken_diags = diag_notifications[1]
        .get("params")
        .and_then(|p| p.get("diagnostics"))
        .and_then(Json::as_array)
        .expect("broken buffer diagnostics");
    assert!(
        !broken_diags.is_empty(),
        "lex-broken buffer must still publish a lex error diagnostic"
    );

    let broken_full_data = response_by_id(&msgs, 5)
        .get("result")
        .and_then(|r| r.get("data"))
        .and_then(Json::as_array)
        .expect("broken full data");
    let broken_full = decode_semantic_tokens(broken_full_data);
    assert!(!broken_full.is_empty(), "broken buffer full semantic tokens must be non-empty");
    assert!(broken_full.iter().any(|(l, _, _, ty, _)| *l == 0 && *ty == "keyword"));
    assert!(broken_full.iter().any(|(l, _, _, ty, _)| *l == 0 && *ty == "type"));
    assert!(broken_full.iter().any(|(l, _, _, ty, _)| *l == 4 && *ty == "string"));
    assert!(broken_full.iter().any(|(l, _, _, ty, _)| *l == 5 && *ty == "number"));

    // Lex-broken buffer `semanticTokens/range` on lines 2..=5 via cached IncrementalHighlighter.
    let broken_range_data = response_by_id(&msgs, 6)
        .get("result")
        .and_then(|r| r.get("data"))
        .and_then(Json::as_array)
        .expect("broken range data");
    let broken_range = decode_semantic_tokens(broken_range_data);
    assert!(!broken_range.is_empty());
    assert!(
        broken_range.iter().all(|(line, ..)| *line >= 2 && *line <= 5),
        "broken range tokens leaked outside 2..=5: {:?}",
        broken_range
    );
    // Line 2 is inside `"""..."""` -> strictly `string`, not `keyword`.
    let line2_toks: Vec<_> = broken_range.iter().filter(|(l, ..)| *l == 2).collect();
    assert!(!line2_toks.is_empty());
    assert!(
        line2_toks.iter().all(|(_, _, _, ty, _)| *ty == "string"),
        "heredoc line 2 must be string: {:?}",
        line2_toks
    );
    // Line 4 has unclosed string, line 5 recovers to `number`.
    assert!(broken_range.iter().any(|(l, _, _, ty, _)| *l == 4 && *ty == "string"));
    assert!(broken_range.iter().any(|(l, _, _, ty, _)| *l == 5 && *ty == "number"));

    // After `didChange` removes closing `"""` on line 3, lines 4..=5 inherit heredoc string state.
    let unclosed_hd_data = response_by_id(&msgs, 7)
        .get("result")
        .and_then(|r| r.get("data"))
        .and_then(Json::as_array)
        .expect("unclosed heredoc range data");
    let unclosed_hd = decode_semantic_tokens(unclosed_hd_data);
    assert!(!unclosed_hd.is_empty());
    assert!(
        unclosed_hd.iter().all(|(l, _, _, ty, _)| (*l == 4 || *l == 5) && *ty == "string"),
        "removing closing triple-quote must propagate heredoc string state to lines 4..=5: {:?}",
        unclosed_hd
    );

    // After repairing buffer, diagnostics clear and `semanticTokens/range` returns clean tokens.
    let repaired_diags = diag_notifications
        .last()
        .unwrap()
        .get("params")
        .and_then(|p| p.get("diagnostics"))
        .and_then(Json::as_array)
        .expect("repaired diagnostics");
    assert!(repaired_diags.is_empty(), "repaired buffer must have zero diagnostics");
    let repaired_range_data = response_by_id(&msgs, 8)
        .get("result")
        .and_then(|r| r.get("data"))
        .and_then(Json::as_array)
        .expect("repaired range data");
    let repaired_range = decode_semantic_tokens(repaired_range_data);
    assert!(repaired_range.iter().any(|(l, _, _, ty, _)| *l == 4 && *ty == "string"));
    assert!(repaired_range.iter().any(|(l, _, _, ty, _)| *l == 5 && *ty == "number"));
}

#[test]
fn kk_repl_highlights_output_when_color_enabled_and_stays_plain_under_no_color() {
    let script = ":type count\nx = 21 * 2\nx\n:env\n:quit\n";

    // 1. With `NO_COLOR=1`: zero ANSI escape sequences, exact plain output.
    let mut child_plain = Command::new(kk_bin())
        .arg("repl")
        .env("NO_COLOR", "1")
        .env_remove("CLICOLOR_FORCE")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn kk repl (plain)");
    child_plain
        .stdin
        .as_mut()
        .unwrap()
        .write_all(script.as_bytes())
        .unwrap();
    let out_plain = child_plain.wait_with_output().unwrap();
    assert!(
        out_plain.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_plain.stderr)
    );
    let plain_stdout = String::from_utf8_lossy(&out_plain.stdout);
    assert!(
        !plain_stdout.contains('\x1b'),
        "NO_COLOR=1 must suppress all ANSI escapes in kk repl:\n{}",
        plain_stdout
    );
    assert!(plain_stdout.contains(":: List[a] -> Int"), "got:\n{}", plain_stdout);
    assert!(plain_stdout.contains("= 42"), "got:\n{}", plain_stdout);
    assert!(plain_stdout.contains("  x :: Int"), "got:\n{}", plain_stdout);

    // 2. With `CLICOLOR_FORCE=1` (and no `NO_COLOR`): ANSI highlighted output that
    //    strips cleanly back to exact plain semantics.
    let mut child_color = Command::new(kk_bin())
        .arg("repl")
        .env_remove("NO_COLOR")
        .env_remove("CLICOLOR")
        .env("CLICOLOR_FORCE", "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn kk repl (color)");
    child_color
        .stdin
        .as_mut()
        .unwrap()
        .write_all(script.as_bytes())
        .unwrap();
    let out_color = child_color.wait_with_output().unwrap();
    assert!(
        out_color.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_color.stderr)
    );
    let color_stdout = String::from_utf8_lossy(&out_color.stdout);
    assert!(
        color_stdout.contains("\x1b["),
        "CLICOLOR_FORCE=1 must enable ANSI highlighting in kk repl:\n{}",
        color_stdout
    );
    let stripped = strip_ansi(&color_stdout);
    assert!(stripped.contains(":: List[a] -> Int"), "got:\n{}", stripped);
    assert!(stripped.contains("= 42"), "got:\n{}", stripped);
    assert!(stripped.contains("  x :: Int"), "got:\n{}", stripped);
}

#[test]
fn kk_doc_keeps_piped_and_file_markdown_pure_and_supports_ansi_and_html_helpers() {
    let dir = temp_dir("doc");
    let src_path = dir.join("math.kk");
    fs::write(
        &src_path,
        r#";;;; Math utilities.

;;; Doubles an integer.
;;;
;;; ```kk
;;; assert-eq (double 21) 42
;;; ```
double = n -> n * 2
"#,
    )
    .unwrap();

    // 1. Piped stdout (non-TTY, no CLICOLOR_FORCE): pure canonical Markdown, zero ANSI.
    let out_piped = Command::new(kk_bin())
        .arg("doc")
        .arg(&src_path)
        .env_remove("CLICOLOR_FORCE")
        .env_remove("NO_COLOR")
        .output()
        .unwrap();
    assert!(
        out_piped.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_piped.stderr)
    );
    let piped_md = String::from_utf8(out_piped.stdout).unwrap();
    assert!(!piped_md.contains('\x1b'), "piped kk doc must not emit ANSI:\n{}", piped_md);
    assert!(piped_md.contains("double :: Int -> Int"), "got:\n{}", piped_md);

    // 2. `--output <file>` even under `CLICOLOR_FORCE=1`: pure canonical Markdown on disk.
    let out_file = dir.join("math.md");
    let out_written = Command::new(kk_bin())
        .args(["doc", "--output"])
        .arg(&out_file)
        .arg(&src_path)
        .env_remove("NO_COLOR")
        .env("CLICOLOR_FORCE", "1")
        .output()
        .unwrap();
    assert!(
        out_written.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_written.stderr)
    );
    let disk_md = fs::read_to_string(&out_file).unwrap();
    assert!(!disk_md.contains('\x1b'), "--output file must never contain ANSI codes");
    assert_eq!(disk_md, piped_md);

    // 3. Forced color stdout (`CLICOLOR_FORCE=1` without `NO_COLOR`): highlights fenced kk blocks,
    //    and stripping ANSI recovers exact canonical Markdown byte-for-byte.
    let out_color = Command::new(kk_bin())
        .arg("doc")
        .arg(&src_path)
        .env_remove("NO_COLOR")
        .env_remove("CLICOLOR")
        .env("CLICOLOR_FORCE", "1")
        .output()
        .unwrap();
    assert!(
        out_color.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_color.stderr)
    );
    let color_md = String::from_utf8(out_color.stdout).unwrap();
    assert!(
        color_md.contains("\x1b["),
        "CLICOLOR_FORCE=1 kk doc stdout must highlight fenced kk blocks:\n{}",
        color_md
    );
    assert_eq!(strip_ansi(&color_md), piped_md);

    // 4. `NO_COLOR=1` overrides `CLICOLOR_FORCE=1`.
    let out_no_color = Command::new(kk_bin())
        .arg("doc")
        .arg(&src_path)
        .env("NO_COLOR", "1")
        .env("CLICOLOR_FORCE", "1")
        .output()
        .unwrap();
    assert!(out_no_color.status.success());
    let no_color_md = String::from_utf8(out_no_color.stdout).unwrap();
    assert!(!no_color_md.contains('\x1b'));
    assert_eq!(no_color_md, piped_md);

    // 5. Direct `docgen` ANSI/HTML/Markdown helpers.
    let snippet = "if a < b and c > 0 do \"ok & fine\" else \"no\" end";
    assert_eq!(highlight_kk_ansi(snippet, false), snippet);
    assert_eq!(strip_ansi(&highlight_kk_ansi(snippet, true)), snippet);
    let html = highlight_kk_html(snippet);
    assert!(html.contains("<span class=\"kk-keyword\">if</span>"));
    assert!(html.contains("&lt;") && html.contains("&gt;") && html.contains("&amp;"));
    assert_eq!(render_markdown_ansi(&piped_md, false), piped_md);
    assert_eq!(strip_ansi(&render_markdown_ansi(&piped_md, true)), piped_md);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn kk_doc_and_kk_repl_neutralize_terminal_escapes_in_ansi_mode_while_keeping_plain_verbatim() {
    let dir = temp_dir("sanitize");
    let src_path = dir.join("evil.kk");
    let evil_kk = concat!(
        ";;;; Module prose \x1b]52;c;YWJj\x07 and \u{202E}rtl.\n\n",
        ";;; Doc prose \x1b[2J clear.\n",
        ";;;\n",
        ";;; ```kk\n",
        ";;; ; \x1b]52;c;ZGF0YQ==\x07\n",
        ";;; x = 'foo\\n'\n",
        ";;; ```\n",
        "f = n -> n + 1\n",
    );
    fs::write(&src_path, evil_kk).unwrap();

    // 1. `kk doc --output <file>` under `CLICOLOR_FORCE=1` writes verbatim pure Markdown.
    let out_file = dir.join("evil.md");
    let out_written = Command::new(kk_bin())
        .args(["doc", "--output"])
        .arg(&out_file)
        .arg(&src_path)
        .env_remove("NO_COLOR")
        .env("CLICOLOR_FORCE", "1")
        .output()
        .unwrap();
    assert!(
        out_written.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_written.stderr)
    );
    let disk_md = fs::read_to_string(&out_file).unwrap();
    assert!(disk_md.contains("\x1b]52;c;YWJj\x07"));
    assert!(disk_md.contains("\x1b[2J"));

    // 2. `kk doc` colored stdout (`CLICOLOR_FORCE=1`) neutralizes raw OSC 52, CSI 2J, and BiDi RLO.
    let out_color = Command::new(kk_bin())
        .arg("doc")
        .arg(&src_path)
        .env_remove("NO_COLOR")
        .env_remove("CLICOLOR")
        .env("CLICOLOR_FORCE", "1")
        .output()
        .unwrap();
    assert!(
        out_color.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_color.stderr)
    );
    let color_md = String::from_utf8(out_color.stdout).unwrap();
    assert!(color_md.contains("\x1b["), "expected SGR highlight codes");
    assert!(!color_md.contains("\x1b]52;"), "raw OSC 52 leaked in kk doc stdout");
    assert!(!color_md.contains("\x1b[2J"), "raw CSI 2J leaked in kk doc stdout");
    assert!(!color_md.contains('\x07'), "raw BEL leaked in kk doc stdout");
    assert!(!color_md.contains('\u{202E}'), "raw BiDi RLO leaked in kk doc stdout");
    let stripped = strip_ansi(&color_md);
    assert!(!stripped.contains('\x1b'));
    assert!(stripped.contains("\\x1B]52;c;YWJj\\x07"));
    assert!(stripped.contains("\\x1B[2J"));
    assert!(stripped.contains("\\u{202E}rtl"));

    // 3. `kk repl` colored stdout (`CLICOLOR_FORCE=1`) neutralizes raw ESC/BiDi in values.
    let repl_script = "\"\x1b]52;c;YWJj\x07\u{202E}hi\"\n:quit\n";
    let mut child = Command::new(kk_bin())
        .arg("repl")
        .env_remove("NO_COLOR")
        .env_remove("CLICOLOR")
        .env("CLICOLOR_FORCE", "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn kk repl");
    child
        .stdin
        .as_mut()
        .unwrap()
        .write_all(repl_script.as_bytes())
        .unwrap();
    let out_repl = child.wait_with_output().unwrap();
    assert!(
        out_repl.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_repl.stderr)
    );
    let repl_stdout = String::from_utf8_lossy(&out_repl.stdout);
    assert!(repl_stdout.contains("\x1b["), "expected SGR highlight in kk repl");
    assert!(!repl_stdout.contains("\x1b]52;"), "raw OSC 52 leaked in kk repl stdout");
    assert!(!repl_stdout.contains('\x07'), "raw BEL leaked in kk repl stdout");
    assert!(!repl_stdout.contains('\u{202E}'), "raw BiDi RLO leaked in kk repl stdout");

    let _ = fs::remove_dir_all(&dir);
}
