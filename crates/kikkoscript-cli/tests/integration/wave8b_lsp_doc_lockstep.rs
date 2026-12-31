//! Wave 8b permanent regression tests for `kk lsp` and `kk doc` across all
//! Milestones 10a-10c constructs:
//! - `HasFields` (`r has { field :: T } => ...`), nominal `record` / `opaque record`,
//!   and `end`/`do` shorthand record punning
//! - Struct-variant ADT braces (`| Circle { radius :: Float }`)
//! - `actions Name for Grammar do ... end` + `..Base` spread + `:sym<...>`/`:sym('...')`
//!   + named `($param)` rule headers
//! - Tuple `.0` / `.0.1` projections and `_` numeric digit separators
//! - Zero `<name>#mh` private macro helper leaks across LSP completion, hover,
//!   documentSymbol, semanticTokens, rename, and `kk doc` output
//! - New 10a-10c prelude/builtin completions and `:std/invalid-utf8-boundary` hover

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use std::sync::Arc;

use kikkoscript::{
    extract_module_doc, extract_module_doc_in_module,
    inspect::{analyze_document, lint_module_with_prelude, SEMANTIC_TOKEN_TYPES},
    json::JsonValue as Json,
    render_module_markdown, Module, Source,
};
use kikkoscript_cli::{decode_lsp_messages, run_lsp_stream_in_memory};

fn frame(body: &str) -> Vec<u8> {
    format!("Content-Length: {}\r\n\r\n{}", body.len(), body).into_bytes()
}

fn json_str(s: &str) -> String {
    kikkoscript::json::stringify(&Json::Str(s.to_string()))
}

fn run_lsp_requests(messages: &[String]) -> Vec<Json> {
    let mut stream = Vec::new();
    stream.extend_from_slice(&frame(
        r#"{"jsonrpc":"2.0","id":0,"method":"initialize","params":{}}"#,
    ));
    for m in messages {
        stream.extend_from_slice(&frame(m));
    }
    stream.extend_from_slice(&frame(
        r#"{"jsonrpc":"2.0","id":9999,"method":"shutdown","params":null}"#,
    ));
    stream.extend_from_slice(&frame(
        r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
    ));
    let (clean, out) = run_lsp_stream_in_memory(&stream).expect("LSP session should succeed");
    assert!(clean, "LSP session must exit cleanly after shutdown");
    decode_lsp_messages(&out).expect("LSP responses must decode as valid JSON-RPC")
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

fn diagnostics_for_uri(msgs: &[Json], uri: &str) -> Vec<Json> {
    msgs.iter()
        .rfind(|m| {
            m.get("method").and_then(Json::as_str) == Some("textDocument/publishDiagnostics")
                && m.get("params")
                    .and_then(|p| p.get("uri"))
                    .and_then(Json::as_str)
                    == Some(uri)
        })
        .and_then(|m| m.get("params"))
        .and_then(|p| p.get("diagnostics"))
        .and_then(Json::as_array)
        .map(<[Json]>::to_vec)
        .unwrap_or_default()
}

fn find_pos(src: &str, needle: &str) -> (usize, usize) {
    let off = src
        .find(needle)
        .unwrap_or_else(|| panic!("needle `{}` not found in source", needle));
    let mut line = 0usize;
    let mut col = 0usize;
    for ch in src[..off].chars() {
        if ch == '\n' {
            line += 1;
            col = 0;
        } else {
            col += ch.len_utf16();
        }
    }
    (line, col)
}

fn decode_semantic_tokens_with_types(data: &[Json]) -> Vec<(u32, u32, u32, &'static str, u32)> {
    let mut out = Vec::new();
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

fn collect_all_strings(val: &Json, out: &mut Vec<String>) {
    match val {
        Json::Str(s) => out.push(s.clone()),
        Json::Array(xs) => {
            for x in xs {
                collect_all_strings(x, out);
            }
        }
        Json::Object(map) => {
            for (k, v) in map {
                out.push(k.clone());
                collect_all_strings(v, out);
            }
        }
        _ => {}
    }
}

#[test]
fn wave8b_lsp_and_doc_has_fields_nominal_records_and_end_punning() {
    let uri = "file:///mem/records_has_fields.kk";
    let src = r#";;;; Nominal records, opaque records, HasFields, and end/do punning.

;;; Byte span record using `end` field punning.
record Byte-Span = {
    start :: Int,
    end :: Int,
}

;;; Sealed token module.
vault = module do
    @pub { Secret, make-secret }
    ;;; Opaque token wrapper.
    opaque record Secret = { raw :: String }
    make-secret = s -> Secret { raw = s }
end

;;; Preserves nominal type while requiring `.start :: Int`.
touch-span :: r has { start :: Int } => r -> r
touch-span = r -> do
    _ = r.start
    r
end

build-span = -> do
    start = 1_000
    end = 2_000
    s = Byte-Span { start, end }
    touch-span s
end

res = build-span ()
(res.start, res.end, vault.make-secret "ok")
"#;

    let (has_line, has_col) = find_pos(src, "has { start");
    let (touch_line, touch_col) = find_pos(src, "touch-span =");
    let (ctor_line, ctor_col) = find_pos(src, "Byte-Span { start");
    let (pun_end_line, pun_end_col) = find_pos(src, "end }");
    let (num_line, num_col) = find_pos(src, "1_000");

    let msgs = run_lsp_requests(&[
        format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":{},"text":{}}}}}}}"#,
            json_str(uri),
            json_str(src)
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":1,"method":"textDocument/hover","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}}}}}}"#,
            json_str(uri),
            touch_line,
            touch_col
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/definition","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}}}}}}"#,
            json_str(uri),
            ctor_line,
            ctor_col
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/semanticTokens/full","params":{{"textDocument":{{"uri":{}}}}}}}"#,
            json_str(uri)
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":4,"method":"textDocument/rename","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}},"newName":"Text-Span"}}}}"#,
            json_str(uri),
            ctor_line,
            ctor_col
        ),
    ]);

    let diags = diagnostics_for_uri(&msgs, uri);
    let errors: Vec<&Json> = diags
        .iter()
        .filter(|d| d.get("severity").and_then(json_i64) == Some(1))
        .collect();
    assert!(errors.is_empty(), "expected zero errors, got {:?}", errors);

    // 1. Hover on `touch-span` renders `has { start :: Int }`.
    let hover = response_by_id(&msgs, 1)
        .get("result")
        .and_then(|r| r.get("contents"))
        .and_then(|c| c.get("value"))
        .and_then(Json::as_str)
        .expect("hover on touch-span must exist");
    assert!(
        hover.contains("has { start :: Int }"),
        "expected HasFields constraint in hover, got:\n{}",
        hover
    );

    // 2. Definition on `Byte-Span { start, end }` jumps to `record Byte-Span`.
    let (decl_line, _) = find_pos(src, "record Byte-Span");
    let def_line = response_by_id(&msgs, 2)
        .get("result")
        .and_then(|r| r.get("range"))
        .and_then(|r| r.get("start"))
        .and_then(|s| s.get("line"))
        .and_then(json_i64)
        .expect("definition for Byte-Span must exist") as usize;
    assert_eq!(def_line, decl_line);

    // 3. Semantic tokens classify contextual `has` as keyword, `Byte-Span` as struct,
    //    punned `end` inside `Byte-Span { start, end }` as variable (not keyword),
    //    and `1_000` underscore literal as number.
    let sem_data = response_by_id(&msgs, 3)
        .get("result")
        .and_then(|r| r.get("data"))
        .and_then(Json::as_array)
        .expect("semantic tokens data must be array");
    let tokens = decode_semantic_tokens_with_types(sem_data);
    assert!(
        tokens
            .iter()
            .any(|&(l, c, len, ty, _)| l as usize == has_line && c as usize == has_col && len == 3 && ty == "keyword"),
        "expected contextual `has` to be classified as keyword, tokens on line {}: {:?}",
        has_line,
        tokens.iter().filter(|t| t.0 as usize == has_line).collect::<Vec<_>>()
    );
    assert!(
        tokens
            .iter()
            .any(|&(l, c, _, ty, _)| l as usize == ctor_line && c as usize == ctor_col && ty == "struct"),
        "expected `Byte-Span` to be classified as struct, tokens on line {}: {:?}",
        ctor_line,
        tokens.iter().filter(|t| t.0 as usize == ctor_line).collect::<Vec<_>>()
    );
    assert!(
        tokens
            .iter()
            .any(|&(l, c, len, ty, _)| l as usize == pun_end_line && c as usize == pun_end_col && len == 3 && ty != "keyword"),
        "expected punned `end` in `Byte-Span {{ start, end }}` NOT to be classified as keyword, tokens on line {}: {:?}",
        pun_end_line,
        tokens.iter().filter(|t| t.0 as usize == pun_end_line).collect::<Vec<_>>()
    );
    assert!(
        tokens
            .iter()
            .any(|&(l, c, len, ty, _)| l as usize == num_line && c as usize == num_col && len == 5 && ty == "number"),
        "expected `1_000` to be classified as number, tokens on line {}: {:?}",
        num_line,
        tokens.iter().filter(|t| t.0 as usize == num_line).collect::<Vec<_>>()
    );

    // 4. Rename `Byte-Span` -> `Text-Span` updates both declaration and constructor.
    let rename_edits = response_by_id(&msgs, 4)
        .get("result")
        .and_then(|r| r.get("changes"))
        .and_then(|c| c.get(uri))
        .and_then(Json::as_array)
        .expect("rename must produce edits for Byte-Span");
    assert!(
        rename_edits.len() >= 2,
        "expected at least 2 rename edits (decl + ctor), got {:?}",
        rename_edits
    );

    // 5. `kk doc` renders record, opaque record, and HasFields cleanly.
    let doc = extract_module_doc(Source::named(src, "records_has_fields.kk"));
    assert!(doc.diagnostics.is_empty(), "doc diagnostics: {:?}", doc.diagnostics);
    let md = render_module_markdown(&doc);
    assert!(md.contains("record Byte-Span"), "missing record in doc:\n{}", md);
    assert!(md.contains("opaque record Secret"), "missing opaque record in doc:\n{}", md);
    assert!(md.contains("has { start :: Int }"), "missing HasFields in doc:\n{}", md);
    assert!(!md.contains('!'), "doc output must contain zero exclamation marks");
}

#[test]
fn wave8b_lsp_and_doc_struct_variant_adts() {
    let uri = "file:///mem/struct_adt.kk";
    let src = r#";;;; Geometry shapes using struct-variant ADT braces.

;;; Closed shape ADT with named struct variants.
type Shape =
    | Circle { radius :: Float }
    | Rect { width :: Float, height :: Float }

area :: Shape -> Float
area = s -> match s do
    | Circle { radius } -> 3.14 * radius * radius
    | Rect { width, height } -> width * height
end

unit-circle = Circle { radius = 1.0 }
area unit-circle
"#;

    let (decl_circle_line, _) = find_pos(src, "| Circle {");
    let (pat_circle_line, pat_circle_col) = find_pos(src, "Circle { radius }");
    let (val_circle_line, val_circle_col) = find_pos(src, "Circle { radius = 1.0 }");

    let msgs = run_lsp_requests(&[
        format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":{},"text":{}}}}}}}"#,
            json_str(uri),
            json_str(src)
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":1,"method":"textDocument/hover","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}}}}}}"#,
            json_str(uri),
            val_circle_line,
            val_circle_col
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/definition","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}}}}}}"#,
            json_str(uri),
            val_circle_line,
            val_circle_col
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/definition","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}}}}}}"#,
            json_str(uri),
            pat_circle_line,
            pat_circle_col
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":4,"method":"textDocument/semanticTokens/full","params":{{"textDocument":{{"uri":{}}}}}}}"#,
            json_str(uri)
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":5,"method":"textDocument/rename","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}},"newName":"Disk"}}}}"#,
            json_str(uri),
            val_circle_line,
            val_circle_col
        ),
    ]);

    let diags = diagnostics_for_uri(&msgs, uri);
    assert!(diags.is_empty(), "expected zero diagnostics, got {:?}", diags);

    // 1. Hover on struct-variant constructor `Circle { radius = 1.0 }`.
    let hover = response_by_id(&msgs, 1)
        .get("result")
        .and_then(|r| r.get("contents"))
        .and_then(|c| c.get("value"))
        .and_then(Json::as_str)
        .expect("hover on struct-variant Circle must exist");
    assert!(
        hover.contains("type Shape") && hover.contains("Circle"),
        "expected Shape ADT hover on Circle, got:\n{}",
        hover
    );

    // 2. Definition from BOTH construction and pattern sites jumps to variant decl.
    for req_id in [2, 3] {
        let def_line = response_by_id(&msgs, req_id)
            .get("result")
            .and_then(|r| r.get("range"))
            .and_then(|r| r.get("start"))
            .and_then(|s| s.get("line"))
            .and_then(json_i64)
            .unwrap_or_else(|| panic!("definition missing for req {}", req_id)) as usize;
        assert_eq!(def_line, decl_circle_line);
    }

    // 3. Semantic tokens classify Circle as `enumMember` at decl, pattern, and ctor sites.
    let sem_data = response_by_id(&msgs, 4)
        .get("result")
        .and_then(|r| r.get("data"))
        .and_then(Json::as_array)
        .unwrap();
    let tokens = decode_semantic_tokens_with_types(sem_data);
    for (line, col, label) in [
        (pat_circle_line, pat_circle_col, "pattern Circle"),
        (val_circle_line, val_circle_col, "ctor Circle"),
    ] {
        assert!(
            tokens
                .iter()
                .any(|&(l, c, _, ty, _)| l as usize == line && c as usize == col && ty == "enumMember"),
            "expected {} to be classified as enumMember, got {:?}",
            label,
            tokens.iter().filter(|t| t.0 as usize == line).collect::<Vec<_>>()
        );
    }

    // 4. Rename `Circle` -> `Disk` updates decl, pattern, and ctor (3 edits).
    let edits = response_by_id(&msgs, 5)
        .get("result")
        .and_then(|r| r.get("changes"))
        .and_then(|c| c.get(uri))
        .and_then(Json::as_array)
        .expect("rename on struct-variant constructor must produce edits");
    assert_eq!(
        edits.len(),
        3,
        "expected 3 edits (decl + pattern + ctor) for Circle rename, got {:?}",
        edits
    );

    // 5. `kk doc` renders struct-variant ADT cleanly.
    let doc = extract_module_doc(Source::named(src, "struct_adt.kk"));
    assert!(doc.diagnostics.is_empty());
    let md = render_module_markdown(&doc);
    assert!(md.contains("type Shape"), "missing Shape in doc:\n{}", md);
    assert!(md.contains("Circle { radius :: Float }"), "missing struct-variant in doc:\n{}", md);
}

#[test]
fn wave8b_lsp_and_doc_actions_blocks_and_tuple_projections() {
    let uri = "file:///mem/actions_tuples.kk";
    let src = r#";;;; Typed grammar actions and tuple projections.

grammar Base-G do
    token ws { \s+ }
    token quoted($q) { $q <-[\n]>* $q }
end

grammar Calc-G do
    ..Base-G
    proto token term { <*> }
    multi token term:sym<int> { \d+ }
    multi token op:sym('->') { '->' }
    rule TOP { <term> }
end

;;; Typed evaluator for `Calc-G`.
actions Calc-Eval for Calc-G do
    term:sym<int> = ctx -> result-or 0 (parse-int ctx.text)
    TOP = ctx -> ctx.term
end

pair = (42_000, "ok")
nested = ((1, "inner"), true)
first-val = pair.0
deep-val = nested.0.1
get-first :: (Int, String) -> Int
get-first = .0
firsts = map get-first [(1, "a"), (2, "b")]
(Calc-Eval.parse.TOP "123", first-val, deep-val, firsts)
"#;

    let (gram_decl_line, _) = find_pos(src, "grammar Calc-G");
    let (act_eval_line, act_eval_col) = find_pos(src, "Calc-Eval for");
    let (act_gram_line, act_gram_col) = find_pos(src, "Calc-G do\n    term");
    let (sym_rule_line, sym_rule_col) = find_pos(src, "term:sym<int> =");
    let (pair0_line, pair0_col) = find_pos(src, "pair.0");
    let (deep1_line, deep1_col) = find_pos(src, "nested.0.1");
    let (sec0_line, sec0_col) = find_pos(src, "get-first = .0");
    let sec0_col = sec0_col + "get-first = ".len();

    let msgs = run_lsp_requests(&[
        format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":{},"text":{}}}}}}}"#,
            json_str(uri),
            json_str(src)
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":1,"method":"textDocument/hover","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}}}}}}"#,
            json_str(uri),
            act_eval_line,
            act_eval_col
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/definition","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}}}}}}"#,
            json_str(uri),
            act_gram_line,
            act_gram_col
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/hover","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}}}}}}"#,
            json_str(uri),
            sym_rule_line,
            sym_rule_col
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":4,"method":"textDocument/hover","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}}}}}}"#,
            json_str(uri),
            pair0_line,
            pair0_col + 5
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":5,"method":"textDocument/hover","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}}}}}}"#,
            json_str(uri),
            deep1_line,
            deep1_col + 9
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":6,"method":"textDocument/hover","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}}}}}}"#,
            json_str(uri),
            sec0_line,
            sec0_col
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":7,"method":"textDocument/semanticTokens/full","params":{{"textDocument":{{"uri":{}}}}}}}"#,
            json_str(uri)
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":8,"method":"textDocument/rename","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}},"newName":"Expr-Eval"}}}}"#,
            json_str(uri),
            act_eval_line,
            act_eval_col
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":9,"method":"textDocument/rename","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}},"newName":"actions"}}}}"#,
            json_str(uri),
            pair0_line,
            pair0_col
        ),
    ]);

    let diags = diagnostics_for_uri(&msgs, uri);
    let errors: Vec<&Json> = diags
        .iter()
        .filter(|d| d.get("severity").and_then(json_i64) == Some(1))
        .collect();
    assert!(errors.is_empty(), "expected zero errors, got {:?}", errors);

    // 1. Hover on `Calc-Eval` has clean `{ parse :: ..., reduce :: ... }` with zero `__kikko_`.
    let eval_hover = response_by_id(&msgs, 1)
        .get("result")
        .and_then(|r| r.get("contents"))
        .and_then(|c| c.get("value"))
        .and_then(Json::as_str)
        .expect("hover on Calc-Eval must exist");
    assert!(
        eval_hover.contains("parse") && eval_hover.contains("reduce"),
        "expected parse/reduce fields in Calc-Eval hover, got:\n{}",
        eval_hover
    );
    assert!(
        !eval_hover.contains("__kikko_"),
        "Calc-Eval hover must not leak internal __kikko_ names:\n{}",
        eval_hover
    );

    // 2. Definition on `Calc-G` inside `actions Calc-Eval for Calc-G` jumps to `grammar Calc-G`.
    let gram_def_line = response_by_id(&msgs, 2)
        .get("result")
        .and_then(|r| r.get("range"))
        .and_then(|r| r.get("start"))
        .and_then(|s| s.get("line"))
        .and_then(json_i64)
        .expect("definition on Calc-G in actions header must exist") as usize;
    assert_eq!(gram_def_line, gram_decl_line);

    // 3. Hover on `term:sym<int>` action rule must NOT leak `__kikko_act_fn_*`.
    let rule_hover = response_by_id(&msgs, 3)
        .get("result")
        .and_then(|r| r.get("contents"))
        .and_then(|c| c.get("value"))
        .and_then(Json::as_str)
        .expect("hover on actions rule LHS must exist");
    assert!(
        rule_hover.contains("term:sym<int>") && !rule_hover.contains("__kikko_"),
        "expected clean rule name without __kikko_ leak, got:\n{}",
        rule_hover
    );

    // 4. Hover on `pair.0` and `nested.0.1` shows `.0 :: Int` and `.1 :: String`.
    let h_pair0 = response_by_id(&msgs, 4)
        .get("result")
        .and_then(|r| r.get("contents"))
        .and_then(|c| c.get("value"))
        .and_then(Json::as_str)
        .expect("hover on pair.0 must exist");
    assert!(
        h_pair0.contains(".0 :: Int"),
        "expected `.0 :: Int` hover, got:\n{}",
        h_pair0
    );
    let h_deep1 = response_by_id(&msgs, 5)
        .get("result")
        .and_then(|r| r.get("contents"))
        .and_then(|c| c.get("value"))
        .and_then(Json::as_str)
        .expect("hover on nested.0.1 must exist");
    assert!(
        h_deep1.contains(".1 :: String"),
        "expected `.1 :: String` hover, got:\n{}",
        h_deep1
    );

    // 5. Hover on `.` of `.0` must NOT leak `__field_sec`.
    if let Some(h_sec) = response_by_id(&msgs, 6)
        .get("result")
        .and_then(|r| r.get("contents"))
        .and_then(|c| c.get("value"))
        .and_then(Json::as_str)
    {
        assert!(
            !h_sec.contains("__field_sec"),
            "field section hover must not leak __field_sec:\n{}",
            h_sec
        );
    }

    // 6. Semantic tokens classify `.0` / `.1` indices as `property`.
    let sem_data = response_by_id(&msgs, 7)
        .get("result")
        .and_then(|r| r.get("data"))
        .and_then(Json::as_array)
        .unwrap();
    let tokens = decode_semantic_tokens_with_types(sem_data);
    assert!(
        tokens
            .iter()
            .any(|&(l, c, len, ty, _)| l as usize == pair0_line && c as usize == pair0_col + 5 && len == 1 && ty == "property"),
        "expected tuple index `0` in `pair.0` to be classified as property, got {:?}",
        tokens.iter().filter(|t| t.0 as usize == pair0_line).collect::<Vec<_>>()
    );

    // 7. Renaming capitalized `Calc-Eval` -> `Expr-Eval` succeeds cleanly,
    //    and renaming a binding to reserved `actions` is rejected.
    let rename_eval = response_by_id(&msgs, 8)
        .get("result")
        .and_then(|r| r.get("changes"))
        .and_then(|c| c.get(uri))
        .and_then(Json::as_array)
        .expect("renaming capitalized Calc-Eval -> Expr-Eval must succeed");
    assert_eq!(rename_eval.len(), 2, "expected decl + ref edits for Calc-Eval");
    assert!(
        response_by_id(&msgs, 9).get("error").is_some(),
        "renaming to reserved keyword `actions` must return an LSP error"
    );

    // 8. `kk doc` renders cleanly with zero `__kikko_` leaks.
    let doc = extract_module_doc(Source::named(src, "actions_tuples.kk"));
    assert!(doc.diagnostics.is_empty());
    let md = render_module_markdown(&doc);
    assert!(md.contains("Calc-Eval"), "missing Calc-Eval in doc:\n{}", md);
    assert!(!md.contains("__kikko_"), "doc leaked internal __kikko_ symbol:\n{}", md);
}

#[test]
fn wave8b_zero_mh_macro_helper_leaks_across_lsp_and_kk_doc() {
    let helper_uri = "file:///mem/mhelpers.kk";
    let helper_src = r#";;;; Sibling module exporting a macro backed by a private helper.

@pub { double-it, visible-val }

secret-double = x -> x * 2
visible-val = 10

;;; Doubles an expression via a private module helper.
macro double-it = [x] -> quote (secret-double $x)
"#;

    let main_uri = "file:///mem/main_mh.kk";
    let main_src = r#";;;; Consumer exercising both file-module and inline-module private macro helpers.

use mhelpers.{ double-it, visible-val }

;;; Inline module with a private helper called by an exported macro.
inline-m = module do
    @pub { triple-it, pub-const }
    private-triple = x -> x * 3
    pub-const = 7
    ;;; Triples an expression via a private inline helper.
    macro triple-it = [x] -> quote (private-triple $x)
end

use inline-m.{ triple-it }

ans = (double-it 21) + (triple-it 14) + visible-val + inline-m.pub-const
ans
"#;

    let (inline_mod_line, inline_mod_col) = find_pos(main_src, "inline-m = mod");
    let (inline_ref_line, inline_ref_col) = find_pos(main_src, "inline-m.pub-const");
    let (use_mhelpers_line, use_mhelpers_col) = find_pos(main_src, "mhelpers.{");
    let (priv_decl_line, priv_decl_col) = find_pos(main_src, "private-triple =");
    let (sib_priv_line, sib_priv_col) = find_pos(helper_src, "secret-double =");

    let msgs = run_lsp_requests(&[
        format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":{},"text":{}}}}}}}"#,
            json_str(helper_uri),
            json_str(helper_src)
        ),
        format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":{},"text":{}}}}}}}"#,
            json_str(main_uri),
            json_str(main_src)
        ),
        // Completions on both files (empty prefix to return everything)
        format!(
            r#"{{"jsonrpc":"2.0","id":1,"method":"textDocument/completion","params":{{"textDocument":{{"uri":{}}},"position":{{"line":0,"character":0}}}}}}"#,
            json_str(helper_uri)
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/completion","params":{{"textDocument":{{"uri":{}}},"position":{{"line":0,"character":0}}}}}}"#,
            json_str(main_uri)
        ),
        // Document symbols on both files
        format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/documentSymbol","params":{{"textDocument":{{"uri":{}}}}}}}"#,
            json_str(helper_uri)
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":4,"method":"textDocument/documentSymbol","params":{{"textDocument":{{"uri":{}}}}}}}"#,
            json_str(main_uri)
        ),
        // Hovers on inline module, module ref, sibling module ref, and private helpers
        format!(
            r#"{{"jsonrpc":"2.0","id":5,"method":"textDocument/hover","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}}}}}}"#,
            json_str(main_uri),
            inline_mod_line,
            inline_mod_col
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":6,"method":"textDocument/hover","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}}}}}}"#,
            json_str(main_uri),
            inline_ref_line,
            inline_ref_col
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":7,"method":"textDocument/hover","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}}}}}}"#,
            json_str(main_uri),
            use_mhelpers_line,
            use_mhelpers_col
        ),
        // Semantic tokens on both files
        format!(
            r#"{{"jsonrpc":"2.0","id":8,"method":"textDocument/semanticTokens/full","params":{{"textDocument":{{"uri":{}}}}}}}"#,
            json_str(helper_uri)
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":9,"method":"textDocument/semanticTokens/full","params":{{"textDocument":{{"uri":{}}}}}}}"#,
            json_str(main_uri)
        ),
        // Rename on private helpers must not leak `#mh`
        format!(
            r#"{{"jsonrpc":"2.0","id":10,"method":"textDocument/rename","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}},"newName":"internal-triple"}}}}"#,
            json_str(main_uri),
            priv_decl_line,
            priv_decl_col
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":11,"method":"textDocument/rename","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}},"newName":"internal-double"}}}}"#,
            json_str(helper_uri),
            sib_priv_line,
            sib_priv_col
        ),
    ]);

    // Zero errors AND zero spurious unused-variable warnings on private macro helpers.
    for uri in [helper_uri, main_uri] {
        let diags = diagnostics_for_uri(&msgs, uri);
        assert!(
            diags.is_empty(),
            "expected zero diagnostics/warnings on {}, got {:?}",
            uri,
            diags
        );
    }

    // Assert ZERO `#mh` leaks across EVERY JSON-RPC message emitted in the session.
    let mut all_strings = Vec::new();
    for m in &msgs {
        collect_all_strings(m, &mut all_strings);
    }
    let mh_leaks: Vec<&String> = all_strings.iter().filter(|s| s.contains("#mh")).collect();
    assert!(
        mh_leaks.is_empty(),
        "LSP leaked `#mh` macro helper slot(s): {:?}",
        mh_leaks
    );

    // Consumer `main_mh.kk` completions (id 2) must NOT leak sibling private helper `secret-double`.
    let main_comp_items = response_by_id(&msgs, 2)
        .get("result")
        .and_then(Json::as_array)
        .expect("completion response (id 2) for main_mh.kk must be a JSON array");
    assert!(
        !main_comp_items.is_empty(),
        "completion list (id 2) for main_mh.kk must be non-empty"
    );
    let main_comp_json = kikkoscript::json::stringify(response_by_id(&msgs, 2));
    assert!(
        !main_comp_json.contains("secret-double") && !main_comp_json.contains("#mh"),
        "main_mh.kk completions leaked private sibling helper `secret-double`: {}",
        main_comp_json
    );

    // Verify hover on `inline-m` shows `pub-const` and does NOT expose `private-triple`.
    let inline_hover = response_by_id(&msgs, 5)
        .get("result")
        .and_then(|r| r.get("contents"))
        .and_then(|c| c.get("value"))
        .and_then(Json::as_str)
        .expect("hover on inline-m must exist");
    assert!(
        inline_hover.contains("pub-const") && !inline_hover.contains("private-triple"),
        "inline-m hover must only expose public members, got:\n{}",
        inline_hover
    );

    // Verify `kk doc` on sibling module `mhelpers.kk` hides `secret-double` and has zero `#mh`.
    let helper_doc = extract_module_doc(Source::named(helper_src, "mhelpers.kk"));
    assert!(helper_doc.diagnostics.is_empty());
    let helper_md = render_module_markdown(&helper_doc);
    assert!(helper_md.contains("double-it"), "missing public macro double-it:\n{}", helper_md);
    assert!(helper_md.contains("visible-val"), "missing public visible-val:\n{}", helper_md);
    assert!(
        !helper_md.contains("secret-double") && !helper_md.contains("#mh"),
        "kk doc leaked private file-module macro helper:\n{}",
        helper_md
    );

    // Verify `kk doc` on `main_mh.kk` (with sibling) hides `private-triple` and has zero `#mh`.
    let sib_mod = Module::from_parts(Source::named(helper_src, "mhelpers.kk"), Vec::new())
        .with_name("mhelpers");
    let root_mod = Module::from_parts(Source::named(main_src, "main_mh.kk"), vec![sib_mod]);
    let main_doc = extract_module_doc_in_module(&root_mod);
    assert!(main_doc.diagnostics.is_empty());
    let main_md = render_module_markdown(&main_doc);
    assert!(main_md.contains("inline-m"), "missing inline-m in doc:\n{}", main_md);
    assert!(main_md.contains("pub-const"), "missing pub-const in doc:\n{}", main_md);
    assert!(
        !main_md.contains("private-triple")
            && !main_md.contains("secret-double")
            && !main_md.contains("#mh"),
        "kk doc leaked private inline-module macro helper:\n{}",
        main_md
    );
}

#[test]
fn wave8b_lsp_completions_and_hover_for_new_10a_10c_builtins_and_conditions() {
    let uri = "file:///mem/new_vocab.kk";
    let src = r#"safe-slice = s -> do
    on-raise err do
        | :std/invalid-utf8-boundary _ -> err.restart :use-value ""
    end
    str-byte-slice 0 2 s
end
safe-slice "hello"
"#;

    let (cond_line, cond_col) = find_pos(src, ":std/invalid-utf8-boundary");

    let msgs = run_lsp_requests(&[
        format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":{},"text":{}}}}}}}"#,
            json_str(uri),
            json_str(src)
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":1,"method":"textDocument/completion","params":{{"textDocument":{{"uri":{}}},"position":{{"line":0,"character":0}}}}}}"#,
            json_str(uri)
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/hover","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}}}}}}"#,
            json_str(uri),
            cond_line,
            cond_col + 2
        ),
    ]);

    let diags = diagnostics_for_uri(&msgs, uri);
    assert!(diags.is_empty(), "expected zero diagnostics, got {:?}", diags);

    let items = response_by_id(&msgs, 1)
        .get("result")
        .and_then(Json::as_array)
        .expect("completion array must exist");
    let labels: BTreeMap<&str, &Json> = items
        .iter()
        .filter_map(|it| it.get("label").and_then(Json::as_str).map(|l| (l, it)))
        .collect();

    for expected in [
        "list-get",
        "list-last",
        "list-get-or",
        "list-slice",
        "list-set",
        "list-update",
        "div-euclid",
        "rem-euclid",
        "is-nan",
        "is-inf",
        "is-finite",
        "str-byte-slice-opt",
        "str-byte-slice",
        "str-scalar-len",
        "str-scalar-slice",
        "str-nfc",
        "str-nfd",
        "str-nfkc",
        "str-nfkd",
        "str-is-nfc",
        "str-canon-eq",
        "str-canon-cmp",
        "str-fold-case",
        "result-or",
        "ok-or",
        "map-err",
        "regex-compile",
        "regex-match-at",
        "regex-match-from",
        "regex-replace-with",
        ":std/invalid-utf8-boundary",
        ":std/race-empty",
        ":std/supervisor-intensity-exceeded",
    ] {
        assert!(
            labels.contains_key(expected),
            "expected `{}` in LSP completion items",
            expected
        );
    }

    for retired in [
        "map-map",
        "map-select-keys",
        "str-grapheme-len",
        "str-grapheme-slice",
        "default-grammar-opts",
        "grammar-default-opts",
        "grammar-parse-with",
        "grammar-parse-with-result",
        "grammar-reduce-spans",
        "grammar-walk-with",
        "path-join",
        "path-is-abs",
    ] {
        assert!(
            !labels.contains_key(retired),
            "retired alias `{}` must not appear in LSP completion items",
            retired
        );
    }

    let cond_hover = response_by_id(&msgs, 2)
        .get("result")
        .and_then(|r| r.get("contents"))
        .and_then(|c| c.get("value"))
        .and_then(Json::as_str)
        .expect("hover on :std/invalid-utf8-boundary must exist");
    assert!(
        cond_hover.contains(":std/invalid-utf8-boundary") && cond_hover.contains(":use-value"),
        "expected rich condition hover for :std/invalid-utf8-boundary, got:\n{}",
        cond_hover
    );

    // Also confirm `use std.path.{..}` and `use std.grammar.{..}` completions
    // expose canonical short exports and exclude retired `path-*` / `grammar-*` twins.
    let std_uri = "file:///mem/std_alias_lockstep.kk";
    let std_src = r#"use std.path.{..}
use std.grammar.{..}

p = join "/a" "b"
opts = default-opts
(p, opts)
"#;
    let std_msgs = run_lsp_requests(&[
        format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":{},"text":{}}}}}}}"#,
            json_str(std_uri),
            json_str(std_src)
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":1,"method":"textDocument/completion","params":{{"textDocument":{{"uri":{}}},"position":{{"line":0,"character":0}}}}}}"#,
            json_str(std_uri)
        ),
    ]);
    let std_diags = diagnostics_for_uri(&std_msgs, std_uri);
    assert!(
        std_diags.is_empty(),
        "expected zero diagnostics for std.path/std.grammar wildcard import, got {:?}",
        std_diags
    );
    let std_labels: Vec<&str> = response_by_id(&std_msgs, 1)
        .get("result")
        .and_then(Json::as_array)
        .expect("std wildcard completion array must exist")
        .iter()
        .filter_map(|it| it.get("label").and_then(Json::as_str))
        .collect();
    for expected in [
        "join",
        "is-abs",
        "dirname",
        "basename",
        "relative",
        "default-opts",
        "parse-with",
        "parse-with-result",
        "parse-with-opts",
        "reduce-spans",
        "walk-with",
    ] {
        assert!(
            std_labels.contains(&expected),
            "expected canonical `{}` in std.path/std.grammar completions, got {:?}",
            expected,
            std_labels
        );
    }
    for retired in [
        "path-join",
        "path-is-abs",
        "path-dirname",
        "path-basename",
        "path-relative",
        "default-grammar-opts",
        "grammar-default-opts",
        "grammar-parse-with",
        "grammar-parse-with-result",
        "grammar-parse-with-opts",
        "grammar-reduce-spans",
        "grammar-walk-with",
    ] {
        assert!(
            !std_labels.contains(&retired),
            "retired twin `{}` must not appear in std.path/std.grammar completions",
            retired
        );
    }
}

#[test]
fn wave8b_macro_helper_lint_scoping_and_check_parity() {
    // 1. Standalone `@pub` module: a macro parameter `[x]` and macro body must
    //    NOT suppress an unused local `x = 123` inside a function, nor an
    //    unused top-level binding sharing the macro parameter name, while
    //    still suppressing the module-level `helper` referenced in the macro body.
    let uri = "file:///mem/scoped_macro_lint.kk";
    let src = r#"@pub { m, foo }

helper = v -> v + 1
x = 999
macro m = [x] -> quote do helper $x end

foo = () -> do
    x = 123
    42
end
"#;
    let (local_x_line, _) = find_pos(src, "x = 123");
    let (top_x_line, _) = find_pos(src, "x = 999");

    let msgs = run_lsp_requests(&[format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":{},"text":{}}}}}}}"#,
        json_str(uri),
        json_str(src)
    )]);
    let diags = diagnostics_for_uri(&msgs, uri);
    let diag_lines: Vec<(i64, &str)> = diags
        .iter()
        .filter_map(|d| {
            let line = d
                .get("range")
                .and_then(|r| r.get("start"))
                .and_then(|s| s.get("line"))
                .and_then(json_i64)?;
            let msg = d.get("message").and_then(Json::as_str)?;
            Some((line, msg))
        })
        .collect();

    assert!(
        diag_lines
            .iter()
            .any(|(l, m)| *l == local_x_line as i64 && m.contains("Unused variable `x`")),
        "unused local `x = 123` inside `foo` must still be warned; got: {:?}",
        diag_lines
    );
    assert!(
        diag_lines
            .iter()
            .any(|(l, m)| *l == top_x_line as i64 && m.contains("Unused variable `x`")),
        "unused top-level `x = 999` sharing macro param name must still be warned; got: {:?}",
        diag_lines
    );
    assert!(
        !diag_lines.iter().any(|(_, m)| m.contains("`helper`")),
        "private module helper referenced by macro must not be warned; got: {:?}",
        diag_lines
    );

    // 2. Multi-file parity between `lint_module_with_prelude` (`kk check`) and
    //    `analyze_document` (`kk lsp`) for a sibling module exporting a macro
    //    (so `<name>#mh` slots exist for every private binding in `sm.exports`):
    //    `sib-helper` referenced by the macro must NOT warn, whereas unused
    //    module-level `dead-sib = 999` and unused local `z = 7` MUST both warn.
    let sib_src = r#"@pub { run-ok, pub-mac }

sib-helper = v -> v * 2
dead-sib = 999
macro pub-mac = [z] -> quote do sib-helper $z end

run-ok = () -> do
    z = 7
    1
end
"#;
    let main_src = r#"use sib.{ run-ok, pub-mac }
a = run-ok ()
b = pub-mac 21
a + b
"#;
    let sib_mod = Module::from_parts(Source::named(sib_src, "sib.kk"), vec![]).with_name("sib");
    let root_mod = Module::from_parts(Source::named(main_src, "main.kk"), vec![sib_mod]);

    let check_warnings = lint_module_with_prelude(&root_mod);
    let sib_analysis = analyze_document(Source::named(sib_src, "sib.kk"));

    assert!(
        !check_warnings
            .iter()
            .any(|(_, w)| w.message.contains("`sib-helper`")),
        "`kk check` must not warn on sibling helper referenced by exported macro: {:?}",
        check_warnings
    );
    assert!(
        check_warnings
            .iter()
            .any(|(f, w)| f == "sib.kk" && w.message.contains("Unused variable `dead-sib`")),
        "`kk check` must warn on unused private `dead-sib` in sibling exporting a macro: {:?}",
        check_warnings
    );
    assert!(
        check_warnings
            .iter()
            .any(|(f, w)| f == "sib.kk" && w.message.contains("Unused variable `z`")),
        "`kk check` must warn on unused local `z` in sibling function: {:?}",
        check_warnings
    );
    assert!(
        !sib_analysis
            .warnings
            .iter()
            .any(|w| w.message.contains("`sib-helper`"))
            && sib_analysis
                .warnings
                .iter()
                .any(|w| w.message.contains("Unused variable `dead-sib`"))
            && sib_analysis
                .warnings
                .iter()
                .any(|w| w.message.contains("Unused variable `z`")),
        "`kk lsp` warnings on sibling module must match `kk check` parity: {:?}",
        sib_analysis.warnings
    );

    // 3. Inline `module do ... end` exporting a macro: unused private binding
    //    `dead-inline = 999` MUST warn while `inner-helper` referenced by the
    //    exported macro must NOT warn across both `kk check` and `kk lsp`.
    let inline_src = r#"m = module do
    @pub { wrap }
    inner-helper = v -> v + 10
    dead-inline = 999
    macro wrap = [v] -> quote do inner-helper $v end
end
m.wrap 5
"#;
    let inline_mod = Module::from_parts(Source::named(inline_src, "inline_mod.kk"), vec![]);
    let inline_check = lint_module_with_prelude(&inline_mod);
    let inline_lsp = analyze_document(Source::named(inline_src, "inline_mod.kk"));

    assert!(
        !inline_check
            .iter()
            .any(|(_, w)| w.message.contains("`inner-helper`")),
        "`kk check` must not warn on inline `mod` helper referenced by exported macro: {:?}",
        inline_check
    );
    assert!(
        inline_check
            .iter()
            .any(|(_, w)| w.message.contains("Unused variable `dead-inline`")),
        "`kk check` must warn on unused private `dead-inline` in inline `mod` exporting a macro: {:?}",
        inline_check
    );
    assert!(
        !inline_lsp
            .warnings
            .iter()
            .any(|w| w.message.contains("`inner-helper`"))
            && inline_lsp
                .warnings
                .iter()
                .any(|w| w.message.contains("Unused variable `dead-inline`")),
        "`kk lsp` warnings on inline `mod` must match `kk check` parity: {:?}",
        inline_lsp.warnings
    );
}

#[test]
fn wave8b_no_mh_leak_in_sibling_trait_and_document_type() {
    // 1. Sibling module with a private trait used by an exported macro must not
    //    leak `Hidden-Show#mh` or `hidden-show#mh` into LSP completions/symbols/hovers
    //    or `kk doc` output.
    let tmod_uri = "file:///mem/sib_trait_pkg/tmod.kk";
    let main_uri = "file:///mem/sib_trait_pkg/main.kk";
    let tmod_src = r#"@pub { wrap-show, pub-val }

trait Hidden-Show[a] = do
    hidden-show :: a -> String
end

impl Hidden-Show for Int do
    hidden-show = n -> "v:" ~ to-string n
end

show-int :: Int -> String
show-int = n -> hidden-show n

pub-val = 1

;;; Public macro using a private helper backed by a private trait.
macro wrap-show = [x] -> quote do show-int $x end
"#;
    let main_src = r#"use tmod

v = tmod.pub-val
res = tmod.wrap-show (v + 41)
res
"#;

    let (tmod_val_line, tmod_val_col) = find_pos(main_src, "tmod.pub-val");
    let (res_line, res_col) = find_pos(main_src, "res =");

    let msgs = run_lsp_requests(&[
        format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":{},"text":{}}}}}}}"#,
            json_str(tmod_uri),
            json_str(tmod_src)
        ),
        format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":{},"text":{}}}}}}}"#,
            json_str(main_uri),
            json_str(main_src)
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":1,"method":"textDocument/completion","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}}}}}}"#,
            json_str(main_uri),
            tmod_val_line,
            tmod_val_col + 5
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/hover","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}}}}}}"#,
            json_str(main_uri),
            tmod_val_line,
            tmod_val_col + 1
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/hover","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}}}}}}"#,
            json_str(main_uri),
            res_line,
            res_col
        ),
    ]);

    let diags = diagnostics_for_uri(&msgs, main_uri);
    assert!(
        diags.is_empty(),
        "expected zero diagnostics for sibling trait macro call, got {:?}",
        diags
    );

    let comp_items = response_by_id(&msgs, 1)
        .get("result")
        .and_then(Json::as_array)
        .expect("completion response (id 1) must be a non-null JSON array");
    assert!(
        !comp_items.is_empty(),
        "completion list (id 1) must be non-empty"
    );
    let comp_json = kikkoscript::json::stringify(response_by_id(&msgs, 1));
    assert!(
        !comp_json.contains("#mh")
            && !comp_json.contains("Hidden-Show")
            && !comp_json.contains("hidden-show")
            && !comp_json.contains("show-int"),
        "LSP completions leaked private sibling trait or helper: {}",
        comp_json
    );

    let tmod_hover = response_by_id(&msgs, 2)
        .get("result")
        .and_then(|r| r.get("contents"))
        .and_then(|c| c.get("value"))
        .and_then(Json::as_str)
        .expect("hover on `tmod` (id 2) must be non-null");
    assert!(
        tmod_hover.contains("pub-val")
            && !tmod_hover.contains("#mh")
            && !tmod_hover.contains("Hidden-Show")
            && !tmod_hover.contains("show-int"),
        "LSP hover on `tmod` must show public exports without `#mh`/private trait leaks:\n{}",
        tmod_hover
    );

    let res_hover = response_by_id(&msgs, 3)
        .get("result")
        .and_then(|r| r.get("contents"))
        .and_then(|c| c.get("value"))
        .and_then(Json::as_str)
        .expect("hover on `res` (id 3) must be non-null");
    assert!(
        res_hover.contains("String")
            && !res_hover.contains("#mh")
            && !res_hover.contains("Hidden-Show")
            && !res_hover.contains("show-int"),
        "LSP hover on `res` must show `String` without `#mh`/private trait leaks:\n{}",
        res_hover
    );

    let tmod_doc = extract_module_doc(Source::named(tmod_src, "tmod.kk"));
    let tmod_md = render_module_markdown(&tmod_doc);
    assert!(
        tmod_md.contains("wrap-show")
            && !tmod_md.contains("#mh")
            && !tmod_md.contains("Hidden-Show")
            && !tmod_md.contains("show-int"),
        "`kk doc` on sibling `tmod` leaked private trait or `#mh` helper:\n{}",
        tmod_md
    );

    let tmod_mod =
        Module::from_parts(Source::named(tmod_src, "tmod.kk"), vec![]).with_name("tmod");
    let root_mod = Module::from_parts(Source::named(main_src, "main.kk"), vec![tmod_mod]);
    let main_analysis = kikkoscript::analyze_module_document(&root_mod);
    let sig_names: Vec<&str> = main_analysis
        .signatures
        .iter()
        .map(|s| s.name.as_str())
        .collect();
    assert!(
        !sig_names.iter().any(|n| {
            *n == "hidden-show" || *n == "show-int" || *n == "Hidden-Show" || n.contains("#mh")
        }),
        "signatureHelp index leaked private sibling trait/helper: {:?}",
        sig_names
    );
    let main_doc = extract_module_doc_in_module(&root_mod);
    let main_md = render_module_markdown(&main_doc);
    assert!(
        !main_md.contains("#mh") && !main_md.contains("Hidden-Show"),
        "`kk doc` on `main` leaked private sibling trait `#mh`:\n{}",
        main_md
    );

    // 2. Module-valued document `document_type` must sanitize `#mh` fields.
    let mod_val_src = r#"module do
    @pub { pub-add, double-mac }
    secret-double = n -> n * 2
    pub-add = a b -> a + b
    macro double-mac = [x] -> quote do secret-double $x end
end
"#;
    let mod_analysis = analyze_document(Arc::clone(&Source::named(mod_val_src, "mod_val.kk")));
    assert!(
        mod_analysis.diagnostics.is_empty(),
        "expected zero diagnostics on module-valued document, got {:?}",
        mod_analysis.diagnostics
    );
    let doc_ty = mod_analysis
        .document_type
        .as_deref()
        .expect("module-valued document must have inferred document_type");
    assert!(
        doc_ty.contains("pub-add") && !doc_ty.contains("#mh") && !doc_ty.contains("secret-double"),
        "document_type leaked private `#mh` helper: {}",
        doc_ty
    );

    // 3. Multi-file module-valued document `document_type` (`analyze_module_document`)
    //    must also sanitize `#mh` fields from sibling modules.
    let sib_mod2 = Module::from_parts(Source::named(tmod_src, "tmod.kk"), vec![]).with_name("tmod");
    let ret_mod = Module::from_parts(
        Source::named("use tmod\ntmod\n", "ret_tmod.kk"),
        vec![sib_mod2],
    );
    let ret_analysis = kikkoscript::analyze_module_document(&ret_mod);
    let ret_doc_ty = ret_analysis
        .document_type
        .as_deref()
        .expect("multi-file module-valued document must have inferred document_type");
    assert!(
        !ret_doc_ty.contains("#mh")
            && !ret_doc_ty.contains("Hidden-Show")
            && !ret_doc_ty.contains("show-int"),
        "multi-file document_type leaked private sibling `#mh` fields: {}",
        ret_doc_ty
    );
}

#[test]
fn wave8b_semantic_tokens_end_ascription_cap_actions_and_hash_sym_rules() {
    let uri = "file:///mem/sem_and_hash_sym.kk";
    let src = r##"record Span-Rec = { start :: Int, end :: Int }

ascribed = do 1 end :: Int

grammar Hash-G do
    flags #{:a}
    proto token comment { <*> }
    multi token comment:sym('#') { '#' <-[\n]>* }
    proto token Op { <*> }
    multi token Op:sym('->') { '->' }
    token top { <comment> | <Op> }
end

actions Hash-Eval for Hash-G do
    comment:sym('#') = ctx -> ctx.text
    Op:sym('->') = ctx -> ctx.text
    top = ctx -> ctx.text
end

span-sample = Span-Rec { start = 0, end = ascribed }
(span-sample.end, Hash-Eval.parse.top "# hi")
"##;

    let (end_field_line, end_field_col) = find_pos(src, "end :: Int }");
    let (end_kw_line, end_kw_col) = find_pos(src, "end :: Int\n");
    let (flags_kw_line, flags_kw_col) = find_pos(src, "flags #{:a}");
    let (cap_act_line, cap_act_col) = find_pos(src, "Op:sym('->') =");
    let (hash_act_line, hash_act_col) = find_pos(src, "comment:sym('#') =");
    let (grammar_line, grammar_col) = find_pos(src, "Hash-G do");

    let msgs = run_lsp_requests(&[
        format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":{},"text":{}}}}}}}"#,
            json_str(uri),
            json_str(src)
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":1,"method":"textDocument/semanticTokens/full","params":{{"textDocument":{{"uri":{}}}}}}}"#,
            json_str(uri)
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/hover","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}}}}}}"#,
            json_str(uri),
            hash_act_line,
            hash_act_col + 2
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/hover","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}}}}}}"#,
            json_str(uri),
            grammar_line,
            grammar_col + 1
        ),
    ]);

    let diags = diagnostics_for_uri(&msgs, uri);
    assert!(
        diags.is_empty(),
        "expected zero diagnostics on semantic/hash-sym test, got {:?}",
        diags
    );

    let sem_data = response_by_id(&msgs, 1)
        .get("result")
        .and_then(|r| r.get("data"))
        .and_then(Json::as_array)
        .expect("semanticTokens data must be present");
    let sem_tokens = decode_semantic_tokens_with_types(sem_data);

    assert!(
        sem_tokens
            .iter()
            .any(|&(l, c, _, ty, _)| l == flags_kw_line as u32
                && c == flags_kw_col as u32
                && ty == "keyword"),
        "contextual `flags` in `flags #{{:a}}` must be classified as `keyword`; got {:?}",
        sem_tokens
            .iter()
            .filter(|&&(l, _, _, _, _)| l == flags_kw_line as u32)
            .collect::<Vec<_>>()
    );
    assert!(
        sem_tokens
            .iter()
            .any(|&(l, c, _, ty, _)| l == end_kw_line as u32
                && c == end_kw_col as u32
                && ty == "keyword"),
        "`end` in `do 1 end :: Int` must be classified as `keyword`; got {:?}",
        sem_tokens
            .iter()
            .filter(|&&(l, _, _, _, _)| l == end_kw_line as u32)
            .collect::<Vec<_>>()
    );
    assert!(
        sem_tokens
            .iter()
            .any(|&(l, c, _, ty, _)| l == end_field_line as u32
                && c == end_field_col as u32
                && ty == "property"),
        "`end` field in `record Span-Rec = {{ start :: Int, end :: Int }}` must remain `property`; got {:?}",
        sem_tokens
            .iter()
            .filter(|&&(l, _, _, _, _)| l == end_field_line as u32)
            .collect::<Vec<_>>()
    );
    assert!(
        sem_tokens
            .iter()
            .any(|&(l, c, _, ty, mods)| l == cap_act_line as u32
                && c == cap_act_col as u32
                && ty == "function"
                && (mods & 3) == 3),
        "capitalized actions rule `Op:sym('->')` must be `function` (declaration|definition); got {:?}",
        sem_tokens
            .iter()
            .filter(|&&(l, _, _, _, _)| l == cap_act_line as u32)
            .collect::<Vec<_>>()
    );

    let hash_act_hover = response_by_id(&msgs, 2)
        .get("result")
        .and_then(|r| r.get("contents"))
        .and_then(|c| c.get("value"))
        .and_then(Json::as_str)
        .expect("hover on `comment:sym('#')` action rule must be preserved");
    assert!(
        hash_act_hover.contains("comment:sym('#')") && hash_act_hover.contains("->"),
        "expected action hover retaining `comment:sym('#')`, got:\n{}",
        hash_act_hover
    );

    let grammar_hover = response_by_id(&msgs, 3)
        .get("result")
        .and_then(|r| r.get("contents"))
        .and_then(|c| c.get("value"))
        .and_then(Json::as_str)
        .expect("hover on `Hash-G` grammar must exist");
    assert!(
        grammar_hover.contains("comment:sym<#>"),
        "grammar hover record type must retain `comment:sym<#>`, got:\n{}",
        grammar_hover
    );

    let doc = extract_module_doc(Source::named(src, "sem_and_hash_sym.kk"));
    let md = render_module_markdown(&doc);
    assert!(
        md.contains("comment:sym<#>"),
        "`kk doc` output must retain `comment:sym<#>` rule field:\n{}",
        md
    );
}

#[test]
fn wave8b_sibling_nested_submod_isolation_and_std_top_level_effects() {
    // 1. Nested inline submodules (including private `secret-sub = module do ... end`)
    //    inside a sibling `.kk` module must NOT leak into consumer top-level LSP
    //    completions or signature help, while qualified `sib.pub-sub.open-fn`
    //    still typechecks and resolves cleanly.
    let sib_uri = "file:///mem/nested_sub_pkg/sib.kk";
    let main_uri = "file:///mem/nested_sub_pkg/main.kk";
    let sib_src = r#"@pub { pub-fn, pub-sub }

secret-sub = module do
    @pub { hidden-fn }
    hidden-fn = x -> x + 1
end

pub-sub = module do
    @pub { open-fn }
    open-fn = x -> x * 2
end

pub-fn = x -> secret-sub.hidden-fn x
"#;
    let main_src = r#"use sib

ans = sib.pub-fn 10 + sib.pub-sub.open-fn 5
ans
"#;

    let msgs = run_lsp_requests(&[
        format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":{},"text":{}}}}}}}"#,
            json_str(sib_uri),
            json_str(sib_src)
        ),
        format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":{},"text":{}}}}}}}"#,
            json_str(main_uri),
            json_str(main_src)
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":1,"method":"textDocument/completion","params":{{"textDocument":{{"uri":{}}},"position":{{"line":2,"character":0}}}}}}"#,
            json_str(main_uri)
        ),
    ]);
    let diags = diagnostics_for_uri(&msgs, main_uri);
    assert!(
        diags.is_empty(),
        "expected zero diagnostics for sibling nested submodule consumer, got {:?}",
        diags
    );

    let comp_items = response_by_id(&msgs, 1)
        .get("result")
        .and_then(Json::as_array)
        .expect("completion list must be a JSON array");
    let comp_labels: Vec<&str> = comp_items
        .iter()
        .filter_map(|it| it.get("label").and_then(Json::as_str))
        .collect();
    assert!(
        comp_labels.contains(&"sib") && comp_labels.contains(&"ans"),
        "expected consumer symbols `sib` and `ans` in completions, got {:?}",
        comp_labels
    );
    for forbidden in ["secret-sub", "hidden-fn", "pub-sub", "open-fn"] {
        assert!(
            !comp_labels.contains(&forbidden),
            "consumer top-level completions leaked sibling submodule symbol `{}`: {:?}",
            forbidden,
            comp_labels
        );
    }

    let sib_mod = Module::from_parts(Source::named(sib_src, "sib.kk"), vec![]).with_name("sib");
    let root_mod = Module::from_parts(Source::named(main_src, "main.kk"), vec![sib_mod]);
    let mod_analysis = kikkoscript::analyze_module_document(&root_mod);
    let mod_sig_names: Vec<&str> = mod_analysis
        .signatures
        .iter()
        .map(|s| s.name.as_str())
        .collect();
    for forbidden in ["secret-sub", "hidden-fn", "pub-sub", "open-fn"] {
        assert!(
            !mod_sig_names.contains(&forbidden),
            "consumer signatureHelp leaked sibling submodule symbol `{}`: {:?}",
            forbidden,
            mod_sig_names
        );
    }

    // 2. Top-level `std.*` algebraic effects (`Write`, `Exit`, `Read-File`, `Os-Args`)
    //    must be retained in BOTH single-file (`analyze_document`) AND multi-file
    //    (`analyze_module_document`) completions and signature help without leaking
    //    internal `__*` std helpers or module-record `std` into signatures.
    let std_user_src = r#"use std.io.{ println }
use std.os.{ args }
use std.grammar.{ default-opts }

run = () -> do
    _opts = default-opts
    _argv = args ()
    println "hello"
end
run
"#;
    let std_user_with_effect_ref = r#"use std.io.{ println }
use std.os.{ read-file }

handled = () -> do
    on-effect k do
        | Write _ -> k.resume ()
        | Exit _ -> ()
    end
    println "ok"
end
(handled, read-file)
"#;

    let check_std_analysis = |label: &str, analysis: &kikkoscript::inspect::DocumentAnalysis| {
        assert!(
            analysis.diagnostics.is_empty(),
            "{}: expected zero diagnostics, got {:?}",
            label,
            analysis.diagnostics
        );
        let comps: Vec<&str> = analysis
            .completions
            .iter()
            .map(|c| c.label.as_str())
            .collect();
        let sigs: Vec<&str> = analysis
            .signatures
            .iter()
            .map(|s| s.name.as_str())
            .collect();
        for expected in ["std", "Write", "Exit"] {
            assert!(
                comps.contains(&expected),
                "{}: expected `{}` in completions",
                label,
                expected
            );
        }
        for expected_sig in ["Write", "Exit"] {
            assert!(
                sigs.contains(&expected_sig),
                "{}: expected `{}` in signatures",
                label,
                expected_sig
            );
        }
        assert!(
            !sigs.contains(&"std"),
            "{}: module record `std` must not appear in signatures",
            label
        );
        assert!(
            !comps.iter().any(|c| c.starts_with("__")),
            "{}: completions leaked internal `__*` helper: {:?}",
            label,
            comps
                .iter()
                .filter(|c| c.starts_with("__"))
                .collect::<Vec<_>>()
        );
        assert!(
            !sigs.iter().any(|s| s.starts_with("__")),
            "{}: signatures leaked internal `__*` helper: {:?}",
            label,
            sigs.iter()
                .filter(|s| s.starts_with("__"))
                .collect::<Vec<_>>()
        );
    };

    // Single-file without explicit `Write`/`Exit` reference in source
    let single_a = analyze_document(Source::named(std_user_src, "std_single_a.kk"));
    check_std_analysis("single-file (indirect std.io/os/grammar)", &single_a);
    assert!(
        single_a.completions.iter().any(|c| c.label == "Read-File")
            && single_a.signatures.iter().any(|s| s.name == "Read-File"),
        "single-file using std.os must expose `Read-File` in completions and signatures"
    );

    // Single-file with explicit `Write`/`Exit` effect handler
    let single_b = analyze_document(Source::named(std_user_with_effect_ref, "std_single_b.kk"));
    check_std_analysis("single-file (explicit Write/Exit handler)", &single_b);

    // Multi-file `analyze_module_document` with sibling module + std.io/os/grammar
    let helper_sib = Module::from_parts(
        Source::named("@pub { tag }\nsecret-val = 1\ntag = \"ok\"\n", "helper.kk"),
        vec![],
    )
    .with_name("helper");
    let multi_src = format!("use helper\n_t = helper.tag\n{}", std_user_src);
    let multi_mod = Module::from_parts(
        Source::named(&multi_src, "std_multi.kk"),
        vec![helper_sib],
    );
    let multi_analysis = kikkoscript::analyze_module_document(&multi_mod);
    check_std_analysis("multi-file (analyze_module_document)", &multi_analysis);
    assert!(
        multi_analysis.completions.iter().any(|c| c.label == "Read-File")
            && multi_analysis.signatures.iter().any(|s| s.name == "Read-File"),
        "multi-file using std.os must expose `Read-File` in completions and signatures"
    );
    assert!(
        !multi_analysis
            .completions
            .iter()
            .any(|c| c.label == "secret-val"),
        "multi-file completions must not leak sibling `secret-val`"
    );
}

#[test]
fn wave11a_lsp_semantic_tokens_advertises_and_emits_type_parameter() {
    let uri = "file:///mem/type_params_lsp.kk";
    let src = r#"type Boxed[a] =
    | Boxed a

record Entry[k, v] = { key :: k, val :: v }

trait Render[a] can e = do
    render :: a -> String can e
end

impl Render for Boxed[a] where To-String[a] do
    render = b -> match b do
        | Boxed x -> to-string x
    end
end

get-host :: r has { host :: String } => r -> String
get-host = r -> r.host
"#;

    let msgs = run_lsp_requests(&[
        format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":{},"text":{}}}}}}}"#,
            json_str(uri),
            json_str(src)
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":1,"method":"textDocument/semanticTokens/full","params":{{"textDocument":{{"uri":{}}}}}}}"#,
            json_str(uri)
        ),
    ]);

    // 1. Initialize legend advertises `"typeParameter"`.
    let legend_types: Vec<&str> = response_by_id(&msgs, 0)
        .get("result")
        .and_then(|r| r.get("capabilities"))
        .and_then(|c| c.get("semanticTokensProvider"))
        .and_then(|s| s.get("legend"))
        .and_then(|l| l.get("tokenTypes"))
        .and_then(Json::as_array)
        .expect("semanticTokensProvider.legend.tokenTypes must exist")
        .iter()
        .filter_map(Json::as_str)
        .collect();
    assert!(
        legend_types.contains(&"typeParameter"),
        "LSP legend must advertise `typeParameter`, got {:?}",
        legend_types
    );

    let diags = diagnostics_for_uri(&msgs, uri);
    let errors: Vec<&Json> = diags
        .iter()
        .filter(|d| d.get("severity").and_then(json_i64) == Some(1))
        .collect();
    assert!(errors.is_empty(), "expected zero errors, got {:?}", errors);

    let sem_data = response_by_id(&msgs, 1)
        .get("result")
        .and_then(|r| r.get("data"))
        .and_then(Json::as_array)
        .expect("semantic tokens data");
    let tokens = decode_semantic_tokens_with_types(sem_data);

    let assert_tok = |needle: &str, offset: usize, len: u32, expected_ty: &str| {
        let (line, col) = find_pos(src, needle);
        let target_col = col + offset;
        assert!(
            tokens.iter().any(|&(l, c, ln, ty, _)| {
                l as usize == line && c as usize == target_col && ln == len && ty == expected_ty
            }),
            "expected `{}` (+{}) at {}:{} (len {}) to be `{}`, line tokens: {:?}",
            needle,
            offset,
            line,
            target_col,
            len,
            expected_ty,
            tokens
                .iter()
                .filter(|t| t.0 as usize == line)
                .collect::<Vec<_>>()
        );
    };

    assert_tok("Boxed[a]", 6, 1, "typeParameter");
    assert_tok("| Boxed a", 8, 1, "typeParameter");
    assert_tok("Entry[k, v]", 6, 1, "typeParameter");
    assert_tok("Entry[k, v]", 9, 1, "typeParameter");
    assert_tok("key :: k", 0, 3, "property");
    assert_tok("key :: k", 7, 1, "typeParameter");
    assert_tok("val :: v", 0, 3, "property");
    assert_tok("val :: v", 7, 1, "typeParameter");
    assert_tok("Render[a] can e", 7, 1, "typeParameter");
    assert_tok("Render[a] can e", 14, 1, "typeParameter");
    assert_tok("render :: a -> String can e", 10, 1, "typeParameter");
    assert_tok("render :: a -> String can e", 26, 1, "typeParameter");
    assert_tok("impl Render for Boxed[a]", 22, 1, "typeParameter");
    assert_tok("where To-String[a]", 16, 1, "typeParameter");
    assert_tok("r has { host :: String }", 0, 1, "typeParameter");
    assert_tok("r has { host :: String }", 8, 4, "property");
    assert_tok("get-host = r -> r.host", 11, 1, "parameter");
}

#[test]
fn wave13a_lsp_document_symbol_and_rename_preserve_local_names_under_pub_alias() {
    let uri = "file:///mem/pub-alias-rename.kk";
    let src = concat!(
        "@pub { internal-add as add }\n",
        "internal-add = a b -> a + b\n",
        "other = x -> x + 1\n",
    );

    let (internal_line, internal_col) = find_pos(src, "internal-add =");
    let (other_line, other_col) = find_pos(src, "other =");

    let msgs = run_lsp_requests(&[
        format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":{},"text":{}}}}}}}"#,
            json_str(uri),
            json_str(src)
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":1,"method":"textDocument/documentSymbol","params":{{"textDocument":{{"uri":{}}}}}}}"#,
            json_str(uri)
        ),
        // Renaming `other` -> `internal-add` must be rejected as a top-level collision.
        format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/rename","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}},"newName":"internal-add"}}}}"#,
            json_str(uri),
            other_line,
            other_col
        ),
        // Renaming `internal-add` -> `add` must be accepted cleanly.
        format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/rename","params":{{"textDocument":{{"uri":{}}},"position":{{"line":{},"character":{}}},"newName":"add"}}}}"#,
            json_str(uri),
            internal_line,
            internal_col
        ),
    ]);

    let diags = diagnostics_for_uri(&msgs, uri);
    let errors: Vec<&Json> = diags
        .iter()
        .filter(|d| d.get("severity").and_then(json_i64) == Some(1))
        .collect();
    assert!(errors.is_empty(), "expected zero errors, got {:?}", errors);

    // 1. `documentSymbol` reports local `internal-add` and `other` with exact `selectionRange`s.
    let syms = response_by_id(&msgs, 1)
        .get("result")
        .and_then(Json::as_array)
        .expect("documentSymbol result must be an array");
    let sym_names: Vec<&str> = syms
        .iter()
        .filter_map(|s| s.get("name").and_then(Json::as_str))
        .collect();
    assert_eq!(sym_names, vec!["internal-add", "other"]);

    let check_sel_range = |sym: &Json, exp_line: usize, exp_start: usize, exp_end: usize| {
        let sel = sym
            .get("selectionRange")
            .expect("selectionRange must be present");
        let start = sel.get("start").expect("selectionRange.start");
        let end = sel.get("end").expect("selectionRange.end");
        assert_eq!(start.get("line").and_then(json_i64), Some(exp_line as i64));
        assert_eq!(
            start.get("character").and_then(json_i64),
            Some(exp_start as i64)
        );
        assert_eq!(end.get("line").and_then(json_i64), Some(exp_line as i64));
        assert_eq!(end.get("character").and_then(json_i64), Some(exp_end as i64));
    };
    check_sel_range(
        &syms[0],
        internal_line,
        internal_col,
        internal_col + "internal-add".len(),
    );
    check_sel_range(&syms[1], other_line, other_col, other_col + "other".len());

    // 2. Renaming `other` -> `internal-add` is rejected as a top-level collision.
    let reject_err = response_by_id(&msgs, 2)
        .get("error")
        .and_then(|e| e.get("message"))
        .and_then(Json::as_str)
        .expect("renaming `other` -> `internal-add` must return a JSON-RPC error");
    assert!(
        reject_err.contains("already exists"),
        "expected top-level collision error, got: {}",
        reject_err
    );

    // 3. Renaming `internal-add` -> `add` is accepted cleanly with valid edits.
    let rename_resp = response_by_id(&msgs, 3);
    assert!(
        rename_resp.get("error").is_none(),
        "renaming `internal-add` -> `add` must not be falsely rejected: {:?}",
        rename_resp
    );
    let edits = rename_resp
        .get("result")
        .and_then(|r| r.get("changes"))
        .and_then(|c| c.get(uri))
        .and_then(Json::as_array)
        .expect("expected workspace edit changes for uri");
    assert_eq!(
        edits.len(),
        2,
        "expected edits at `@pub` local reference and declaration, got {:?}",
        edits
    );
    for edit in edits {
        assert_eq!(edit.get("newText").and_then(Json::as_str), Some("add"));
    }
}
