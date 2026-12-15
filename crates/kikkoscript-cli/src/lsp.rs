//! Zero-dependency JSON-RPC 2.0 Language Server Protocol (`kk lsp`) over stdio.
//!
//! Capabilities:
//! - Live diagnostics on `didOpen` / `didChange` / `didClose` (including
//!   macro-expansion provenance frames)
//! - `textDocument/hover` showing inferred Hindley-Milner / Castagna types,
//!   Koka effect rows, built-in condition docs, and attached `;;` doc comments
//! - `textDocument/definition` jumping from references, `mod.member` fields,
//!   `use` imports, `:=` targets, `type`/`trait` names, and macros to their
//!   declarations
//! - `textDocument/signatureHelp` displaying curried/tuple parameter signatures
//!   with active parameter highlighting
//! - `textDocument/documentSymbol` listing functions, variables, modules (with
//!   nested members), types, traits (with methods), effects, and macros
//! - `textDocument/completion` suggesting local symbols, prelude functions,
//!   built-in primitives, conditions, restarts, and keywords
//! - `textDocument/formatting` via `kikkoscript::format_source`

use std::{
    collections::{BTreeMap, HashMap},
    io::{self, BufRead, BufReader, Write},
    path::{Path, PathBuf},
    sync::Arc,
};

use kikkoscript::{
    analyze_document, analyze_module_document, format_source,
    inspect::{
        byte_to_utf16_line_col, CompletionKind, DocumentAnalysis, DocumentSymbolInfo,
        DocumentSymbolKind, TextRange,
    },
    Module, Source,
};

use crate::{
    doc::{load_candidate_sibling_modules, select_referenced_siblings},
    manifest::Manifest,
};

/// Maximum incoming LSP message payload size (16 MiB).
const MAX_LSP_MESSAGE_BYTES: usize = 16 * 1024 * 1024;
/// Maximum JSON nesting depth accepted by the built-in RFC 8259 parser.
const MAX_JSON_DEPTH: usize = 64;

/// Entrypoint for `kk lsp` communicating over standard input/output.
pub fn lsp() -> Result<(), String> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = BufReader::new(stdin.lock());
    let mut writer = stdout.lock();
    let mut server = LspServer::new();
    let clean_exit = server.run(&mut reader, &mut writer)?;
    if clean_exit {
        Ok(())
    } else {
        Err("LSP client exited before sending `shutdown`".to_string())
    }
}

struct OpenDocument {
    text: String,
    analysis: DocumentAnalysis,
}

/// Stateful single-threaded LSP server driving document inspection.
pub struct LspServer {
    docs: HashMap<String, OpenDocument>,
    shutdown_requested: bool,
}

impl LspServer {
    pub fn new() -> Self {
        LspServer {
            docs: HashMap::new(),
            shutdown_requested: false,
        }
    }

    /// Runs the JSON-RPC stdio message loop until `exit` or EOF.
    /// Returns `Ok(true)` on clean exit (after `shutdown` or EOF), `Ok(false)`
    /// if `exit` arrived before `shutdown`.
    pub fn run<R: BufRead, W: Write>(
        &mut self,
        reader: &mut R,
        writer: &mut W,
    ) -> Result<bool, String> {
        loop {
            let Some(msg) = read_lsp_message(reader)? else {
                return Ok(true);
            };
            let Json::Object(obj) = msg else {
                continue;
            };
            let id = obj.get("id").cloned();
            let method = obj
                .get("method")
                .and_then(|m| match m {
                    Json::Str(s) => Some(s.as_str()),
                    _ => None,
                })
                .unwrap_or("");
            let params = obj.get("params");

            match method {
                "initialize" => {
                    if let Some(req_id) = id {
                        let result = json_obj(vec![
                            (
                                "serverInfo",
                                json_obj(vec![
                                    ("name", Json::Str("kk-lsp".to_string())),
                                    ("version", Json::Str(env!("CARGO_PKG_VERSION").to_string())),
                                ]),
                            ),
                            (
                                "capabilities",
                                json_obj(vec![
                                    ("textDocumentSync", Json::Int(1)),
                                    ("hoverProvider", Json::Bool(true)),
                                    ("definitionProvider", Json::Bool(true)),
                                    ("documentSymbolProvider", Json::Bool(true)),
                                    ("documentFormattingProvider", Json::Bool(true)),
                                    (
                                        "completionProvider",
                                        json_obj(vec![(
                                            "triggerCharacters",
                                            Json::Array(vec![
                                                Json::Str("-".to_string()),
                                                Json::Str(".".to_string()),
                                                Json::Str(":".to_string()),
                                            ]),
                                        )]),
                                    ),
                                    (
                                        "signatureHelpProvider",
                                        json_obj(vec![(
                                            "triggerCharacters",
                                            Json::Array(vec![
                                                Json::Str(" ".to_string()),
                                                Json::Str("(".to_string()),
                                                Json::Str(",".to_string()),
                                            ]),
                                        )]),
                                    ),
                                ]),
                            ),
                        ]);
                        send_response(writer, req_id, result)?;
                    }
                }
                "initialized" => {}
                "shutdown" => {
                    self.shutdown_requested = true;
                    if let Some(req_id) = id {
                        send_response(writer, req_id, Json::Null)?;
                    }
                }
                "exit" => {
                    return Ok(self.shutdown_requested);
                }
                "textDocument/didOpen" => {
                    if let Some((uri, text)) = extract_did_open(params) {
                        self.update_document(&uri, text, writer)?;
                    }
                }
                "textDocument/didChange" => {
                    if let Some((uri, text)) = extract_did_change(params) {
                        self.update_document(&uri, text, writer)?;
                    }
                }
                "textDocument/didClose" => {
                    if let Some(uri) = extract_doc_uri(params) {
                        self.docs.remove(&uri);
                        publish_diagnostics(writer, &uri, &[], &[])?;
                    }
                }
                "textDocument/hover" => {
                    if let Some(req_id) = id {
                        let res = self.handle_hover(params);
                        send_response(writer, req_id, res)?;
                    }
                }
                "textDocument/definition" => {
                    if let Some(req_id) = id {
                        let res = self.handle_definition(params);
                        send_response(writer, req_id, res)?;
                    }
                }
                "textDocument/documentSymbol" => {
                    if let Some(req_id) = id {
                        let res = self.handle_document_symbol(params);
                        send_response(writer, req_id, res)?;
                    }
                }
                "textDocument/formatting" => {
                    if let Some(req_id) = id {
                        let res = self.handle_formatting(params);
                        send_response(writer, req_id, res)?;
                    }
                }
                "textDocument/completion" => {
                    if let Some(req_id) = id {
                        let res = self.handle_completion(params);
                        send_response(writer, req_id, res)?;
                    }
                }
                "textDocument/signatureHelp" => {
                    if let Some(req_id) = id {
                        let res = self.handle_signature_help(params);
                        send_response(writer, req_id, res)?;
                    }
                }
                _ => {
                    if let Some(req_id) = id {
                        send_error(
                            writer,
                            req_id,
                            -32601,
                            &format!("Method not found: {}", method),
                        )?;
                    }
                }
            }
        }
    }

    fn update_document<W: Write>(
        &mut self,
        uri: &str,
        text: String,
        writer: &mut W,
    ) -> Result<(), String> {
        let display_path = uri_to_display_path(uri);
        let source = Source::named(&text, &display_path);
        let analysis = self.analyze_with_siblings(uri, &display_path, source);
        publish_diagnostics(writer, uri, &analysis.diagnostics, &analysis.warnings)?;
        self.docs
            .insert(uri.to_string(), OpenDocument { text, analysis });
        Ok(())
    }

    fn analyze_with_siblings(
        &self,
        uri: &str,
        display_path: &str,
        source: Arc<Source>,
    ) -> DocumentAnalysis {
        let file_path = Path::new(display_path);
        let Some(parent_dir) = file_path.parent() else {
            return analyze_document(source);
        };
        let mut overrides: BTreeMap<PathBuf, Arc<Source>> = BTreeMap::new();
        for (open_uri, open_doc) in &self.docs {
            if open_uri == uri {
                continue;
            }
            let open_path = PathBuf::from(uri_to_display_path(open_uri));
            if open_path.parent() == Some(parent_dir) {
                let open_disp = open_path.display().to_string();
                overrides.insert(open_path, Source::named(&open_doc.text, &open_disp));
            }
        }
        let pkg_ctx = Manifest::package(parent_dir).ok();
        let pkg_ref = pkg_ctx.as_ref().map(|(m, r)| (*r, m));
        let candidates = load_candidate_sibling_modules(parent_dir, pkg_ref, &overrides);
        let self_stem = file_path.file_stem().and_then(|s| s.to_str());
        let siblings = select_referenced_siblings(&source, self_stem, &candidates);
        if siblings.is_empty() {
            analyze_document(source)
        } else {
            let mod_tree = Module::from_parts(source, siblings);
            analyze_module_document(&mod_tree)
        }
    }

    fn handle_hover(&self, params: Option<&Json>) -> Json {
        let Some((uri, line, col)) = extract_text_doc_pos(params) else {
            return Json::Null;
        };
        let Some(doc) = self.docs.get(&uri) else {
            return Json::Null;
        };
        let Some(entry) = doc.analysis.hover_at(line, col) else {
            return Json::Null;
        };
        json_obj(vec![
            (
                "contents",
                json_obj(vec![
                    ("kind", Json::Str("markdown".to_string())),
                    ("value", Json::Str(entry.contents.clone())),
                ]),
            ),
            ("range", range_to_json(entry.range)),
        ])
    }

    fn handle_definition(&self, params: Option<&Json>) -> Json {
        let Some((uri, line, col)) = extract_text_doc_pos(params) else {
            return Json::Null;
        };
        let Some(doc) = self.docs.get(&uri) else {
            return Json::Null;
        };
        let Some(link) = doc.analysis.definition_at(line, col) else {
            return Json::Null;
        };
        let target_uri = match &link.target_path {
            Some(path) => path_to_file_uri(path),
            None => uri,
        };
        json_obj(vec![
            ("uri", Json::Str(target_uri)),
            ("range", range_to_json(link.target)),
        ])
    }

    fn handle_document_symbol(&self, params: Option<&Json>) -> Json {
        let Some(uri) = extract_doc_uri(params) else {
            return Json::Array(Vec::new());
        };
        let Some(doc) = self.docs.get(&uri) else {
            return Json::Array(Vec::new());
        };
        let items = doc.analysis.symbols.iter().map(symbol_to_json).collect();
        Json::Array(items)
    }

    fn handle_signature_help(&self, params: Option<&Json>) -> Json {
        let Some((uri, line, col)) = extract_text_doc_pos(params) else {
            return Json::Null;
        };
        let Some(doc) = self.docs.get(&uri) else {
            return Json::Null;
        };
        let Some(help) = doc.analysis.signature_help_at(&doc.text, line, col) else {
            return Json::Null;
        };
        let mut sig_fields = vec![
            ("label", Json::Str(help.label)),
            (
                "parameters",
                Json::Array(
                    help.parameters
                        .into_iter()
                        .map(|p| json_obj(vec![("label", Json::Str(p))]))
                        .collect(),
                ),
            ),
        ];
        if let Some(doc_md) = help.documentation {
            sig_fields.push((
                "documentation",
                json_obj(vec![
                    ("kind", Json::Str("markdown".to_string())),
                    ("value", Json::Str(doc_md)),
                ]),
            ));
        }
        json_obj(vec![
            ("signatures", Json::Array(vec![json_obj(sig_fields)])),
            ("activeSignature", Json::Int(0)),
            ("activeParameter", Json::Int(help.active_parameter as i64)),
        ])
    }

    fn handle_completion(&self, params: Option<&Json>) -> Json {
        let Some((uri, line, col)) = extract_text_doc_pos(params) else {
            return Json::Array(Vec::new());
        };
        let Some(doc) = self.docs.get(&uri) else {
            return Json::Array(Vec::new());
        };
        let prefix = word_prefix_at(&doc.text, line, col);
        let prefix_lower = prefix.to_ascii_lowercase();
        let items: Vec<Json> = doc
            .analysis
            .completions
            .iter()
            .filter(|item| {
                prefix.is_empty()
                    || item.label.starts_with(&prefix)
                    || item.label.to_ascii_lowercase().starts_with(&prefix_lower)
            })
            .map(|item| {
                let mut fields = vec![
                    ("label", Json::Str(item.label.clone())),
                    ("kind", Json::Int(lsp_completion_kind(item.kind))),
                ];
                if let Some(ref detail) = item.detail {
                    fields.push(("detail", Json::Str(detail.clone())));
                }
                if let Some(ref doc_md) = item.documentation {
                    fields.push((
                        "documentation",
                        json_obj(vec![
                            ("kind", Json::Str("markdown".to_string())),
                            ("value", Json::Str(doc_md.clone())),
                        ]),
                    ));
                }
                json_obj(fields)
            })
            .collect();
        Json::Array(items)
    }

    fn handle_formatting(&self, params: Option<&Json>) -> Json {
        let Some(uri) = extract_doc_uri(params) else {
            return Json::Array(Vec::new());
        };
        let Some(doc) = self.docs.get(&uri) else {
            return Json::Array(Vec::new());
        };
        let Ok(formatted) = format_source(&doc.text) else {
            return Json::Array(Vec::new());
        };
        if formatted == doc.text {
            return Json::Array(Vec::new());
        }
        let (end_line, end_col) = byte_to_utf16_line_col(&doc.text, doc.text.len());
        let full_range = TextRange {
            start_line: 0,
            start_col: 0,
            end_line,
            end_col,
            start_byte: 0,
            end_byte: doc.text.len(),
        };
        Json::Array(vec![json_obj(vec![
            ("range", range_to_json(full_range)),
            ("newText", Json::Str(formatted)),
        ])])
    }
}

fn symbol_to_json(sym: &DocumentSymbolInfo) -> Json {
    let mut fields = vec![
        ("name", Json::Str(sym.name.clone())),
        ("kind", Json::Int(lsp_symbol_kind(sym.kind))),
        ("range", range_to_json(sym.range)),
        ("selectionRange", range_to_json(sym.selection_range)),
    ];
    if let Some(ref detail) = sym.detail {
        fields.push(("detail", Json::Str(detail.clone())));
    }
    if !sym.children.is_empty() {
        fields.push((
            "children",
            Json::Array(sym.children.iter().map(symbol_to_json).collect()),
        ));
    }
    json_obj(fields)
}

fn lsp_symbol_kind(kind: DocumentSymbolKind) -> i64 {
    match kind {
        DocumentSymbolKind::Function => 12,
        DocumentSymbolKind::Variable => 13,
        DocumentSymbolKind::Module => 2,
        DocumentSymbolKind::Type => 10,
        DocumentSymbolKind::Trait => 11,
        DocumentSymbolKind::Effect => 24,
        DocumentSymbolKind::Macro => 14,
    }
}

fn lsp_completion_kind(kind: CompletionKind) -> i64 {
    match kind {
        CompletionKind::Function => 3,
        CompletionKind::Variable => 6,
        CompletionKind::Type => 7,
        CompletionKind::Condition => 23,
        CompletionKind::Restart => 20,
        CompletionKind::Keyword => 14,
    }
}

/// Extracts the kebab-case / Title-Kebab identifier prefix immediately preceding
/// 0-based `(line, col_utf16)` in `text`.
fn word_prefix_at(text: &str, target_line: usize, target_col_utf16: usize) -> String {
    let Some(line_str) = text.split('\n').nth(target_line) else {
        return String::new();
    };
    let mut byte_idx = 0usize;
    let mut col = 0usize;
    for (idx, ch) in line_str.char_indices() {
        if col >= target_col_utf16 {
            byte_idx = idx;
            break;
        }
        col += ch.len_utf16();
        byte_idx = idx + ch.len_utf8();
    }
    let before = &line_str[..byte_idx];
    let start = before
        .char_indices()
        .rev()
        .take_while(|&(_, ch)| {
            ch.is_alphanumeric()
                || ch == '-'
                || ch == '_'
                || ch == ':'
                || ch == '/'
                || ch == '@'
        })
        .last()
        .map(|(idx, _)| idx)
        .unwrap_or(before.len());
    before[start..].to_string()
}

fn uri_to_display_path(uri: &str) -> String {
    if let Some(rest) = uri.strip_prefix("file://") {
        percent_decode(rest)
    } else {
        uri.to_string()
    }
}

fn path_to_file_uri(path: &str) -> String {
    if path.starts_with("file://") {
        return path.to_string();
    }
    let mut out = String::from("file://");
    for b in path.bytes() {
        match b {
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'-' | b'_' | b'.' | b'~' | b'/' | b':' => {
                out.push(b as char);
            }
            _ => {
                out.push_str(&format!("%{:02X}", b));
            }
        }
    }
    out
}

fn percent_decode(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 2 < bytes.len() {
            if let (Some(hi), Some(lo)) = (hex_val(bytes[i + 1]), hex_val(bytes[i + 2])) {
                out.push((hi << 4) | lo);
                i += 3;
                continue;
            }
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8(out).unwrap_or_else(|_| s.to_string())
}

fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn range_to_json(r: TextRange) -> Json {
    json_obj(vec![
        (
            "start",
            json_obj(vec![
                ("line", Json::Int(r.start_line as i64)),
                ("character", Json::Int(r.start_col as i64)),
            ]),
        ),
        (
            "end",
            json_obj(vec![
                ("line", Json::Int(r.end_line as i64)),
                ("character", Json::Int(r.end_col as i64)),
            ]),
        ),
    ])
}

fn publish_diagnostics<W: Write>(
    writer: &mut W,
    uri: &str,
    diags: &[kikkoscript::inspect::DiagnosticInfo],
    warnings: &[kikkoscript::inspect::DiagnosticInfo],
) -> Result<(), String> {
    let mut items: Vec<Json> = diags
        .iter()
        .map(|d| {
            json_obj(vec![
                ("range", range_to_json(d.range)),
                ("severity", Json::Int(1)),
                ("source", Json::Str("kikkoscript".to_string())),
                ("message", Json::Str(d.message.clone())),
            ])
        })
        .collect();
    for w in warnings {
        let mut message = w.message.clone();
        if let Some(ref hint) = w.hint {
            message.push_str("\nhint: ");
            message.push_str(hint);
        }
        items.push(json_obj(vec![
            ("range", range_to_json(w.range)),
            ("severity", Json::Int(2)),
            ("tags", Json::Array(vec![Json::Int(1)])),
            ("source", Json::Str("kikkoscript".to_string())),
            ("message", Json::Str(message)),
        ]));
    }
    let msg = json_obj(vec![
        ("jsonrpc", Json::Str("2.0".to_string())),
        (
            "method",
            Json::Str("textDocument/publishDiagnostics".to_string()),
        ),
        (
            "params",
            json_obj(vec![
                ("uri", Json::Str(uri.to_string())),
                ("diagnostics", Json::Array(items)),
            ]),
        ),
    ]);
    write_lsp_message(writer, &msg)
}

fn send_response<W: Write>(writer: &mut W, id: Json, result: Json) -> Result<(), String> {
    let msg = json_obj(vec![
        ("jsonrpc", Json::Str("2.0".to_string())),
        ("id", id),
        ("result", result),
    ]);
    write_lsp_message(writer, &msg)
}

fn send_error<W: Write>(
    writer: &mut W,
    id: Json,
    code: i64,
    message: &str,
) -> Result<(), String> {
    let msg = json_obj(vec![
        ("jsonrpc", Json::Str("2.0".to_string())),
        ("id", id),
        (
            "error",
            json_obj(vec![
                ("code", Json::Int(code)),
                ("message", Json::Str(message.to_string())),
            ]),
        ),
    ]);
    write_lsp_message(writer, &msg)
}

fn extract_did_open(params: Option<&Json>) -> Option<(String, String)> {
    let td = params?.get("textDocument")?;
    let uri = td.get("uri")?.as_str()?.to_string();
    let text = td.get("text")?.as_str()?.to_string();
    Some((uri, text))
}

fn extract_did_change(params: Option<&Json>) -> Option<(String, String)> {
    let uri = params?.get("textDocument")?.get("uri")?.as_str()?.to_string();
    let changes = params?.get("contentChanges")?.as_array()?;
    let last = changes.last()?;
    let text = last.get("text")?.as_str()?.to_string();
    Some((uri, text))
}

fn extract_doc_uri(params: Option<&Json>) -> Option<String> {
    Some(
        params?
            .get("textDocument")?
            .get("uri")?
            .as_str()?
            .to_string(),
    )
}

fn extract_text_doc_pos(params: Option<&Json>) -> Option<(String, usize, usize)> {
    let uri = extract_doc_uri(params)?;
    let pos = params?.get("position")?;
    let line = pos.get("line")?.as_usize()?;
    let col = pos.get("character")?.as_usize()?;
    Some((uri, line, col))
}

// -----------------------------------------------------------------------------
// LSP stdio framing
// -----------------------------------------------------------------------------

fn read_lsp_message<R: BufRead>(reader: &mut R) -> Result<Option<Json>, String> {
    let mut content_length: Option<usize> = None;
    let mut saw_any_header = false;
    loop {
        let mut line = String::new();
        let n = reader
            .read_line(&mut line)
            .map_err(|e| format!("Failed reading LSP header: {}", e))?;
        if n == 0 {
            if !saw_any_header {
                return Ok(None);
            }
            return Err("Unexpected EOF while reading LSP headers".to_string());
        }
        let trimmed = line.trim_end_matches(&['\r', '\n'][..]);
        if trimmed.is_empty() {
            break;
        }
        saw_any_header = true;
        if let Some((k, v)) = trimmed.split_once(':') {
            if k.trim().eq_ignore_ascii_case("Content-Length") {
                let len: usize = v
                    .trim()
                    .parse()
                    .map_err(|_| format!("Invalid Content-Length header `{}`", v.trim()))?;
                if len > MAX_LSP_MESSAGE_BYTES {
                    return Err(format!(
                        "LSP payload ({} bytes) exceeds {} byte limit",
                        len, MAX_LSP_MESSAGE_BYTES
                    ));
                }
                content_length = Some(len);
            }
        }
    }

    let len = content_length
        .ok_or_else(|| "Missing Content-Length header in LSP message".to_string())?;
    let mut buf = vec![0u8; len];
    reader
        .read_exact(&mut buf)
        .map_err(|e| format!("Failed reading LSP message body: {}", e))?;
    let body = String::from_utf8(buf).map_err(|_| "Invalid UTF-8 in LSP message".to_string())?;
    let val = parse_json(&body)?;
    Ok(Some(val))
}

fn write_lsp_message<W: Write>(writer: &mut W, val: &Json) -> Result<(), String> {
    let body = val.to_string_compact();
    write!(writer, "Content-Length: {}\r\n\r\n{}", body.len(), body)
        .map_err(|e| format!("Failed writing LSP message: {}", e))?;
    writer
        .flush()
        .map_err(|e| format!("Failed flushing LSP output: {}", e))?;
    Ok(())
}

// -----------------------------------------------------------------------------
// Minimal zero-dependency RFC 8259 JSON parser & serializer
// -----------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq)]
enum Json {
    Null,
    Bool(bool),
    Int(i64),
    Float(f64),
    Str(String),
    Array(Vec<Json>),
    Object(BTreeMap<String, Json>),
}

fn json_obj(entries: Vec<(&str, Json)>) -> Json {
    let mut map = BTreeMap::new();
    for (k, v) in entries {
        map.insert(k.to_string(), v);
    }
    Json::Object(map)
}

impl Json {
    fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Object(map) => map.get(key),
            _ => None,
        }
    }

    fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    fn as_array(&self) -> Option<&[Json]> {
        match self {
            Json::Array(xs) => Some(xs.as_slice()),
            _ => None,
        }
    }

    fn as_usize(&self) -> Option<usize> {
        match self {
            Json::Int(n) if *n >= 0 => Some(*n as usize),
            _ => None,
        }
    }

    fn to_string_compact(&self) -> String {
        let mut out = String::new();
        self.write_compact(&mut out);
        out
    }

    fn write_compact(&self, out: &mut String) {
        match self {
            Json::Null => out.push_str("null"),
            Json::Bool(true) => out.push_str("true"),
            Json::Bool(false) => out.push_str("false"),
            Json::Int(n) => out.push_str(&n.to_string()),
            Json::Float(f) => {
                if f.is_finite() {
                    out.push_str(&f.to_string());
                } else {
                    out.push_str("null");
                }
            }
            Json::Str(s) => write_json_str(s, out),
            Json::Array(xs) => {
                out.push('[');
                for (i, item) in xs.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    item.write_compact(out);
                }
                out.push(']');
            }
            Json::Object(map) => {
                out.push('{');
                for (i, (k, v)) in map.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    write_json_str(k, out);
                    out.push(':');
                    v.write_compact(out);
                }
                out.push('}');
            }
        }
    }
}

fn write_json_str(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

struct JsonParser<'a> {
    src: &'a [u8],
    pos: usize,
}

fn parse_json(input: &str) -> Result<Json, String> {
    let mut p = JsonParser {
        src: input.as_bytes(),
        pos: 0,
    };
    p.skip_ws();
    let val = p.parse_value(0)?;
    p.skip_ws();
    if p.pos != p.src.len() {
        return Err(format!("Trailing characters in JSON at byte {}", p.pos));
    }
    Ok(val)
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.src.len()
            && matches!(self.src[self.pos], b' ' | b'\t' | b'\r' | b'\n')
        {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.src.get(self.pos).copied()
    }

    fn parse_value(&mut self, depth: usize) -> Result<Json, String> {
        if depth >= MAX_JSON_DEPTH {
            return Err("JSON nesting depth exceeded".to_string());
        }
        self.skip_ws();
        match self.peek() {
            Some(b'n') => self.expect_lit(b"null").map(|_| Json::Null),
            Some(b't') => self.expect_lit(b"true").map(|_| Json::Bool(true)),
            Some(b'f') => self.expect_lit(b"false").map(|_| Json::Bool(false)),
            Some(b'"') => self.parse_string().map(Json::Str),
            Some(b'[') => self.parse_array(depth + 1),
            Some(b'{') => self.parse_object(depth + 1),
            Some(b'-' | b'0'..=b'9') => self.parse_number(),
            Some(b) => Err(format!("Unexpected byte 0x{:02x} in JSON", b)),
            None => Err("Unexpected end of JSON input".to_string()),
        }
    }

    fn expect_lit(&mut self, lit: &[u8]) -> Result<(), String> {
        if self.src[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err(format!("Invalid JSON token at byte {}", self.pos))
        }
    }

    fn parse_string(&mut self) -> Result<String, String> {
        if self.peek() != Some(b'"') {
            return Err("Expected '\"'".to_string());
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.src.len() {
            let b = self.src[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = *self
                    .src
                    .get(self.pos)
                    .ok_or_else(|| "Unterminated JSON escape".to_string())?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000C}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let code = self.parse_hex4()?;
                        if (0xD800..=0xDBFF).contains(&code) {
                            if self.src[self.pos..].starts_with(b"\\u") {
                                self.pos += 2;
                                let low = self.parse_hex4()?;
                                if (0xDC00..=0xDFFF).contains(&low) {
                                    let combined = 0x10000
                                        + (((code as u32 - 0xD800) << 10) | (low as u32 - 0xDC00));
                                    if let Some(ch) = char::from_u32(combined) {
                                        out.push(ch);
                                        continue;
                                    }
                                }
                            }
                            return Err("Invalid UTF-16 surrogate pair in JSON string".to_string());
                        }
                        let ch = char::from_u32(code as u32)
                            .ok_or_else(|| "Invalid Unicode scalar in JSON string".to_string())?;
                        out.push(ch);
                    }
                    other => return Err(format!("Unknown JSON escape \\{}", other as char)),
                }
            } else {
                let rest = core::str::from_utf8(&self.src[self.pos..])
                    .map_err(|_| "Invalid UTF-8 in JSON string".to_string())?;
                let ch = rest.chars().next().unwrap();
                out.push(ch);
                self.pos += ch.len_utf8();
            }
        }
        Err("Unterminated JSON string".to_string())
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        if self.pos + 4 > self.src.len() {
            return Err("Incomplete \\uXXXX escape in JSON".to_string());
        }
        let mut v = 0u16;
        for _ in 0..4 {
            let d = hex_val(self.src[self.pos])
                .ok_or_else(|| "Invalid hex digit in \\uXXXX escape".to_string())?;
            v = (v << 4) | (d as u16);
            self.pos += 1;
        }
        Ok(v)
    }

    fn parse_number(&mut self) -> Result<Json, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        let mut is_float = false;
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.pos += 1;
        }
        if self.peek() == Some(b'.') {
            is_float = true;
            self.pos += 1;
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            is_float = true;
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        let s = core::str::from_utf8(&self.src[start..self.pos])
            .map_err(|_| "Invalid UTF-8 in JSON number".to_string())?;
        if is_float {
            let f: f64 = s
                .parse()
                .map_err(|_| format!("Invalid JSON float `{}`", s))?;
            Ok(Json::Float(f))
        } else {
            let n: i64 = s
                .parse()
                .map_err(|_| format!("Invalid JSON integer `{}`", s))?;
            Ok(Json::Int(n))
        }
    }

    fn parse_array(&mut self, depth: usize) -> Result<Json, String> {
        self.pos += 1;
        self.skip_ws();
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(Json::Array(items));
        }
        loop {
            items.push(self.parse_value(depth)?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b']') => {
                    self.pos += 1;
                    return Ok(Json::Array(items));
                }
                _ => return Err("Expected ',' or ']' in JSON array".to_string()),
            }
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<Json, String> {
        self.pos += 1;
        self.skip_ws();
        let mut map = BTreeMap::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(Json::Object(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err("Expected ':' in JSON object".to_string());
            }
            self.pos += 1;
            let val = self.parse_value(depth)?;
            map.insert(key, val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(Json::Object(map));
                }
                _ => return Err("Expected ',' or '}' in JSON object".to_string()),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    fn frame(body: &str) -> String {
        format!("Content-Length: {}\r\n\r\n{}", body.len(), body)
    }

    fn decode_all_messages(raw: &[u8]) -> Vec<Json> {
        let mut cursor = Cursor::new(raw);
        let mut out = Vec::new();
        while let Some(msg) = read_lsp_message(&mut cursor).unwrap() {
            out.push(msg);
        }
        out
    }

    #[test]
    fn lsp_end_to_end_initialize_diagnostics_hover_definition_symbols_and_format() {
        let uri = "file:///workspace/demo.kk";
        let doc_text = "double = x -> x * 2\nanswer = double 21\nanswer\n";
        let mut input = String::new();
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#,
        ));
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#,
        ));
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
            uri,
            Json::Str(doc_text.to_string()).to_string_compact()
        )));
        // Hover over `double` on line 1, col 10 (`answer = double 21`)
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/hover","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":1,"character":10}}}}}}"#,
            uri
        )));
        // Go-to-definition from `double` on line 1, col 10 -> line 0, col 0
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/definition","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":1,"character":10}}}}}}"#,
            uri
        )));
        // Document symbols
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":4,"method":"textDocument/documentSymbol","params":{{"textDocument":{{"uri":"{}"}}}}}}"#,
            uri
        )));
        // Change document to unformatted + type-broken code
        let broken = "x=1+2\nbad = 1 + \"oops\"\n";
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didChange","params":{{"textDocument":{{"uri":"{}","version":2}},"contentChanges":[{{"text":{}}}]}}}}"#,
            uri,
            Json::Str(broken.to_string()).to_string_compact()
        )));
        // Format document (even with type error, syntax is valid so formatter runs)
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":5,"method":"textDocument/formatting","params":{{"textDocument":{{"uri":"{}"}}}}}}"#,
            uri
        )));
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":6,"method":"shutdown","params":null}"#,
        ));
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
        ));

        let mut reader = Cursor::new(input.into_bytes());
        let mut output = Vec::new();
        let mut server = LspServer::new();
        let clean = server.run(&mut reader, &mut output).unwrap();
        assert!(clean, "LSP server must exit cleanly after shutdown + exit");

        let msgs = decode_all_messages(&output);
        // 1: initialize response
        assert_eq!(msgs[0].get("id"), Some(&Json::Int(1)));
        assert_eq!(
            msgs[0]
                .get("result")
                .and_then(|r| r.get("capabilities"))
                .and_then(|c| c.get("hoverProvider")),
            Some(&Json::Bool(true))
        );

        // 2: didOpen publishDiagnostics (empty -> clean file)
        assert_eq!(
            msgs[1].get("method").and_then(Json::as_str),
            Some("textDocument/publishDiagnostics")
        );
        assert_eq!(
            msgs[1]
                .get("params")
                .and_then(|p| p.get("diagnostics"))
                .and_then(Json::as_array)
                .map(|a| a.len()),
            Some(0)
        );

        // 3: hover on `double` shows `Int -> Int`
        let hover_val = msgs[2]
            .get("result")
            .and_then(|r| r.get("contents"))
            .and_then(|c| c.get("value"))
            .and_then(Json::as_str)
            .expect("hover value");
        assert!(
            hover_val.contains("double :: Int -> Int"),
            "unexpected hover:\n{}",
            hover_val
        );

        // 4: definition jumps to line 0, col 0
        let def_line = msgs[3]
            .get("result")
            .and_then(|r| r.get("range"))
            .and_then(|r| r.get("start"))
            .and_then(|s| s.get("line"))
            .and_then(Json::as_usize);
        assert_eq!(def_line, Some(0));

        // 5: document symbols contain `double` and `answer`
        let syms = msgs[4]
            .get("result")
            .and_then(Json::as_array)
            .expect("symbols array");
        let sym_names: Vec<&str> = syms
            .iter()
            .filter_map(|s| s.get("name").and_then(Json::as_str))
            .collect();
        assert!(sym_names.contains(&"double"), "{:?}", sym_names);
        assert!(sym_names.contains(&"answer"), "{:?}", sym_names);

        // 6: didChange publishDiagnostics reports the type error on line 1
        let diags = msgs[5]
            .get("params")
            .and_then(|p| p.get("diagnostics"))
            .and_then(Json::as_array)
            .expect("diagnostics array");
        assert!(!diags.is_empty(), "expected type error diagnostic");
        assert_eq!(
            diags[0]
                .get("range")
                .and_then(|r| r.get("start"))
                .and_then(|s| s.get("line"))
                .and_then(Json::as_usize),
            Some(1)
        );

        // 7: formatting returns a TextEdit normalizing `x=1+2` -> `x = 1 + 2`
        let edits = msgs[6]
            .get("result")
            .and_then(Json::as_array)
            .expect("formatting edits");
        assert_eq!(edits.len(), 1);
        let new_text = edits[0]
            .get("newText")
            .and_then(Json::as_str)
            .expect("newText");
        assert!(new_text.contains("x = 1 + 2"), "got:\n{}", new_text);
    }

    #[test]
    fn lsp_condition_hover_and_completion_for_contract_failed_and_builtins() {
        let doc = "type Zip = String where /^ \\d ** 5 $/\nrecovered = do\n    on-raise err do\n        | :std/contract-failed info -> err.restart :use-value '00000'\n    end\n    z :: Zip = 'bad'\n    z\nend\n";
        let escaped_doc = doc
            .replace('\\', "\\\\")
            .replace('\n', "\\n")
            .replace('"', "\\\"");

        let mut input = String::new();
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#,
        ));
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"file:///contract.kk","languageId":"kikkoscript","version":1,"text":"{}"}}}}}}"#,
            escaped_doc
        )));
        // Hover over `:std/contract-failed` on line 3, col 15.
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":2,"method":"textDocument/hover","params":{"textDocument":{"uri":"file:///contract.kk"},"position":{"line":3,"character":15}}}"#,
        ));
        // Hover over `:use-value` on line 3, col 55.
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":3,"method":"textDocument/hover","params":{"textDocument":{"uri":"file:///contract.kk"},"position":{"line":3,"character":55}}}"#,
        ));
        // Completion at `:std/con` (line 3, col 18) -> suggests `:std/contract-failed`.
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":4,"method":"textDocument/completion","params":{"textDocument":{"uri":"file:///contract.kk"},"position":{"line":3,"character":18}}}"#,
        ));
        // Completion on `recovered` prefix (line 1, col 4) -> suggests user symbol `recovered`.
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":5,"method":"textDocument/completion","params":{"textDocument":{"uri":"file:///contract.kk"},"position":{"line":1,"character":4}}}"#,
        ));
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":6,"method":"shutdown","params":null}"#,
        ));
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
        ));

        let mut reader = Cursor::new(input.into_bytes());
        let mut output = Vec::new();
        let mut server = LspServer::new();
        assert!(server.run(&mut reader, &mut output).unwrap());

        let msgs = decode_all_messages(&output);
        // 0: initialize advertises completionProvider
        assert!(msgs[0]
            .get("result")
            .and_then(|r| r.get("capabilities"))
            .and_then(|c| c.get("completionProvider"))
            .is_some());

        // 2: hover on `:std/contract-failed`
        let cf_hover = msgs[2]
            .get("result")
            .and_then(|r| r.get("contents"))
            .and_then(|c| c.get("value"))
            .and_then(Json::as_str)
            .expect("hover value for :std/contract-failed");
        assert!(
            cf_hover.contains(":std/contract-failed") && cf_hover.contains(":use-value"),
            "unexpected :std/contract-failed hover:\n{}",
            cf_hover
        );

        // 3: hover on `:use-value`
        let uv_hover = msgs[3]
            .get("result")
            .and_then(|r| r.get("contents"))
            .and_then(|c| c.get("value"))
            .and_then(Json::as_str)
            .expect("hover value for :use-value");
        assert!(
            uv_hover.contains(":use-value") && uv_hover.contains("restart"),
            "unexpected :use-value hover:\n{}",
            uv_hover
        );

        // 4: completion on `:std/con` includes `:std/contract-failed` with docs
        let comp_cf = msgs[4]
            .get("result")
            .and_then(Json::as_array)
            .expect("completion array");
        assert!(
            comp_cf.iter().any(|it| {
                it.get("label").and_then(Json::as_str) == Some(":std/contract-failed")
                    && it
                        .get("documentation")
                        .and_then(|d| d.get("value"))
                        .and_then(Json::as_str)
                        .is_some_and(|v| v.contains("where"))
            }),
            "expected :std/contract-failed completion with markdown docs, got: {:?}",
            comp_cf
        );

        // 5: completion on `reco` includes document symbol `recovered`
        let comp_rec = msgs[5]
            .get("result")
            .and_then(Json::as_array)
            .expect("completion array");
        assert!(
            comp_rec
                .iter()
                .any(|it| it.get("label").and_then(Json::as_str) == Some("recovered")),
            "expected `recovered` completion, got: {:?}",
            comp_rec
        );
    }

    #[test]
    fn lsp_expanded_definitions_signature_help_and_doc_hovers() {
        let doc = concat!(
            ";;; Renderable trait.\n",                                      // line 0
            "trait Show a = do show :: a -> String end\n",                  // line 1
            ";;; Validated TCP port.\n",                                    // line 2
            "type Port = Int where n -> n >= 1 and n <= 65535\n",           // line 3
            "impl Show for Port do\n",                                      // line 4
            "    show = p -> to-string p\n",                                // line 5
            "end\n",                                                        // line 6
            "net = mod do\n",                                               // line 7
            "    ;;; Builds a port.\n",                                     // line 8
            "    make :: (Int -> Port can Condition) = n -> n\n",           // line 9
            "end\n",                                                        // line 10
            "use net.{ make }\n",                                           // line 11
            "pair-add = (a, b) -> a + b\n",                                 // line 12
            "p1 = net.make 8080\n",                                         // line 13
            "p2 = make 443\n",                                              // line 14
            "mut counter = 0\n",                                            // line 15
            "counter := counter + 1\n",                                     // line 16
            "record Db = { host :: String, port :: Int }\n",                // line 17
            "Db { host, .. } as whole = Db { host = 'db', port = 5432 }\n", // line 18
            "seen = whole.host\n",                                          // line 19
            "total = reduce (acc x -> acc + x) 0 [1, 2, 3]\n",              // line 20
            "sum2 = pair-add (10, 20)\n",                                   // line 21
        );
        let escaped_doc = doc
            .replace('\\', "\\\\")
            .replace('\n', "\\n")
            .replace('"', "\\\"");

        let mut input = String::new();
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#,
        ));
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"file:///ergo.kk","languageId":"kikkoscript","version":1,"text":"{}"}}}}}}"#,
            escaped_doc
        )));
        // id 2: definition on `make` in `p1 = net.make 8080` (line 13, col 11) -> line 9
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":2,"method":"textDocument/definition","params":{"textDocument":{"uri":"file:///ergo.kk"},"position":{"line":13,"character":11}}}"#,
        ));
        // id 3: definition on `make` in `p2 = make 443` (line 14, col 7) -> line 9 (via `use`)
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":3,"method":"textDocument/definition","params":{"textDocument":{"uri":"file:///ergo.kk"},"position":{"line":14,"character":7}}}"#,
        ));
        // id 4: definition on `Show` in `impl Show for Port` (line 4, col 6) -> line 1
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":4,"method":"textDocument/definition","params":{"textDocument":{"uri":"file:///ergo.kk"},"position":{"line":4,"character":6}}}"#,
        ));
        // id 5: definition on `Port` in `impl Show for Port` (line 4, col 15) -> line 3
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":5,"method":"textDocument/definition","params":{"textDocument":{"uri":"file:///ergo.kk"},"position":{"line":4,"character":15}}}"#,
        ));
        // id 6: definition on LHS `counter` in `counter := counter + 1` (line 16, col 2) -> line 15
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":6,"method":"textDocument/definition","params":{"textDocument":{"uri":"file:///ergo.kk"},"position":{"line":16,"character":2}}}"#,
        ));
        // id 7: definition on `whole` in `seen = whole.host` (line 19, col 9) -> line 18
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":7,"method":"textDocument/definition","params":{"textDocument":{"uri":"file:///ergo.kk"},"position":{"line":19,"character":9}}}"#,
        ));
        // id 8: hover on `make` in `p1 = net.make 8080` (line 13, col 11) -> includes `;;` doc
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":8,"method":"textDocument/hover","params":{"textDocument":{"uri":"file:///ergo.kk"},"position":{"line":13,"character":11}}}"#,
        ));
        // id 9: signatureHelp on `total = reduce (acc x -> acc + x) 0 [1, 2, 3]` at `0` (line 20, col 35) -> activeParameter 1
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":9,"method":"textDocument/signatureHelp","params":{"textDocument":{"uri":"file:///ergo.kk"},"position":{"line":20,"character":35}}}"#,
        ));
        // id 10: signatureHelp on `p1 = net.make 8080` at `8080` (line 13, col 16) -> net.make + doc
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":10,"method":"textDocument/signatureHelp","params":{"textDocument":{"uri":"file:///ergo.kk"},"position":{"line":13,"character":16}}}"#,
        ));
        // id 11: signatureHelp on `sum2 = pair-add (10, 20)` at `20` (line 21, col 22) -> tuple activeParameter 1
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":11,"method":"textDocument/signatureHelp","params":{"textDocument":{"uri":"file:///ergo.kk"},"position":{"line":21,"character":22}}}"#,
        ));
        // id 12: documentSymbol includes nested `children` under `net`
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":12,"method":"textDocument/documentSymbol","params":{"textDocument":{"uri":"file:///ergo.kk"}}}"#,
        ));
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":13,"method":"shutdown","params":null}"#,
        ));
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
        ));

        let mut reader = Cursor::new(input.into_bytes());
        let mut output = Vec::new();
        let mut server = LspServer::new();
        assert!(server.run(&mut reader, &mut output).unwrap());

        let msgs = decode_all_messages(&output);
        // 0: initialize advertises signatureHelpProvider
        assert!(msgs[0]
            .get("result")
            .and_then(|r| r.get("capabilities"))
            .and_then(|c| c.get("signatureHelpProvider"))
            .is_some());

        // 1: publishDiagnostics reports zero errors on valid document
        let diags = msgs[1]
            .get("params")
            .and_then(|p| p.get("diagnostics"))
            .and_then(Json::as_array)
            .expect("diagnostics array");
        assert!(diags.is_empty(), "expected zero diagnostics, got {:?}", diags);

        let def_line = |msg: &Json| -> usize {
            msg.get("result")
                .and_then(|r| r.get("range"))
                .and_then(|r| r.get("start"))
                .and_then(|s| s.get("line"))
                .and_then(Json::as_usize)
                .unwrap_or_else(|| panic!("expected definition target line, got {:?}", msg))
        };
        assert_eq!(def_line(&msgs[2]), 9, "net.make should jump to line 9");
        assert_eq!(def_line(&msgs[3]), 9, "imported `make` should jump to line 9");
        assert_eq!(def_line(&msgs[4]), 1, "impl trait `Show` should jump to line 1");
        assert_eq!(def_line(&msgs[5]), 3, "impl target `Port` should jump to line 3");
        assert_eq!(def_line(&msgs[6]), 15, "`:=` LHS `counter` should jump to line 15");
        assert_eq!(def_line(&msgs[7]), 18, "`@` alias `whole` should jump to line 18");

        // 8: hover on `net.make` includes attached `;;` doc comment
        let hover_val = msgs[8]
            .get("result")
            .and_then(|r| r.get("contents"))
            .and_then(|c| c.get("value"))
            .and_then(Json::as_str)
            .expect("hover value for net.make");
        assert!(
            hover_val.contains("Builds a port.") && hover_val.contains("net.make"),
            "unexpected net.make hover:\n{}",
            hover_val
        );

        // 9: signatureHelp on `reduce`
        assert_eq!(
            msgs[9]
                .get("result")
                .and_then(|r| r.get("activeParameter"))
                .and_then(Json::as_usize),
            Some(1),
            "expected activeParameter 1 for reduce init arg, got {:?}",
            msgs[9]
        );
        let reduce_label = msgs[9]
            .get("result")
            .and_then(|r| r.get("signatures"))
            .and_then(Json::as_array)
            .and_then(|a| a.first())
            .and_then(|s| s.get("label"))
            .and_then(Json::as_str)
            .unwrap_or("");
        assert!(reduce_label.starts_with("reduce ::"), "got {}", reduce_label);

        // 10: signatureHelp on `net.make` includes doc comment
        let net_sig_doc = msgs[10]
            .get("result")
            .and_then(|r| r.get("signatures"))
            .and_then(Json::as_array)
            .and_then(|a| a.first())
            .and_then(|s| s.get("documentation"))
            .and_then(|d| d.get("value"))
            .and_then(Json::as_str)
            .unwrap_or("");
        assert!(
            net_sig_doc.contains("Builds a port."),
            "expected net.make signatureHelp doc, got {:?}",
            msgs[10]
        );

        // 11: signatureHelp on tuple call `pair-add (10, 20)`
        assert_eq!(
            msgs[11]
                .get("result")
                .and_then(|r| r.get("activeParameter"))
                .and_then(Json::as_usize),
            Some(1),
            "expected activeParameter 1 for tuple arg 2, got {:?}",
            msgs[11]
        );

        // 12: hierarchical documentSymbol children for `net`
        let syms = msgs[12]
            .get("result")
            .and_then(Json::as_array)
            .expect("document symbols");
        let net_sym = syms
            .iter()
            .find(|s| s.get("name").and_then(Json::as_str) == Some("net"))
            .expect("net module symbol");
        let children = net_sym
            .get("children")
            .and_then(Json::as_array)
            .expect("net children");
        assert!(
            children
                .iter()
                .any(|c| c.get("name").and_then(Json::as_str) == Some("make")),
            "expected `make` child under `net`, got {:?}",
            children
        );
    }

    #[test]
    fn lsp_publishes_unused_variable_warnings_and_respects_underscore() {
        let uri_warn = "file:///workspace/warn.kk";
        let doc_warn = concat!(
            "@pub { host-of }\n",
            "record Secret-Cfg = { secret :: String, host :: String }\n",
            "dead-private = 123\n",
            "host-of = cfg -> match cfg do\n",
            "    | Secret-Cfg { secret, host } -> host\n",
            "end\n",
        );
        let uri_clean = "file:///workspace/clean.kk";
        let doc_clean = concat!(
            "@pub { host-of }\n",
            "record Secret-Cfg = { secret :: String, host :: String }\n",
            "_ignored-private = 123\n",
            "host-of = cfg -> match cfg do\n",
            "    | Secret-Cfg { secret = _, host } -> host\n",
            "end\n",
        );

        let mut input = String::new();
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#,
        ));
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
            uri_warn,
            Json::Str(doc_warn.to_string()).to_string_compact()
        )));
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
            uri_clean,
            Json::Str(doc_clean.to_string()).to_string_compact()
        )));
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":2,"method":"shutdown","params":null}"#,
        ));
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
        ));

        let mut reader = Cursor::new(input.into_bytes());
        let mut output = Vec::new();
        let mut server = LspServer::new();
        assert!(server.run(&mut reader, &mut output).unwrap());

        let msgs = decode_all_messages(&output);
        let warn_diags = msgs[1]
            .get("params")
            .and_then(|p| p.get("diagnostics"))
            .and_then(Json::as_array)
            .expect("warn diagnostics");
        assert_eq!(warn_diags.len(), 2, "expected 2 warnings, got {:?}", warn_diags);
        for d in warn_diags {
            assert_eq!(d.get("severity"), Some(&Json::Int(2)));
            assert_eq!(d.get("tags"), Some(&Json::Array(vec![Json::Int(1)])));
        }
        let warn_msgs: Vec<&str> = warn_diags
            .iter()
            .filter_map(|d| d.get("message").and_then(Json::as_str))
            .collect();
        assert!(
            warn_msgs.iter().any(|m| m.contains("`dead-private`")),
            "expected dead-private warning: {:?}",
            warn_msgs
        );
        assert!(
            warn_msgs
                .iter()
                .any(|m| m.contains("`secret`") && m.contains("secret = _")),
            "expected record-punning hint for secret: {:?}",
            warn_msgs
        );

        let clean_diags = msgs[2]
            .get("params")
            .and_then(|p| p.get("diagnostics"))
            .and_then(Json::as_array)
            .expect("clean diagnostics");
        assert!(
            clean_diags.is_empty(),
            "expected zero diagnostics on clean file, got {:?}",
            clean_diags
        );
    }

    #[test]
    fn lsp_advertises_colon_trigger_and_resolves_sibling_modules_and_cross_file_goto_def() {
        let uri_math = "file:///virtual-pkg/src/math.kk";
        let doc_math = concat!(
            "@pub { double }\n",
            ";;; Doubles an integer.\n",
            "double :: Int -> Int\n",
            "double = x -> x * 2\n",
        );
        let uri_main = "file:///virtual-pkg/src/main.kk";
        let doc_main = "use math.{ double }\ndouble 21\n";

        let mut input = String::new();
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#,
        ));
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
            uri_math,
            Json::Str(doc_math.to_string()).to_string_compact()
        )));
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
            uri_main,
            Json::Str(doc_main.to_string()).to_string_compact()
        )));
        // Hover & goto-definition on `double` at line 1, col 2 in main.kk.
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/hover","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":1,"character":2}}}}}}"#,
            uri_main
        )));
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/definition","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":1,"character":2}}}}}}"#,
            uri_main
        )));
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":4,"method":"shutdown","params":null}"#,
        ));
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
        ));

        let mut reader = Cursor::new(input.into_bytes());
        let mut output = Vec::new();
        let mut server = LspServer::new();
        assert!(server.run(&mut reader, &mut output).unwrap());

        let msgs = decode_all_messages(&output);
        // 1. Initialize advertises `:` in completion triggerCharacters.
        let triggers = msgs[0]
            .get("result")
            .and_then(|r| r.get("capabilities"))
            .and_then(|c| c.get("completionProvider"))
            .and_then(|cp| cp.get("triggerCharacters"))
            .and_then(Json::as_array)
            .expect("triggerCharacters");
        assert!(
            triggers.contains(&Json::Str(":".to_string())),
            "expected `:` trigger character: {:?}",
            triggers
        );

        // 2. main.kk has zero diagnostics when importing sibling `math.kk`.
        let main_diags = msgs[2]
            .get("params")
            .and_then(|p| p.get("diagnostics"))
            .and_then(Json::as_array)
            .expect("main diagnostics");
        assert!(
            main_diags.is_empty(),
            "expected zero diagnostics on main.kk importing math.kk, got {:?}",
            main_diags
        );

        // 3. Hover on `double` includes type and sibling doc comment.
        let hover_val = msgs[3]
            .get("result")
            .and_then(|r| r.get("contents"))
            .and_then(|c| c.get("value"))
            .and_then(Json::as_str)
            .expect("hover value");
        assert!(
            hover_val.contains("Int -> Int") && hover_val.contains("Doubles an integer."),
            "unexpected hover:\n{}",
            hover_val
        );

        // 4. Go-to-definition jumps cross-file to `file:///virtual-pkg/src/math.kk`.
        let def_uri = msgs[4]
            .get("result")
            .and_then(|r| r.get("uri"))
            .and_then(Json::as_str)
            .expect("definition uri");
        assert_eq!(def_uri, uri_math);
    }
}
