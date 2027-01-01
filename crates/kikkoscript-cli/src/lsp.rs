//! Zero-dependency JSON-RPC 2.0 Language Server Protocol (`kk lsp`) over stdio.
//!
//! Capabilities:
//! - Live diagnostics on `didOpen` / `didChange` / `didClose` (including
//!   macro-expansion provenance frames and live sibling-module refresh)
//! - `textDocument/hover` showing inferred Hindley-Milner / Castagna types,
//!   Koka effect rows, built-in condition docs, and attached `;;;` doc comments
//! - `textDocument/definition` jumping from references, `mod.member` fields,
//!   multi-hop `a.b.c` paths, `use` imports, `@pub` lists, `:=` targets,
//!   `type`/`record`/`opaque`/`trait`/`impl` names, constructors, and macros
//!   (including cross-module definitions) to their declarations
//! - `textDocument/semanticTokens/full` and `textDocument/semanticTokens/range`
//!   classifying keywords, types, traits, effects, modules, functions,
//!   parameters, mutable bindings, macros, strings, numbers, regexes,
//!   operators, and comments (with resilient KK-in-KK grammar fallback on
//!   lex-broken buffers)
//! - `textDocument/codeAction` offering `quickfix` edits for unused bindings,
//!   typo suggestions (`did you mean`), string/sequence `+`,
//!   asymmetric operator spacing, `mut` declarations, and unhandled `can ()`
//! - `textDocument/prepareRename` & `textDocument/rename` supporting
//!   scope-aware lexical rename, record field punning expansion, aliased `use`
//!   preservation, and cross-file workspace rename across open and disk modules
//! - `textDocument/signatureHelp` displaying curried/tuple parameter signatures
//!   with active parameter highlighting
//! - `textDocument/documentSymbol` listing functions, variables, modules (with
//!   nested members), types, traits (with methods), effects, and macros
//! - `textDocument/completion` suggesting local symbols, prelude functions,
//!   built-in primitives, conditions, restarts, and keywords
//! - `textDocument/formatting` via `kikkoscript::format_source_with_options`

use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    fs,
    io::{self, BufRead, BufReader, Read, Write},
    path::{Component, Path, PathBuf},
    sync::Arc,
};

use kikkoscript::{
    format_source_with_options, FormatOptions,
    inspect::{
        analyze_document_with_options, analyze_module_document_with_options,
        byte_to_utf16_line_col, encode_semantic_tokens, highlight_doc_line_count_within_cap,
        highlight_kk_range_semantic_tokens, new_kk_highlighter, CompletionKind, DocumentAnalysis,
        DocumentSymbolInfo, DocumentSymbolKind, OccurrenceRole, SymbolKindTag, SymbolOccurrence,
        SymbolTargetKey, TextRange, SEMANTIC_TOKEN_MODIFIERS, SEMANTIC_TOKEN_TYPES,
    },
    json::JsonValue as Json,
    IncrementalHighlighter, Module, Source,
};

use crate::{
    doc::{load_candidate_sibling_modules, referenced_module_names, select_referenced_siblings},
    manifest::Manifest,
};

/// Maximum incoming LSP message payload size (16 MiB).
const MAX_LSP_MESSAGE_BYTES: usize = 16 * 1024 * 1024;
/// Maximum number of on-disk `.kk` files scanned during workspace rename.
const MAX_WORKSPACE_RENAME_FILES: usize = 128;
/// Maximum single on-disk `.kk` file size analyzed during workspace rename (512 KiB).
const MAX_WORKSPACE_RENAME_FILE_BYTES: u64 = 512 * 1024;
/// Maximum directory depth crawled inside a package during workspace rename.
const MAX_WORKSPACE_RENAME_DIR_DEPTH: usize = 16;
/// Maximum directory entries inspected per directory during workspace rename.
const MAX_WORKSPACE_RENAME_DIR_ENTRIES: usize = 4096;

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
    highlighter: Option<IncrementalHighlighter>,
}

/// Stateful single-threaded LSP server driving document inspection.
pub struct LspServer {
    docs: HashMap<String, OpenDocument>,
    shutdown_requested: bool,
    allow_disk_reads: bool,
}

impl Default for LspServer {
    fn default() -> Self {
        Self::new()
    }
}

impl LspServer {
    pub fn new() -> Self {
        LspServer {
            docs: HashMap::new(),
            shutdown_requested: false,
            allow_disk_reads: true,
        }
    }

    /// Creates an in-memory LSP server that never reads sibling or workspace
    /// files from the host filesystem (ideal for fuzzing untrusted JSON-RPC
    /// streams containing arbitrary `file://` URIs while still exercising
    /// cross-document siblings and rename across open buffers).
    pub fn new_in_memory() -> Self {
        LspServer {
            docs: HashMap::new(),
            shutdown_requested: false,
            allow_disk_reads: false,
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
                                        "semanticTokensProvider",
                                        json_obj(vec![
                                            (
                                                "legend",
                                                json_obj(vec![
                                                    (
                                                        "tokenTypes",
                                                        Json::Array(
                                                            SEMANTIC_TOKEN_TYPES
                                                                .iter()
                                                                .map(|s| Json::Str((*s).to_string()))
                                                                .collect(),
                                                        ),
                                                    ),
                                                    (
                                                        "tokenModifiers",
                                                        Json::Array(
                                                            SEMANTIC_TOKEN_MODIFIERS
                                                                .iter()
                                                                .map(|s| Json::Str((*s).to_string()))
                                                                .collect(),
                                                        ),
                                                    ),
                                                ]),
                                            ),
                                            ("full", Json::Bool(true)),
                                            ("range", Json::Bool(true)),
                                        ]),
                                    ),
                                    (
                                        "codeActionProvider",
                                        json_obj(vec![(
                                            "codeActionKinds",
                                            Json::Array(vec![Json::Str("quickfix".to_string())]),
                                        )]),
                                    ),
                                    (
                                        "renameProvider",
                                        json_obj(vec![("prepareProvider", Json::Bool(true))]),
                                    ),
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
                        self.refresh_dependent_open_docs(&uri, writer)?;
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
                "textDocument/semanticTokens/full" => {
                    if let Some(req_id) = id {
                        let res = self.handle_semantic_tokens_full(params);
                        send_response(writer, req_id, res)?;
                    }
                }
                "textDocument/semanticTokens/range" => {
                    if let Some(req_id) = id {
                        let res = self.handle_semantic_tokens_range(params);
                        send_response(writer, req_id, res)?;
                    }
                }
                "textDocument/codeAction" => {
                    if let Some(req_id) = id {
                        let res = self.handle_code_action(params);
                        send_response(writer, req_id, res)?;
                    }
                }
                "textDocument/prepareRename" => {
                    if let Some(req_id) = id {
                        let res = self.handle_prepare_rename(params);
                        send_response(writer, req_id, res)?;
                    }
                }
                "textDocument/rename" => {
                    if let Some(req_id) = id {
                        match self.handle_rename(params) {
                            Ok(res) => send_response(writer, req_id, res)?,
                            Err(msg) => send_error(writer, req_id, -32602, &msg)?,
                        }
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
        let highlighter = if analysis.lex_failed
            && highlight_doc_line_count_within_cap(&text).is_some()
        {
            self.docs.get_mut(uri).and_then(|prev| {
                let mut hl = prev.highlighter.take()?;
                if highlight_doc_line_count_within_cap(&prev.text).is_some() {
                    update_highlighter_for_text_change(&mut hl, &prev.text, &text);
                    Some(hl)
                } else {
                    None
                }
            })
        } else {
            None
        };
        publish_diagnostics(writer, uri, &analysis.diagnostics, &analysis.warnings)?;
        self.docs.insert(
            uri.to_string(),
            OpenDocument {
                text,
                analysis,
                highlighter,
            },
        );
        self.refresh_dependent_open_docs(uri, writer)
    }

    /// Re-analyzes any other open sibling documents that reference `changed_uri`'s
    /// module stem so cross-file diagnostics stay fresh on `didChange` and `didClose`.
    fn refresh_dependent_open_docs<W: Write>(
        &mut self,
        changed_uri: &str,
        writer: &mut W,
    ) -> Result<(), String> {
        let display_path = uri_to_display_path(changed_uri);
        let changed_path = PathBuf::from(&display_path);
        let changed_stem = changed_path
            .file_stem()
            .and_then(|s| s.to_str())
            .filter(|s| *s != "main")
            .map(str::to_string);
        if let Some(stem) = changed_stem {
            let mut dependents: Vec<String> = self
                .docs
                .iter()
                .filter_map(|(other_uri, other_doc)| {
                    if other_uri == changed_uri {
                        return None;
                    }
                    let other_disp = uri_to_display_path(other_uri);
                    let other_src = Source::named(&other_doc.text, &other_disp);
                    if referenced_module_names(&other_src).contains(&stem) {
                        Some(other_uri.clone())
                    } else {
                        None
                    }
                })
                .collect();
            dependents.sort();
            for dep_uri in dependents {
                let Some(dep_text) = self.docs.get(&dep_uri).map(|d| d.text.clone()) else {
                    continue;
                };
                let dep_disp = uri_to_display_path(&dep_uri);
                let dep_src = Source::named(&dep_text, &dep_disp);
                let dep_analysis = self.analyze_with_siblings(&dep_uri, &dep_disp, dep_src);
                publish_diagnostics(
                    writer,
                    &dep_uri,
                    &dep_analysis.diagnostics,
                    &dep_analysis.warnings,
                )?;
                if let Some(slot) = self.docs.get_mut(&dep_uri) {
                    if !dep_analysis.lex_failed {
                        slot.highlighter = None;
                    }
                    slot.analysis = dep_analysis;
                }
            }
        }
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
            return analyze_document_with_options(source, false);
        };
        let search_dir = if parent_dir.as_os_str().is_empty() {
            Path::new(".")
        } else {
            parent_dir
        };
        let ws_member = if self.allow_disk_reads {
            crate::manifest::WorkspaceContext::discover(search_dir)
                .ok()
                .and_then(|ws| {
                    ws.select_single_package(None, "kk lsp")
                        .ok()
                        .map(|m| (ws, m))
                })
        } else {
            None
        };
        let pkg_ctx_fallback = if self.allow_disk_reads && ws_member.is_none() {
            Manifest::package(search_dir).ok()
        } else {
            None
        };
        let pkg_src_dir = ws_member
            .as_ref()
            .map(|(_, m)| m.root.join(crate::SOURCE))
            .or_else(|| pkg_ctx_fallback.as_ref().map(|(_, r)| r.join(crate::SOURCE)));
        let canon_pkg_src = pkg_src_dir
            .as_deref()
            .and_then(|sd| std::fs::canonicalize(sd).ok());
        let mut overrides: BTreeMap<PathBuf, Arc<Source>> = BTreeMap::new();
        for (open_uri, open_doc) in &self.docs {
            if open_uri == uri {
                continue;
            }
            let open_path = PathBuf::from(uri_to_display_path(open_uri));
            let in_parent = open_path.parent() == Some(parent_dir);
            let in_pkg_src = pkg_src_dir
                .as_deref()
                .is_some_and(|sd| open_path.starts_with(sd))
                || canon_pkg_src.as_deref().is_some_and(|csd| {
                    open_path
                        .parent()
                        .and_then(|p| std::fs::canonicalize(p).ok())
                        .is_some_and(|cp| cp.starts_with(csd))
                });
            if in_parent || in_pkg_src {
                let open_disp = open_path.display().to_string();
                overrides.insert(open_path, Source::named(&open_doc.text, &open_disp));
            }
        }
        let mut dep_resolution_error: Option<String> = None;
        let candidates = if self.allow_disk_reads {
            let mut merged: BTreeMap<String, Module> = BTreeMap::new();
            let member_ctx = ws_member.clone().or_else(|| {
                let (manifest, root) = pkg_ctx_fallback.as_ref()?;
                let pkg = manifest.pkg().ok()?;
                let member = crate::manifest::WorkspaceMember {
                    name: pkg.name.clone(),
                    root: root.to_path_buf(),
                    manifest: manifest.clone(),
                };
                let ws_ctx = crate::manifest::WorkspaceContext {
                    lock_root: root.to_path_buf(),
                    current_root: root.to_path_buf(),
                    current_manifest: manifest.clone(),
                    is_workspace: false,
                    members: vec![member.clone()],
                };
                Some((ws_ctx, member))
            });
            if let Some((ref ws_ctx, ref member)) = member_ctx {
                let include_dev = crate::doc::is_dev_target_file(&member.root, file_path);
                let resolve_opts = crate::deps::ResolveOptions {
                    lock_root: ws_ctx.lock_root.clone(),
                    allow_fetch: false,
                    locked: false,
                    verify_lock_if_present: true,
                    include_dev,
                    cache_dir: None,
                    key_base_policy: crate::deps::KeyBasePolicy::Strict,
                };
                let (runtime_deps, dev_deps) =
                    match crate::deps::resolve_member_dep_modules(ws_ctx, member, &resolve_opts) {
                        Ok(pair) => pair,
                        Err(dep_err) => {
                            dep_resolution_error = Some(dep_err);
                            (Vec::new(), Vec::new())
                        }
                    };
                for dep in &runtime_deps {
                    if let Some(name) = dep.name() {
                        merged.insert(name, dep.clone());
                    }
                }
                if let Ok((lib_opt, src_sibs)) =
                    crate::deps::load_src_sibling_modules_with_overrides(
                        &member.root,
                        &overrides,
                        Some(file_path),
                    )
                {
                    if let Some(lib_base) = lib_opt {
                        let mut lib_children: Vec<Module> = lib_base.children().to_vec();
                        let mut seen: BTreeSet<String> =
                            lib_children.iter().filter_map(|c| c.name()).collect();
                        for dep in &runtime_deps {
                            if let Some(name) = dep.name() {
                                if seen.insert(name) {
                                    lib_children.push(dep.clone());
                                }
                            }
                        }
                        let lib_mod =
                            Module::from_parts(Arc::clone(lib_base.source()), lib_children);
                        merged.insert("lib".to_string(), lib_mod.clone().with_name("lib"));
                        let dep_uses_pkg_name = member.manifest.dependencies.contains_key(&member.name)
                            || (include_dev
                                && member.manifest.dev_dependencies.contains_key(&member.name));
                        if !dep_uses_pkg_name
                            && member.name != "lib"
                            && !merged.contains_key(&member.name)
                        {
                            merged.insert(
                                member.name.clone(),
                                lib_mod.with_name(member.name.clone()),
                            );
                        }
                    }
                    for sib in src_sibs {
                        if let Some(name) = sib.name() {
                            merged.entry(name).or_insert(sib);
                        }
                    }
                }
                if include_dev {
                    for dep in dev_deps {
                        if let Some(name) = dep.name() {
                            merged.insert(name, dep);
                        }
                    }
                }
                let local = load_candidate_sibling_modules(
                    search_dir,
                    None,
                    &overrides,
                    Some(file_path),
                );
                for (k, v) in local {
                    merged.entry(k).or_insert(v);
                }
            } else {
                merged = load_candidate_sibling_modules(
                    search_dir,
                    None,
                    &overrides,
                    Some(file_path),
                );
            }
            merged
        } else {
            let mut in_mem = BTreeMap::new();
            for (path, src) in overrides {
                if path == file_path {
                    continue;
                }
                if path.extension().and_then(|e| e.to_str()) != Some("kk") {
                    continue;
                }
                if let Some(stem) = path.file_stem().and_then(|s| s.to_str()) {
                    in_mem.insert(
                        stem.to_string(),
                        Module::from_parts(src, Vec::new()).with_name(stem),
                    );
                }
            }
            in_mem
        };
        let exclude_name = if self.allow_disk_reads {
            None
        } else {
            file_path.file_stem().and_then(|s| s.to_str())
        };
        let siblings = select_referenced_siblings(&source, exclude_name, &candidates);
        let mut analysis = if siblings.is_empty() {
            analyze_document_with_options(source, false)
        } else {
            let mod_tree = Module::from_parts(source, siblings);
            analyze_module_document_with_options(&mod_tree, false)
        };
        if let Some(err_msg) = dep_resolution_error {
            analysis.diagnostics.insert(
                0,
                kikkoscript::inspect::DiagnosticInfo {
                    message: err_msg,
                    range: TextRange {
                        start_line: 0,
                        start_col: 0,
                        end_line: 0,
                        end_col: 0,
                        start_byte: 0,
                        end_byte: 0,
                    },
                    hint: None,
                    macro_trace: Vec::new(),
                },
            );
        }
        analysis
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
        let opts = if self.allow_disk_reads && uri.starts_with("file://") {
            let path = PathBuf::from(uri_to_display_path(&uri));
            Manifest::resolve_format_options_for_path(&path).unwrap_or_default()
        } else {
            FormatOptions::default()
        };
        let Ok(formatted) = format_source_with_options(&doc.text, opts) else {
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

    fn handle_semantic_tokens_full(&mut self, params: Option<&Json>) -> Json {
        let Some(uri) = extract_doc_uri(params) else {
            return json_obj(vec![("data", Json::Array(Vec::new()))]);
        };
        let Some(doc) = self.docs.get_mut(&uri) else {
            return json_obj(vec![("data", Json::Array(Vec::new()))]);
        };
        let encoded = if !doc.analysis.lex_failed {
            doc.analysis.encode_semantic_tokens()
        } else if let Some(line_count) = highlight_doc_line_count_within_cap(&doc.text) {
            let hl = doc.highlighter.get_or_insert_with(new_kk_highlighter);
            let tokens = highlight_kk_range_semantic_tokens(&doc.text, 0, line_count, Some(hl));
            encode_semantic_tokens(&tokens)
        } else {
            doc.highlighter = None;
            Vec::new()
        };
        let data = encoded.into_iter().map(|n| Json::Int(n as i64)).collect();
        json_obj(vec![("data", Json::Array(data))])
    }

    fn handle_semantic_tokens_range(&mut self, params: Option<&Json>) -> Json {
        let Some(uri) = extract_doc_uri(params) else {
            return json_obj(vec![("data", Json::Array(Vec::new()))]);
        };
        let Some(range) = extract_range(params) else {
            return json_obj(vec![("data", Json::Array(Vec::new()))]);
        };
        if range.start_line > range.end_line
            || (range.start_line == range.end_line && range.start_col > range.end_col)
        {
            return json_obj(vec![("data", Json::Array(Vec::new()))]);
        }
        let Some(doc) = self.docs.get_mut(&uri) else {
            return json_obj(vec![("data", Json::Array(Vec::new()))]);
        };
        let encoded = if !doc.analysis.lex_failed {
            let line_count = 1 + doc.text.bytes().filter(|&b| b == b'\n').count();
            if line_count == 0 || range.start_line >= line_count {
                return json_obj(vec![("data", Json::Array(Vec::new()))]);
            }
            let start_line = range.start_line;
            let end_line = range.end_line.min(line_count - 1);
            doc.analysis.encode_semantic_tokens_range(
                u32::try_from(start_line).unwrap_or(u32::MAX),
                u32::try_from(end_line).unwrap_or(u32::MAX),
            )
        } else {
            let Some(line_count) = highlight_doc_line_count_within_cap(&doc.text) else {
                doc.highlighter = None;
                return json_obj(vec![("data", Json::Array(Vec::new()))]);
            };
            if line_count == 0 || range.start_line >= line_count {
                return json_obj(vec![("data", Json::Array(Vec::new()))]);
            }
            let start_line = range.start_line;
            let end_line = range.end_line.min(line_count - 1);
            let hl = doc.highlighter.get_or_insert_with(new_kk_highlighter);
            let end_excl = end_line.saturating_add(1).min(line_count);
            let tokens =
                highlight_kk_range_semantic_tokens(&doc.text, start_line, end_excl, Some(hl));
            encode_semantic_tokens(&tokens)
        };
        let data = encoded.into_iter().map(|n| Json::Int(n as i64)).collect();
        json_obj(vec![("data", Json::Array(data))])
    }

    fn handle_code_action(&self, params: Option<&Json>) -> Json {
        let Some(uri) = extract_doc_uri(params) else {
            return Json::Array(Vec::new());
        };
        let Some(doc) = self.docs.get(&uri) else {
            return Json::Array(Vec::new());
        };
        if let Some(only) = params
            .and_then(|p| p.get("context"))
            .and_then(|c| c.get("only"))
            .and_then(Json::as_array)
        {
            if !only.is_empty()
                && !only.iter().any(|k| {
                    k.as_str().is_some_and(|s| {
                        s.is_empty() || s == "quickfix" || s.starts_with("quickfix.")
                    })
                })
            {
                return Json::Array(Vec::new());
            }
        }
        let req_range = extract_range(params).unwrap_or(TextRange {
            start_line: 0,
            start_col: 0,
            end_line: usize::MAX,
            end_col: usize::MAX,
            start_byte: 0,
            end_byte: doc.text.len(),
        });
        let fixes = doc.analysis.quick_fixes_for_range(&doc.text, req_range);
        let actions: Vec<Json> = fixes
            .into_iter()
            .map(|qf| {
                let edits: Vec<Json> = qf
                    .edits
                    .into_iter()
                    .map(|e| {
                        json_obj(vec![
                            ("range", range_to_json(e.range)),
                            ("newText", Json::Str(e.new_text)),
                        ])
                    })
                    .collect();
                let mut changes = BTreeMap::new();
                changes.insert(uri.clone(), Json::Array(edits));
                json_obj(vec![
                    ("title", Json::Str(qf.title)),
                    ("kind", Json::Str("quickfix".to_string())),
                    ("isPreferred", Json::Bool(qf.is_preferred)),
                    ("edit", json_obj(vec![("changes", Json::Object(changes))])),
                ])
            })
            .collect();
        Json::Array(actions)
    }

    fn handle_prepare_rename(&self, params: Option<&Json>) -> Json {
        let Some((uri, line, col)) = extract_text_doc_pos(params) else {
            return Json::Null;
        };
        let Some(doc) = self.docs.get(&uri) else {
            return Json::Null;
        };
        let Some(occ) = doc.analysis.occurrence_at(line, col) else {
            return Json::Null;
        };
        if !is_renameable_occurrence(occ) {
            return Json::Null;
        }
        json_obj(vec![
            ("range", range_to_json(occ.range)),
            ("placeholder", Json::Str(occ.name.clone())),
        ])
    }

    fn handle_rename(&self, params: Option<&Json>) -> Result<Json, String> {
        let Some((uri, line, col)) = extract_text_doc_pos(params) else {
            return Ok(Json::Null);
        };
        let new_name = params
            .and_then(|p| p.get("newName"))
            .and_then(Json::as_str)
            .ok_or_else(|| "Missing `newName` in `textDocument/rename` request".to_string())?;
        let Some(doc) = self.docs.get(&uri) else {
            return Ok(Json::Null);
        };
        let Some(occ) = doc.analysis.occurrence_at(line, col) else {
            return Ok(Json::Null);
        };
        if !is_renameable_occurrence(occ) {
            return Err(format!(
                "Cannot rename symbol `{}` at this location",
                occ.name
            ));
        }
        let expects_capitalized = occ.kind.expects_capitalized()
            || occ.name.chars().next().is_some_and(char::is_uppercase);
        validate_rename_identifier(new_name, expects_capitalized)?;

        let target_key = occ.key.clone();
        let old_name = occ.name.clone();
        if new_name == old_name {
            return Ok(json_obj(vec![("changes", Json::Object(BTreeMap::new()))]));
        }
        let mut edits_by_uri: BTreeMap<String, Vec<(TextRange, String)>> = BTreeMap::new();

        // 1. Always collect matching edits (and check for lexical/scope collisions)
        //    in the active document.
        check_rename_collisions(&doc.analysis, &target_key, &old_name, new_name)?;
        let self_edits = collect_matching_rename_edits(&doc.analysis, &target_key, new_name);
        if !self_edits.is_empty() {
            edits_by_uri.insert(uri.clone(), self_edits);
        }

        // 2. For file-anchored (exported / cross-module / type / trait / macro)
        //    symbols, also scan all other open documents and bounded non-symlink
        //    workspace/sibling `.kk` files on disk.
        if let SymbolTargetKey::Anchored {
            path: ref anchor_path,
            ..
        } = target_key
        {
            let mut visited_uris: BTreeSet<String> = BTreeSet::new();
            let mut visited_canon_paths: BTreeSet<PathBuf> = BTreeSet::new();
            visited_uris.insert(uri.clone());
            let active_path = PathBuf::from(uri_to_display_path(&uri));
            if self.allow_disk_reads {
                if let Ok(canon) = fs::canonicalize(&active_path) {
                    visited_canon_paths.insert(canon);
                }
            }

            // 2a. Open buffers first (in deterministic URI order).
            let mut open_uris: Vec<String> = self.docs.keys().cloned().collect();
            open_uris.sort();
            for other_uri in open_uris {
                let other_path = PathBuf::from(uri_to_display_path(&other_uri));
                let other_canon = if self.allow_disk_reads {
                    fs::canonicalize(&other_path).ok()
                } else {
                    None
                };
                if !visited_uris.insert(other_uri.clone()) {
                    continue;
                }
                if let Some(ref c) = other_canon {
                    if !visited_canon_paths.insert(c.clone()) {
                        continue;
                    }
                }
                let Some(other_doc) = self.docs.get(&other_uri) else {
                    continue;
                };
                if !other_doc.text.contains(&old_name) {
                    continue;
                }
                let other_edits =
                    collect_matching_rename_edits(&other_doc.analysis, &target_key, new_name);
                if !other_edits.is_empty() {
                    check_rename_collisions(&other_doc.analysis, &target_key, &old_name, new_name)?;
                    edits_by_uri.insert(other_uri, other_edits);
                }
            }

            // 2b. Bounded on-disk sibling / package `.kk` files (refusing `..`
            //     traversal, ancestor/leaf symlinks, FIFOs, oversized files,
            //     and already-open buffers).
            if self.allow_disk_reads {
                let anchor_pb = PathBuf::from(anchor_path);
                let mut disk_candidates = collect_workspace_rename_files(&active_path, &anchor_pb);
                disk_candidates.sort();
                disk_candidates.dedup();

                for path in disk_candidates {
                    let disk_disp = path.display().to_string();
                    let disk_uri = path_to_file_uri(&disk_disp);
                    let disk_canon = fs::canonicalize(&path).ok();
                    if !visited_uris.insert(disk_uri.clone()) {
                        continue;
                    }
                    if let Some(ref c) = disk_canon {
                        if !visited_canon_paths.insert(c.clone()) {
                            continue;
                        }
                    }
                    let Some(contents) = read_kk_file_nofollow_bounded(&path) else {
                        continue;
                    };
                    if !contents.contains(&old_name) {
                        continue;
                    }
                    let disk_src = Source::named(&contents, &disk_disp);
                    let disk_analysis = self.analyze_with_siblings(&disk_uri, &disk_disp, disk_src);
                    let disk_edits =
                        collect_matching_rename_edits(&disk_analysis, &target_key, new_name);
                    if !disk_edits.is_empty() {
                        check_rename_collisions(&disk_analysis, &target_key, &old_name, new_name)?;
                        edits_by_uri.insert(disk_uri, disk_edits);
                    }
                }
            }
        }

        let mut changes = BTreeMap::new();
        for (edit_uri, edits) in edits_by_uri {
            let json_edits: Vec<Json> = edits
                .into_iter()
                .map(|(range, new_text)| {
                    json_obj(vec![
                        ("range", range_to_json(range)),
                        ("newText", Json::Str(new_text)),
                    ])
                })
                .collect();
            if !json_edits.is_empty() {
                changes.insert(edit_uri, Json::Array(json_edits));
            }
        }

        Ok(json_obj(vec![("changes", Json::Object(changes))]))
    }
}

/// Synchronizes a cached per-document [`IncrementalHighlighter`] across a full
/// text replacement by diffing unchanged prefix/suffix lines and applying a
/// minimal `apply_line_edit` + `sync_line_count` update.
fn update_highlighter_for_text_change(
    hl: &mut IncrementalHighlighter,
    old_text: &str,
    new_text: &str,
) {
    let old_lines: Vec<&str> = old_text.split('\n').collect();
    let new_lines: Vec<&str> = new_text.split('\n').collect();
    let min_len = old_lines.len().min(new_lines.len());
    let mut prefix = 0usize;
    while prefix < min_len && old_lines[prefix] == new_lines[prefix] {
        prefix += 1;
    }
    let mut suffix = 0usize;
    while prefix + suffix < min_len
        && old_lines[old_lines.len() - 1 - suffix] == new_lines[new_lines.len() - 1 - suffix]
    {
        suffix += 1;
    }
    let old_changed = old_lines.len() - prefix - suffix;
    let new_changed = new_lines.len() - prefix - suffix;
    if old_changed > 0 || new_changed > 0 {
        hl.sync_line_count(old_lines.len());
        hl.apply_line_edit(prefix, old_changed, new_changed);
    }
    hl.sync_line_count(new_lines.len());
}

fn is_renameable_occurrence(occ: &SymbolOccurrence) -> bool {
    if occ.is_builtin {
        return false;
    }
    if occ.kind == SymbolKindTag::Field {
        return false;
    }
    // Reject file-backed module references (`use math`, `math.f`) because
    // renaming a module stem without renaming `math.kk` breaks imports.
    if occ.kind == SymbolKindTag::Module
        && (occ.target_path.is_some()
            || occ.target_range.is_some_and(|r| r.start_byte == r.end_byte))
    {
        return false;
    }
    if matches!(occ.key, SymbolTargetKey::Local(usize::MAX)) {
        return false;
    }
    occ.range.start_byte < occ.range.end_byte
}

fn validate_rename_identifier(new_name: &str, expects_capitalized: bool) -> Result<(), String> {
    if new_name.is_empty() || new_name.len() > 128 {
        return Err(format!("Invalid identifier `{}`", new_name));
    }
    let mut chars = new_name.chars().peekable();
    let Some(first) = chars.next() else {
        return Err("Identifier cannot be empty".to_string());
    };
    if expects_capitalized {
        if !(first.is_alphabetic() && first.is_uppercase()) {
            return Err(format!(
                "Capitalized symbol `{}` must start with an uppercase letter",
                new_name
            ));
        }
    } else if !((first.is_alphabetic() && !first.is_uppercase()) || first == '_') {
        return Err(format!(
            "Identifier `{}` must start with a lowercase letter or `_`",
            new_name
        ));
    }
    while let Some(ch) = chars.next() {
        if ch.is_alphanumeric() || ch == '_' {
            continue;
        }
        if ch == '-' {
            if chars.peek().is_some_and(|next| next.is_alphanumeric()) {
                continue;
            }
            return Err(format!(
                "Invalid kebab-case hyphen in identifier `{}`",
                new_name
            ));
        }
        return Err(format!(
            "Invalid character `{}` in identifier `{}`",
            ch, new_name
        ));
    }
    if new_name == "_" {
        return Err("Cannot rename a symbol to wildcard `_`".to_string());
    }
    if is_reserved_rename_name(new_name) {
        return Err(format!(
            "`{}` is a reserved keyword or built-in name",
            new_name
        ));
    }
    Ok(())
}

fn is_reserved_rename_name(name: &str) -> bool {
    matches!(
        name,
        "do"
            | "end"
            | "if"
            | "if-let"
            | "if-not"
            | "else"
            | "when"
            | "when-match"
            | "when-pipe"
            | "some-pipe"
            | "unless"
            | "comment"
            | "match"
            | "with"
            | "where"
            | "module"
            | "use"
            | "as"
            | "type"
            | "record"
            | "opaque"
            | "trait"
            | "impl"
            | "for"
            | "effect"
            | "handle"
            | "handler"
            | "on-raise"
            | "on-warn"
            | "on-effect"
            | "on-restart"
            | "raise"
            | "warn"
            | "restart"
            | "defer"
            | "mut"
            | "not"
            | "and"
            | "or"
            | "mod"
            | "rem"
            | "true"
            | "false"
            | "can"
            | "macro"
            | "quote"
            | "syntax"
            | "grammar"
            | "actions"
            | "token"
            | "rule"
            | "regex"
            | "proto"
            | "multi"
            | "pub"
            | "tap"
            | "while"
            | "loop"
            | "break"
            | "continue"
            | "return"
            | "in"
            | "is"
            | "of"
            | "True"
            | "False"
            | "Int"
            | "Float"
            | "Rat"
            | "String"
            | "Bool"
            | "Char"
            | "Keyword"
            | "Bytes"
            | "Secret-Bytes"
            | "F64Array"
            | "Regex"
            | "Any"
            | "Never"
            | "List"
            | "Set"
            | "Map"
            | "Seq"
            | "Stream"
            | "Option"
            | "Result"
            | "Some"
            | "None"
            | "Ok"
            | "Err"
            | "Token-Tree"
            | "Condition"
            | "Warning"
            | "Io"
            | "Fs"
            | "Env"
            | "Net"
            | "Process"
            | "Clock"
            | "Random"
            | "Term"
            | "Async"
    )
}

/// Checks whether renaming `target_key` (`old_name`) to `new_name` in
/// `analysis` would duplicate a top-level declaration or cause variable
/// capture / shadowing with another live binding in an enclosing lexical scope.
fn check_rename_collisions(
    analysis: &DocumentAnalysis,
    target_key: &SymbolTargetKey,
    old_name: &str,
    new_name: &str,
) -> Result<(), String> {
    let top_decl_names: BTreeSet<&str> = analysis
        .symbols
        .iter()
        .map(|s| s.name.as_str())
        .collect();
    let top_item_idx = |pos: usize| -> Option<usize> {
        analysis
            .symbols
            .iter()
            .position(|s| s.range.start_byte <= pos && pos <= s.range.end_byte)
    };

    let mut target_min = usize::MAX;
    let mut target_max = 0usize;
    let mut target_decl_pos: Option<usize> = None;
    let mut target_is_top_decl = false;
    let mut target_has_unqualified_use = false;
    let mut target_occs: Vec<(usize, usize)> = Vec::new();

    for occ in &analysis.occurrences {
        if &occ.key != target_key {
            continue;
        }
        target_min = target_min.min(occ.range.start_byte);
        target_max = target_max.max(occ.range.end_byte);
        if matches!(
            occ.role,
            OccurrenceRole::Declaration
                | OccurrenceRole::UseImport
                | OccurrenceRole::UseImportAlias
                | OccurrenceRole::PunnedFieldPat
        ) {
            target_decl_pos = Some(
                target_decl_pos.map_or(occ.range.start_byte, |p| p.min(occ.range.start_byte)),
            );
            if occ.is_exported
                || analysis
                    .symbols
                    .iter()
                    .any(|s| s.selection_range == occ.range)
            {
                target_is_top_decl = true;
            }
            if occ.role != OccurrenceRole::ModuleMember {
                target_has_unqualified_use = true;
                target_occs.push((occ.range.start_byte, occ.range.end_byte));
            }
        } else if matches!(
            occ.role,
            OccurrenceRole::Reference | OccurrenceRole::PunnedFieldVal
        ) {
            target_has_unqualified_use = true;
            target_occs.push((occ.range.start_byte, occ.range.end_byte));
        }
    }
    if target_min >= target_max {
        return Ok(());
    }

    // 1. Top-level duplicate declaration check.
    if target_is_top_decl && top_decl_names.contains(new_name) {
        let is_same_symbol = analysis.occurrences.iter().any(|o| {
            &o.key == target_key
                && o.name == new_name
                && matches!(
                    o.role,
                    OccurrenceRole::Declaration | OccurrenceRole::PunnedFieldPat
                )
        });
        if !is_same_symbol {
            return Err(format!(
                "Cannot rename `{}` to `{}`: a top-level declaration `{}` already exists in this module",
                old_name, new_name, new_name
            ));
        }
    }

    // 2. Lexical scope containment / variable-capture check for unqualified bindings.
    if target_has_unqualified_use {
        struct OtherInfo {
            min_byte: usize,
            max_byte: usize,
            decl_pos: Option<usize>,
            is_top_decl: bool,
            occs: Vec<(usize, usize)>,
        }
        let mut others: HashMap<&SymbolTargetKey, OtherInfo> = HashMap::new();
        for occ in &analysis.occurrences {
            if &occ.key == target_key || occ.name != new_name {
                continue;
            }
            if occ.kind == SymbolKindTag::Field
                || occ.role == OccurrenceRole::ModuleMember
                || occ.role == OccurrenceRole::UseImportSource
            {
                continue;
            }
            let entry = others.entry(&occ.key).or_insert_with(|| OtherInfo {
                min_byte: occ.range.start_byte,
                max_byte: occ.range.end_byte,
                decl_pos: None,
                is_top_decl: false,
                occs: Vec::new(),
            });
            entry.min_byte = entry.min_byte.min(occ.range.start_byte);
            entry.max_byte = entry.max_byte.max(occ.range.end_byte);
            if matches!(
                occ.role,
                OccurrenceRole::Declaration
                    | OccurrenceRole::UseImport
                    | OccurrenceRole::UseImportAlias
                    | OccurrenceRole::PunnedFieldPat
            ) {
                entry.decl_pos = Some(
                    entry
                        .decl_pos
                        .map_or(occ.range.start_byte, |p| p.min(occ.range.start_byte)),
                );
                if occ.is_exported
                    || analysis
                        .symbols
                        .iter()
                        .any(|s| s.selection_range == occ.range)
                {
                    entry.is_top_decl = true;
                }
            }
            entry.occs.push((occ.range.start_byte, occ.range.end_byte));
        }

        let target_decl = target_decl_pos.unwrap_or(target_min);
        let target_item = top_item_idx(target_decl);

        for other in others.values() {
            let other_decl = other.decl_pos.unwrap_or(other.min_byte);
            let other_item = top_item_idx(other_decl);

            // (a) A reference/decl of `target` falls strictly inside local `other`'s live range.
            let target_inside_other = !other.is_top_decl
                && target_occs
                    .iter()
                    .any(|&(s, e)| s >= other.min_byte && e <= other.max_byte);

            // (b) A reference/decl of `other` falls inside local `target`'s live range.
            let other_inside_target = !target_is_top_decl
                && other
                    .occs
                    .iter()
                    .any(|&(s, e)| s >= target_min && e <= target_max);

            // (c) `target` is top-level and referenced inside the same top-level item
            //     after local `other`'s declaration (so `other` would capture `target`).
            let local_other_captures_top_target = target_is_top_decl
                && !other.is_top_decl
                && target_occs
                    .iter()
                    .any(|&(s, _)| top_item_idx(s) == other_item && other_decl <= s);

            // (d) `other` is top-level and referenced inside the same top-level item
            //     after local `target`'s declaration (so renamed `target` would capture `other`).
            let local_target_captures_top_other = !target_is_top_decl
                && other.is_top_decl
                && other
                    .occs
                    .iter()
                    .any(|&(s, _)| top_item_idx(s) == target_item && target_decl <= s);

            if target_inside_other
                || other_inside_target
                || local_other_captures_top_target
                || local_target_captures_top_other
            {
                return Err(format!(
                    "Cannot rename `{}` to `{}`: would shadow or capture existing binding `{}`",
                    old_name, new_name, new_name
                ));
            }
        }
    }

    Ok(())
}

fn collect_matching_rename_edits(
    analysis: &DocumentAnalysis,
    target_key: &SymbolTargetKey,
    new_name: &str,
) -> Vec<(TextRange, String)> {
    let mut raw: Vec<(TextRange, String)> = Vec::new();
    for occ in &analysis.occurrences {
        if &occ.key != target_key {
            continue;
        }
        if occ.range.start_byte >= occ.range.end_byte {
            continue;
        }
        let replacement = match occ.role {
            OccurrenceRole::PunnedFieldPat | OccurrenceRole::PunnedFieldVal => {
                format!("{} = {}", occ.name, new_name)
            }
            _ => new_name.to_string(),
        };
        raw.push((occ.range, replacement));
    }
    raw.sort_by_key(|(r, _)| (r.start_byte, r.end_byte));
    let mut out: Vec<(TextRange, String)> = Vec::with_capacity(raw.len());
    let mut last_end = 0usize;
    for (range, replacement) in raw {
        if let Some((prev_range, _)) = out.last() {
            if prev_range.start_byte == range.start_byte && prev_range.end_byte == range.end_byte {
                continue;
            }
            if range.start_byte < last_end {
                continue;
            }
        }
        last_end = range.end_byte;
        out.push((range, replacement));
    }
    out
}

fn path_has_parent_dir_component(path: &Path) -> bool {
    path.components().any(|c| matches!(c, Component::ParentDir))
}

/// Verifies that `path` has no symlink component anywhere at or below `root`
/// and resolves inside `root_canon`.
fn path_confined_without_symlinks(root: &Path, root_canon: &Path, path: &Path) -> bool {
    if path_has_parent_dir_component(path) {
        return false;
    }
    let Ok(rel) = path.strip_prefix(root) else {
        return false;
    };
    let mut cur = root.to_path_buf();
    for comp in rel.components() {
        cur.push(comp);
        let Ok(meta) = fs::symlink_metadata(&cur) else {
            return false;
        };
        if meta.file_type().is_symlink() {
            return false;
        }
    }
    fs::canonicalize(path)
        .map(|c| c.starts_with(root_canon))
        .unwrap_or(false)
}

/// Opens `path` without following leaf symlinks (`O_NOFOLLOW | O_NONBLOCK` on
/// Unix) and reads up to `MAX_WORKSPACE_RENAME_FILE_BYTES` bytes from regular
/// files only, preventing symlink TOCTOU, FIFO hangs, and size-growth races.
fn read_kk_file_nofollow_bounded(path: &Path) -> Option<String> {
    crate::manifest::read_regular_utf8_nofollow_bounded(
        path,
        MAX_WORKSPACE_RENAME_FILE_BYTES as usize,
    )
    .ok()
}

/// Discovers bounded, non-symlink `.kk` files strictly confined inside the
/// active package (when `Umibudo.toml` is found) or direct non-symlink siblings
/// in `active_path`'s directory (when no manifest exists, so opening
/// `/tmp/demo.kk` never recursively crawls `/tmp`).
fn collect_workspace_rename_files(active_path: &Path, anchor_path: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    if path_has_parent_dir_component(active_path) {
        return out;
    }
    let Some(parent_dir) = active_path.parent() else {
        return out;
    };
    if let Ok((_, pkg_root)) = Manifest::package(parent_dir) {
        let Ok(pkg_meta) = fs::symlink_metadata(pkg_root) else {
            return out;
        };
        if pkg_meta.file_type().is_symlink() || !pkg_meta.is_dir() {
            return out;
        }
        let Ok(pkg_canon) = fs::canonicalize(pkg_root) else {
            return out;
        };
        if !path_has_parent_dir_component(anchor_path)
            && anchor_path.extension().and_then(|e| e.to_str()) == Some("kk")
            && path_confined_without_symlinks(pkg_root, &pkg_canon, anchor_path)
        {
            out.push(anchor_path.to_path_buf());
        }
        for sub in [crate::SOURCE, "tests", "examples"] {
            let dir = pkg_root.join(sub);
            collect_rename_dir_bounded(pkg_root, &pkg_canon, &dir, 0, true, &mut out);
            if out.len() >= MAX_WORKSPACE_RENAME_FILES {
                break;
            }
        }
    } else {
        // Standalone file without a manifest: scan only direct `.kk` siblings
        // in `parent_dir` (non-recursive, no symlink escape).
        let Ok(dir_meta) = fs::symlink_metadata(parent_dir) else {
            return out;
        };
        if dir_meta.file_type().is_symlink() || !dir_meta.is_dir() {
            return out;
        }
        let Ok(dir_canon) = fs::canonicalize(parent_dir) else {
            return out;
        };
        if !path_has_parent_dir_component(anchor_path)
            && anchor_path.extension().and_then(|e| e.to_str()) == Some("kk")
            && path_confined_without_symlinks(parent_dir, &dir_canon, anchor_path)
        {
            out.push(anchor_path.to_path_buf());
        }
        collect_rename_dir_bounded(parent_dir, &dir_canon, parent_dir, 0, false, &mut out);
    }
    out
}

fn collect_rename_dir_bounded(
    root: &Path,
    root_canon: &Path,
    dir: &Path,
    depth: usize,
    recursive: bool,
    out: &mut Vec<PathBuf>,
) {
    if depth > MAX_WORKSPACE_RENAME_DIR_DEPTH || out.len() >= MAX_WORKSPACE_RENAME_FILES {
        return;
    }
    let Ok(dir_meta) = fs::symlink_metadata(dir) else {
        return;
    };
    if dir_meta.file_type().is_symlink() || !dir_meta.is_dir() {
        return;
    }
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    // Cap total inspected entries per directory so huge non-`.kk` directories
    // cannot trigger unbounded allocation or CPU work.
    let mut paths: Vec<PathBuf> = entries
        .take(MAX_WORKSPACE_RENAME_DIR_ENTRIES)
        .flatten()
        .map(|e| e.path())
        .collect();
    paths.sort();
    for p in paths {
        if out.len() >= MAX_WORKSPACE_RENAME_FILES {
            break;
        }
        let Ok(meta) = fs::symlink_metadata(&p) else {
            continue;
        };
        if meta.file_type().is_symlink() {
            continue;
        }
        if meta.is_dir() {
            if !recursive {
                continue;
            }
            if let Some(name) = p.file_name().and_then(|n| n.to_str()) {
                if name.starts_with('.') || matches!(name, "target" | "result") {
                    continue;
                }
            }
            collect_rename_dir_bounded(root, root_canon, &p, depth + 1, true, out);
        } else if meta.is_file()
            && p.extension().and_then(|e| e.to_str()) == Some("kk")
            && path_confined_without_symlinks(root, root_canon, &p)
        {
            out.push(p);
        }
    }
}

fn extract_range(params: Option<&Json>) -> Option<TextRange> {
    let range = params?.get("range")?;
    let start = range.get("start")?;
    let end = range.get("end")?;
    Some(TextRange {
        start_line: start.get("line")?.as_usize()?,
        start_col: start.get("character")?.as_usize()?,
        end_line: end.get("line")?.as_usize()?,
        end_col: end.get("character")?.as_usize()?,
        start_byte: 0,
        end_byte: 0,
    })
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

const MAX_LSP_HEADER_LINE_BYTES: usize = 8 * 1024;
const MAX_LSP_HEADERS: usize = 64;

fn read_lsp_header_line<R: BufRead>(reader: &mut R) -> Result<Option<String>, String> {
    let mut line = String::new();
    let n = reader
        .take((MAX_LSP_HEADER_LINE_BYTES + 1) as u64)
        .read_line(&mut line)
        .map_err(|e| format!("Failed reading LSP header: {}", e))?;
    if n == 0 {
        return Ok(None);
    }
    if line.len() > MAX_LSP_HEADER_LINE_BYTES
        || (!line.ends_with('\n') && line.len() == MAX_LSP_HEADER_LINE_BYTES)
    {
        return Err(format!(
            "LSP header line exceeds {} byte limit",
            MAX_LSP_HEADER_LINE_BYTES
        ));
    }
    Ok(Some(line))
}

fn read_lsp_message<R: BufRead>(reader: &mut R) -> Result<Option<Json>, String> {
    let mut content_length: Option<usize> = None;
    let mut header_count = 0usize;
    loop {
        let Some(line) = read_lsp_header_line(reader)? else {
            if header_count == 0 {
                return Ok(None);
            }
            return Err("Unexpected EOF while reading LSP headers".to_string());
        };
        let trimmed = line.trim_end_matches(&['\r', '\n'][..]);
        if trimmed.is_empty() {
            break;
        }
        header_count += 1;
        if header_count > MAX_LSP_HEADERS {
            return Err(format!(
                "LSP header count exceeds {} header limit",
                MAX_LSP_HEADERS
            ));
        }
        if let Some((k, v)) = trimmed.split_once(':') {
            if k.trim().eq_ignore_ascii_case("Content-Length") {
                if content_length.is_some() {
                    return Err("Duplicate Content-Length header in LSP message".to_string());
                }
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
    // Cap initial preallocation so a truncated frame claiming a huge
    // `Content-Length` cannot trigger multi-MiB allocation amplification.
    let mut buf = Vec::with_capacity(len.min(64 * 1024));
    reader
        .take(len as u64)
        .read_to_end(&mut buf)
        .map_err(|e| format!("Failed reading LSP message body: {}", e))?;
    if buf.len() != len {
        return Err(format!(
            "Failed reading LSP message body: expected {} bytes, got {}",
            len,
            buf.len()
        ));
    }
    let body = String::from_utf8(buf).map_err(|_| "Invalid UTF-8 in LSP message".to_string())?;
    let val = parse_json(&body)?;
    Ok(Some(val))
}

/// Decodes all framed JSON-RPC messages from a raw LSP byte stream.
pub(crate) fn read_all_lsp_messages(raw: &[u8]) -> Result<Vec<Json>, String> {
    let mut cursor = io::Cursor::new(raw);
    let mut out = Vec::new();
    while let Some(msg) = read_lsp_message(&mut cursor)? {
        out.push(msg);
    }
    Ok(out)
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

fn json_obj(entries: Vec<(&str, Json)>) -> Json {
    let mut map = BTreeMap::new();
    for (k, v) in entries {
        map.insert(k.to_string(), v);
    }
    Json::Object(map)
}

fn parse_json(input: &str) -> Result<Json, String> {
    kikkoscript::json::parse(input).map_err(|e| e.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    use kikkoscript::analyze_document;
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
            "trait Show[a] = do show :: a -> String end\n",                 // line 1
            ";;; Validated TCP port.\n",                                    // line 2
            "type Port = Int where n -> n >= 1 and n <= 65535\n",           // line 3
            "impl Show for Port do\n",                                      // line 4
            "    show = p -> to-string p\n",                                // line 5
            "end\n",                                                        // line 6
            "net = module do\n",                                               // line 7
            "    @pub { make }\n",                                          // line 8
            "    ;;; Builds a port.\n",                                     // line 9
            "    make :: (Int -> Port can Condition) = n -> n\n",           // line 10
            "end\n",                                                        // line 11
            "use net.{ make }\n",                                           // line 12
            "pair-add = (a, b) -> a + b\n",                                 // line 13
            "p1 = net.make 8080\n",                                         // line 14
            "p2 = make 443\n",                                              // line 15
            "mut counter = 0\n",                                            // line 16
            "counter := counter + 1\n",                                     // line 17
            "record Db = { host :: String, port :: Int }\n",                // line 18
            "Db { host, .. } as whole = Db { host = 'db', port = 5432 }\n", // line 19
            "seen = whole.host\n",                                          // line 20
            "total = reduce (acc x -> acc + x) 0 [1, 2, 3]\n",              // line 21
            "sum2 = pair-add (10, 20)\n",                                   // line 22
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
        // id 2: definition on `make` in `p1 = net.make 8080` (line 14, col 11) -> line 10
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":2,"method":"textDocument/definition","params":{"textDocument":{"uri":"file:///ergo.kk"},"position":{"line":14,"character":11}}}"#,
        ));
        // id 3: definition on `make` in `p2 = make 443` (line 15, col 7) -> line 10 (via `use`)
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":3,"method":"textDocument/definition","params":{"textDocument":{"uri":"file:///ergo.kk"},"position":{"line":15,"character":7}}}"#,
        ));
        // id 4: definition on `Show` in `impl Show for Port` (line 4, col 6) -> line 1
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":4,"method":"textDocument/definition","params":{"textDocument":{"uri":"file:///ergo.kk"},"position":{"line":4,"character":6}}}"#,
        ));
        // id 5: definition on `Port` in `impl Show for Port` (line 4, col 15) -> line 3
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":5,"method":"textDocument/definition","params":{"textDocument":{"uri":"file:///ergo.kk"},"position":{"line":4,"character":15}}}"#,
        ));
        // id 6: definition on LHS `counter` in `counter := counter + 1` (line 17, col 2) -> line 16
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":6,"method":"textDocument/definition","params":{"textDocument":{"uri":"file:///ergo.kk"},"position":{"line":17,"character":2}}}"#,
        ));
        // id 7: definition on `whole` in `seen = whole.host` (line 20, col 9) -> line 19
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":7,"method":"textDocument/definition","params":{"textDocument":{"uri":"file:///ergo.kk"},"position":{"line":20,"character":9}}}"#,
        ));
        // id 8: hover on `make` in `p1 = net.make 8080` (line 14, col 11) -> includes `;;` doc
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":8,"method":"textDocument/hover","params":{"textDocument":{"uri":"file:///ergo.kk"},"position":{"line":14,"character":11}}}"#,
        ));
        // id 9: signatureHelp on `total = reduce (acc x -> acc + x) 0 [1, 2, 3]` at `0` (line 21, col 35) -> activeParameter 1
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":9,"method":"textDocument/signatureHelp","params":{"textDocument":{"uri":"file:///ergo.kk"},"position":{"line":21,"character":35}}}"#,
        ));
        // id 10: signatureHelp on `p1 = net.make 8080` at `8080` (line 14, col 16) -> net.make + doc
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":10,"method":"textDocument/signatureHelp","params":{"textDocument":{"uri":"file:///ergo.kk"},"position":{"line":14,"character":16}}}"#,
        ));
        // id 11: signatureHelp on `sum2 = pair-add (10, 20)` at `20` (line 22, col 22) -> tuple activeParameter 1
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":11,"method":"textDocument/signatureHelp","params":{"textDocument":{"uri":"file:///ergo.kk"},"position":{"line":22,"character":22}}}"#,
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
        assert_eq!(def_line(&msgs[2]), 10, "net.make should jump to line 10");
        assert_eq!(def_line(&msgs[3]), 10, "imported `make` should jump to line 10");
        assert_eq!(def_line(&msgs[4]), 1, "impl trait `Show` should jump to line 1");
        assert_eq!(def_line(&msgs[5]), 3, "impl target `Port` should jump to line 3");
        assert_eq!(def_line(&msgs[6]), 16, "`:=` LHS `counter` should jump to line 16");
        assert_eq!(def_line(&msgs[7]), 19, "`@` alias `whole` should jump to line 19");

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

    #[test]
    fn lsp_framing_rejects_oversized_headers_excess_header_count_and_duplicate_content_length() {
        // 1. Oversized single header line (no newline within MAX_LSP_HEADER_LINE_BYTES).
        let huge_line = "X-Pad: ".to_string() + &"a".repeat(MAX_LSP_HEADER_LINE_BYTES + 64) + "\r\n\r\n";
        let mut r1 = Cursor::new(huge_line.into_bytes());
        let err1 = read_lsp_message(&mut r1).expect_err("oversized header line must fail");
        assert!(err1.contains("header line exceeds"), "unexpected err: {}", err1);

        // 2. Excess header count.
        let mut many = String::new();
        for i in 0..(MAX_LSP_HEADERS + 2) {
            many.push_str(&format!("X-H-{}: v\r\n", i));
        }
        many.push_str("Content-Length: 2\r\n\r\n{}");
        let mut r2 = Cursor::new(many.into_bytes());
        let err2 = read_lsp_message(&mut r2).expect_err("excess header count must fail");
        assert!(err2.contains("header count exceeds"), "unexpected err: {}", err2);

        // 3. Duplicate Content-Length header.
        let dup = "Content-Length: 2\r\nContent-Length: 2\r\n\r\n{}";
        let mut r3 = Cursor::new(dup.as_bytes());
        let err3 = read_lsp_message(&mut r3).expect_err("duplicate Content-Length must fail");
        assert!(
            err3.contains("Duplicate Content-Length"),
            "unexpected err: {}",
            err3
        );
    }

    /// Applies an array of LSP `TextEdit` JSON objects to `src` and returns
    /// the resulting string, verifying non-overlapping ranges.
    fn apply_lsp_edits(src: &str, edits: &[Json]) -> String {
        fn line_col_to_byte(text: &str, target_line: usize, target_col_utf16: usize) -> usize {
            let mut line = 0usize;
            let mut col = 0usize;
            for (idx, ch) in text.char_indices() {
                if line == target_line && col == target_col_utf16 {
                    return idx;
                }
                if ch == '\n' {
                    if line == target_line {
                        return idx;
                    }
                    line += 1;
                    col = 0;
                } else {
                    col += ch.len_utf16();
                }
            }
            text.len()
        }

        let mut resolved: Vec<(usize, usize, String)> = edits
            .iter()
            .map(|e| {
                let r = e.get("range").expect("edit range");
                let s = r.get("start").expect("range start");
                let en = r.get("end").expect("range end");
                let sb = line_col_to_byte(
                    src,
                    s.get("line").and_then(Json::as_usize).unwrap(),
                    s.get("character").and_then(Json::as_usize).unwrap(),
                );
                let eb = line_col_to_byte(
                    src,
                    en.get("line").and_then(Json::as_usize).unwrap(),
                    en.get("character").and_then(Json::as_usize).unwrap(),
                );
                let nt = e.get("newText").and_then(Json::as_str).unwrap().to_string();
                (sb, eb, nt)
            })
            .collect();
        resolved.sort_by_key(|(s, e, _)| (*s, *e));
        for pair in resolved.windows(2) {
            assert!(
                pair[0].1 <= pair[1].0,
                "overlapping LSP edits: {:?} vs {:?}",
                pair[0],
                pair[1]
            );
        }
        let mut out = String::with_capacity(src.len());
        let mut cursor = 0usize;
        for (s, e, nt) in resolved {
            out.push_str(&src[cursor..s]);
            out.push_str(&nt);
            cursor = e;
        }
        out.push_str(&src[cursor..]);
        out
    }

    #[test]
    fn lsp_semantic_tokens_full_advertises_legend_and_classifies_constructs() {
        let uri = "file:///workspace/tokens.kk";
        let doc_text = concat!(
            ";;; Sample doc comment\n",
            "effect Audit\n",
            "trait Show[a] = do\n",
            "    show :: a -> String\n",
            "end\n",
            "record User = { age :: Int }\n",
            "mut count = 0\n",
            "greet = u -> \"hi \" ~ to-string u.age\n",
        );

        let mut input = String::new();
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#,
        ));
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
            uri,
            Json::Str(doc_text.to_string()).to_string_compact()
        )));
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/semanticTokens/full","params":{{"textDocument":{{"uri":"{}"}}}}}}"#,
            uri
        )));
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":3,"method":"shutdown","params":null}"#,
        ));
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
        ));

        let mut reader = Cursor::new(input.into_bytes());
        let mut output = Vec::new();
        let mut server = LspServer::new();
        assert!(server.run(&mut reader, &mut output).unwrap());

        let msgs = decode_all_messages(&output);
        let legend = msgs[0]
            .get("result")
            .and_then(|r| r.get("capabilities"))
            .and_then(|c| c.get("semanticTokensProvider"))
            .and_then(|s| s.get("legend"))
            .expect("semanticTokensProvider.legend");
        let types: Vec<&str> = legend
            .get("tokenTypes")
            .and_then(Json::as_array)
            .unwrap()
            .iter()
            .filter_map(Json::as_str)
            .collect();
        assert!(types.contains(&"keyword") && types.contains(&"type") && types.contains(&"comment"));

        let data: Vec<usize> = msgs[2]
            .get("result")
            .and_then(|r| r.get("data"))
            .and_then(Json::as_array)
            .expect("semantic token data")
            .iter()
            .map(|v| v.as_usize().unwrap())
            .collect();
        assert_eq!(data.len() % 5, 0, "LSP semantic token array must be groups of 5");
        assert!(data.len() >= 50, "expected rich semantic tokens, got {} ints", data.len());

        // Decode relative tokens to absolute (line, col, len, type_name, mods).
        let mut decoded = Vec::new();
        let mut line = 0usize;
        let mut col = 0usize;
        for chunk in data.chunks_exact(5) {
            if chunk[0] > 0 {
                line += chunk[0];
                col = chunk[1];
            } else {
                col += chunk[1];
            }
            decoded.push((line, col, chunk[2], types[chunk[3]], chunk[4]));
        }
        // Line 0: doc comment classified as `comment`.
        assert!(
            decoded.iter().any(|&(l, c, _, ty, _)| l == 0 && c == 0 && ty == "comment"),
            "expected comment token on line 0: {:?}",
            decoded
        );
        // Line 1: `effect` keyword and `Audit` effect/type token.
        assert!(
            decoded.iter().any(|&(l, c, _, ty, _)| l == 1 && c == 0 && ty == "keyword"),
            "expected `effect` keyword on line 1: {:?}",
            decoded
        );
        // Line 6: `count` mutable variable carries the `modification` modifier bit.
        let mod_idx = SEMANTIC_TOKEN_MODIFIERS
            .iter()
            .position(|m| *m == "modification")
            .unwrap();
        assert!(
            decoded
                .iter()
                .any(|&(l, _, len, _, mods)| l == 6 && len == 5 && (mods & (1 << mod_idx)) != 0),
            "expected `count` on line 6 with modification bit: {:?}",
            decoded
        );
    }

    #[test]
    fn lsp_code_action_quickfixes_apply_cleanly_across_diagnostic_categories() {
        let cases: &[(&str, &str, &str, &str)] = &[
            (
                "file:///qf/unused.kk",
                "@pub { ok }\nunused-val = 1\nok = 2\n",
                "Prefix unused binding",
                "_unused-val = 1",
            ),
            (
                "file:///qf/strcat.kk",
                "s = \"a\" + \"b\"\n",
                "Replace `+` with `~`",
                "s = \"a\" ~ \"b\"",
            ),
            (
                "file:///qf/typo.kk",
                "xs = fliter (n -> n > 0) [1, -2]\n",
                "Replace `fliter` with `filter`",
                "xs = filter (n -> n > 0) [1, -2]",
            ),
            (
                "file:///qf/mut.kk",
                "x = 1\nx := 2\n",
                "Declare `x` as `mut`",
                "mut x = 1\nx := 2",
            ),
            (
                "file:///qf/can.kk",
                "type Port = Int where n -> n > 0\nmk :: Int -> Port can ()\nmk = n -> n\n",
                "Replace `can ()` with `can Condition`",
                "mk :: Int -> Port can Condition",
            ),
        ];

        for &(uri, src, expected_title_substr, expected_after) in cases {
            let mut input = String::new();
            input.push_str(&frame(
                r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#,
            ));
            input.push_str(&frame(&format!(
                r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
                uri,
                Json::Str(src.to_string()).to_string_compact()
            )));
            input.push_str(&frame(&format!(
                r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/codeAction","params":{{"textDocument":{{"uri":"{}"}},"range":{{"start":{{"line":0,"character":0}},"end":{{"line":10,"character":0}}}},"context":{{"diagnostics":[],"only":["quickfix"]}}}}}}"#,
                uri
            )));
            input.push_str(&frame(
                r#"{"jsonrpc":"2.0","id":3,"method":"shutdown","params":null}"#,
            ));
            input.push_str(&frame(
                r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
            ));

            let mut reader = Cursor::new(input.into_bytes());
            let mut output = Vec::new();
            let mut server = LspServer::new();
            assert!(server.run(&mut reader, &mut output).unwrap());

            let msgs = decode_all_messages(&output);
            let actions = msgs[2]
                .get("result")
                .and_then(Json::as_array)
                .expect("codeAction array");
            let action = actions
                .iter()
                .find(|a| {
                    a.get("title")
                        .and_then(Json::as_str)
                        .is_some_and(|t| t.contains(expected_title_substr))
                })
                .unwrap_or_else(|| {
                    panic!(
                        "expected quickfix containing `{}` for `{}`, got {:?}",
                        expected_title_substr, uri, actions
                    )
                });
            let edits = action
                .get("edit")
                .and_then(|e| e.get("changes"))
                .and_then(|c| c.get(uri))
                .and_then(Json::as_array)
                .expect("quickfix edits");
            let patched = apply_lsp_edits(src, edits);
            assert!(
                patched.contains(expected_after),
                "quickfix for `{}` produced:\n{}\nexpected substring:\n{}",
                uri,
                patched,
                expected_after
            );
        }
    }

    #[test]
    fn lsp_prepare_rename_and_local_rename_respects_shadowing_punning_and_validation() {
        let uri = "file:///workspace/rename_local.kk";
        let src = concat!(
            "record User = { age :: Int }\n",        // line 0
            "f = u -> match u do\n",                 // line 1
            "    | User { age } -> do\n",            // line 2: `age` punned pattern
            "        other = age -> age + 1\n",      // line 3: inner shadowed `age`
            "        (age, other 1, User { age })\n",// line 4: outer `age` + punned value
            "    end\n",                             // line 5
            "end\n",                                 // line 6
        );

        let mut input = String::new();
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#,
        ));
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
            uri,
            Json::Str(src.to_string()).to_string_compact()
        )));
        // id 2: prepareRename on outer `age` at line 4, col 10 -> ok
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/prepareRename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":4,"character":10}}}}}}"#,
            uri
        )));
        // id 3: rename outer `age` -> `years` (must expand BOTH punning sites and NOT touch shadowed `other = age -> age + 1`)
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":4,"character":10}},"newName":"years"}}}}"#,
            uri
        )));
        // id 4: invalid identifier (`match` keyword) must return JSON-RPC -32602 error
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":4,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":4,"character":10}},"newName":"match"}}}}"#,
            uri
        )));
        // id 5: invalid lowercase name for capitalized record `User` (line 0, col 8) -> -32602 error
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":5,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":0,"character":8}},"newName":"user"}}}}"#,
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
        assert!(server.run(&mut reader, &mut output).unwrap());

        let msgs = decode_all_messages(&output);
        assert_eq!(
            msgs[2]
                .get("result")
                .and_then(|r| r.get("placeholder"))
                .and_then(Json::as_str),
            Some("age")
        );

        let edits = msgs[3]
            .get("result")
            .and_then(|r| r.get("changes"))
            .and_then(|c| c.get(uri))
            .and_then(Json::as_array)
            .expect("rename edits");
        let renamed = apply_lsp_edits(src, edits);
        assert!(
            renamed.contains("| User { age = years } -> do"),
            "expected punned pattern expansion:\n{}",
            renamed
        );
        assert!(
            renamed.contains("other = age -> age + 1"),
            "inner shadowed `age` must remain untouched:\n{}",
            renamed
        );
        assert!(
            renamed.contains("(years, other 1, User { age = years })"),
            "expected outer ref + punned record literal expansion:\n{}",
            renamed
        );
        // Verify the renamed code still typechecks cleanly.
        kikkoscript::typecheck_with_prelude(Source::source(&renamed))
            .unwrap_or_else(|e| panic!("renamed code must typecheck:\n{}\nerr: {}", renamed, e));

        assert_eq!(
            msgs[4].get("error").and_then(|e| e.get("code")),
            Some(&Json::Int(-32602))
        );
        assert_eq!(
            msgs[5].get("error").and_then(|e| e.get("code")),
            Some(&Json::Int(-32602))
        );
    }

    #[test]
    fn lsp_workspace_rename_updates_open_and_disk_files_pub_sigs_aliases_and_skips_symlinks() {
        let base = std::env::temp_dir().join(format!("kk_lsp_ws_rename_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let src_dir = base.join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            base.join("Umibudo.toml"),
            "[package]\nname = \"ws-ren\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        )
        .unwrap();

        let math_path = src_dir.join("math.kk");
        let math_src = concat!(
            "@pub { double }\n",
            "double :: Int -> Int\n",
            "double = x -> x * 2\n",
        );
        fs::write(&math_path, math_src).unwrap();

        let main_path = src_dir.join("main.kk");
        let main_src = "use math.{ double }\nans = double 21\n";
        fs::write(&main_path, main_src).unwrap();

        // Unopened on-disk sibling using aliased import (`use math.{ double as dbl }`).
        let alias_path = src_dir.join("aliased.kk");
        let alias_src = "use math\nuse math.{ double as dbl }\nres = dbl 10 + math.double 5\n";
        fs::write(&alias_path, alias_src).unwrap();

        // Symlinked outside file must never be touched by workspace rename.
        let outside_path = base.join("outside.kk");
        fs::write(&outside_path, "use math.{ double }\nx = double 1\n").unwrap();
        #[cfg(unix)]
        {
            let _ = std::os::unix::fs::symlink(&outside_path, src_dir.join("linked.kk"));
        }

        let math_uri = path_to_file_uri(&math_path.display().to_string());
        let main_uri = path_to_file_uri(&main_path.display().to_string());
        let alias_uri = path_to_file_uri(&alias_path.display().to_string());
        let linked_uri = path_to_file_uri(&src_dir.join("linked.kk").display().to_string());

        let mut input = String::new();
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#,
        ));
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
            math_uri,
            Json::Str(math_src.to_string()).to_string_compact()
        )));
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
            main_uri,
            Json::Str(main_src.to_string()).to_string_compact()
        )));
        // Trigger rename on `double` in `main.kk` line 1, col 8 -> `twice`.
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":1,"character":8}},"newName":"twice"}}}}"#,
            main_uri
        )));
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":3,"method":"shutdown","params":null}"#,
        ));
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
        ));

        let mut reader = Cursor::new(input.into_bytes());
        let mut output = Vec::new();
        let mut server = LspServer::new();
        assert!(server.run(&mut reader, &mut output).unwrap());

        let msgs = decode_all_messages(&output);
        let rename_msg = msgs
            .iter()
            .find(|m| m.get("id") == Some(&Json::Int(2)))
            .expect("rename response");
        let changes = rename_msg
            .get("result")
            .and_then(|r| r.get("changes"))
            .expect("workspace edit changes");

        // 1. `math.kk` updates `@pub`, standalone signature, and definition.
        let math_edits = changes
            .get(&math_uri)
            .and_then(Json::as_array)
            .expect("math.kk edits");
        let math_after = apply_lsp_edits(math_src, math_edits);
        assert_eq!(
            math_after,
            "@pub { twice }\ntwice :: Int -> Int\ntwice = x -> x * 2\n"
        );

        // 2. `main.kk` updates unaliased `use` and call site.
        let main_edits = changes
            .get(&main_uri)
            .and_then(Json::as_array)
            .expect("main.kk edits");
        let main_after = apply_lsp_edits(main_src, main_edits);
        assert_eq!(main_after, "use math.{ twice }\nans = twice 21\n");

        // 3. Unopened on-disk `aliased.kk` updates source export name and `math.double` while keeping local alias `dbl` intact.
        let alias_edits = changes
            .get(&alias_uri)
            .and_then(Json::as_array)
            .unwrap_or_else(|| {
                panic!(
                    "expected aliased.kk edits for `{}`, got changes: {:?}",
                    alias_uri, changes
                )
            });
        let alias_after = apply_lsp_edits(alias_src, alias_edits);
        assert_eq!(
            alias_after,
            "use math\nuse math.{ twice as dbl }\nres = dbl 10 + math.twice 5\n"
        );

        // 4. Symlinked file must not appear in workspace edits.
        assert!(
            changes.get(&linked_uri).is_none(),
            "symlinked file must be skipped by workspace rename"
        );

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn lsp_cross_module_goto_definition_covers_types_traits_impl_opaque_macros_and_live_refresh() {
        let uri_lib = "file:///vpkg2/src/domain.kk";
        let lib_src = concat!(
            "@pub { Port, Show, render, Box-Item, sub, make-port, wrap-inc }\n",                 // line 0
            "opaque record Port = { value :: Int } where p -> p.value >= 1 and p.value <= 65535\n", // line 1
            "trait Show[a] = do\n",                                                              // line 2
            "    render :: a -> String\n",                                                       // line 3
            "end\n",                                                                             // line 4
            "record Box-Item = { val :: Int }\n",                                                // line 5
            "make-port :: Int -> Port can Condition\n",                                          // line 6
            "make-port = n -> Port { value = n }\n",                                             // line 7
            "sub = module do\n",                                                 // line 8
            "    @pub { deep }\n",                                               // line 9
            "    deep = module do\n",                                            // line 10
            "        @pub { ping }\n",                                           // line 11
            "        ping = -> 42\n",                                            // line 12
            "    end\n",                                                         // line 13
            "end\n",                                                             // line 14
            "macro wrap-inc = [x] -> Form [Lit 1, Op \"+\", x]\n",               // line 15
        );
        let uri_app = "file:///vpkg2/src/app.kk";
        let app_src = concat!(
            "use domain\n",                                                       // line 0
            "use domain.{ Port, Show, render, Box-Item, make-port, wrap-inc }\n", // line 1
            "impl Show for Box-Item do\n",                                        // line 2
            "    render = b -> to-string b.val\n",                                // line 3
            "end\n",                                                              // line 4
            "p :: Port = make-port 8080\n",                                       // line 5
            "item = Box-Item { val = domain.sub.deep.ping () }\n",                // line 6
            "inc = wrap-inc 41\n",                                                // line 7
            "(p, render item, inc)\n",                                            // line 8
        );

        let mut input = String::new();
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#,
        ));
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
            uri_lib,
            Json::Str(lib_src.to_string()).to_string_compact()
        )));
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
            uri_app,
            Json::Str(app_src.to_string()).to_string_compact()
        )));
        // id 2: opaque type `Port` at line 5, col 6 -> domain.kk line 1
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/definition","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":5,"character":6}}}}}}"#,
            uri_app
        )));
        // id 3: trait `Show` in `impl Show for Box-Item` at line 2, col 6 -> domain.kk line 2
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/definition","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":2,"character":6}}}}}}"#,
            uri_app
        )));
        // id 4: impl method `render` at line 3, col 5 -> domain.kk line 3
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":4,"method":"textDocument/definition","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":3,"character":5}}}}}}"#,
            uri_app
        )));
        // id 5: multi-hop `domain.sub.deep.ping` at line 6, col 42 -> domain.kk line 10
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":5,"method":"textDocument/definition","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":6,"character":42}}}}}}"#,
            uri_app
        )));
        // id 6: cross-module macro `wrap-inc` at line 7, col 8 -> domain.kk line 13
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":6,"method":"textDocument/definition","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":7,"character":8}}}}}}"#,
            uri_app
        )));
        // Live sibling refresh: remove `make-port` from `@pub` in `domain.kk` -> `app.kk` gets re-published diagnostic.
        let broken_lib = lib_src.replace("make-port, ", "");
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didChange","params":{{"textDocument":{{"uri":"{}","version":2}},"contentChanges":[{{"text":{}}}]}}}}"#,
            uri_lib,
            Json::Str(broken_lib).to_string_compact()
        )));
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":7,"method":"shutdown","params":null}"#,
        ));
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
        ));

        let mut reader = Cursor::new(input.into_bytes());
        let mut output = Vec::new();
        let mut server = LspServer::new();
        assert!(server.run(&mut reader, &mut output).unwrap());

        let msgs = decode_all_messages(&output);
        for m in &msgs {
            if m.get("method").and_then(Json::as_str) == Some("textDocument/publishDiagnostics")
                && m.get("params").and_then(|p| p.get("uri")).and_then(Json::as_str) == Some(uri_app)
            {
                let ds = m.get("params").and_then(|p| p.get("diagnostics")).and_then(Json::as_array).unwrap();
                assert!(ds.is_empty(), "expected zero initial diagnostics on app.kk, got {:?}", ds);
                break;
            }
        }
        let check_def = |req_id: i64, expected_line: usize, label: &str| {
            let msg = msgs
                .iter()
                .find(|m| m.get("id") == Some(&Json::Int(req_id)))
                .unwrap_or_else(|| panic!("missing response for {}", label));
            let res = msg.get("result").expect("definition result");
            assert_eq!(
                res.get("uri").and_then(Json::as_str),
                Some(uri_lib),
                "{}: expected uri {}, got {:?}",
                label,
                uri_lib,
                res
            );
            assert_eq!(
                res.get("range")
                    .and_then(|r| r.get("start"))
                    .and_then(|s| s.get("line"))
                    .and_then(Json::as_usize),
                Some(expected_line),
                "{}: expected line {}, got {:?}",
                label,
                expected_line,
                res
            );
        };
        check_def(2, 1, "opaque type Port");
        check_def(3, 2, "trait Show");
        check_def(4, 3, "impl method render");
        check_def(5, 12, "multi-hop domain.sub.deep.ping");
        check_def(6, 15, "cross-module macro wrap-inc");

        // Verify live sibling diagnostic refresh fired for `app.kk` after `domain.kk` changed.
        let app_publishes: Vec<&Json> = msgs
            .iter()
            .filter(|m| {
                m.get("method").and_then(Json::as_str) == Some("textDocument/publishDiagnostics")
                    && m.get("params")
                        .and_then(|p| p.get("uri"))
                        .and_then(Json::as_str)
                        == Some(uri_app)
            })
            .collect();
        assert!(
            app_publishes.len() >= 2,
            "expected live sibling diagnostic refresh for app.kk, got {} publishes",
            app_publishes.len()
        );
        let last_diags = app_publishes
            .last()
            .unwrap()
            .get("params")
            .and_then(|p| p.get("diagnostics"))
            .and_then(Json::as_array)
            .unwrap();
        assert!(
            !last_diags.is_empty(),
            "expected error diagnostic on app.kk after removing make-port from @pub"
        );
    }

    #[test]
    fn lsp_wave8_audit_r1_regressions_mut_pub_alias_handle_punning_collisions_quickfixes_and_symlinks() {
        // 1. H4 (`:=` mutable target) + M1 (`handle ... with e do`) + M2 (`{ age = age }`) + L1/L3.
        let uri_local = "file:///audit/local.kk";
        let src_local = concat!(
            "effect Ping\n",                             // line 0
            "record User = { age :: Int }\n",            // line 1
            "mut count = 0\n",                           // line 2
            "count := count + 1\n",                      // line 3
            "bump = User { age = age } -> age + count\n",// line 4: non-punned `{ age = age }`
            "ran = handle (Ping ()) with e do\n",        // line 5: capture binder `e` (substring of `handle`)
            "    | Ping _ -> e.resume 1\n",              // line 6
            "end\n",                                     // line 7
            "outer-y = 10\n",                            // line 8
            "adder = x -> x + outer-y\n",                // line 9: renaming `x` -> `outer-y` must fail collision check
            "(bump (User { age = 1 }), ran, adder 2)\n", // line 10
        );

        let mut input = String::new();
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#,
        ));
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
            uri_local,
            Json::Str(src_local.to_string()).to_string_compact()
        )));
        // id 2: rename `count` (line 3, col 1 -> `:=` LHS) to `total`
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":3,"character":1}},"newName":"total"}}}}"#,
            uri_local
        )));
        // id 3: rename non-punned `age` (line 4, col 22) to `years`
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":4,"character":22}},"newName":"years"}}}}"#,
            uri_local
        )));
        // id 4: rename handle capture `e` (line 6, col 17) to `cap`
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":4,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":6,"character":17}},"newName":"cap"}}}}"#,
            uri_local
        )));
        // id 5: L3 collision check — renaming `x` (line 9, col 9) -> `outer-y` must error
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":5,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":9,"character":9}},"newName":"outer-y"}}}}"#,
            uri_local
        )));
        // id 6: L1 reserved keyword `warn` must be rejected
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":6,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":9,"character":9}},"newName":"warn"}}}}"#,
            uri_local
        )));
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":7,"method":"shutdown","params":null}"#,
        ));
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
        ));

        let mut reader = Cursor::new(input.into_bytes());
        let mut output = Vec::new();
        let mut server = LspServer::new();
        assert!(server.run(&mut reader, &mut output).unwrap());
        let msgs = decode_all_messages(&output);

        let get_edits = |req_id: i64| -> Vec<Json> {
            msgs.iter()
                .find(|m| m.get("id") == Some(&Json::Int(req_id)))
                .unwrap()
                .get("result")
                .and_then(|r| r.get("changes"))
                .and_then(|c| c.get(uri_local))
                .and_then(Json::as_array)
                .map(|s| s.to_vec())
                .unwrap_or_else(|| panic!("expected edits for req {}", req_id))
        };

        // H4: `:=` LHS renamed and result still typechecks.
        let after_mut = apply_lsp_edits(src_local, &get_edits(2));
        assert!(
            after_mut.contains("mut total = 0\ntotal := total + 1\n")
                && after_mut.contains("age + total"),
            "H4 mutable rename failed:\n{}",
            after_mut
        );
        kikkoscript::typecheck_with_prelude(Source::source(&after_mut))
            .expect("H4 renamed source must typecheck");

        // M2: non-punned `{ age = age }` -> `{ age = years }` (NOT `{ age = age = years }`).
        let after_nonpun = apply_lsp_edits(src_local, &get_edits(3));
        assert!(
            after_nonpun.contains("bump = User { age = years } -> years + count"),
            "M2 non-punned rename failed:\n{}",
            after_nonpun
        );
        kikkoscript::typecheck_with_prelude(Source::source(&after_nonpun))
            .expect("M2 renamed source must typecheck");

        // M1: handle capture `e` renamed cleanly without corrupting `handle`.
        let after_handle = apply_lsp_edits(src_local, &get_edits(4));
        assert!(
            after_handle.contains("ran = handle (Ping ()) with cap do\n    | Ping _ -> cap.resume 1\n"),
            "M1 handle capture rename failed:\n{}",
            after_handle
        );
        kikkoscript::typecheck_with_prelude(Source::source(&after_handle))
            .expect("M1 renamed handle source must typecheck");

        // L3 & L1 errors.
        for req_id in [5, 6] {
            let m = msgs
                .iter()
                .find(|m| m.get("id") == Some(&Json::Int(req_id)))
                .unwrap();
            assert_eq!(
                m.get("error").and_then(|e| e.get("code")),
                Some(&Json::Int(-32602)),
                "expected -32602 for req {}, got {:?}",
                req_id,
                m
            );
        }

        // 2. H5 (aliased `@pub { internal-add as add }` + file-backed module refusal)
        //    + H6 (ancestor symlink escape refusal) + L2 (`didClose` dependent refresh).
        let base = std::env::temp_dir().join(format!("kk_lsp_audit_r1_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let src_dir = base.join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            base.join("Umibudo.toml"),
            "[package]\nname = \"audit-r1\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        )
        .unwrap();

        let outside_dir = base.join("outside_dir");
        fs::create_dir_all(&outside_dir).unwrap();
        let outside_file = outside_dir.join("escape.kk");
        fs::write(&outside_file, "use math.{ add }\nx = add 1 2\n").unwrap();
        #[cfg(unix)]
        {
            let _ = std::os::unix::fs::symlink(&outside_dir, src_dir.join("symdir"));
        }

        let math_path = src_dir.join("math.kk");
        let math_src = "@pub { internal-add as add }\ninternal-add = a b -> a + b\n";
        fs::write(&math_path, math_src).unwrap();

        let main_path = src_dir.join("main.kk");
        let main_src = "use math\nuse math.{ add }\nres = add 1 2 + math.add 3 4\n";
        fs::write(&main_path, main_src).unwrap();

        let math_uri = path_to_file_uri(&math_path.display().to_string());
        let main_uri = path_to_file_uri(&main_path.display().to_string());
        let escape_uri = path_to_file_uri(&src_dir.join("symdir/escape.kk").display().to_string());

        let mut input2 = String::new();
        input2.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#,
        ));
        input2.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
            math_uri,
            Json::Str(math_src.to_string()).to_string_compact()
        )));
        input2.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
            main_uri,
            Json::Str(main_src.to_string()).to_string_compact()
        )));
        // id 2: H5 rename exported alias `add` from `main.kk` (line 2, col 7) -> `sum-two`
        input2.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":2,"character":7}},"newName":"sum-two"}}}}"#,
            main_uri
        )));
        // id 3: H5 rename private local `internal-add` in `math.kk` (line 1, col 2) -> `helper`
        input2.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":1,"character":2}},"newName":"helper"}}}}"#,
            math_uri
        )));
        // id 4: H5 prepareRename on file-backed module `math` (line 2, col 17 in `math.add`) -> Null
        input2.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":4,"method":"textDocument/prepareRename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":2,"character":17}}}}}}"#,
            main_uri
        )));
        // L2: Edit `math.kk` in memory to break `main.kk`, then `didClose` `math.kk` -> `main.kk` must recover cleanly from disk.
        input2.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didChange","params":{{"textDocument":{{"uri":"{}","version":2}},"contentChanges":[{{"text":"@pub {{}}\ninternal-add = a b -> a + b\n"}}]}}}}"#,
            math_uri
        )));
        input2.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didClose","params":{{"textDocument":{{"uri":"{}"}}}}}}"#,
            math_uri
        )));
        input2.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":5,"method":"shutdown","params":null}"#,
        ));
        input2.push_str(&frame(
            r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
        ));

        let mut reader2 = Cursor::new(input2.into_bytes());
        let mut output2 = Vec::new();
        let mut server2 = LspServer::new();
        assert!(server2.run(&mut reader2, &mut output2).unwrap());
        let msgs2 = decode_all_messages(&output2);

        // H5a: renaming `add` -> `sum-two` updates ONLY the alias `add` in math.kk + main.kk (never `internal-add`, never symlinked outside file).
        let c2 = msgs2
            .iter()
            .find(|m| m.get("id") == Some(&Json::Int(2)))
            .unwrap()
            .get("result")
            .and_then(|r| r.get("changes"))
            .unwrap();
        let math_after_alias = apply_lsp_edits(math_src, c2.get(&math_uri).unwrap().as_array().unwrap());
        assert_eq!(
            math_after_alias,
            "@pub { internal-add as sum-two }\ninternal-add = a b -> a + b\n"
        );
        let main_after_alias = apply_lsp_edits(main_src, c2.get(&main_uri).unwrap().as_array().unwrap());
        assert_eq!(
            main_after_alias,
            "use math\nuse math.{ sum-two }\nres = sum-two 1 2 + math.sum-two 3 4\n"
        );
        assert!(c2.get(&escape_uri).is_none(), "H6 symlink ancestor dir must be skipped");

        // H5b: renaming `internal-add` -> `helper` updates ONLY `math.kk`, NEVER `main.kk`.
        let c3 = msgs2
            .iter()
            .find(|m| m.get("id") == Some(&Json::Int(3)))
            .unwrap()
            .get("result")
            .and_then(|r| r.get("changes"))
            .unwrap();
        let math_after_priv = apply_lsp_edits(math_src, c3.get(&math_uri).unwrap().as_array().unwrap());
        assert_eq!(
            math_after_priv,
            "@pub { helper as add }\nhelper = a b -> a + b\n"
        );
        assert!(
            c3.get(&main_uri).is_none(),
            "H5 private local rename must not touch consumer main.kk: {:?}",
            c3
        );

        // H5c: file-backed module `math` returns Null for prepareRename.
        let prep_mod = msgs2
            .iter()
            .find(|m| m.get("id") == Some(&Json::Int(4)))
            .unwrap()
            .get("result");
        assert_eq!(prep_mod, Some(&Json::Null));

        // L2: `didClose` on broken unsaved `math.kk` must re-publish clean (0) diagnostics on `main.kk`.
        let main_publishes: Vec<&Json> = msgs2
            .iter()
            .filter(|m| {
                m.get("method").and_then(Json::as_str) == Some("textDocument/publishDiagnostics")
                    && m.get("params")
                        .and_then(|p| p.get("uri"))
                        .and_then(Json::as_str)
                        == Some(main_uri.as_str())
            })
            .collect();
        assert!(
            main_publishes.len() >= 3,
            "expected open + broken change + clean didClose refreshes for main.kk, got {}",
            main_publishes.len()
        );
        let final_main_diags = main_publishes
            .last()
            .unwrap()
            .get("params")
            .and_then(|p| p.get("diagnostics"))
            .and_then(Json::as_array)
            .unwrap();
        assert!(
            final_main_diags.is_empty(),
            "L2 didClose must restore clean diagnostics for main.kk, got {:?}",
            final_main_diags
        );

        let _ = fs::remove_dir_all(&base);

        // 3. M3 quick-fix safety regressions:
        //    - Missing record field on variable `u` must NOT suggest replacing `u` with `nam`
        //    - `can ()` inside a string literal must NOT be replaced
        let qf_record = "greet :: { name :: String } -> String\ngreet = r -> r.name\nu = { nam = \"Alice\" }\ngreet u\n";
        let qf_rec_analysis = analyze_document(Source::named(qf_record, "rec.kk"));
        let full_r = TextRange {
            start_line: 0,
            start_col: 0,
            end_line: 10,
            end_col: 0,
            start_byte: 0,
            end_byte: qf_record.len(),
        };
        assert!(
            qf_rec_analysis.quick_fixes_for_range(qf_record, full_r).is_empty(),
            "M3 must not offer field-name replacement on non-projection variable `u`"
        );

        let qf_str_can = "effect Ask\nf :: () -> String can ()\nf = -> Ask \"can ()\"\n";
        let qf_str_analysis = analyze_document(Source::named(qf_str_can, "str_can.kk"));
        let str_fixes = qf_str_analysis.quick_fixes_for_range(qf_str_can, full_r);
        for qf in &str_fixes {
            for e in &qf.edits {
                assert_ne!(
                    e.range.start_line, 2,
                    "M3 must never edit `can ()` inside string literal on line 2: {:?}",
                    qf
                );
            }
        }
    }

    #[test]
    fn lsp_wave8_round2_audit_regressions() {
        // 1. R2-H1 (aliased type/record/trait/effect `@pub` exports with doc comment decoy)
        //    + R2-M1b (`use types.{ Foo as Bar, Bar as Baz }` source vs alias disambiguation)
        let base = std::env::temp_dir().join(format!("kk_lsp_audit_r2_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let src_dir = base.join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            base.join("Umibudo.toml"),
            "[package]\nname = \"audit-r2\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        )
        .unwrap();

        let types_path = src_dir.join("types.kk");
        let types_src = concat!(
            ";;; Decoy doc mentioning @pub { Inner-Pt as Point, Inner-Eff as Public-Eff, Inner-Tr as Public-Tr }\n",
            "record Inner-Pt = { x :: Int }\n",
            "effect Inner-Eff\n",
            "trait Inner-Tr[a] = do\n",
            "    show-it :: a -> String\n",
            "end\n",
            "record Foo = { a :: Int }\n",
            "record Bar = { b :: Int }\n",
            "@pub { Inner-Pt as Point, Inner-Eff as Public-Eff, Inner-Tr as Public-Tr, Foo, Bar }\n",
        );
        fs::write(&types_path, types_src).unwrap();

        let main_path = src_dir.join("main.kk");
        let main_src = concat!(
            "use types.{ Point, Public-Eff, Public-Tr, Foo as Bar, Bar as Baz }\n",
            "p :: Point = Point { x = 1 }\n",
            "impl Public-Tr for Point do\n",
            "    show-it = pt -> to-string pt.x\n",
            "end\n",
            "run-eff = () -> handle (Public-Eff 1) with k do\n",
            "    | Public-Eff n -> k.resume (n + 1)\n",
            "end\n",
            "b1 :: Bar = Bar { a = 1 }\n",
            "b2 :: Baz = Baz { b = 2 }\n",
        );
        fs::write(&main_path, main_src).unwrap();

        let types_uri = path_to_file_uri(&types_path.display().to_string());
        let main_uri = path_to_file_uri(&main_path.display().to_string());

        let mut input = String::new();
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#,
        ));
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
            types_uri,
            Json::Str(types_src.to_string()).to_string_compact()
        )));
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
            main_uri,
            Json::Str(main_src.to_string()).to_string_compact()
        )));
        // id 2: R2-H1 rename aliased record `Point` -> `Coord` from `main.kk` (line 1, col 6)
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":1,"character":6}},"newName":"Coord"}}}}"#,
            main_uri
        )));
        // id 3: R2-H1 rename private `Inner-Pt` -> `Raw-Pt` from `types.kk` (line 1, col 8)
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":1,"character":8}},"newName":"Raw-Pt"}}}}"#,
            types_uri
        )));
        // id 4: R2-H1 rename aliased effect `Public-Eff` -> `My-Eff` from `main.kk` (line 5, col 25)
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":4,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":5,"character":25}},"newName":"My-Eff"}}}}"#,
            main_uri
        )));
        // id 5: R2-H1 rename private `Inner-Eff` -> `Raw-Eff` from `types.kk` (line 2, col 8)
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":5,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":2,"character":8}},"newName":"Raw-Eff"}}}}"#,
            types_uri
        )));
        // id 6: R2-H1 rename aliased trait `Public-Tr` -> `My-Tr` from `main.kk` (line 2, col 6)
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":6,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":2,"character":6}},"newName":"My-Tr"}}}}"#,
            main_uri
        )));
        // id 7: R2-M1b rename `Bar` in `types.kk` (line 7, col 8) -> `Qux`
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":7,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":7,"character":8}},"newName":"Qux"}}}}"#,
            types_uri
        )));
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":8,"method":"shutdown","params":null}"#,
        ));
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
        ));

        let mut reader = Cursor::new(input.into_bytes());
        let mut output = Vec::new();
        let mut server = LspServer::new();
        assert!(server.run(&mut reader, &mut output).unwrap());
        let msgs = decode_all_messages(&output);

        // id 2: Point -> Coord touches ONLY real `@pub` alias (not doc comment, not `Inner-Pt`) + `main.kk`
        let c2 = msgs
            .iter()
            .find(|m| m.get("id") == Some(&Json::Int(2)))
            .unwrap()
            .get("result")
            .and_then(|r| r.get("changes"))
            .unwrap();
        let types_after_pt = apply_lsp_edits(types_src, c2.get(&types_uri).unwrap().as_array().unwrap());
        assert!(
            types_after_pt.contains(";;; Decoy doc mentioning @pub { Inner-Pt as Point,")
                && types_after_pt.contains("record Inner-Pt = { x :: Int }")
                && types_after_pt.contains("@pub { Inner-Pt as Coord,"),
            "R2-H1 Point->Coord corrupted types.kk:\n{}",
            types_after_pt
        );
        let main_after_pt = apply_lsp_edits(main_src, c2.get(&main_uri).unwrap().as_array().unwrap());
        assert!(
            main_after_pt.contains("use types.{ Coord, Public-Eff, Public-Tr, Foo as Bar, Bar as Baz }")
                && main_after_pt.contains("p :: Coord = Coord { x = 1 }")
                && main_after_pt.contains("impl Public-Tr for Coord do"),
            "R2-H1 Point->Coord missed sites in main.kk:\n{}",
            main_after_pt
        );

        // id 3: Inner-Pt -> Raw-Pt stays private to types.kk
        let c3 = msgs
            .iter()
            .find(|m| m.get("id") == Some(&Json::Int(3)))
            .unwrap()
            .get("result")
            .and_then(|r| r.get("changes"))
            .unwrap();
        let types_after_inner = apply_lsp_edits(types_src, c3.get(&types_uri).unwrap().as_array().unwrap());
        assert!(
            types_after_inner.contains("record Raw-Pt = { x :: Int }")
                && types_after_inner.contains("@pub { Raw-Pt as Point,"),
            "R2-H1 Inner-Pt->Raw-Pt failed in types.kk:\n{}",
            types_after_inner
        );
        assert!(c3.get(&main_uri).is_none(), "R2-H1 private Inner-Pt must not edit main.kk");

        // id 4: Public-Eff -> My-Eff updates alias + main.kk, leaving `Inner-Eff` intact
        let c4 = msgs
            .iter()
            .find(|m| m.get("id") == Some(&Json::Int(4)))
            .unwrap()
            .get("result")
            .and_then(|r| r.get("changes"))
            .unwrap();
        let types_after_eff = apply_lsp_edits(types_src, c4.get(&types_uri).unwrap().as_array().unwrap());
        assert!(
            types_after_eff.contains("effect Inner-Eff\n")
                && types_after_eff.contains("Inner-Eff as My-Eff,"),
            "R2-H1 Public-Eff->My-Eff corrupted types.kk:\n{}",
            types_after_eff
        );
        let main_after_eff = apply_lsp_edits(main_src, c4.get(&main_uri).unwrap().as_array().unwrap());
        assert!(
            main_after_eff.contains("use types.{ Point, My-Eff, Public-Tr,")
                && main_after_eff.contains("handle (My-Eff 1)")
                && main_after_eff.contains("| My-Eff n ->"),
            "R2-H1 Public-Eff->My-Eff missed sites in main.kk:\n{}",
            main_after_eff
        );

        // id 5: Inner-Eff -> Raw-Eff stays private to types.kk
        let c5 = msgs
            .iter()
            .find(|m| m.get("id") == Some(&Json::Int(5)))
            .unwrap()
            .get("result")
            .and_then(|r| r.get("changes"))
            .unwrap();
        let types_after_priv_eff = apply_lsp_edits(types_src, c5.get(&types_uri).unwrap().as_array().unwrap());
        assert!(
            types_after_priv_eff.contains("effect Raw-Eff\n")
                && types_after_priv_eff.contains("Raw-Eff as Public-Eff,"),
            "R2-H1 Inner-Eff->Raw-Eff failed in types.kk:\n{}",
            types_after_priv_eff
        );
        assert!(c5.get(&main_uri).is_none(), "R2-H1 private Inner-Eff must not edit main.kk");

        // id 6: Public-Tr -> My-Tr updates alias + main.kk, leaving `Inner-Tr` intact
        let c6 = msgs
            .iter()
            .find(|m| m.get("id") == Some(&Json::Int(6)))
            .unwrap()
            .get("result")
            .and_then(|r| r.get("changes"))
            .unwrap();
        let types_after_tr = apply_lsp_edits(types_src, c6.get(&types_uri).unwrap().as_array().unwrap());
        assert!(
            types_after_tr.contains("trait Inner-Tr[a] = do")
                && types_after_tr.contains("Inner-Tr as My-Tr,"),
            "R2-H1 Public-Tr->My-Tr corrupted types.kk:\n{}",
            types_after_tr
        );
        let main_after_tr = apply_lsp_edits(main_src, c6.get(&main_uri).unwrap().as_array().unwrap());
        assert!(
            main_after_tr.contains("use types.{ Point, Public-Eff, My-Tr,")
                && main_after_tr.contains("impl My-Tr for Point do"),
            "R2-H1 Public-Tr->My-Tr missed sites in main.kk:\n{}",
            main_after_tr
        );

        // id 7: R2-M1b Bar -> Qux updates `Bar as Baz` to `Qux as Baz` while keeping `Foo as Bar` intact
        let c7 = msgs
            .iter()
            .find(|m| m.get("id") == Some(&Json::Int(7)))
            .unwrap()
            .get("result")
            .and_then(|r| r.get("changes"))
            .unwrap();
        let main_after_bar = apply_lsp_edits(main_src, c7.get(&main_uri).unwrap().as_array().unwrap());
        assert!(
            main_after_bar.contains("Foo as Bar, Qux as Baz }")
                && main_after_bar.contains("b1 :: Bar = Bar { a = 1 }")
                && main_after_bar.contains("b2 :: Baz = Baz { b = 2 }"),
            "R2-M1b Bar->Qux corrupted `Foo as Bar` in main.kk:\n{}",
            main_after_bar
        );

        let _ = fs::remove_dir_all(&base);

        // 2. R2-M1a (`handle (match k do | x -> x end) with k do ... end`)
        //    + R2-L1 (collision check allows disjoint top-level rename `foo -> bar`, still rejects true capture)
        let src_m1_l1 = concat!(
            "effect Ask\n",
            "k = 42\n",
            "res-h = handle (match k do | x -> Ask x end) with k do\n",
            "    | Ask n -> k.resume (n + 1)\n",
            "end\n",
            "foo = x -> x + 1\n",
            "helper = bar -> bar * 2\n",
            "res-f = foo 10\n",
            "cap-top = 1\n",
            "cap-fn = cap-loc -> cap-loc + cap-top\n",
        );
        let uri_m1 = "file:///audit_r2_m1_l1.kk";
        let mut input2 = String::new();
        input2.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#,
        ));
        input2.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
            uri_m1,
            Json::Str(src_m1_l1.to_string()).to_string_compact()
        )));
        // id 2: R2-M1a rename handler cap `k` at line 3, col 15 (`k.resume`) -> `cont`
        input2.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":3,"character":15}},"newName":"cont"}}}}"#,
            uri_m1
        )));
        // id 3: R2-L1 rename `foo` (line 5, col 1) -> `bar` (must SUCCEED despite `helper`'s unrelated param `bar`)
        input2.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":5,"character":1}},"newName":"bar"}}}}"#,
            uri_m1
        )));
        // id 4: R2-L1 rename `cap-top` (line 8, col 1) -> `cap-loc` (must REJECT: captured inside `cap-fn`)
        input2.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":4,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":8,"character":1}},"newName":"cap-loc"}}}}"#,
            uri_m1
        )));
        // id 5: R2-L1 rename `cap-loc` (line 9, col 10) -> `cap-top` (must REJECT: would shadow `cap-top` inside `cap-fn`)
        input2.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":5,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":9,"character":10}},"newName":"cap-top"}}}}"#,
            uri_m1
        )));
        input2.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":6,"method":"shutdown","params":null}"#,
        ));
        input2.push_str(&frame(
            r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
        ));

        let mut reader2 = Cursor::new(input2.into_bytes());
        let mut output2 = Vec::new();
        let mut server2 = LspServer::new();
        assert!(server2.run(&mut reader2, &mut output2).unwrap());
        let msgs2 = decode_all_messages(&output2);

        // id 2: R2-M1a must rename ONLY `with k do` and `k.resume`, preserving `match k do` and outer `k = 42`
        let edits_k = msgs2
            .iter()
            .find(|m| m.get("id") == Some(&Json::Int(2)))
            .unwrap()
            .get("result")
            .and_then(|r| r.get("changes"))
            .and_then(|c| c.get(uri_m1))
            .and_then(Json::as_array)
            .unwrap();
        let after_k = apply_lsp_edits(src_m1_l1, edits_k);
        assert!(
            after_k.contains("k = 42\n")
                && after_k.contains("handle (match k do | x -> Ask x end) with cont do")
                && after_k.contains("| Ask n -> cont.resume (n + 1)"),
            "R2-M1a handle cap rename corrupted outer `k`:\n{}",
            after_k
        );

        // id 3: R2-L1 `foo -> bar` must succeed cleanly
        let edits_foo = msgs2
            .iter()
            .find(|m| m.get("id") == Some(&Json::Int(3)))
            .unwrap()
            .get("result")
            .and_then(|r| r.get("changes"))
            .and_then(|c| c.get(uri_m1))
            .and_then(Json::as_array)
            .expect("R2-L1 disjoint top-level rename foo -> bar must succeed");
        let after_foo = apply_lsp_edits(src_m1_l1, edits_foo);
        assert!(
            after_foo.contains("bar = x -> x + 1\nhelper = bar -> bar * 2\nres-f = bar 10\n"),
            "R2-L1 foo -> bar produced unexpected text:\n{}",
            after_foo
        );

        // id 4 & id 5: true captures must still be rejected with -32602
        for req_id in [4, 5] {
            let m = msgs2
                .iter()
                .find(|m| m.get("id") == Some(&Json::Int(req_id)))
                .unwrap();
            assert_eq!(
                m.get("error").and_then(|e| e.get("code")),
                Some(&Json::Int(-32602)),
                "R2-L1 true capture req {} must fail with -32602, got {:?}",
                req_id,
                m
            );
        }

        // 3. R2-L2: mutating a shadowed lambda param `f = x -> do x := 2 end` must NOT suggest `mut ` on outer `x = 1`
        let qf_shadow = "x = 1\nf = x -> do\n    x := 2\nend\n";
        let qf_shadow_analysis = analyze_document(Source::named(qf_shadow, "shadow.kk"));
        let full_r = TextRange {
            start_line: 0,
            start_col: 0,
            end_line: 10,
            end_col: 0,
            start_byte: 0,
            end_byte: qf_shadow.len(),
        };
        assert!(
            qf_shadow_analysis.quick_fixes_for_range(qf_shadow, full_r).is_empty(),
            "R2-L2 must not suggest `mut ` on outer `x = 1` when shadowed by lambda param `x ->`"
        );
        // Non-shadowed outer `x = 1` inside `f = y -> do x := 2 end` MUST still offer `mut ` on line 0.
        let qf_outer = "x = 1\nf = y -> do\n    x := 2\nend\n";
        let qf_outer_analysis = analyze_document(Source::named(qf_outer, "outer.kk"));
        let outer_fixes = qf_outer_analysis.quick_fixes_for_range(qf_outer, full_r);
        assert!(
            outer_fixes
                .iter()
                .any(|a| a.title.contains("mut") && a.edits.iter().any(|e| e.range.start_line == 0 && e.new_text == "mut ")),
            "R2-L2 non-shadowed outer `x = 1` should still offer `mut ` quick-fix, got {:?}",
            outer_fixes
        );
    }

    #[test]
    fn lsp_wave8_round3_audit_regressions() {
        // 1. R3-M1: Newtype ADT `type Endpoint = | Endpoint Int` keeps Type span
        //    (`type [Endpoint]`) distinct from Constructor span (`| [Endpoint] Int`)
        //    both in the defining file and across consumer files.
        let base = std::env::temp_dir().join(format!("kk_lsp_audit_r3_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let src_dir = base.join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            base.join("Umibudo.toml"),
            "[package]\nname = \"audit-r3\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        )
        .unwrap();

        let types_path = src_dir.join("types.kk");
        let types_src = concat!(
            "type Endpoint = | Endpoint Int\n",
            "mk :: Int -> Endpoint\n",
            "mk = n -> Endpoint n\n",
            "@pub { Endpoint, mk }\n",
        );
        fs::write(&types_path, types_src).unwrap();

        let main_path = src_dir.join("main.kk");
        let main_src = concat!(
            "use types.{ Endpoint }\n",
            "ep :: Endpoint = Endpoint 80\n",
        );
        fs::write(&main_path, main_src).unwrap();

        let types_uri = path_to_file_uri(&types_path.display().to_string());
        let main_uri = path_to_file_uri(&main_path.display().to_string());

        let mut input = String::new();
        input.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#,
        ));
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
            types_uri,
            Json::Str(types_src.to_string()).to_string_compact()
        )));
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
            main_uri,
            Json::Str(main_src.to_string()).to_string_compact()
        )));
        // id 2: rename Type `Endpoint` at `type [Endpoint] =` (line 0, col 6) -> `Target`
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":0,"character":6}},"newName":"Target"}}}}"#,
            types_uri
        )));
        // id 3: rename Constructor `Endpoint` at `| [Endpoint] Int` (line 0, col 19) -> `Make-Ep`
        input.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":0,"character":19}},"newName":"Make-Ep"}}}}"#,
            types_uri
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

        // id 2: Type rename updates `type Target`, `mk :: Int -> Target`, `@pub { Target, mk }`,
        //       and `use types.{ Target }`, `ep :: Target` — leaving constructor `Endpoint` intact.
        let c2 = msgs
            .iter()
            .find(|m| m.get("id") == Some(&Json::Int(2)))
            .unwrap()
            .get("result")
            .and_then(|r| r.get("changes"))
            .unwrap();
        let types_after_ty = apply_lsp_edits(types_src, c2.get(&types_uri).unwrap().as_array().unwrap());
        assert_eq!(
            types_after_ty,
            "type Target = | Endpoint Int\nmk :: Int -> Target\nmk = n -> Endpoint n\n@pub { Target, mk }\n"
        );
        let main_after_ty = apply_lsp_edits(main_src, c2.get(&main_uri).unwrap().as_array().unwrap());
        assert_eq!(
            main_after_ty,
            "use types.{ Target }\nep :: Target = Endpoint 80\n"
        );

        // id 3: Constructor rename updates `| Make-Ep Int`, `Make-Ep n`, and `Make-Ep 80` in main.kk — leaving type `Endpoint` intact.
        let c3 = msgs
            .iter()
            .find(|m| m.get("id") == Some(&Json::Int(3)))
            .unwrap()
            .get("result")
            .and_then(|r| r.get("changes"))
            .unwrap();
        let types_after_ctor = apply_lsp_edits(types_src, c3.get(&types_uri).unwrap().as_array().unwrap());
        assert_eq!(
            types_after_ctor,
            "type Endpoint = | Make-Ep Int\nmk :: Int -> Endpoint\nmk = n -> Make-Ep n\n@pub { Endpoint, mk }\n"
        );
        let main_after_ctor = apply_lsp_edits(main_src, c3.get(&main_uri).unwrap().as_array().unwrap());
        assert_eq!(
            main_after_ctor,
            "use types.{ Endpoint }\nep :: Endpoint = Make-Ep 80\n"
        );

        let _ = fs::remove_dir_all(&base);

        // 2. R3-M2: PunnedFieldVal & PunnedFieldPat participate in rename collision detection.
        let pun_src = concat!(
            "record Holder = { age :: Int }\n",
            "age = 1\n",
            "f = () -> do\n",
            "    count = 2\n",
            "    Holder { age }\n",
            "end\n",
            "outer-c = 10\n",
            "g = Holder { age } -> outer-c + 1\n",
        );
        let pun_uri = "file:///audit_r3_pun.kk";
        let mut input2 = String::new();
        input2.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#,
        ));
        input2.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","languageId":"kikkoscript","version":1,"text":{}}}}}}}"#,
            pun_uri,
            Json::Str(pun_src.to_string()).to_string_compact()
        )));
        // id 2: rename top-level `age` (line 1, col 1) -> `count` (captured by `count = 2` at `Holder { age }`)
        input2.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":1,"character":1}},"newName":"count"}}}}"#,
            pun_uri
        )));
        // id 3: rename punned pattern binder `age` (line 7, col 14) -> `outer-c` (would capture `outer-c` in body)
        input2.push_str(&frame(&format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":7,"character":14}},"newName":"outer-c"}}}}"#,
            pun_uri
        )));
        input2.push_str(&frame(
            r#"{"jsonrpc":"2.0","id":4,"method":"shutdown","params":null}"#,
        ));
        input2.push_str(&frame(
            r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
        ));

        let mut reader2 = Cursor::new(input2.into_bytes());
        let mut output2 = Vec::new();
        let mut server2 = LspServer::new();
        assert!(server2.run(&mut reader2, &mut output2).unwrap());
        let msgs2 = decode_all_messages(&output2);

        for req_id in [2, 3] {
            let m = msgs2
                .iter()
                .find(|m| m.get("id") == Some(&Json::Int(req_id)))
                .unwrap();
            assert_eq!(
                m.get("error").and_then(|e| e.get("code")),
                Some(&Json::Int(-32602)),
                "R3-M2 punned capture req {} must fail with -32602, got {:?}",
                req_id,
                m
            );
        }

        // 3. R3-L1: `if` / `where` match guards do NOT suppress valid `mut ` quickfix,
        //    while shadowed function-equation parameters `f x = do x := 2 end` DO suppress it.
        let qf_guard_if = "x = 1\nmatch 0 do\n    | a if x > 0 -> do\n        x := 2\n    end\n    | _ -> ()\nend\n";
        let qf_guard_analysis = analyze_document(Source::named(qf_guard_if, "guard_if.kk"));
        let full_r = TextRange {
            start_line: 0,
            start_col: 0,
            end_line: 20,
            end_col: 0,
            start_byte: 0,
            end_byte: qf_guard_if.len(),
        };
        let guard_fixes = qf_guard_analysis.quick_fixes_for_range(qf_guard_if, full_r);
        assert!(
            guard_fixes
                .iter()
                .any(|a| a.title.contains("mut") && a.edits.iter().any(|e| e.range.start_line == 0 && e.new_text == "mut ")),
            "R3-L1 `if` guard referencing outer `x` must still offer `mut ` quickfix on line 0, got {:?}",
            guard_fixes
        );

        let qf_fn_eq = "x = 1\nf x = do\n    x := 2\nend\n";
        let qf_fn_eq_analysis = analyze_document(Source::named(qf_fn_eq, "fn_eq.kk"));
        let fn_eq_fixes = qf_fn_eq_analysis.quick_fixes_for_range(qf_fn_eq, full_r);
        assert!(
            fn_eq_fixes.is_empty(),
            "R3-L1 shadowed function-equation param `f x = do x := 2 end` must NOT suggest `mut ` on outer `x = 1`, got {:?}",
            fn_eq_fixes
        );
    }

    #[test]
    fn lsp_semantic_tokens_distinguishes_builtin_list_type_from_token_tree_list_ctor() {
        let src = concat!(
            "type My-Tree =\n",                      // line 0
            "    | Block List[List[My-Tree]]\n",     // line 1
            "    | List List[My-Tree]\n",            // line 2
            "f :: List[Int] -> My-Tree\n",           // line 3
            "f = _ -> List []\n",                    // line 4
            "g = t -> match t do\n",                 // line 5
            "    | List _ -> 1\n",                   // line 6
            "    | _ -> 0\n",                        // line 7
            "end\n",                                 // line 8
            "h = tt -> match tt do\n",               // line 9
            "    | List _ -> List []\n",             // line 10 (prelude Token-Tree::List)
            "    | _ -> tt\n",                       // line 11
            "end\n",                                 // line 12
        );
        let analysis = analyze_document(Source::named(src, "list_ctor_vs_type.kk"));
        assert!(
            analysis.diagnostics.is_empty(),
            "expected zero diagnostics, got {:?}",
            analysis.diagnostics
        );
        let tok_type_idx = SEMANTIC_TOKEN_TYPES
            .iter()
            .position(|t| *t == "type")
            .unwrap() as u32;
        let tok_enum_member_idx = SEMANTIC_TOKEN_TYPES
            .iter()
            .position(|t| *t == "enumMember")
            .unwrap() as u32;
        let mod_default_lib = 1u32
            << SEMANTIC_TOKEN_MODIFIERS
                .iter()
                .position(|m| *m == "defaultLibrary")
                .unwrap();

        let tokens = &analysis.semantic_tokens;
        let token_at = |line: u32, col: u32| {
            tokens
                .iter()
                .find(|t| t.line == line && t.start_char == col && t.length == 4)
                .unwrap_or_else(|| {
                    panic!(
                        "missing 4-char token at line {}, col {} in {:?}",
                        line, col, tokens
                    )
                })
        };

        // Line 1: `    | Block List[List[My-Tree]]` -> both `List`s are builtin type `List`
        let l1_first = token_at(1, 12);
        assert_eq!(l1_first.token_type, tok_type_idx);
        assert_ne!(l1_first.modifiers & mod_default_lib, 0);
        let l1_second = token_at(1, 17);
        assert_eq!(l1_second.token_type, tok_type_idx);
        assert_ne!(l1_second.modifiers & mod_default_lib, 0);

        // Line 2: `    | List List[My-Tree]` -> col 6 is enumMember ctor, col 11 is builtin type `List`
        let l2_ctor = token_at(2, 6);
        assert_eq!(l2_ctor.token_type, tok_enum_member_idx);
        let l2_type = token_at(2, 11);
        assert_eq!(l2_type.token_type, tok_type_idx);
        assert_ne!(l2_type.modifiers & mod_default_lib, 0);

        // Line 3: `f :: List[Int] -> My-Tree` -> col 5 is builtin type `List`
        let l3_type = token_at(3, 5);
        assert_eq!(l3_type.token_type, tok_type_idx);
        assert_ne!(l3_type.modifiers & mod_default_lib, 0);

        // Line 4: `f = _ -> List []` -> col 9 is enumMember ctor
        let l4_ctor = token_at(4, 9);
        assert_eq!(l4_ctor.token_type, tok_enum_member_idx);

        // Line 6: `    | List _ -> 1` -> col 6 is enumMember pattern ctor
        let l6_pat = token_at(6, 6);
        assert_eq!(l6_pat.token_type, tok_enum_member_idx);

        // Second file: prelude `Token-Tree::List` (no local `List` constructor) vs builtin `List[Int]`
        let prelude_src = concat!(
            "xs :: List[Int] = [1, 2]\n",               // line 0
            "unwrap-list = tt -> match tt do\n",        // line 1
            "    | List items -> List items\n",         // line 2
            "    | other -> other\n",                   // line 3
            "end\n",                                    // line 4
        );
        let p_analysis = analyze_document(Source::named(prelude_src, "prelude_list_ctor.kk"));
        assert!(
            p_analysis.diagnostics.is_empty(),
            "expected zero diagnostics on prelude Token-Tree::List doc, got {:?}",
            p_analysis.diagnostics
        );
        let p_token_at = |line: u32, col: u32| {
            p_analysis
                .semantic_tokens
                .iter()
                .find(|t| t.line == line && t.start_char == col && t.length == 4)
                .unwrap_or_else(|| {
                    panic!(
                        "missing 4-char token at line {}, col {} in {:?}",
                        line, col, p_analysis.semantic_tokens
                    )
                })
        };
        let p0_type = p_token_at(0, 6);
        assert_eq!(p0_type.token_type, tok_type_idx);
        assert_ne!(p0_type.modifiers & mod_default_lib, 0);
        let p2_pat = p_token_at(2, 6);
        assert_eq!(p2_pat.token_type, tok_enum_member_idx);
        let p2_expr = p_token_at(2, 20);
        assert_eq!(p2_expr.token_type, tok_enum_member_idx);
    }

    #[test]
    fn lsp_semantic_tokens_classifies_type_parameters_without_misclassifying_fields_or_values() {
        let src = concat!(
            "type Maybe[a] =\n",                                                    // 0
            "    | Just a\n",                                                       // 1
            "    | Nothing\n",                                                      // 2
            "record Pair[a, b] = { first :: a, second :: b }\n",                    // 3
            "trait Convert[target, source] = do\n",                                 // 4
            "    convert :: target -> source -> target\n",                          // 5
            "end\n",                                                                // 6
            "impl To-String for Maybe[a] where To-String[a] do\n",                  // 7
            "    to-string = m -> match m do\n",                                    // 8
            "        | Just v -> to-string v\n",                                    // 9
            "        | Nothing -> \"nothing\"\n",                                   // 10
            "    end\n",                                                            // 11
            "end\n",                                                                // 12
            "id :: a -> a\n",                                                       // 13
            "id = a -> a\n",                                                        // 14
            "pick :: r has { host :: String, item :: a } => r -> a\n",              // 15
            "pick = r -> r.item\n",                                                 // 16
            "ascribe = (x :: a) -> x\n",                                            // 17
        );
        let analysis = analyze_document(Source::named(src, "type_params.kk"));
        assert!(
            analysis.diagnostics.is_empty(),
            "expected zero diagnostics, got {:?}",
            analysis.diagnostics
        );
        let tok_tp = SEMANTIC_TOKEN_TYPES
            .iter()
            .position(|t| *t == "typeParameter")
            .expect("typeParameter must be in SEMANTIC_TOKEN_TYPES") as u32;
        let tok_prop = SEMANTIC_TOKEN_TYPES
            .iter()
            .position(|t| *t == "property")
            .unwrap() as u32;
        let tok_param = SEMANTIC_TOKEN_TYPES
            .iter()
            .position(|t| *t == "parameter")
            .unwrap() as u32;
        let mod_decl = 1u32
            << SEMANTIC_TOKEN_MODIFIERS
                .iter()
                .position(|m| *m == "declaration")
                .unwrap();

        let tok_at = |line: u32, col: u32, len: u32| {
            analysis
                .semantic_tokens
                .iter()
                .find(|t| t.line == line && t.start_char == col && t.length == len)
                .unwrap_or_else(|| {
                    panic!(
                        "missing token at {}:{} (len {}) on line {:?}",
                        line,
                        col,
                        len,
                        analysis
                            .semantic_tokens
                            .iter()
                            .filter(|t| t.line == line)
                            .collect::<Vec<_>>()
                    )
                })
        };

        // Line 0: `type Maybe[a] =` -> `a` at col 11 is declared typeParameter
        let t_decl_a = tok_at(0, 11, 1);
        assert_eq!(t_decl_a.token_type, tok_tp);
        assert_ne!(t_decl_a.modifiers & mod_decl, 0);

        // Line 1: `    | Just a` -> `a` at col 11 is typeParameter
        assert_eq!(tok_at(1, 11, 1).token_type, tok_tp);

        // Line 3: `record Pair[a, b] = { first :: a, second :: b }`
        assert_eq!(tok_at(3, 12, 1).token_type, tok_tp);
        assert_ne!(tok_at(3, 12, 1).modifiers & mod_decl, 0);
        assert_eq!(tok_at(3, 15, 1).token_type, tok_tp);
        assert_ne!(tok_at(3, 15, 1).modifiers & mod_decl, 0);
        assert_eq!(tok_at(3, 22, 5).token_type, tok_prop); // `first`
        assert_eq!(tok_at(3, 31, 1).token_type, tok_tp); // `a`
        assert_eq!(tok_at(3, 34, 6).token_type, tok_prop); // `second`
        assert_eq!(tok_at(3, 44, 1).token_type, tok_tp); // `b`

        // Line 4 & 5: `trait Convert[target, source]` & `convert :: target -> source -> target`
        assert_eq!(tok_at(4, 14, 6).token_type, tok_tp);
        assert_ne!(tok_at(4, 14, 6).modifiers & mod_decl, 0);
        assert_eq!(tok_at(4, 22, 6).token_type, tok_tp);
        assert_eq!(tok_at(5, 15, 6).token_type, tok_tp);
        assert_eq!(tok_at(5, 25, 6).token_type, tok_tp);
        assert_eq!(tok_at(5, 35, 6).token_type, tok_tp);

        // Line 7: `impl To-String for Maybe[a] where To-String[a] do`
        assert_eq!(tok_at(7, 25, 1).token_type, tok_tp);
        assert_eq!(tok_at(7, 44, 1).token_type, tok_tp);

        // Line 13 vs 14: `id :: a -> a` (typeParameter) vs `id = a -> a` (value-space parameter)
        assert_eq!(tok_at(13, 6, 1).token_type, tok_tp);
        assert_eq!(tok_at(13, 11, 1).token_type, tok_tp);
        assert_eq!(tok_at(14, 5, 1).token_type, tok_param);
        assert_eq!(tok_at(14, 10, 1).token_type, tok_param);

        // Line 15: `pick :: r has { host :: String, item :: a } => r -> a`
        assert_eq!(tok_at(15, 8, 1).token_type, tok_tp); // `r`
        assert_eq!(tok_at(15, 16, 4).token_type, tok_prop); // `host`
        assert_eq!(tok_at(15, 32, 4).token_type, tok_prop); // `item`
        assert_eq!(tok_at(15, 40, 1).token_type, tok_tp); // `a`
        assert_eq!(tok_at(15, 47, 1).token_type, tok_tp); // `r`
        assert_eq!(tok_at(15, 52, 1).token_type, tok_tp); // `a`

        // Line 17: `ascribe = (x :: a) -> x`
        assert_eq!(tok_at(17, 11, 1).token_type, tok_param); // `x`
        assert_eq!(tok_at(17, 16, 1).token_type, tok_tp); // `a`
        assert_eq!(tok_at(17, 22, 1).token_type, tok_param); // `x`
    }

    #[test]
    fn lsp_highlighter_reuses_cache_drops_on_repair_caps_oversized_and_rejects_same_line_reversed_range() {
        use kikkoscript::inspect::{MAX_HIGHLIGHT_DOC_BYTES, MAX_HIGHLIGHT_DOC_LINES};

        let uri = "file:///mem/hl_lifecycle.kk";
        let mut server = LspServer::new_in_memory();
        let mut sink = Vec::new();

        // 1. Clean open: no incremental highlighter allocated.
        server
            .update_document(uri, "x = 1\ny = 2\n".to_string(), &mut sink)
            .unwrap();
        {
            let doc = server.docs.get(uri).unwrap();
            assert!(!doc.analysis.lex_failed);
            assert!(doc.highlighter.is_none());
        }

        // Same-line reversed range on clean doc returns empty data.
        let rev_params = json_obj(vec![
            ("textDocument", json_obj(vec![("uri", Json::Str(uri.to_string()))])),
            (
                "range",
                json_obj(vec![
                    ("start", json_obj(vec![("line", Json::Int(0)), ("character", Json::Int(5))])),
                    ("end", json_obj(vec![("line", Json::Int(0)), ("character", Json::Int(2))])),
                ]),
            ),
        ]);
        let rev_clean = server.handle_semantic_tokens_range(Some(&rev_params));
        assert!(
            rev_clean
                .get("data")
                .and_then(Json::as_array)
                .unwrap()
                .is_empty(),
            "same-line reversed range on clean doc must return empty data"
        );

        // 2. Edit to lex-broken doc: LSP skips eager full-file fallback highlighting
        //    and defers `doc.highlighter` creation until semantic tokens are requested.
        let broken_1 = "record P = { x :: Int }\ndoc = \"\"\"\n  inside\n\"\"\"\nbad = \"unclosed\nafter = 42\n";
        server
            .update_document(uri, broken_1.to_string(), &mut sink)
            .unwrap();
        {
            let doc = server.docs.get(uri).unwrap();
            assert!(doc.analysis.lex_failed);
            assert!(
                doc.analysis.semantic_tokens.is_empty(),
                "LSP update_document should not eagerly re-highlight broken buffers"
            );
            assert!(doc.highlighter.is_none());
        }

        // Standalone `analyze_document` outside LSP still populates fallback tokens.
        let standalone = analyze_document(Source::named(broken_1, "broken_1.kk"));
        assert!(standalone.lex_failed);
        assert!(!standalone.semantic_tokens.is_empty());

        // Same-line reversed range on broken doc returns empty data without creating highlighter.
        let rev_broken = server.handle_semantic_tokens_range(Some(&rev_params));
        assert!(
            rev_broken
                .get("data")
                .and_then(Json::as_array)
                .unwrap()
                .is_empty()
        );
        assert!(server.docs.get(uri).unwrap().highlighter.is_none());

        // 3. `semanticTokens/full` on broken doc lazily initializes and populates `doc.highlighter`.
        let full_params = json_obj(vec![(
            "textDocument",
            json_obj(vec![("uri", Json::Str(uri.to_string()))]),
        )]);
        let full_res = server.handle_semantic_tokens_full(Some(&full_params));
        assert!(
            !full_res
                .get("data")
                .and_then(Json::as_array)
                .unwrap()
                .is_empty()
        );
        {
            let hl = server
                .docs
                .get(uri)
                .unwrap()
                .highlighter
                .as_ref()
                .expect("semanticTokens/full must cache IncrementalHighlighter on lex_failed doc");
            assert!(hl.cached_exit_state(0).is_some());
        }

        // 4. Subsequent broken-buffer `didChange` reuses and updates cached `doc.highlighter`.
        let broken_2 = "record P = { x :: Int }\ndoc = \"\"\"\n  inside\n\"\"\"\nbad = \"still unclosed\nafter = 99\n";
        server
            .update_document(uri, broken_2.to_string(), &mut sink)
            .unwrap();
        {
            let doc = server.docs.get(uri).unwrap();
            assert!(doc.analysis.lex_failed);
            let hl = doc
                .highlighter
                .as_ref()
                .expect("broken-to-broken didChange must retain cached highlighter");
            assert!(
                hl.cached_exit_state(0).is_some(),
                "unchanged prefix checkpoint must remain cached across broken didChange"
            );
        }

        // 5. Repairing the document drops `doc.highlighter` immediately.
        let repaired = "record P = { x :: Int }\ndoc = \"\"\"\n  inside\n\"\"\"\ngood = \"closed\"\nafter = 99\n";
        server
            .update_document(uri, repaired.to_string(), &mut sink)
            .unwrap();
        {
            let doc = server.docs.get(uri).unwrap();
            assert!(!doc.analysis.lex_failed);
            assert!(
                doc.highlighter.is_none(),
                "repaired document must drop cached IncrementalHighlighter"
            );
        }

        // 6. Broken document exceeding `MAX_HIGHLIGHT_DOC_LINES` drops highlighter and returns empty data.
        server
            .update_document(uri, broken_1.to_string(), &mut sink)
            .unwrap();
        let _ = server.handle_semantic_tokens_full(Some(&full_params));
        assert!(server.docs.get(uri).unwrap().highlighter.is_some());

        let mut over_lines = "\"unclosed".to_string();
        over_lines.push_str(&"\n".repeat(MAX_HIGHLIGHT_DOC_LINES));
        assert!(over_lines.len() < MAX_HIGHLIGHT_DOC_BYTES);
        server.update_document(uri, over_lines, &mut sink).unwrap();
        assert!(
            server.docs.get(uri).unwrap().highlighter.is_none(),
            "over-line-cap buffer must drop cached highlighter"
        );
        let capped_full = server.handle_semantic_tokens_full(Some(&full_params));
        assert!(
            capped_full
                .get("data")
                .and_then(Json::as_array)
                .unwrap()
                .is_empty()
        );
        assert!(server.docs.get(uri).unwrap().highlighter.is_none());

        let range_params = json_obj(vec![
            ("textDocument", json_obj(vec![("uri", Json::Str(uri.to_string()))])),
            (
                "range",
                json_obj(vec![
                    ("start", json_obj(vec![("line", Json::Int(0)), ("character", Json::Int(0))])),
                    ("end", json_obj(vec![("line", Json::Int(5)), ("character", Json::Int(10))])),
                ]),
            ),
        ]);
        let capped_range = server.handle_semantic_tokens_range(Some(&range_params));
        assert!(
            capped_range
                .get("data")
                .and_then(Json::as_array)
                .unwrap()
                .is_empty()
        );
        assert!(server.docs.get(uri).unwrap().highlighter.is_none());

        // 7. Broken document exceeding `MAX_HIGHLIGHT_DOC_BYTES` returns empty data and keeps highlighter None.
        let mut over_bytes = "\"unclosed ".to_string();
        over_bytes.push_str(&"a".repeat(MAX_HIGHLIGHT_DOC_BYTES));
        server.update_document(uri, over_bytes, &mut sink).unwrap();
        assert!(server.docs.get(uri).unwrap().highlighter.is_none());
        let over_bytes_full = server.handle_semantic_tokens_full(Some(&full_params));
        assert!(
            over_bytes_full
                .get("data")
                .and_then(Json::as_array)
                .unwrap()
                .is_empty()
        );
        assert!(server.docs.get(uri).unwrap().highlighter.is_none());
    }

    #[test]
    fn lsp_formatting_respects_nearest_umibudo_fmt_multi_recite_name() {
        use std::time::{SystemTime, UNIX_EPOCH};

        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("kikkoscript-lsp-fmt-{}", nanos));
        let src_dir = dir.join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            dir.join("Umibudo.toml"),
            "[package]\nname = \"lsp-fmt\"\nversion = \"0.1.0\"\n\n[fmt]\nmulti-recite-name = true\n",
        )
        .unwrap();
        let kk_path = src_dir.join("main.kk");
        let uri = path_to_file_uri(&kk_path.to_string_lossy());

        let mut server = LspServer::new();
        let mut sink = Vec::new();
        server
            .update_document(
                &uri,
                "tier-port :: multi\n    | :dev -> 8080\n    | :prod -> 443\n".to_string(),
                &mut sink,
            )
            .unwrap();

        let fmt_params = json_obj(vec![(
            "textDocument",
            json_obj(vec![("uri", Json::Str(uri.clone()))]),
        )]);
        let edits = server.handle_formatting(Some(&fmt_params));
        let arr = edits.as_array().expect("expected formatting edit array");
        assert_eq!(arr.len(), 1);
        let new_text = arr[0].get("newText").and_then(Json::as_str).unwrap();
        assert_eq!(
            new_text,
            "tier-port :: multi\ntier-port | :dev -> 8080\ntier-port | :prod -> 443\n"
        );

        let _ = fs::remove_dir_all(&dir);
    }
}
