//! Static document inspection API powering `kk lsp` and editor tooling.
//!
//! Runs the standard compiler front-end against the built-in prelude baseline
//! to extract:
//! - Structured diagnostics (including macro-expansion provenance frames),
//! - Document outline symbols (functions, variables, modules, types, traits,
//!   effects, and macros),
//! - Hover signatures (inferred Hindley-Milner + Castagna types and Koka
//!   effect rows) on definitions, local parameters, and references,
//! - Go-to-definition links resolved via hoisted lexical [`UniqueSymbol`]s.
//!
//! Works under `#![no_std] + alloc` with zero external crate dependencies.


use crate::{
    common::{span::Span, Module, Source},
    compat::*,
    compiler::{syntax::Syntax, Desugarer, Hoister, Lexer, Reader, Unifier},
    prelude::{build_module_ast_with_options, inspect_user_tree_with_prelude, tokens_std_needs},
};

mod docs;
mod hover;
mod lint;
mod signature;
mod symbols;

pub use docs::{builtin_condition_hover, static_completion_entries, static_signature_entries};
pub use lint::lint_module_with_prelude;

use docs::{
    build_completion_entries, build_signature_entries, format_sig_hover, partition_doc_comments,
};
use hover::collect_hovers_and_refs;
use lint::collect_unused_binding_warnings_for_source;
use signature::{compute_signature_params, extract_call_context_at};
use symbols::{
    collect_defs_and_symbols, collect_raw_macro_refs, extract_raw_macro_symbols,
    index_sibling_module_defs, DefIndex,
};

/// 0-based UTF-16 line/column span paired with UTF-8 byte offsets, matching
/// the Language Server Protocol coordinate model.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TextRange {
    pub start_line: usize,
    pub start_col: usize,
    pub end_line: usize,
    pub end_col: usize,
    pub start_byte: usize,
    pub end_byte: usize,
}

impl TextRange {
    /// Returns `true` if the 0-based `(line, col_utf16)` cursor position lies
    /// within this range (inclusive of endpoints).
    pub fn contains_pos(&self, line: usize, col_utf16: usize) -> bool {
        let after_start =
            line > self.start_line || (line == self.start_line && col_utf16 >= self.start_col);
        let before_end =
            line < self.end_line || (line == self.end_line && col_utf16 <= self.end_col);
        after_start && before_end
    }

    fn byte_len(&self) -> usize {
        self.end_byte.saturating_sub(self.start_byte)
    }
}

/// One frame in a diagnostic's macro-expansion provenance stack.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MacroTraceFrame {
    pub macro_name: String,
    pub file: String,
    /// 1-based line number of the macro call site.
    pub line: usize,
    /// 1-based column number of the macro call site.
    pub col: usize,
}

/// A structured compiler diagnostic anchored to a [`TextRange`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiagnosticInfo {
    pub message: String,
    pub range: TextRange,
    pub hint: Option<String>,
    pub macro_trace: Vec<MacroTraceFrame>,
}

/// Classification of a top-level document symbol.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DocumentSymbolKind {
    Function,
    Variable,
    Module,
    Type,
    Trait,
    Effect,
    Macro,
}

/// A declaration exposed to editor outlines (`documentSymbol`) and `kk doc`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DocumentSymbolInfo {
    pub name: String,
    pub kind: DocumentSymbolKind,
    pub detail: Option<String>,
    pub doc: Option<String>,
    pub range: TextRange,
    pub selection_range: TextRange,
    pub children: Vec<DocumentSymbolInfo>,
    /// `true` when this declaration is part of the module's public API (all
    /// declarations in modules without `@pub`, or only `@pub`-exported items
    /// when `@pub` encapsulation is active).
    pub is_public: bool,
}

/// Hover documentation bound to a source span.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HoverEntry {
    pub range: TextRange,
    pub contents: String,
}

/// Go-to-definition mapping from an identifier reference span to its
/// declaration span (in the same document when `target_path` is `None`, or in
/// a sibling module file when `target_path` is `Some`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DefinitionLink {
    pub origin: TextRange,
    pub target: TextRange,
    pub target_path: Option<String>,
}

/// Classification of a completion candidate returned by static inspection.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompletionKind {
    Function,
    Variable,
    Type,
    Condition,
    Restart,
    Keyword,
}

/// A single IDE completion suggestion.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompletionEntry {
    pub label: String,
    pub kind: CompletionKind,
    pub detail: Option<String>,
    pub documentation: Option<String>,
}

/// Callable signature indexed for `textDocument/signatureHelp`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignatureEntry {
    pub name: String,
    pub signature: String,
    pub documentation: Option<String>,
}

/// Active signature-help result computed for a cursor position.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignatureHelpResult {
    pub label: String,
    pub documentation: Option<String>,
    pub parameters: Vec<String>,
    pub active_parameter: usize,
}

/// Complete static inspection snapshot for a single KikkoScript document.
#[derive(Debug, Clone, Default)]
pub struct DocumentAnalysis {
    pub module_doc: Option<String>,
    pub diagnostics: Vec<DiagnosticInfo>,
    pub warnings: Vec<DiagnosticInfo>,
    pub symbols: Vec<DocumentSymbolInfo>,
    pub hovers: Vec<HoverEntry>,
    pub definitions: Vec<DefinitionLink>,
    pub completions: Vec<CompletionEntry>,
    pub signatures: Vec<SignatureEntry>,
    pub document_type: Option<String>,
}

impl DocumentAnalysis {
    /// Returns the narrowest [`HoverEntry`] covering 0-based `(line, col_utf16)`.
    pub fn hover_at(&self, line: usize, col_utf16: usize) -> Option<&HoverEntry> {
        self.hovers
            .iter()
            .filter(|h| h.range.contains_pos(line, col_utf16))
            .min_by_key(|h| h.range.byte_len())
    }

    /// Returns the narrowest [`DefinitionLink`] covering 0-based `(line, col_utf16)`.
    pub fn definition_at(&self, line: usize, col_utf16: usize) -> Option<&DefinitionLink> {
        self.definitions
            .iter()
            .filter(|d| d.origin.contains_pos(line, col_utf16))
            .min_by_key(|d| d.origin.byte_len())
    }

    /// Computes active signature help at 0-based `(line, col_utf16)` inside
    /// `text` for curried applications, pipeline stages, tuple-argument calls,
    /// built-in primitives, and built-in conditions/restarts.
    pub fn signature_help_at(
        &self,
        text: &str,
        line: usize,
        col_utf16: usize,
    ) -> Option<SignatureHelpResult> {
        let ctx = extract_call_context_at(text, line, col_utf16)?;
        let entry = self
            .signatures
            .iter()
            .find(|s| s.name == ctx.callee)?;
        let (params, active) = compute_signature_params(&entry.signature, &ctx);
        let label = if entry.signature.starts_with(&entry.name) {
            entry.signature.clone()
        } else {
            format!("{} :: {}", entry.name, entry.signature)
        };
        Some(SignatureHelpResult {
            label,
            documentation: entry.documentation.clone(),
            parameters: params,
            active_parameter: active,
        })
    }
}

/// Converts a UTF-8 byte offset inside `contents` into a 0-based
/// `(line, col_utf16)` pair.
pub fn byte_to_utf16_line_col(contents: &str, byte_offset: usize) -> (usize, usize) {
    let mut clamped = byte_offset.min(contents.len());
    while clamped > 0 && !contents.is_char_boundary(clamped) {
        clamped -= 1;
    }
    let mut line = 0usize;
    let mut col = 0usize;
    for ch in contents[..clamped].chars() {
        if ch == '\n' {
            line += 1;
            col = 0;
        } else {
            col += ch.len_utf16();
        }
    }
    (line, col)
}

/// Converts a [`Span`] into an LSP-compatible 0-based UTF-16 [`TextRange`].
pub fn span_to_text_range(span: &Span) -> TextRange {
    let contents = &span.source().contents;
    let start_byte = span.start().min(contents.len());
    let end_byte = span.end().min(contents.len());
    let (start_line, start_col) = byte_to_utf16_line_col(contents, start_byte);
    let (end_line, end_col) = byte_to_utf16_line_col(contents, end_byte);
    TextRange {
        start_line,
        start_col,
        end_line,
        end_col,
        start_byte,
        end_byte,
    }
}

/// Analyzes a single KikkoScript [`Source`] document against the standard
/// prelude, returning diagnostics, document symbols, `;;` doc comments, hover
/// signatures, go-to-definition links, completions, and signature help index.
pub fn analyze_document(source: Arc<Source>) -> DocumentAnalysis {
    let mut analysis = DocumentAnalysis::default();

    // Extract `;;;` / `;;;;` doc-comment blocks up front so both module docs and
    // declaration-attached docs are available even if later phases fail.
    let (module_doc, doc_by_target_line) = partition_doc_comments(&source.contents);
    analysis.module_doc = module_doc;

    let tokens = match Lexer::lex(Arc::clone(&source)) {
        Ok(toks) => toks,
        Err(err) => {
            analysis.diagnostics = syntax_to_diagnostics(&err, &source);
            analysis.completions = static_completion_entries();
            analysis.signatures = static_signature_entries();
            return analysis;
        }
    };
    let std_needs = tokens_std_needs(&tokens);

    let user_tree = match Reader::read(tokens) {
        Ok(tree) => tree,
        Err(err) => {
            analysis.diagnostics = syntax_to_diagnostics(&err, &source);
            analysis.completions = static_completion_entries();
            analysis.signatures = static_signature_entries();
            return analysis;
        }
    };

    // Collect `macro name = ...` symbols and call-site links before macro
    // expansion strips macro declarations from the AST.
    let (macro_symbols, macro_defs) =
        extract_raw_macro_symbols(&user_tree, &source, &doc_by_target_line);
    analysis.symbols.extend(macro_symbols);
    let mut macro_def_map: HashMap<String, (TextRange, Option<String>)> = HashMap::new();
    for (mname, mrange, mdoc) in &macro_defs {
        macro_def_map.insert(mname.clone(), (*mrange, mdoc.clone()));
        analysis.hovers.push(HoverEntry {
            range: *mrange,
            contents: format_sig_hover(mname, "macro", mdoc.as_deref()),
        });
    }
    if !macro_def_map.is_empty() {
        collect_raw_macro_refs(
            &user_tree,
            &source,
            &macro_def_map,
            &mut analysis.hovers,
            &mut analysis.definitions,
        );
    }

    let pipeline = match inspect_user_tree_with_prelude(user_tree, std_needs) {
        Ok(out) => out,
        Err(err) => {
            analysis.diagnostics = syntax_to_diagnostics(&err, &source);
            analysis.completions = static_completion_entries();
            analysis.signatures = static_signature_entries();
            return analysis;
        }
    };

    match &pipeline.result {
        Ok(inferred) => {
            analysis.document_type = Some(inferred.to_string());
            analysis.warnings =
                collect_unused_binding_warnings_for_source(&pipeline.sst, &source, &pipeline.meta);
        }
        Err(err) => {
            analysis.diagnostics = syntax_to_diagnostics(err, &source);
        }
    }

    let mut index = DefIndex {
        doc_by_target_line,
        use_import_syms: pipeline.meta.use_import_syms.clone(),
        side_table: pipeline.side_table,
        ..DefIndex::default()
    };
    collect_defs_and_symbols(
        &pipeline.sst,
        true,
        None,
        &source,
        &pipeline.meta.symbol_names,
        &pipeline.env_schemes,
        &mut index,
        &mut analysis.symbols,
        &mut analysis.definitions,
    );
    // Keep document symbols in source order (merging macros and declarations cleanly).
    analysis
        .symbols
        .sort_by_key(|s| (s.range.start_byte, s.selection_range.start_byte));
    if pipeline.meta.root_has_pub {
        for sym in &mut analysis.symbols {
            sym.is_public = pipeline.meta.root_pub_locals.contains(&sym.name);
        }
    }

    collect_hovers_and_refs(
        &pipeline.sst,
        &source,
        &pipeline.meta.symbol_names,
        &pipeline.env_schemes,
        &index,
        &mut analysis.hovers,
        &mut analysis.definitions,
    );
    analysis.completions = build_completion_entries(
        &analysis.symbols,
        &pipeline.meta.symbol_names,
        &pipeline.env_schemes,
    );
    analysis.signatures = build_signature_entries(
        &analysis.symbols,
        &pipeline.meta.symbol_names,
        &pipeline.env_schemes,
    );

    analysis
}

/// Analyzes the root [`Source`] of a multi-file [`Module`] tree with all
/// sibling/child modules in scope, resolving cross-module `use` imports,
/// hover signatures, and cross-file go-to-definition links.
pub fn analyze_module_document(module: &Module) -> DocumentAnalysis {
    if module.children().is_empty() {
        return analyze_document(Arc::clone(module.source()));
    }
    let source = Arc::clone(module.source());
    let mut analysis = DocumentAnalysis::default();

    let (module_doc, doc_by_target_line) = partition_doc_comments(&source.contents);
    analysis.module_doc = module_doc;

    let tokens = match Lexer::lex(Arc::clone(&source)) {
        Ok(toks) => toks,
        Err(err) => {
            analysis.diagnostics = syntax_to_diagnostics(&err, &source);
            analysis.completions = static_completion_entries();
            analysis.signatures = static_signature_entries();
            return analysis;
        }
    };
    let user_tree = match Reader::read(tokens) {
        Ok(tree) => tree,
        Err(err) => {
            analysis.diagnostics = syntax_to_diagnostics(&err, &source);
            analysis.completions = static_completion_entries();
            analysis.signatures = static_signature_entries();
            return analysis;
        }
    };

    let (macro_symbols, macro_defs) =
        extract_raw_macro_symbols(&user_tree, &source, &doc_by_target_line);
    analysis.symbols.extend(macro_symbols);
    let mut macro_def_map: HashMap<String, (TextRange, Option<String>)> = HashMap::new();
    for (mname, mrange, mdoc) in &macro_defs {
        macro_def_map.insert(mname.clone(), (*mrange, mdoc.clone()));
        analysis.hovers.push(HoverEntry {
            range: *mrange,
            contents: format_sig_hover(mname, "macro", mdoc.as_deref()),
        });
    }
    if !macro_def_map.is_empty() {
        collect_raw_macro_refs(
            &user_tree,
            &source,
            &macro_def_map,
            &mut analysis.hovers,
            &mut analysis.definitions,
        );
    }

    let (ast, symbols) = match build_module_ast_with_options(module, true, &[]) {
        Ok(pair) => pair,
        Err(err) => {
            analysis.diagnostics = syntax_to_diagnostics(&err, &source);
            analysis.completions = static_completion_entries();
            analysis.signatures = static_signature_entries();
            return analysis;
        }
    };
    let cst = match Desugarer::desugar(ast) {
        Ok(c) => c,
        Err(err) => {
            analysis.diagnostics = syntax_to_diagnostics(&err, &source);
            analysis.completions = static_completion_entries();
            analysis.signatures = static_signature_entries();
            return analysis;
        }
    };
    let (sst, _scope, meta) = match Hoister::hoist_with_meta(cst, symbols) {
        Ok(triple) => triple,
        Err(err) => {
            analysis.diagnostics = syntax_to_diagnostics(&err, &source);
            analysis.completions = static_completion_entries();
            analysis.signatures = static_signature_entries();
            return analysis;
        }
    };

    let (result, env_schemes, side_table) = Unifier::check_for_inspect(&sst, &meta);
    match &result {
        Ok(inferred) => {
            analysis.document_type = Some(inferred.to_string());
            analysis.warnings = collect_unused_binding_warnings_for_source(&sst, &source, &meta);
        }
        Err(err) => {
            analysis.diagnostics = syntax_to_diagnostics(err, &source);
        }
    }

    let mut index = DefIndex {
        doc_by_target_line,
        use_import_syms: meta.use_import_syms.clone(),
        side_table,
        ..DefIndex::default()
    };
    index_sibling_module_defs(&sst, &source, &meta.symbol_names, &env_schemes, &mut index);
    collect_defs_and_symbols(
        &sst,
        true,
        None,
        &source,
        &meta.symbol_names,
        &env_schemes,
        &mut index,
        &mut analysis.symbols,
        &mut analysis.definitions,
    );
    analysis
        .symbols
        .sort_by_key(|s| (s.range.start_byte, s.selection_range.start_byte));
    if meta.root_has_pub {
        for sym in &mut analysis.symbols {
            sym.is_public = meta.root_pub_locals.contains(&sym.name);
        }
    }

    collect_hovers_and_refs(
        &sst,
        &source,
        &meta.symbol_names,
        &env_schemes,
        &index,
        &mut analysis.hovers,
        &mut analysis.definitions,
    );
    analysis.completions = build_completion_entries(
        &analysis.symbols,
        &meta.symbol_names,
        &env_schemes,
    );
    analysis.signatures = build_signature_entries(
        &analysis.symbols,
        &meta.symbol_names,
        &env_schemes,
    );

    analysis
}


pub(super) fn is_user_span(span: &Span, user_source: &Arc<Source>) -> bool {
    Arc::ptr_eq(span.source(), user_source) && span.macro_origin().is_none()
}

fn syntax_to_diagnostics(err: &Syntax, user_source: &Arc<Source>) -> Vec<DiagnosticInfo> {
    if err.notes().is_empty() {
        return vec![DiagnosticInfo {
            message: err.reason().to_string(),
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
        }];
    }

    let mut out = Vec::with_capacity(err.notes().len());
    for note in err.notes() {
        let trace: Vec<MacroTraceFrame> = note
            .span
            .macro_trace()
            .into_iter()
            .map(|(macro_name, cs)| {
                let f = cs.format();
                MacroTraceFrame {
                    macro_name,
                    file: f.path,
                    line: f.start + 1,
                    col: f.start_col + 1,
                }
            })
            .collect();

        // Anchor the diagnostic inside the user's document even if a macro call
        // site originated there while an inner note pointed elsewhere.
        let anchor_span = if Arc::ptr_eq(note.span.source(), user_source) {
            note.span.clone()
        } else if let Some((_, cs)) = note
            .span
            .macro_trace()
            .into_iter()
            .find(|(_, cs)| Arc::ptr_eq(cs.source(), user_source))
        {
            cs
        } else {
            Span::point(user_source, 0)
        };

        let mut msg = err.reason().to_string();
        if let Some(ref hint) = note.hint {
            msg.push_str("\nnote: ");
            msg.push_str(hint);
        }
        for frame in &trace {
            msg.push_str(&format!(
                "\nnote: in expansion of macro `{}` at {}:{}:{}",
                frame.macro_name, frame.file, frame.line, frame.col
            ));
        }

        out.push(DiagnosticInfo {
            message: msg,
            range: span_to_text_range(&anchor_span),
            hint: note.hint.clone(),
            macro_trace: trace,
        });
    }
    out
}
