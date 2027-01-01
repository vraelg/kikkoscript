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
    common::{Module, Source, Span, Spanned},
    compat::*,
    compiler::{syntax::Syntax, Desugarer, Hoister, Lexer, Reader, Unifier},
    construct::token::{TokenTree, Tokens},
    prelude::{
        build_module_ast_with_options, inspect_builtin_std_tree, inspect_user_tree_with_prelude,
        match_builtin_std_source, tokens_std_needs, InspectPipelineOutput,
    },
};

pub(crate) mod docs;
mod hover;
mod kk_highlight;
mod lint;
mod quickfix;
mod semantic;
mod signature;
mod symbols;

pub use docs::{builtin_condition_hover, static_completion_entries, static_signature_entries};
pub use hover::{MAX_HOVER_ENTRY_BYTES, MAX_TOTAL_HOVER_BYTES};
pub use kk_highlight::{
    highlight_doc_line_count_within_cap, highlight_kk_ansi, highlight_kk_html,
    highlight_kk_range_semantic_tokens, kk_highlight_grammar, kk_rule_to_semantic_token,
    new_kk_highlighter, DEFAULT_HIGHLIGHT_MAX_ALLOC_BYTES, DEFAULT_HIGHLIGHT_MAX_LINE_BYTES,
    DEFAULT_HIGHLIGHT_STEP_BUDGET, KK_HIGHLIGHT_GRAMMAR_SOURCE, MAX_HIGHLIGHT_DOC_BYTES,
    MAX_HIGHLIGHT_DOC_LINES, MAX_HIGHLIGHT_RENDER_BYTES, MAX_HIGHLIGHT_SEMANTIC_TOKENS,
};
pub(crate) use kk_highlight::{
    highlight_kk_ansi_with_shared_budget, push_sanitized_terminal_text,
};
pub use lint::lint_module_with_prelude;
pub use quickfix::{QuickFix, QuickFixEdit};
pub use semantic::{
    encode_semantic_tokens, encode_semantic_tokens_range, SemanticTokenInfo,
    SEMANTIC_TOKEN_MODIFIERS, SEMANTIC_TOKEN_TYPES,
};

use docs::{
    build_completion_entries, build_signature_entries, format_sig_hover, partition_doc_comments,
};
use hover::{collect_hovers_and_refs, enforce_hover_budgets};
use lint::collect_unused_binding_warnings_for_source;
use quickfix::compute_quick_fixes;
use semantic::build_semantic_tokens;
use signature::{compute_signature_params, extract_call_context_at};
use symbols::{
    annotate_pub_exports, collect_cross_module_macro_refs, collect_defs_and_symbols,
    collect_macro_body_referenced_idents, collect_pub_decl_refs, collect_raw_macro_refs,
    extract_raw_macro_symbols, extract_raw_root_pub_entries, index_sibling_module_defs,
    record_pub_export, DefIndex,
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
    /// Explicit `@pub` export names when this public declaration is exported
    /// under at least one alias (for example `["pred"]` for
    /// `@pub { mk-pred as pred }`, or `["dual", "dual-alias"]` for
    /// `@pub { dual, dual as dual-alias }`).
    ///
    /// Empty when `is_public == false` or when exported strictly under its own
    /// local `name` (zero allocation on the common path).
    pub exported_names: Vec<String>,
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

/// Fine-grained semantic classification tag shared by semantic tokens and
/// rename validation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SymbolKindTag {
    Value,
    Function,
    Parameter,
    Mutable,
    Module,
    Type,
    Record,
    Trait,
    Effect,
    Constructor,
    Macro,
    Field,
}

impl SymbolKindTag {
    /// Returns `true` for capitalized KikkoScript namespace symbols (`Type`,
    /// `Record`, `Trait`, `Effect`, `Constructor`).
    pub fn expects_capitalized(self) -> bool {
        matches!(
            self,
            SymbolKindTag::Type
                | SymbolKindTag::Record
                | SymbolKindTag::Trait
                | SymbolKindTag::Effect
                | SymbolKindTag::Constructor
        )
    }
}

/// Canonical identity for a renameable symbol across single-file and
/// workspace-wide rename operations.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum SymbolTargetKey {
    /// Lexical local symbol defined inside the active document (`UniqueSymbol` raw id).
    Local(usize),
    /// File-anchored declaration `(canonical_path, def_start_byte, def_end_byte)`.
    /// Matches references across sibling files pointing to the exact same definition.
    Anchored {
        path: String,
        start_byte: usize,
        end_byte: usize,
    },
}

/// Syntactic role of a [`SymbolOccurrence`] used to produce valid edits during rename.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OccurrenceRole {
    Declaration,
    Reference,
    /// Record pattern field punning (`User { age }`) -> renaming local binding
    /// expands to `age = <new_name>` so the record field name stays intact.
    PunnedFieldPat,
    /// Record literal field punning (`User { age }`) -> renaming local variable
    /// expands to `age = <new_name>` so the record field name stays intact.
    PunnedFieldVal,
    /// Unaliased `use mod.{ name }` import item.
    UseImport,
    /// Original exported name in `use mod.{ orig as alias }`.
    UseImportSource,
    /// Local alias in `use mod.{ orig as alias }`.
    UseImportAlias,
    /// Qualified module member projection (`mod.member`).
    ModuleMember,
}

/// A resolved identifier/type/trait/macro occurrence recorded during static
/// inspection for semantic highlighting and lexical/workspace rename.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymbolOccurrence {
    pub key: SymbolTargetKey,
    pub name: String,
    pub range: TextRange,
    pub role: OccurrenceRole,
    pub kind: SymbolKindTag,
    pub is_exported: bool,
    pub is_builtin: bool,
    pub target_path: Option<String>,
    pub target_range: Option<TextRange>,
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
    pub semantic_tokens: Vec<SemanticTokenInfo>,
    pub occurrences: Vec<SymbolOccurrence>,
    pub document_type: Option<String>,
    /// `true` when lexing failed and `semantic_tokens` was populated by the
    /// resilient KK-in-KK highlight grammar fallback.
    pub lex_failed: bool,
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

    /// Returns the narrowest [`SymbolOccurrence`] covering 0-based `(line, col_utf16)`.
    pub fn occurrence_at(&self, line: usize, col_utf16: usize) -> Option<&SymbolOccurrence> {
        self.occurrences
            .iter()
            .filter(|o| o.range.contains_pos(line, col_utf16))
            .min_by_key(|o| o.range.byte_len())
    }

    /// Encodes [`Self::semantic_tokens`] as an LSP 3.16 relative integer array.
    pub fn encode_semantic_tokens(&self) -> Vec<u32> {
        encode_semantic_tokens(&self.semantic_tokens)
    }

    /// Filters [`Self::semantic_tokens`] overlapping `start_line..=end_line`
    /// and encodes them as an LSP 3.17 `semanticTokens/range` integer array.
    pub fn encode_semantic_tokens_range(&self, start_line: u32, end_line: u32) -> Vec<u32> {
        encode_semantic_tokens_range(&self.semantic_tokens, start_line, end_line)
    }

    /// Computes ready-to-apply quick-fix code actions for diagnostics and
    /// warnings overlapping `selection` in `text`.
    pub fn quick_fixes_for_range(&self, text: &str, selection: TextRange) -> Vec<QuickFix> {
        compute_quick_fixes(self, text, selection)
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

struct PreparedDocument {
    analysis: DocumentAnalysis,
    doc_by_target_line: HashMap<usize, String>,
    raw_tokens: Spanned<Tokens>,
    user_tree: Spanned<TokenTree>,
    self_path: String,
    macro_referenced_names: HashSet<String>,
    raw_root_pub_entries: Vec<(String, String)>,
    macro_def_map: HashMap<String, (TextRange, Option<String>, Option<String>)>,
}

fn prepare_document_analysis(
    source: &Arc<Source>,
    eager_lex_fallback_tokens: bool,
) -> Result<PreparedDocument, Box<DocumentAnalysis>> {
    let mut analysis = DocumentAnalysis::default();

    // Extract `;;;` / `;;;;` doc-comment blocks up front so both module docs and
    // declaration-attached docs are available even if later phases fail.
    let (module_doc, doc_by_target_line) = partition_doc_comments(&source.contents);
    analysis.module_doc = module_doc;

    let tokens = match Lexer::lex(Arc::clone(source)) {
        Ok(toks) => toks,
        Err(err) => {
            analysis.lex_failed = true;
            analysis.diagnostics = syntax_to_diagnostics(&err, source);
            analysis.completions = static_completion_entries();
            analysis.signatures = static_signature_entries();
            if eager_lex_fallback_tokens {
                if let Some(line_count) = highlight_doc_line_count_within_cap(&source.contents) {
                    analysis.semantic_tokens =
                        highlight_kk_range_semantic_tokens(&source.contents, 0, line_count, None);
                }
            }
            return Err(Box::new(analysis));
        }
    };
    let raw_tokens = tokens.clone();

    let user_tree = match Reader::read(tokens) {
        Ok(tree) => tree,
        Err(err) => {
            analysis.diagnostics = syntax_to_diagnostics(&err, source);
            analysis.completions = static_completion_entries();
            analysis.signatures = static_signature_entries();
            analysis.semantic_tokens = build_semantic_tokens(source, &raw_tokens, &[]);
            return Err(Box::new(analysis));
        }
    };

    let self_path = source.path_display();

    // Collect `macro name = ...` symbols and call-site links before macro
    // expansion strips macro declarations from the AST.
    let macro_referenced_names = collect_macro_body_referenced_idents(&user_tree);
    let raw_root_pub_entries = extract_raw_root_pub_entries(&user_tree);
    let (macro_symbols, macro_defs) =
        extract_raw_macro_symbols(&user_tree, source, &doc_by_target_line);
    analysis.symbols.extend(macro_symbols);
    let mut macro_def_map: HashMap<String, (TextRange, Option<String>, Option<String>)> =
        HashMap::new();
    for (mname, mrange, mdoc) in &macro_defs {
        macro_def_map.insert(mname.clone(), (*mrange, None, mdoc.clone()));
        analysis.hovers.push(HoverEntry {
            range: *mrange,
            contents: format_sig_hover(mname, "macro", mdoc.as_deref()),
        });
        analysis.occurrences.push(SymbolOccurrence {
            key: SymbolTargetKey::Anchored {
                path: self_path.clone(),
                start_byte: mrange.start_byte,
                end_byte: mrange.end_byte,
            },
            name: mname.clone(),
            range: *mrange,
            role: OccurrenceRole::Declaration,
            kind: SymbolKindTag::Macro,
            is_exported: true,
            is_builtin: false,
            target_path: None,
            target_range: Some(*mrange),
        });
    }

    Ok(PreparedDocument {
        analysis,
        doc_by_target_line,
        raw_tokens,
        user_tree,
        self_path,
        macro_referenced_names,
        raw_root_pub_entries,
        macro_def_map,
    })
}

fn finish_pipeline_error(
    mut analysis: DocumentAnalysis,
    err: &Syntax,
    source: &Arc<Source>,
    raw_tokens: &Spanned<Tokens>,
) -> DocumentAnalysis {
    enforce_hover_budgets(&mut analysis.hovers);
    analysis.diagnostics = syntax_to_diagnostics(err, source);
    analysis.completions = static_completion_entries();
    analysis.signatures = static_signature_entries();
    analysis.semantic_tokens = build_semantic_tokens(source, raw_tokens, &analysis.occurrences);
    analysis
}

fn finish_document_analysis(
    prepared: PreparedDocument,
    source: &Arc<Source>,
    pipeline: InspectPipelineOutput,
    index_siblings: bool,
) -> DocumentAnalysis {
    let PreparedDocument {
        mut analysis,
        doc_by_target_line,
        raw_tokens,
        self_path,
        macro_referenced_names,
        raw_root_pub_entries,
        macro_def_map,
        ..
    } = prepared;

    match &pipeline.result {
        Ok(inferred) => {
            analysis.document_type = Some(docs::format_user_inferred(inferred));
            analysis.warnings = collect_unused_binding_warnings_for_source(
                &pipeline.sst,
                source,
                &pipeline.meta,
                &macro_referenced_names,
            );
        }
        Err(err) => {
            analysis.diagnostics = syntax_to_diagnostics(err, source);
        }
    }

    let root_pub_aliased_only_locals =
        compute_aliased_only_pub_locals(&pipeline.meta.root_pub_entry_spans);
    let mut index = DefIndex {
        self_path,
        doc_by_target_line,
        use_import_syms: pipeline.meta.use_import_syms.clone(),
        pub_use_import_syms: pipeline.meta.pub_use_import_syms.clone(),
        mut_syms: pipeline.meta.mutable_symbols.clone(),
        root_has_pub: pipeline.meta.root_has_pub,
        root_pub_locals: pipeline.meta.root_pub_locals.clone(),
        root_pub_aliased_only_locals,
        pub_decls: vec![(None, pipeline.meta.root_pub_entry_spans.clone())],
        side_table: pipeline.side_table,
        ..DefIndex::default()
    };
    if index_siblings {
        index_sibling_module_defs(
            &pipeline.sst,
            source,
            &pipeline.meta.symbol_names,
            &pipeline.env_schemes,
            &mut index,
        );
    }
    collect_defs_and_symbols(
        &pipeline.sst,
        true,
        None,
        source,
        Some(&raw_tokens.item),
        &pipeline.meta.symbol_names,
        &pipeline.env_schemes,
        &mut index,
        &mut analysis.symbols,
        &mut analysis.definitions,
        &mut analysis.hovers,
        &mut analysis.occurrences,
    );
    collect_pub_decl_refs(
        source,
        &pipeline.meta.symbol_names,
        &macro_def_map,
        &index,
        &mut analysis.definitions,
        &mut analysis.occurrences,
    );
    // Keep document symbols in source order (merging macros and declarations cleanly).
    analysis
        .symbols
        .sort_by_key(|s| (s.range.start_byte, s.selection_range.start_byte));
    if pipeline.meta.root_has_pub {
        let mut exports_by_local: HashMap<&str, Vec<&str>> = HashMap::new();
        let mut seen_exports: HashSet<(&str, &str)> = HashSet::new();
        for (local, exported) in &pipeline.meta.root_pub_entry_spans {
            record_pub_export(
                &mut exports_by_local,
                &mut seen_exports,
                local.item.as_str(),
                exported.item.as_str(),
            );
        }
        let has_macros = analysis
            .symbols
            .iter()
            .any(|s| s.kind == DocumentSymbolKind::Macro);
        let macro_exports_by_local = if has_macros {
            let mut map: HashMap<&str, Vec<&str>> = HashMap::new();
            let mut seen_macro: HashSet<(&str, &str)> = HashSet::new();
            for (local, exported) in &raw_root_pub_entries {
                record_pub_export(
                    &mut map,
                    &mut seen_macro,
                    local.as_str(),
                    exported.as_str(),
                );
            }
            Some(map)
        } else {
            None
        };
        annotate_pub_exports(
            &mut analysis.symbols,
            &exports_by_local,
            macro_exports_by_local.as_ref(),
            &mut index.used_export_alias_bytes,
        );
    }

    collect_hovers_and_refs(
        &pipeline.sst,
        source,
        &pipeline.meta.symbol_names,
        &pipeline.env_schemes,
        &index,
        &mut analysis.hovers,
        &mut analysis.definitions,
        &mut analysis.occurrences,
    );
    analysis.semantic_tokens =
        build_semantic_tokens(source, &raw_tokens, &analysis.occurrences);
    analysis.completions = build_completion_entries(
        &analysis.symbols,
        &pipeline.meta.symbol_names,
        &pipeline.env_schemes,
        &index,
        pipeline.prelude_iface.as_deref(),
        &pipeline.std_mods,
    );
    analysis.signatures = build_signature_entries(
        &analysis.symbols,
        &pipeline.meta.symbol_names,
        &pipeline.env_schemes,
        &index,
        pipeline.prelude_iface.as_deref(),
        &pipeline.std_mods,
    );

    analysis
}

/// Analyzes a single KikkoScript [`Source`] document against the standard
/// prelude, returning diagnostics, document symbols, `;;` doc comments, hover
/// signatures, go-to-definition links, completions, and signature help index.
pub fn analyze_document(source: Arc<Source>) -> DocumentAnalysis {
    analyze_document_with_options(source, true)
}

/// Analyzes a single KikkoScript [`Source`] document against the standard
/// prelude, optionally skipping eager full-file `KK-Highlight` semantic-token
/// fallback on lex failure (for callers such as `kk lsp` that serve broken-buffer
/// tokens incrementally from a cached per-document [`crate::IncrementalHighlighter`]).
pub fn analyze_document_with_options(
    source: Arc<Source>,
    eager_lex_fallback_tokens: bool,
) -> DocumentAnalysis {
    // Authenticate exact built-in stdlib sources (`prelude.kk`, `std-*.kk`) so
    // `kk doc` and `kk lsp` analyze them with their real internal dependencies
    // without ever granting privileges to modified/untrusted user files.
    let (source, builtin_std_match) = match match_builtin_std_source(&source) {
        Some((auth_src, which)) => (auth_src, Some(which)),
        None => (source, None),
    };

    let mut prepared = match prepare_document_analysis(&source, eager_lex_fallback_tokens) {
        Ok(p) => p,
        Err(analysis) => return *analysis,
    };
    let std_needs = tokens_std_needs(&prepared.raw_tokens);
    if !prepared.macro_def_map.is_empty() {
        collect_raw_macro_refs(
            &prepared.user_tree,
            &source,
            &prepared.self_path,
            &prepared.macro_def_map,
            &mut prepared.analysis.hovers,
            &mut prepared.analysis.definitions,
            &mut prepared.analysis.occurrences,
        );
    }

    let user_tree = core::mem::replace(
        &mut prepared.user_tree,
        Spanned::new(TokenTree::Block(Vec::new()), Span::point(&source, 0)),
    );
    let pipeline_res = match builtin_std_match {
        Some(which) => inspect_builtin_std_tree(user_tree, which),
        None => inspect_user_tree_with_prelude(user_tree, std_needs),
    };
    let pipeline = match pipeline_res {
        Ok(out) => out,
        Err(err) => {
            return finish_pipeline_error(prepared.analysis, &err, &source, &prepared.raw_tokens);
        }
    };

    finish_document_analysis(prepared, &source, pipeline, false)
}

/// Analyzes the root [`Source`] of a multi-file [`Module`] tree with all
/// sibling/child modules in scope, resolving cross-module `use` imports,
/// hover signatures, and cross-file go-to-definition links.
pub fn analyze_module_document(module: &Module) -> DocumentAnalysis {
    analyze_module_document_with_options(module, true)
}

/// Multi-file variant of [`analyze_document_with_options`].
pub fn analyze_module_document_with_options(
    module: &Module,
    eager_lex_fallback_tokens: bool,
) -> DocumentAnalysis {
    if module.children().is_empty() {
        return analyze_document_with_options(
            Arc::clone(module.source()),
            eager_lex_fallback_tokens,
        );
    }
    let source = Arc::clone(module.source());
    let mut prepared = match prepare_document_analysis(&source, eager_lex_fallback_tokens) {
        Ok(p) => p,
        Err(analysis) => return *analysis,
    };

    // Index macro definitions from sibling modules for cross-module `use m.{ mac }`
    // and `m.mac` go-to-definition / hover / rename before macro expansion runs.
    let mut sibling_macros: HashMap<(String, String), (TextRange, String, Option<String>)> =
        HashMap::new();
    for child in module.children() {
        let Some(mod_name) = child.name() else {
            continue;
        };
        let child_src = child.source();
        let child_path = child_src.path_display();
        let (_, child_docs) = partition_doc_comments(&child_src.contents);
        if let Ok(ctoks) = Lexer::lex(Arc::clone(child_src)) {
            if let Ok(ctree) = Reader::read(ctoks) {
                let (_, cdefs) = extract_raw_macro_symbols(&ctree, child_src, &child_docs);
                for (mname, mrange, mdoc) in cdefs {
                    sibling_macros.insert(
                        (mod_name.clone(), mname),
                        (mrange, child_path.clone(), mdoc),
                    );
                }
            }
        }
    }
    if !sibling_macros.is_empty() {
        collect_cross_module_macro_refs(
            &prepared.user_tree,
            &source,
            &sibling_macros,
            &mut prepared.macro_def_map,
            &mut prepared.analysis.hovers,
            &mut prepared.analysis.definitions,
            &mut prepared.analysis.occurrences,
        );
    }
    if !prepared.macro_def_map.is_empty() {
        collect_raw_macro_refs(
            &prepared.user_tree,
            &source,
            &prepared.self_path,
            &prepared.macro_def_map,
            &mut prepared.analysis.hovers,
            &mut prepared.analysis.definitions,
            &mut prepared.analysis.occurrences,
        );
    }

    let pipeline_res = (|| -> Result<InspectPipelineOutput, Syntax> {
        let (ast, symbols) = build_module_ast_with_options(module, true, &[])?;
        let cst = Desugarer::desugar(ast)?;
        let (sst, _scope, meta) = Hoister::hoist_with_meta(cst, symbols)?;
        let (result, env_schemes, side_table) = Unifier::check_for_inspect(&sst, &meta);
        Ok(InspectPipelineOutput {
            sst,
            meta,
            env_schemes,
            side_table,
            result,
            prelude_iface: Some(crate::prelude::cached_prelude_interface()),
            std_mods: crate::prelude::cached_std_modules(crate::prelude::module_std_needs(module)),
        })
    })();
    let pipeline = match pipeline_res {
        Ok(out) => out,
        Err(err) => {
            return finish_pipeline_error(prepared.analysis, &err, &source, &prepared.raw_tokens);
        }
    };

    finish_document_analysis(prepared, &source, pipeline, true)
}


pub(super) fn is_user_span(span: &Span, user_source: &Arc<Source>) -> bool {
    Arc::ptr_eq(span.source(), user_source) && span.macro_origin().is_none()
}

/// Returns the set of top-level local names that appear in `@pub { ... }` ONLY
/// under an alias (`local as exported` with `local != exported`), never unaliased.
fn compute_aliased_only_pub_locals(
    entries: &[(crate::common::Spanned<String>, crate::common::Spanned<String>)],
) -> HashSet<String> {
    let mut aliased: HashSet<String> = HashSet::new();
    let mut unaliased: HashSet<String> = HashSet::new();
    for (local, exported) in entries {
        if local.item == exported.item {
            unaliased.insert(local.item.clone());
        } else {
            aliased.insert(local.item.clone());
        }
    }
    aliased.retain(|n| !unaliased.contains(n));
    aliased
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
