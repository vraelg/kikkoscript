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
    common::{
        data::Builtin,
        span::Span,
        ty::{FieldRow, Scheme, Ty},
        Module, Source, Spanned,
    },
    compat::*,
    compiler::{syntax::Syntax, Desugarer, Hoister, Lexer, Reader, Unifier},
    construct::{
        symbol::UniqueSymbol,
        token::TokenTree,
        tree::{Base, HandleArmMatch, Pattern, TypeDeclBody, TypeExpr, SST},
    },
    doctest::extract_kk_doc_blocks,
    prelude::{
        build_module_ast_with_options, inspect_user_tree_with_prelude, is_std_source_path,
        tokens_std_needs,
    },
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

    // Collect `@pub { ... }` / `@pub use ...` directives before macro expansion
    // so unused-variable linting treats `@pub`-exported top-level bindings as live.
    let (doc_has_pub, doc_pub_locals) = extract_raw_top_level_pub(&user_tree);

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
            analysis.warnings = collect_unused_binding_warnings_for_source(
                &pipeline.sst,
                &source,
                &pipeline.meta.symbol_names,
                doc_has_pub,
                &doc_pub_locals,
            );
        }
        Err(err) => {
            analysis.diagnostics = syntax_to_diagnostics(err, &source);
        }
    }

    let mut index = DefIndex {
        doc_by_target_line,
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
    if doc_has_pub {
        for sym in &mut analysis.symbols {
            sym.is_public = doc_pub_locals.contains(&sym.name);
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

    let (doc_has_pub, doc_pub_locals) = extract_raw_top_level_pub(&user_tree);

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

    let (result, env_schemes) = Unifier::check_for_inspect(&sst, &meta);
    match &result {
        Ok(inferred) => {
            analysis.document_type = Some(inferred.to_string());
            analysis.warnings = collect_unused_binding_warnings_for_source(
                &sst,
                &source,
                &meta.symbol_names,
                doc_has_pub,
                &doc_pub_locals,
            );
        }
        Err(err) => {
            analysis.diagnostics = syntax_to_diagnostics(err, &source);
        }
    }

    let mut index = DefIndex {
        doc_by_target_line,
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
    if doc_has_pub {
        for sym in &mut analysis.symbols {
            sym.is_public = doc_pub_locals.contains(&sym.name);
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

/// Built-in conditions and standard restarts cataloged for LSP hover and
/// completion. Entries are `(name, kind, payload_sig, doc_summary)`.
const BUILTIN_CONDITION_DOCS: &[(&str, CompletionKind, &str, &str)] = &[
    (
        ":std/contract-failed",
        CompletionKind::Condition,
        ":std/contract-failed (Contract-Fail { contract :: String, value :: a })",
        "Raised when a `where` boundary contract fails. Offers restart `:use-value`.",
    ),
    (
        ":std/empty-list",
        CompletionKind::Condition,
        ":std/empty-list (Op-Cond { op :: String, message :: String })",
        "Raised by `first` or `rest` on an empty list `[]`. Offers restart `:use-value`.",
    ),
    (
        ":std/index-out-of-bounds",
        CompletionKind::Condition,
        ":std/index-out-of-bounds (Index-Cond { index :: Int, message :: String })",
        "Raised by `nth`, `bytes-set`, or `f64-set` when an index is out of bounds. `nth` offers restart `:use-value`.",
    ),
    (
        ":std/unwrap-none",
        CompletionKind::Condition,
        ":std/unwrap-none (Cond-Msg { message :: String })",
        "Raised by `unwrap None`. Offers restart `:use-value`.",
    ),
    (
        ":std/unwrap-err",
        CompletionKind::Condition,
        ":std/unwrap-err (Unwrap-Err-Cond { error :: e, message :: String })",
        "Raised by `unwrap (Err reason)`. Offers restart `:use-value`.",
    ),
    (
        ":std/assertion-failed",
        CompletionKind::Condition,
        ":std/assertion-failed (Cond-Msg { message :: String } | Assert-Eq-Cond { message :: String, actual :: a, expected :: b })",
        "Raised by `assert`, `assert-eq`, or `assert-raises` on test failure. Offers restart `:continue`.",
    ),
    (
        ":std/zero-div",
        CompletionKind::Condition,
        ":std/zero-div { op :: String, message :: String }",
        "Raised on division or remainder by zero, or `rat n 0`.",
    ),
    (
        ":std/arithmetic-overflow",
        CompletionKind::Condition,
        ":std/arithmetic-overflow { op :: String, message :: String }",
        "Raised when exact `Rat` numerator or denominator exceeds signed 64-bit `Int` range.",
    ),
    (
        ":std/invalid-float",
        CompletionKind::Condition,
        ":std/invalid-float { op :: String, message :: String }",
        "Raised by `floor`, `ceil`, `round`, or `float-to-int` on NaN, Infinity, or out-of-range floats.",
    ),
    (
        ":std/invalid-byte",
        CompletionKind::Condition,
        ":std/invalid-byte { op :: String, message :: String }",
        "Raised by `bytes-from-list`, `bytes-set`, or `bytes-push` for integers outside `0..=255`.",
    ),
    (
        ":std/invalid-range",
        CompletionKind::Condition,
        ":std/invalid-range { op :: String, message :: String }",
        "Raised by `bytes-write-u32-be` when an integer is outside `0..=4294967295`.",
    ),
    (
        ":std/invalid-length",
        CompletionKind::Condition,
        ":std/invalid-length { op :: String, message :: String }",
        "Raised by `f64-zeros` on negative or oversized length.",
    ),
    (
        ":std/length-mismatch",
        CompletionKind::Condition,
        ":std/length-mismatch { op :: String, message :: String }",
        "Raised by `bytes-xor`, `f64-dot`, or `f64-add` when operand lengths differ.",
    ),
    (
        ":std/match-fail",
        CompletionKind::Condition,
        ":std/match-fail { message :: String }",
        "Raised when a refutable pattern match fails at runtime.",
    ),
    (
        ":std/missing-field",
        CompletionKind::Condition,
        ":std/missing-field { field :: String, message :: String }",
        "Raised when a record projection encounters a missing field at runtime.",
    ),
    (
        ":std/grammar-error",
        CompletionKind::Condition,
        ":std/grammar-error { op :: String, message :: String }",
        "Raised by `grammar-parse*` on a missing rule name or exceeded rule recursion depth.",
    ),
    (
        ":std/grammar-left-recursion",
        CompletionKind::Condition,
        ":std/grammar-left-recursion { op :: String, message :: String }",
        "Raised by `grammar-parse*` when a grammar contains a left-recursive rule cycle.",
    ),
    (
        ":std/scope-deadlock",
        CompletionKind::Condition,
        ":std/scope-deadlock (Cond-Msg { message :: String })",
        "Raised by `std.concurrency.scope` when all runnable tasks are blocked on mutual `await` or empty queues.",
    ),
    (
        ":std/scope-aborted",
        CompletionKind::Condition,
        ":std/scope-aborted (Cond-Msg { message :: String })",
        "Raised inside `std.concurrency.scope` when a sibling task aborts.",
    ),
    (
        ":std/task-cancelled",
        CompletionKind::Condition,
        ":std/task-cancelled ()",
        "Raised when awaiting a cancelled task or when all branches of `race` are cancelled.",
    ),
    (
        ":std/queue-closed",
        CompletionKind::Condition,
        ":std/queue-closed (Cond-Msg { message :: String })",
        "Raised when calling `q.send` on a closed `std.concurrency.make-queue`.",
    ),
    (
        ":use-value",
        CompletionKind::Restart,
        ":use-value replacement",
        "Standard keyword restart offered by `where` contracts, `first`, `rest`, `nth`, and `unwrap` to substitute a recovery value without unwinding.",
    ),
    (
        ":skip",
        CompletionKind::Restart,
        ":skip ()",
        "Standard keyword restart convention to skip a failing item and continue.",
    ),
    (
        ":continue",
        CompletionKind::Restart,
        ":continue ()",
        "Standard keyword restart offered by `assert` and `assert-eq` to continue past a failing check.",
    ),
];

/// Returns formatted Markdown hover documentation for a built-in condition or
/// standard restart keyword (`:std/contract-failed`, `:std/empty-list`,
/// `:use-value`, etc.).
pub fn builtin_condition_hover(name: &str) -> Option<String> {
    BUILTIN_CONDITION_DOCS.iter().find_map(|(n, kind, sig, doc)| {
        if *n == name {
            let tag = match kind {
                CompletionKind::Restart => "standard restart",
                _ => "built-in condition",
            };
            Some(format!("```kk\n{}\n```\n\n*{}*: {}", sig, tag, doc))
        } else {
            None
        }
    })
}

const PUBLIC_BUILTIN_NAMES: &[&str] = &[
    "map-empty", "map-from", "map-get", "map-assoc", "map-dissoc", "map-merge", "map-has",
    "map-count", "map-keys", "map-vals", "map-entries", "set-empty", "set-from", "set-conj",
    "set-disj", "set-has", "set-count", "set-union", "set-intersect", "set-diff", "set-to-list",
    "str-len", "str-split", "str-join", "str-trim", "str-contains", "str-starts-with",
    "str-ends-with", "str-compare", "str-replace", "str-upper", "str-lower", "str-chars",
    "str-bytes", "str-scalars", "str-graphemes", "str-slice", "str-byte-slice", "to-string",
    "abs", "min", "max", "clamp", "floor", "ceil", "round", "sqrt", "exp", "ln", "sin", "cos",
    "tan", "int-to-float", "float-to-int", "parse-int", "parse-float", "bit-and", "bit-or",
    "bit-xor", "bit-not", "bit-shl", "bit-shr", "record-keys", "record-has", "record-to-map",
    "rat", "rat-from-int", "rat-num", "rat-den", "rat-to-float", "bytes-empty", "bytes-from-list",
    "bytes-to-list", "bytes-from-str", "bytes-to-str", "bytes-len", "bytes-get", "bytes-set",
    "bytes-push", "bytes-slice", "bytes-xor", "bytes-to-hex", "bytes-from-hex",
    "bytes-read-u32-be", "bytes-write-u32-be", "bytes-read-u64-be", "bytes-write-u64-be",
    "sha256-bytes", "sha256-hex", "f64-zeros", "f64-from-list", "f64-to-list", "f64-len",
    "f64-get", "f64-set", "f64-push", "f64-slice", "f64-sum", "f64-dot", "f64-add", "f64-scale",
    "list-reverse", "u64-add", "u64-sub", "u64-mul", "u64-div", "u64-rem", "u64-lt", "u64-le",
    "u64-shr", "u64-rotl", "u64-rotr", "u64-to-string", "regex-match", "regex-find-all",
    "regex-replace", "grammar-parse", "grammar-parse-tree", "grammar-parse-result",
    "grammar-parse-spans", "grammar-parse-opts", "grammar-parse-spans-opts", "grammar-trace",
    "is-unit", "is-int", "is-float", "is-rat", "is-bool", "is-string", "is-list", "is-record",
    "is-map", "is-set", "is-bytes", "is-f64-array", "is-regex", "is-keyword", "keyword-name",
    "keyword-ns",
];

/// Returns static completion candidates for built-in conditions, restarts,
/// keywords, and VM primitives (used even when a document fails to parse).
pub fn static_completion_entries() -> Vec<CompletionEntry> {
    let mut out = Vec::new();
    for &(name, kind, sig, doc) in BUILTIN_CONDITION_DOCS {
        out.push(CompletionEntry {
            label: name.to_string(),
            kind,
            detail: Some(sig.to_string()),
            documentation: Some(format!("```kk\n{}\n```\n\n{}", sig, doc)),
        });
    }
    for &bname in PUBLIC_BUILTIN_NAMES {
        if let Some(b) = Builtin::from_name(bname) {
            let sig = Unifier::builtin_signature(b);
            out.push(CompletionEntry {
                label: bname.to_string(),
                kind: CompletionKind::Function,
                detail: Some(sig.clone()),
                documentation: Some(format!(
                    "```kk\n{} :: {}\n```\n\nBuilt-in VM primitive.",
                    bname, sig
                )),
            });
        }
    }
    for kw in [
        "if", "then", "else", "match", "type", "record", "opaque", "trait", "impl", "for", "where",
        "effect", "can", "on-restart", "on-raise", "on-warn", "on-effect", "handle", "handler",
        "restart", "raise", "warn", "defer", "do", "end", "mod", "use", "as", "@pub", "mut",
        "macro", "quote", "grammar", "include",
    ] {
        out.push(CompletionEntry {
            label: kw.to_string(),
            kind: CompletionKind::Keyword,
            detail: Some("keyword".to_string()),
            documentation: None,
        });
    }
    out
}

/// Returns static signature entries for built-in VM primitives, conditions, and
/// standard restarts.
pub fn static_signature_entries() -> Vec<SignatureEntry> {
    let mut out = Vec::new();
    for &(name, _, sig, doc) in BUILTIN_CONDITION_DOCS {
        out.push(SignatureEntry {
            name: name.to_string(),
            signature: sig.to_string(),
            documentation: Some(doc.to_string()),
        });
    }
    for &bname in PUBLIC_BUILTIN_NAMES {
        if let Some(b) = Builtin::from_name(bname) {
            out.push(SignatureEntry {
                name: bname.to_string(),
                signature: Unifier::builtin_signature(b),
                documentation: Some("Built-in VM primitive.".to_string()),
            });
        }
    }
    out
}

fn strip_synthetic_fields(ty: &Ty) -> Ty {
    match ty {
        Ty::Record(row) => {
            let (fields, tail) = row.flatten();
            let cleaned: BTreeMap<String, Ty> = fields
                .into_iter()
                .filter(|(k, _)| !k.starts_with("__"))
                .map(|(k, v)| (k, strip_synthetic_fields(&v)))
                .collect();
            Ty::Record(FieldRow::from_fields(cleaned, tail))
        }
        other => other.clone(),
    }
}

fn format_user_scheme(scheme: &Scheme) -> String {
    if matches!(scheme.ty, Ty::Record(_)) {
        let mut cleaned = scheme.clone();
        cleaned.ty = strip_synthetic_fields(&scheme.ty);
        cleaned.to_string()
    } else {
        scheme.to_string()
    }
}

fn format_sig_hover(name: &str, detail: &str, doc: Option<&str>) -> String {
    let header = if detail == "macro"
        || detail.starts_with("type ")
        || detail.starts_with("opaque type ")
        || detail.starts_with("record ")
        || detail.starts_with("opaque record ")
        || detail.starts_with("trait ")
    {
        if detail == "macro" {
            format!("```kk\nmacro {}\n```", name)
        } else {
            format!("```kk\n{}\n```", detail)
        }
    } else {
        format!("```kk\n{} :: {}\n```", name, detail)
    };
    match doc {
        Some(d) if !d.is_empty() => format!("{}\n\n{}", header, d),
        _ => header,
    }
}

fn build_completion_entries(
    doc_symbols: &[DocumentSymbolInfo],
    names: &HashMap<UniqueSymbol, String>,
    schemes: &HashMap<UniqueSymbol, Scheme>,
) -> Vec<CompletionEntry> {
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut out = Vec::new();

    for sym in doc_symbols {
        if seen.insert(sym.name.clone()) {
            let kind = match sym.kind {
                DocumentSymbolKind::Function | DocumentSymbolKind::Macro => CompletionKind::Function,
                DocumentSymbolKind::Type | DocumentSymbolKind::Trait => CompletionKind::Type,
                _ => CompletionKind::Variable,
            };
            let documentation = match (&sym.detail, &sym.doc) {
                (Some(d), doc) => Some(format_sig_hover(&sym.name, d, doc.as_deref())),
                (None, Some(doc)) => Some(doc.clone()),
                (None, None) => None,
            };
            out.push(CompletionEntry {
                label: sym.name.clone(),
                kind,
                detail: sym.detail.clone(),
                documentation,
            });
        }
    }

    // Prelude & in-scope inferred bindings.
    let mut named_schemes: Vec<(&String, &Scheme)> = names
        .iter()
        .filter_map(|(id, name)| {
            if name.starts_with("__") || name.contains('#') {
                None
            } else {
                schemes.get(id).map(|s| (name, s))
            }
        })
        .collect();
    named_schemes.sort_by(|a, b| a.0.cmp(b.0));
    for (name, scheme) in named_schemes {
        if seen.insert(name.clone()) {
            let ty_str = format_user_scheme(scheme);
            let kind = if ty_str.contains("->") {
                CompletionKind::Function
            } else {
                CompletionKind::Variable
            };
            out.push(CompletionEntry {
                label: name.clone(),
                kind,
                detail: Some(ty_str.clone()),
                documentation: Some(format!("```kk\n{} :: {}\n```", name, ty_str)),
            });
        }
    }

    for entry in static_completion_entries() {
        if seen.insert(entry.label.clone()) {
            out.push(entry);
        }
    }

    out
}

fn push_symbol_signatures(
    prefix: Option<&str>,
    syms: &[DocumentSymbolInfo],
    seen: &mut BTreeSet<String>,
    out: &mut Vec<SignatureEntry>,
) {
    for sym in syms {
        let full_name = match prefix {
            Some(p) => format!("{}.{}", p, sym.name),
            None => sym.name.clone(),
        };
        if let Some(ref detail) = sym.detail {
            let is_callable = matches!(
                sym.kind,
                DocumentSymbolKind::Function | DocumentSymbolKind::Effect
            ) || detail.contains("->");
            if is_callable && seen.insert(full_name.clone()) {
                out.push(SignatureEntry {
                    name: full_name.clone(),
                    signature: detail.clone(),
                    documentation: sym.doc.clone(),
                });
            }
        }
        if !sym.children.is_empty() {
            let child_prefix = if sym.kind == DocumentSymbolKind::Module {
                Some(full_name.as_str())
            } else {
                None
            };
            push_symbol_signatures(child_prefix, &sym.children, seen, out);
        }
    }
}

fn build_signature_entries(
    doc_symbols: &[DocumentSymbolInfo],
    names: &HashMap<UniqueSymbol, String>,
    schemes: &HashMap<UniqueSymbol, Scheme>,
) -> Vec<SignatureEntry> {
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut out = Vec::new();

    push_symbol_signatures(None, doc_symbols, &mut seen, &mut out);

    // Prelude & in-scope callable schemes.
    let mut named_schemes: Vec<(&String, &Scheme)> = names
        .iter()
        .filter_map(|(id, name)| {
            if name.starts_with("__") || name.contains('#') {
                None
            } else {
                schemes.get(id).map(|s| (name, s))
            }
        })
        .collect();
    named_schemes.sort_by(|a, b| a.0.cmp(b.0));
    for (name, scheme) in named_schemes {
        let sig = format_user_scheme(scheme);
        if sig.contains("->") && seen.insert(name.clone()) {
            out.push(SignatureEntry {
                name: name.clone(),
                signature: sig,
                documentation: None,
            });
        }
    }

    for entry in static_signature_entries() {
        if seen.insert(entry.name.clone()) {
            out.push(entry);
        }
    }

    out
}

fn is_user_span(span: &Span, user_source: &Arc<Source>) -> bool {
    Arc::ptr_eq(span.source(), user_source) && span.macro_origin().is_none()
}

fn syntax_to_diagnostics(err: &Syntax, user_source: &Arc<Source>) -> Vec<DiagnosticInfo> {
    if err.notes.is_empty() {
        return vec![DiagnosticInfo {
            message: err.reason.clone(),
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

    let mut out = Vec::with_capacity(err.notes.len());
    for note in &err.notes {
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

        let mut msg = err.reason.clone();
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

/// Splits `;;;;` (file/module) and `;;;` (declaration) doc-comment blocks in
/// `contents` into an optional module-level doc header and a map from 0-based
/// declaration start line to its attached doc Markdown. Regular `;` and `;;`
/// comments are ignored cleanly.
fn partition_doc_comments(contents: &str) -> (Option<String>, HashMap<usize, String>) {
    let blocks = extract_kk_doc_blocks(contents);
    let lines: Vec<&str> = contents.split('\n').collect();
    let mut module_docs: Vec<String> = Vec::new();
    let mut fallback_leading_doc: Option<String> = None;
    let mut by_line: HashMap<usize, String> = HashMap::new();

    // First non-empty line in the file (ignoring leading blank lines).
    let first_non_blank = lines
        .iter()
        .position(|l| !l.trim().is_empty())
        .unwrap_or(0);

    for (idx, block) in blocks.into_iter().enumerate() {
        let md = block.as_markdown();
        if md.is_empty() {
            continue;
        }
        if block.is_file_doc {
            module_docs.push(md);
            continue;
        }
        let next_line_idx = block.end_line + 1;
        let followed_by_blank_or_eof = lines
            .get(next_line_idx)
            .map(|l| l.trim().is_empty())
            .unwrap_or(true);
        if idx == 0 && block.start_line == first_non_blank && followed_by_blank_or_eof {
            fallback_leading_doc = Some(md);
        } else if !followed_by_blank_or_eof {
            by_line.insert(next_line_idx, md);
        }
    }

    let module_doc = if !module_docs.is_empty() {
        Some(module_docs.join("\n\n"))
    } else {
        fallback_leading_doc
    };

    (module_doc, by_line)
}

#[derive(Default)]
struct DefIndex {
    sym_defs: HashMap<UniqueSymbol, TextRange>,
    sym_def_paths: HashMap<UniqueSymbol, String>,
    sym_docs: HashMap<UniqueSymbol, String>,
    type_defs: HashMap<String, (TextRange, String, Option<String>)>,
    trait_defs: HashMap<String, (TextRange, String, Option<String>)>,
    module_members: HashMap<(UniqueSymbol, String), (TextRange, Option<String>, Option<String>)>,
    module_member_paths: HashMap<(UniqueSymbol, String), String>,
    module_aliases: HashMap<UniqueSymbol, UniqueSymbol>,
    doc_by_target_line: HashMap<usize, String>,
}

fn is_sibling_module_source(src: &Arc<Source>, user_source: &Arc<Source>) -> bool {
    if Arc::ptr_eq(src, user_source) {
        return false;
    }
    let path = src.path_display();
    path != "<prelude>" && !is_std_source_path(&path)
}

/// Indexes top-level sibling module declarations (e.g. `math = mod do ... end`
/// lowered from `src/math.kk`) into `index` so `use math.{...}` and `math.fn`
/// in `user_source` resolve hover docs and cross-file go-to-definition links.
fn index_sibling_module_defs(
    node: &Spanned<SST>,
    user_source: &Arc<Source>,
    names: &HashMap<UniqueSymbol, String>,
    schemes: &HashMap<UniqueSymbol, Scheme>,
    index: &mut DefIndex,
) {
    let SST::Base(Base::Block(stmts)) = &node.item else {
        return;
    };
    for stmt in stmts {
        if let SST::Base(Base::Assign(pat, rhs)) = &stmt.item {
            if let SST::ScopedModule(sm) = &rhs.item {
                let sib_src = sm.body.span.source();
                if !is_sibling_module_source(sib_src, user_source) {
                    continue;
                }
                let sib_path = sib_src.path_display();
                let (_, sib_docs) = partition_doc_comments(&sib_src.contents);
                if let Some(mod_sym) = pattern_primary_sym(&pat.item) {
                    let mod_range = span_to_text_range(&Span::point(sib_src, 0));
                    index.sym_defs.entry(mod_sym).or_insert(mod_range);
                    index
                        .sym_def_paths
                        .entry(mod_sym)
                        .or_insert_with(|| sib_path.clone());
                    let mut member_spans: HashMap<UniqueSymbol, (TextRange, Option<String>)> =
                        HashMap::new();
                    collect_sibling_body_spans(&sm.body, sib_src, &sib_docs, &mut member_spans);
                    for (export_name, sym) in &sm.exports {
                        let (target, doc) = member_spans
                            .get(sym)
                            .cloned()
                            .unwrap_or((mod_range, None));
                        let detail = schemes.get(sym).map(format_user_scheme);
                        index.module_members.insert(
                            (mod_sym, export_name.clone()),
                            (target, detail, doc),
                        );
                        index
                            .module_member_paths
                            .insert((mod_sym, export_name.clone()), sib_path.clone());
                    }
                    // Also index nested submodules inside `sm.body`.
                    index_sibling_module_defs(&sm.body, user_source, names, schemes, index);
                }
            }
        }
    }
}

fn collect_sibling_body_spans(
    node: &Spanned<SST>,
    sib_src: &Arc<Source>,
    sib_docs: &HashMap<usize, String>,
    out: &mut HashMap<UniqueSymbol, (TextRange, Option<String>)>,
) {
    let SST::Base(Base::Block(stmts)) = &node.item else {
        return;
    };
    for stmt in stmts {
        if !Arc::ptr_eq(stmt.span.source(), sib_src) {
            continue;
        }
        let full_range = span_to_text_range(&stmt.span);
        let doc = sib_docs.get(&full_range.start_line).cloned();
        match &stmt.item {
            SST::Base(Base::Assign(pat, _) | Base::DeclareMut(pat, _)) => {
                if let Some(sym) = pattern_primary_sym(&pat.item) {
                    let sel = span_to_text_range(&pat.span);
                    out.entry(sym).or_insert((sel, doc));
                }
            }
            SST::Base(Base::Effect(sym, name)) => {
                let sel = find_ident_subrange(&stmt.span, name);
                out.entry(*sym).or_insert((sel, doc));
            }
            _ => {}
        }
    }
}

fn find_ident_subrange(span: &Span, ident: &str) -> TextRange {
    let contents = &span.source().contents;
    let start = span.start().min(contents.len());
    let end = span.end().min(contents.len());
    if let Some(slice) = contents.get(start..end) {
        if let Some(off) = slice.find(ident) {
            let sub = Span::new(span.source(), start + off, ident.len());
            return span_to_text_range(&sub);
        }
    }
    span_to_text_range(span)
}

fn compact_source_snippet(span: &Span, max_chars: usize) -> String {
    let contents = &span.source().contents;
    let start = span.start().min(contents.len());
    let end = span.end().min(contents.len());
    let raw = contents.get(start..end).unwrap_or("").trim();
    let mut collapsed = String::new();
    let mut prev_ws = false;
    for ch in raw.chars() {
        if ch.is_whitespace() {
            if !prev_ws {
                collapsed.push(' ');
                prev_ws = true;
            }
        } else {
            collapsed.push(ch);
            prev_ws = false;
        }
    }
    if collapsed.chars().count() > max_chars {
        let mut out: String = collapsed.chars().take(max_chars.saturating_sub(3)).collect();
        out.push_str("...");
        out
    } else {
        collapsed
    }
}

fn pattern_primary_sym(pat: &Pattern<UniqueSymbol>) -> Option<UniqueSymbol> {
    match pat {
        Pattern::Symbol(sym) => Some(*sym),
        Pattern::Typed(inner, _) | Pattern::Label(_, inner) => pattern_primary_sym(&inner.item),
        Pattern::As(alias, _) => Some(alias.item),
        _ => None,
    }
}

fn resolve_module_sym(expr: &Spanned<SST>, index: &DefIndex) -> Option<UniqueSymbol> {
    match &expr.item {
        SST::Base(Base::Symbol(sym)) => {
            let canonical = index.module_aliases.get(sym).copied().unwrap_or(*sym);
            let has_members = index
                .module_members
                .keys()
                .any(|(m, _)| *m == canonical);
            if has_members {
                Some(canonical)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn is_use_import_span(span: &Span, user_source: &Arc<Source>) -> bool {
    if !is_user_span(span, user_source) {
        return false;
    }
    span_starts_with_use(span)
}

fn span_starts_with_use(span: &Span) -> bool {
    let contents = &span.source().contents;
    let start = span.start().min(contents.len());
    let end = span.end().min(contents.len());
    let slice = contents.get(start..end).unwrap_or("").trim_start();
    slice.starts_with("use ") || slice.starts_with("use\t")
}

fn span_starts_with_pub_use(span: &Span) -> bool {
    let contents = &span.source().contents;
    let start = span.start().min(contents.len());
    let end = span.end().min(contents.len());
    let slice = contents.get(start..end).unwrap_or("").trim_start();
    if let Some(rest) = slice.strip_prefix("@pub") {
        let trimmed = rest.trim_start();
        trimmed.starts_with("use ") || trimmed.starts_with("use\t")
    } else {
        false
    }
}

fn is_any_use_import_span(span: &Span, user_source: &Arc<Source>) -> bool {
    is_use_import_span(span, user_source)
        || (is_user_span(span, user_source) && span_starts_with_pub_use(span))
}

fn extract_raw_macro_symbols(
    tree: &Spanned<TokenTree>,
    user_source: &Arc<Source>,
    doc_by_target_line: &HashMap<usize, String>,
) -> (
    Vec<DocumentSymbolInfo>,
    Vec<(String, TextRange, Option<String>)>,
) {
    let mut symbols = Vec::new();
    let mut defs = Vec::new();
    if let TokenTree::Block(lines) = &tree.item {
        for line in lines {
            if line.item.len() >= 3
                && matches!(&line.item[0].item, TokenTree::Iden(kw) if kw == "macro")
                && matches!(&line.item[2].item, TokenTree::Op(op) if op == "=")
            {
                if let TokenTree::Iden(name) = &line.item[1].item {
                    if Arc::ptr_eq(line.item[1].span.source(), user_source) {
                        let sel = span_to_text_range(&line.item[1].span);
                        let full = span_to_text_range(&line.span);
                        let doc = doc_by_target_line.get(&full.start_line).cloned();
                        symbols.push(DocumentSymbolInfo {
                            name: name.clone(),
                            kind: DocumentSymbolKind::Macro,
                            detail: Some("macro".to_string()),
                            doc: doc.clone(),
                            range: full,
                            selection_range: sel,
                            children: Vec::new(),
                            is_public: true,
                        });
                        defs.push((name.clone(), sel, doc));
                    }
                }
            }
        }
    }
    (symbols, defs)
}

fn collect_raw_macro_refs(
    tree: &Spanned<TokenTree>,
    user_source: &Arc<Source>,
    macro_defs: &HashMap<String, (TextRange, Option<String>)>,
    hovers: &mut Vec<HoverEntry>,
    definitions: &mut Vec<DefinitionLink>,
) {
    match &tree.item {
        TokenTree::Block(lines) => {
            for line in lines {
                let skip_decl_idx = if line.item.len() >= 3
                    && matches!(&line.item[0].item, TokenTree::Iden(kw) if kw == "macro")
                    && matches!(&line.item[2].item, TokenTree::Op(op) if op == "=")
                {
                    Some(1usize)
                } else {
                    None
                };
                for (i, item) in line.item.iter().enumerate() {
                    if skip_decl_idx == Some(i) {
                        continue;
                    }
                    collect_raw_macro_refs(item, user_source, macro_defs, hovers, definitions);
                }
            }
        }
        TokenTree::Brace(lines) => {
            for line in lines {
                for item in &line.item {
                    collect_raw_macro_refs(item, user_source, macro_defs, hovers, definitions);
                }
            }
        }
        TokenTree::Set(items) | TokenTree::List(items) | TokenTree::Form(items) => {
            for item in items {
                collect_raw_macro_refs(item, user_source, macro_defs, hovers, definitions);
            }
        }
        TokenTree::Iden(name) => {
            if is_user_span(&tree.span, user_source) {
                if let Some((target, doc)) = macro_defs.get(name) {
                    let origin = span_to_text_range(&tree.span);
                    if origin != *target {
                        definitions.push(DefinitionLink {
                            origin,
                            target: *target,
                            target_path: None,
                        });
                        hovers.push(HoverEntry {
                            range: origin,
                            contents: format_sig_hover(name, "macro", doc.as_deref()),
                        });
                    }
                }
            }
        }
        TokenTree::Label(_) | TokenTree::Op(_) | TokenTree::Lit(_) => {}
    }
}

struct SymbolSink<'a> {
    names: &'a HashMap<UniqueSymbol, String>,
    schemes: &'a HashMap<UniqueSymbol, Scheme>,
    kind: DocumentSymbolKind,
    full_range: TextRange,
    doc: Option<String>,
    owner_mod: Option<UniqueSymbol>,
    children: Vec<DocumentSymbolInfo>,
    out: &'a mut Vec<DocumentSymbolInfo>,
}

fn collect_pattern_defs(
    pat: &Spanned<Pattern<UniqueSymbol>>,
    user_source: &Arc<Source>,
    index: &mut DefIndex,
    mut sink: Option<&mut SymbolSink<'_>>,
) {
    match &pat.item {
        Pattern::Symbol(sym) => {
            if is_user_span(&pat.span, user_source) {
                let sel = span_to_text_range(&pat.span);
                let is_reassignment = index
                    .sym_defs
                    .get(sym)
                    .is_some_and(|&existing| existing != sel);
                index.sym_defs.entry(*sym).or_insert(sel);
                if !is_reassignment {
                    if let Some(ref mut s) = sink {
                        if let Some(ref doc) = s.doc {
                            index.sym_docs.entry(*sym).or_insert_with(|| doc.clone());
                        }
                        if let Some(name) = s.names.get(sym) {
                            let detail = s.schemes.get(sym).map(format_user_scheme);
                            if let Some(mod_sym) = s.owner_mod {
                                index.module_members.insert(
                                    (mod_sym, name.clone()),
                                    (sel, detail.clone(), s.doc.clone()),
                                );
                            }
                            s.out.push(DocumentSymbolInfo {
                                name: name.clone(),
                                kind: s.kind,
                                detail,
                                doc: s.doc.clone(),
                                range: s.full_range,
                                selection_range: sel,
                                children: core::mem::take(&mut s.children),
                                is_public: true,
                            });
                        }
                    }
                }
            }
        }
        Pattern::Typed(inner, _) | Pattern::Label(_, inner) => {
            collect_pattern_defs(inner, user_source, index, sink);
        }
        Pattern::As(alias, inner) => {
            if is_user_span(&alias.span, user_source) {
                let sel = span_to_text_range(&alias.span);
                let is_reassignment = index
                    .sym_defs
                    .get(&alias.item)
                    .is_some_and(|&existing| existing != sel);
                index.sym_defs.entry(alias.item).or_insert(sel);
                if !is_reassignment {
                    if let Some(ref mut s) = sink {
                        if let Some(ref doc) = s.doc {
                            index
                                .sym_docs
                                .entry(alias.item)
                                .or_insert_with(|| doc.clone());
                        }
                        if let Some(name) = s.names.get(&alias.item) {
                            let detail = s.schemes.get(&alias.item).map(format_user_scheme);
                            if let Some(mod_sym) = s.owner_mod {
                                index.module_members.insert(
                                    (mod_sym, name.clone()),
                                    (sel, detail.clone(), s.doc.clone()),
                                );
                            }
                            s.out.push(DocumentSymbolInfo {
                                name: name.clone(),
                                kind: s.kind,
                                detail,
                                doc: s.doc.clone(),
                                range: s.full_range,
                                selection_range: sel,
                                children: core::mem::take(&mut s.children),
                                is_public: true,
                            });
                        }
                    }
                }
            }
            collect_pattern_defs(inner, user_source, index, sink);
        }
        Pattern::Tuple(items) => {
            for item in items {
                collect_pattern_defs(item, user_source, index, sink.as_deref_mut());
            }
        }
        Pattern::List { head, rest } => {
            for item in head {
                collect_pattern_defs(item, user_source, index, sink.as_deref_mut());
            }
            if let Some(r) = rest {
                collect_pattern_defs(r, user_source, index, sink);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_pattern_defs(p, user_source, index, sink.as_deref_mut());
            }
        }
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_defs_and_symbols(
    node: &Spanned<SST>,
    is_top_level: bool,
    owner_mod: Option<UniqueSymbol>,
    user_source: &Arc<Source>,
    names: &HashMap<UniqueSymbol, String>,
    schemes: &HashMap<UniqueSymbol, Scheme>,
    index: &mut DefIndex,
    symbols: &mut Vec<DocumentSymbolInfo>,
    definitions: &mut Vec<DefinitionLink>,
) {
    match &node.item {
        SST::Base(base) => match base {
            Base::Block(stmts) => {
                for stmt in stmts {
                    collect_defs_and_symbols(
                        stmt,
                        is_top_level,
                        owner_mod,
                        user_source,
                        names,
                        schemes,
                        index,
                        symbols,
                        definitions,
                    );
                }
            }
            Base::Assign(pat, rhs) | Base::DeclareMut(pat, rhs) => {
                // `use mod.{ a, b }` lowers to `Assign(Record { ... }, Symbol(mod_sym))`.
                // Link imported names directly to their definitions inside the module
                // without creating duplicate outline entries.
                if is_any_use_import_span(&node.span, user_source) {
                    if let Some(mod_sym) = resolve_module_sym(rhs, index) {
                        if let Pattern::Record { fields, .. } = &pat.item {
                            for (field_name, fpat) in fields {
                                if let Some((target, _, member_doc)) =
                                    index.module_members.get(&(mod_sym, field_name.clone())).cloned()
                                {
                                    let target_path = index
                                        .module_member_paths
                                        .get(&(mod_sym, field_name.clone()))
                                        .cloned();
                                    if is_user_span(&fpat.span, user_source) {
                                        definitions.push(DefinitionLink {
                                            origin: span_to_text_range(&fpat.span),
                                            target,
                                            target_path: target_path.clone(),
                                        });
                                    }
                                    if let Some(local_sym) = pattern_primary_sym(&fpat.item) {
                                        index.sym_defs.insert(local_sym, target);
                                        if let Some(p) = target_path {
                                            index.sym_def_paths.insert(local_sym, p);
                                        }
                                        if let Some(d) = member_doc {
                                            index.sym_docs.insert(local_sym, d);
                                        }
                                    }
                                } else {
                                    collect_pattern_defs(fpat, user_source, index, None);
                                }
                            }
                            return;
                        }
                    }
                    collect_pattern_defs(pat, user_source, index, None);
                    return;
                }

                // Track module aliasing (`m2 = m1`) so `m2.member` also jumps to `m1`.
                if let (Some(lhs_sym), Some(rhs_mod)) = (
                    pattern_primary_sym(&pat.item),
                    resolve_module_sym(rhs, index),
                ) {
                    index.module_aliases.insert(lhs_sym, rhs_mod);
                }

                let kind = match &rhs.item {
                    SST::ScopedLambda(_) => DocumentSymbolKind::Function,
                    SST::ScopedModule(_) => DocumentSymbolKind::Module,
                    _ => DocumentSymbolKind::Variable,
                };

                // Collect nested `mod { ... }` member symbols before emitting the parent.
                let mut mod_children = Vec::new();
                if let SST::ScopedModule(sm) = &rhs.item {
                    let mod_sym = pattern_primary_sym(&pat.item);
                    collect_defs_and_symbols(
                        &sm.body,
                        true,
                        mod_sym,
                        user_source,
                        names,
                        schemes,
                        index,
                        &mut mod_children,
                        definitions,
                    );
                    if let Some(ref type_exports) = sm.type_exports {
                        let mut pub_locals: HashSet<&str> = HashSet::new();
                        for (_, sym) in &sm.exports {
                            if let Some(local_name) = names.get(sym) {
                                pub_locals.insert(local_name.as_str());
                            }
                        }
                        for (_, local_type) in type_exports.iter() {
                            pub_locals.insert(local_type.as_str());
                        }
                        for child in &mut mod_children {
                            child.is_public = pub_locals.contains(child.name.as_str());
                        }
                    }
                }

                if is_top_level && is_user_span(&node.span, user_source) {
                    let full_range = span_to_text_range(&node.span);
                    let doc = index.doc_by_target_line.get(&full_range.start_line).cloned();
                    let mut sink = SymbolSink {
                        names,
                        schemes,
                        kind,
                        full_range,
                        doc,
                        owner_mod,
                        children: mod_children,
                        out: symbols,
                    };
                    collect_pattern_defs(pat, user_source, index, Some(&mut sink));
                } else {
                    collect_pattern_defs(pat, user_source, index, None);
                }

                if !matches!(&rhs.item, SST::ScopedModule(_)) {
                    collect_defs_and_symbols(
                        rhs,
                        false,
                        None,
                        user_source,
                        names,
                        schemes,
                        index,
                        symbols,
                        definitions,
                    );
                }
            }
            Base::MutAssign(_, rhs) => {
                collect_defs_and_symbols(
                    rhs,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
            }
            Base::Effect(sym, name) => {
                if is_user_span(&node.span, user_source) {
                    let range = span_to_text_range(&node.span);
                    let sel = find_ident_subrange(&node.span, name);
                    let doc = index.doc_by_target_line.get(&range.start_line).cloned();
                    index.sym_defs.entry(*sym).or_insert(sel);
                    if let Some(ref d) = doc {
                        index.sym_docs.entry(*sym).or_insert_with(|| d.clone());
                    }
                    let detail = schemes.get(sym).map(format_user_scheme);
                    if let Some(mod_sym) = owner_mod {
                        index
                            .module_members
                            .insert((mod_sym, name.clone()), (sel, detail.clone(), doc.clone()));
                    }
                    if is_top_level {
                        symbols.push(DocumentSymbolInfo {
                            name: name.clone(),
                            kind: DocumentSymbolKind::Effect,
                            detail,
                            doc,
                            range,
                            selection_range: sel,
                            children: Vec::new(),
                            is_public: true,
                        });
                    }
                }
            }
            Base::EffectAlias(name, _) => {
                if is_user_span(&node.span, user_source) {
                    let range = span_to_text_range(&node.span);
                    let sel = find_ident_subrange(&node.span, name);
                    let doc = index.doc_by_target_line.get(&range.start_line).cloned();
                    let detail = Some(compact_source_snippet(&node.span, 140));
                    if let Some(mod_sym) = owner_mod {
                        index
                            .module_members
                            .insert((mod_sym, name.clone()), (sel, detail.clone(), doc.clone()));
                    }
                    if is_top_level {
                        symbols.push(DocumentSymbolInfo {
                            name: name.clone(),
                            kind: DocumentSymbolKind::Effect,
                            detail,
                            doc,
                            range,
                            selection_range: sel,
                            children: Vec::new(),
                            is_public: true,
                        });
                    }
                }
            }
            Base::TypeDecl(td) => {
                if is_user_span(&node.span, user_source) {
                    let range = span_to_text_range(&node.span);
                    let sel = find_ident_subrange(&node.span, &td.name);
                    let doc = index.doc_by_target_line.get(&range.start_line).cloned();
                    let snippet = compact_source_snippet(&node.span, 140);
                    let detail = if snippet.is_empty() {
                        if td.is_opaque {
                            format!("opaque type {}", td.name)
                        } else {
                            format!("type {}", td.name)
                        }
                    } else {
                        snippet
                    };
                    index
                        .type_defs
                        .entry(td.name.clone())
                        .or_insert((sel, detail.clone(), doc.clone()));
                    if let Some(mod_sym) = owner_mod {
                        index.module_members.insert(
                            (mod_sym, td.name.clone()),
                            (sel, Some(detail.clone()), doc.clone()),
                        );
                    }
                    if is_top_level {
                        symbols.push(DocumentSymbolInfo {
                            name: td.name.clone(),
                            kind: DocumentSymbolKind::Type,
                            detail: Some(detail),
                            doc,
                            range,
                            selection_range: sel,
                            children: Vec::new(),
                            is_public: true,
                        });
                    }
                }
                match &td.body {
                    TypeDeclBody::Contract { predicate, .. } => {
                        collect_defs_and_symbols(
                            predicate,
                            false,
                            None,
                            user_source,
                            names,
                            schemes,
                            index,
                            symbols,
                            definitions,
                        );
                    }
                    TypeDeclBody::Record {
                        contract: Some(c), ..
                    } => {
                        collect_defs_and_symbols(
                            &c.predicate,
                            false,
                            None,
                            user_source,
                            names,
                            schemes,
                            index,
                            symbols,
                            definitions,
                        );
                    }
                    _ => {}
                }
            }
            Base::Trait(tr) => {
                if is_user_span(&node.span, user_source) {
                    let range = span_to_text_range(&node.span);
                    let sel = find_ident_subrange(&node.span, &tr.name);
                    let doc = index.doc_by_target_line.get(&range.start_line).cloned();
                    let snippet = compact_source_snippet(&node.span, 140);
                    let detail = if snippet.is_empty() {
                        let params_str = tr
                            .params
                            .iter()
                            .map(|(_, n)| n.as_str())
                            .collect::<Vec<_>>()
                            .join(" ");
                        if let Some((_, eff_name)) = &tr.effect_param {
                            format!("trait {} {} can {}", tr.name, params_str, eff_name)
                        } else {
                            format!("trait {} {}", tr.name, params_str)
                        }
                    } else {
                        snippet
                    };
                    let mut method_children = Vec::new();
                    for m in &tr.methods {
                        if is_user_span(&m.sym.span, user_source) {
                            let mrange = span_to_text_range(&m.sym.span);
                            let mdoc = index.doc_by_target_line.get(&mrange.start_line).cloned();
                            index.sym_defs.entry(m.sym.item).or_insert(mrange);
                            if let Some(ref d) = mdoc {
                                index.sym_docs.entry(m.sym.item).or_insert_with(|| d.clone());
                            }
                            let mdetail = schemes
                                .get(&m.sym.item)
                                .map(|s| s.to_string())
                                .or_else(|| Some(compact_source_snippet(&m.ty.span, 100)));
                            if let Some(mod_sym) = owner_mod {
                                index.module_members.insert(
                                    (mod_sym, m.name.clone()),
                                    (mrange, mdetail.clone(), mdoc.clone()),
                                );
                            }
                            method_children.push(DocumentSymbolInfo {
                                name: m.name.clone(),
                                kind: DocumentSymbolKind::Function,
                                detail: mdetail,
                                doc: mdoc,
                                range: mrange,
                                selection_range: mrange,
                                children: Vec::new(),
                                is_public: true,
                            });
                        }
                    }
                    index
                        .trait_defs
                        .entry(tr.name.clone())
                        .or_insert((sel, detail.clone(), doc.clone()));
                    if let Some(mod_sym) = owner_mod {
                        index.module_members.insert(
                            (mod_sym, tr.name.clone()),
                            (sel, Some(detail.clone()), doc.clone()),
                        );
                    }
                    if is_top_level {
                        symbols.push(DocumentSymbolInfo {
                            name: tr.name.clone(),
                            kind: DocumentSymbolKind::Trait,
                            detail: Some(detail),
                            doc,
                            range,
                            selection_range: sel,
                            children: method_children,
                            is_public: true,
                        });
                    }
                }
            }
            Base::Impl(imp) => {
                for (_, _, body) in &imp.methods {
                    collect_defs_and_symbols(
                        body,
                        false,
                        None,
                        user_source,
                        names,
                        schemes,
                        index,
                        symbols,
                        definitions,
                    );
                }
            }
            Base::Tuple(xs) | Base::List(xs) => {
                for x in xs {
                    collect_defs_and_symbols(
                        x,
                        false,
                        None,
                        user_source,
                        names,
                        schemes,
                        index,
                        symbols,
                        definitions,
                    );
                }
            }
            Base::Record(fs) | Base::NominalRecord(_, fs) => {
                for (_, v) in fs {
                    collect_defs_and_symbols(
                        v,
                        false,
                        None,
                        user_source,
                        names,
                        schemes,
                        index,
                        symbols,
                        definitions,
                    );
                }
            }
            Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                collect_defs_and_symbols(
                    b,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
                for (_, v) in fs {
                    collect_defs_and_symbols(
                        v,
                        false,
                        None,
                        user_source,
                        names,
                        schemes,
                        index,
                        symbols,
                        definitions,
                    );
                }
            }
            Base::Field(r, _)
            | Base::UnaryOp(_, r)
            | Base::Module(r, _)
            | Base::Raise(r)
            | Base::Warn(r)
            | Base::Defer(r)
            | Base::TypeAscribe(r, _) => {
                collect_defs_and_symbols(
                    r,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
            }
            Base::BinOp(_, l, r) | Base::Call(l, r) => {
                collect_defs_and_symbols(
                    l,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
                collect_defs_and_symbols(
                    r,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
            }
            Base::If(c, t, e) => {
                collect_defs_and_symbols(
                    c,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
                collect_defs_and_symbols(
                    t,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
                collect_defs_and_symbols(
                    e,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
            }
            Base::Match(s, arms) => {
                collect_defs_and_symbols(
                    s,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
                for arm in arms {
                    collect_pattern_defs(&arm.pattern, user_source, index, None);
                    if let Some(g) = &arm.guard {
                        collect_defs_and_symbols(
                            g,
                            false,
                            None,
                            user_source,
                            names,
                            schemes,
                            index,
                            symbols,
                            definitions,
                        );
                    }
                    collect_defs_and_symbols(
                        &arm.body,
                        false,
                        None,
                        user_source,
                        names,
                        schemes,
                        index,
                        symbols,
                        definitions,
                    );
                }
            }
            Base::Handle { body, arms, .. } => {
                collect_defs_and_symbols(
                    body,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        collect_defs_and_symbols(
                            g,
                            false,
                            None,
                            user_source,
                            names,
                            schemes,
                            index,
                            symbols,
                            definitions,
                        );
                    }
                    collect_defs_and_symbols(
                        &arm.body,
                        false,
                        None,
                        user_source,
                        names,
                        schemes,
                        index,
                        symbols,
                        definitions,
                    );
                }
            }
            Base::Restart { body, arms } => {
                collect_defs_and_symbols(
                    body,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
                for arm in arms {
                    collect_defs_and_symbols(
                        &arm.body,
                        false,
                        None,
                        user_source,
                        names,
                        schemes,
                        index,
                        symbols,
                        definitions,
                    );
                }
            }
            Base::Lit(_)
            | Base::Wildcard
            | Base::Symbol(_)
            | Base::Builtin(_)
            | Base::Label(_, _)
            | Base::Use(_)
            | Base::Pub(_)
            | Base::TypeUse(_) => {}
        },
        SST::ScopedLambda(sl) => {
            collect_pattern_defs(&sl.arg, user_source, index, None);
            collect_defs_and_symbols(
                &sl.body,
                false,
                None,
                user_source,
                names,
                schemes,
                index,
                symbols,
                definitions,
            );
        }
        SST::ScopedModule(sm) => {
            collect_defs_and_symbols(
                &sm.body,
                false,
                None,
                user_source,
                names,
                schemes,
                index,
                symbols,
                definitions,
            );
        }
        SST::ScopedHandle(sh) => {
            if let Some(cap_sym) = sh.cap_sym {
                if is_user_span(&node.span, user_source) {
                    let cap_name = names.get(&cap_sym).map(String::as_str).unwrap_or("");
                    if !cap_name.is_empty() {
                        let range = find_ident_subrange(&node.span, cap_name);
                        index.sym_defs.entry(cap_sym).or_insert(range);
                    }
                }
            }
            collect_defs_and_symbols(
                &sh.body,
                false,
                None,
                user_source,
                names,
                schemes,
                index,
                symbols,
                definitions,
            );
            for arm in &sh.arms {
                if let HandleArmMatch::Effect(eff_expr) = &arm.matcher {
                    collect_defs_and_symbols(
                        eff_expr,
                        false,
                        None,
                        user_source,
                        names,
                        schemes,
                        index,
                        symbols,
                        definitions,
                    );
                }
                collect_pattern_defs(&arm.pattern, user_source, index, None);
                if let Some(g) = &arm.guard {
                    collect_defs_and_symbols(
                        g,
                        false,
                        None,
                        user_source,
                        names,
                        schemes,
                        index,
                        symbols,
                        definitions,
                    );
                }
                collect_defs_and_symbols(
                    &arm.body,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
            }
        }
        SST::ScopedRestart(sr) => {
            collect_defs_and_symbols(
                &sr.body,
                false,
                None,
                user_source,
                names,
                schemes,
                index,
                symbols,
                definitions,
            );
            for arm in &sr.arms {
                collect_pattern_defs(&arm.pattern, user_source, index, None);
                collect_defs_and_symbols(
                    &arm.body,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
            }
        }
        SST::ScopedDefer(sd) => {
            collect_defs_and_symbols(
                &sd.body,
                false,
                None,
                user_source,
                names,
                schemes,
                index,
                symbols,
                definitions,
            );
        }
    }
}

fn push_symbol_hover(
    sym: UniqueSymbol,
    span: &Span,
    user_source: &Arc<Source>,
    names: &HashMap<UniqueSymbol, String>,
    schemes: &HashMap<UniqueSymbol, Scheme>,
    index: &DefIndex,
    hovers: &mut Vec<HoverEntry>,
) {
    if !is_user_span(span, user_source) {
        return;
    }
    if let Some(scheme) = schemes.get(&sym) {
        let name = names.get(&sym).map(String::as_str).unwrap_or("_");
        let doc = index.sym_docs.get(&sym).map(String::as_str);
        hovers.push(HoverEntry {
            range: span_to_text_range(span),
            contents: format_sig_hover(name, &format_user_scheme(scheme), doc),
        });
    }
}

fn collect_type_expr_refs(
    te: &Spanned<TypeExpr>,
    user_source: &Arc<Source>,
    index: &DefIndex,
    hovers: &mut Vec<HoverEntry>,
    definitions: &mut Vec<DefinitionLink>,
) {
    match &te.item {
        TypeExpr::Named(name, args) => {
            if is_user_span(&te.span, user_source) {
                if let Some((target, summary, doc)) = index.type_defs.get(name) {
                    let origin = find_ident_subrange(&te.span, name);
                    definitions.push(DefinitionLink {
                        origin,
                        target: *target,
                        target_path: None,
                    });
                    hovers.push(HoverEntry {
                        range: origin,
                        contents: format_sig_hover(name, summary, doc.as_deref()),
                    });
                }
            }
            for arg in args {
                collect_type_expr_refs(arg, user_source, index, hovers, definitions);
            }
        }
        TypeExpr::Tuple(xs) | TypeExpr::Union(xs) | TypeExpr::Intersection(xs) => {
            for x in xs {
                collect_type_expr_refs(x, user_source, index, hovers, definitions);
            }
        }
        TypeExpr::List(inner) | TypeExpr::Neg(inner) => {
            collect_type_expr_refs(inner, user_source, index, hovers, definitions);
        }
        TypeExpr::Record { fields, .. } => {
            for (_, fty) in fields {
                collect_type_expr_refs(fty, user_source, index, hovers, definitions);
            }
        }
        TypeExpr::Function { arg, ret, .. } => {
            collect_type_expr_refs(arg, user_source, index, hovers, definitions);
            collect_type_expr_refs(ret, user_source, index, hovers, definitions);
        }
        TypeExpr::Constrained { constraints, ty } => {
            for c in constraints {
                if is_user_span(&c.span, user_source) {
                    if let Some((target, summary, doc)) = index.trait_defs.get(&c.trait_name) {
                        let origin = find_ident_subrange(&c.span, &c.trait_name);
                        definitions.push(DefinitionLink {
                            origin,
                            target: *target,
                            target_path: None,
                        });
                        hovers.push(HoverEntry {
                            range: origin,
                            contents: format_sig_hover(&c.trait_name, summary, doc.as_deref()),
                        });
                    }
                }
            }
            collect_type_expr_refs(ty, user_source, index, hovers, definitions);
        }
        TypeExpr::Unit
        | TypeExpr::Int
        | TypeExpr::Float
        | TypeExpr::Bool
        | TypeExpr::String
        | TypeExpr::Wildcard
        | TypeExpr::Var(_)
        | TypeExpr::Never
        | TypeExpr::LitBool(_)
        | TypeExpr::LitInt(_)
        | TypeExpr::LitString(_)
        | TypeExpr::LitKeyword(_) => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_pattern_hovers(
    pat: &Spanned<Pattern<UniqueSymbol>>,
    is_mut_target: bool,
    user_source: &Arc<Source>,
    names: &HashMap<UniqueSymbol, String>,
    schemes: &HashMap<UniqueSymbol, Scheme>,
    index: &DefIndex,
    hovers: &mut Vec<HoverEntry>,
    definitions: &mut Vec<DefinitionLink>,
) {
    match &pat.item {
        Pattern::Symbol(sym) => {
            push_symbol_hover(*sym, &pat.span, user_source, names, schemes, index, hovers);
            if is_user_span(&pat.span, user_source) {
                let origin = span_to_text_range(&pat.span);
                if let Some(&target) = index.sym_defs.get(sym) {
                    if is_mut_target || target != origin {
                        definitions.push(DefinitionLink {
                            origin,
                            target,
                            target_path: index.sym_def_paths.get(sym).cloned(),
                        });
                    }
                }
            }
        }
        Pattern::Typed(inner, ty_expr) => {
            collect_pattern_hovers(
                inner,
                is_mut_target,
                user_source,
                names,
                schemes,
                index,
                hovers,
                definitions,
            );
            collect_type_expr_refs(ty_expr, user_source, index, hovers, definitions);
        }
        Pattern::Lit(crate::common::lit::Lit::Keyword(kw)) => {
            if is_user_span(&pat.span, user_source) {
                let full = format!(":{}", kw);
                if let Some(doc) = builtin_condition_hover(&full) {
                    hovers.push(HoverEntry {
                        range: span_to_text_range(&pat.span),
                        contents: doc,
                    });
                }
            }
        }
        Pattern::Label(label_name, inner) => {
            if is_user_span(&pat.span, user_source) {
                if let Some(doc) = builtin_condition_hover(label_name) {
                    let label_len = label_name.len().min(pat.span.len());
                    let label_span = Span::new(pat.span.source(), pat.span.start(), label_len);
                    hovers.push(HoverEntry {
                        range: span_to_text_range(&label_span),
                        contents: doc,
                    });
                }
            }
            collect_pattern_hovers(
                inner,
                is_mut_target,
                user_source,
                names,
                schemes,
                index,
                hovers,
                definitions,
            );
        }
        Pattern::As(alias, inner) => {
            push_symbol_hover(
                alias.item,
                &alias.span,
                user_source,
                names,
                schemes,
                index,
                hovers,
            );
            if is_user_span(&alias.span, user_source) {
                let origin = span_to_text_range(&alias.span);
                if let Some(&target) = index.sym_defs.get(&alias.item) {
                    if is_mut_target || target != origin {
                        definitions.push(DefinitionLink {
                            origin,
                            target,
                            target_path: index.sym_def_paths.get(&alias.item).cloned(),
                        });
                    }
                }
            }
            collect_pattern_hovers(
                inner,
                is_mut_target,
                user_source,
                names,
                schemes,
                index,
                hovers,
                definitions,
            );
        }
        Pattern::Tuple(xs) => {
            for x in xs {
                collect_pattern_hovers(
                    x,
                    is_mut_target,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                );
            }
        }
        Pattern::List { head, rest } => {
            for x in head {
                collect_pattern_hovers(
                    x,
                    is_mut_target,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                );
            }
            if let Some(r) = rest {
                collect_pattern_hovers(
                    r,
                    is_mut_target,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                );
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_pattern_hovers(
                    p,
                    is_mut_target,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                );
            }
        }
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

fn collect_hovers_and_refs(
    node: &Spanned<SST>,
    user_source: &Arc<Source>,
    names: &HashMap<UniqueSymbol, String>,
    schemes: &HashMap<UniqueSymbol, Scheme>,
    index: &DefIndex,
    hovers: &mut Vec<HoverEntry>,
    definitions: &mut Vec<DefinitionLink>,
) {
    match &node.item {
        SST::Base(base) => match base {
            Base::Symbol(sym) => {
                push_symbol_hover(*sym, &node.span, user_source, names, schemes, index, hovers);
                if is_user_span(&node.span, user_source) {
                    if let Some(&target) = index.sym_defs.get(sym) {
                        definitions.push(DefinitionLink {
                            origin: span_to_text_range(&node.span),
                            target,
                            target_path: index.sym_def_paths.get(sym).cloned(),
                        });
                    }
                }
            }
            Base::Effect(sym, _) => {
                push_symbol_hover(*sym, &node.span, user_source, names, schemes, index, hovers);
            }
            Base::EffectAlias(name, _) => {
                if is_user_span(&node.span, user_source) {
                    let range = span_to_text_range(&node.span);
                    let doc = index.doc_by_target_line.get(&range.start_line).map(String::as_str);
                    let snippet = compact_source_snippet(&node.span, 140);
                    hovers.push(HoverEntry {
                        range,
                        contents: format_sig_hover(name, &snippet, doc),
                    });
                }
            }
            Base::TypeDecl(td) => {
                if is_user_span(&node.span, user_source) {
                    let (summary, doc) = index
                        .type_defs
                        .get(&td.name)
                        .map(|(_, s, d)| (s.as_str(), d.as_deref()))
                        .unwrap_or((td.name.as_str(), None));
                    hovers.push(HoverEntry {
                        range: span_to_text_range(&node.span),
                        contents: format_sig_hover(&td.name, summary, doc),
                    });
                }
                match &td.body {
                    TypeDeclBody::Alias(te) => {
                        collect_type_expr_refs(te, user_source, index, hovers, definitions);
                    }
                    TypeDeclBody::Adt(variants) => {
                        for v in variants {
                            if let Some(ref payload) = v.payload {
                                collect_type_expr_refs(
                                    payload,
                                    user_source,
                                    index,
                                    hovers,
                                    definitions,
                                );
                            }
                        }
                    }
                    TypeDeclBody::Contract {
                        base, predicate, ..
                    } => {
                        collect_type_expr_refs(base, user_source, index, hovers, definitions);
                        collect_hovers_and_refs(
                            predicate,
                            user_source,
                            names,
                            schemes,
                            index,
                            hovers,
                            definitions,
                        );
                    }
                    TypeDeclBody::Record { fields, contract } => {
                        for (_, fte) in fields {
                            collect_type_expr_refs(fte, user_source, index, hovers, definitions);
                        }
                        if let Some(c) = contract {
                            collect_hovers_and_refs(
                                &c.predicate,
                                user_source,
                                names,
                                schemes,
                                index,
                                hovers,
                                definitions,
                            );
                        }
                    }
                }
            }
            Base::Trait(tr) => {
                if is_user_span(&node.span, user_source) {
                    let (summary, doc) = index
                        .trait_defs
                        .get(&tr.name)
                        .map(|(_, s, d)| (s.as_str(), d.as_deref()))
                        .unwrap_or((tr.name.as_str(), None));
                    hovers.push(HoverEntry {
                        range: span_to_text_range(&node.span),
                        contents: format_sig_hover(&tr.name, summary, doc),
                    });
                    for m in &tr.methods {
                        push_symbol_hover(
                            m.sym.item,
                            &m.sym.span,
                            user_source,
                            names,
                            schemes,
                            index,
                            hovers,
                        );
                        collect_type_expr_refs(&m.ty, user_source, index, hovers, definitions);
                    }
                }
            }
            Base::Impl(imp) => {
                if is_user_span(&imp.trait_span, user_source) {
                    if let Some((target, summary, doc)) = index.trait_defs.get(&imp.trait_name) {
                        let origin = find_ident_subrange(&imp.trait_span, &imp.trait_name);
                        definitions.push(DefinitionLink {
                            origin,
                            target: *target,
                            target_path: None,
                        });
                        hovers.push(HoverEntry {
                            range: origin,
                            contents: format_sig_hover(&imp.trait_name, summary, doc.as_deref()),
                        });
                    }
                }
                for c in &imp.constraints {
                    if is_user_span(&c.span, user_source) {
                        if let Some((target, summary, doc)) = index.trait_defs.get(&c.trait_name) {
                            let origin = find_ident_subrange(&c.span, &c.trait_name);
                            definitions.push(DefinitionLink {
                                origin,
                                target: *target,
                                target_path: None,
                            });
                            hovers.push(HoverEntry {
                                range: origin,
                                contents: format_sig_hover(&c.trait_name, summary, doc.as_deref()),
                            });
                        }
                    }
                }
                collect_type_expr_refs(&imp.target, user_source, index, hovers, definitions);
                for (_, _, body) in &imp.methods {
                    collect_hovers_and_refs(
                        body,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                    );
                }
            }
            Base::Assign(pat, rhs) | Base::DeclareMut(pat, rhs) => {
                collect_pattern_hovers(
                    pat,
                    false,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                );
                collect_hovers_and_refs(rhs, user_source, names, schemes, index, hovers, definitions);
            }
            Base::MutAssign(pat, rhs) => {
                collect_pattern_hovers(
                    pat,
                    true,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                );
                collect_hovers_and_refs(rhs, user_source, names, schemes, index, hovers, definitions);
            }
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                for x in xs {
                    collect_hovers_and_refs(
                        x,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                    );
                }
            }
            Base::Record(fs) => {
                for (_, v) in fs {
                    collect_hovers_and_refs(
                        v,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                    );
                }
            }
            Base::NominalRecord(rec_name, fs) => {
                if is_user_span(&node.span, user_source) {
                    if let Some((target, summary, doc)) = index.type_defs.get(rec_name) {
                        let range = find_ident_subrange(&node.span, rec_name);
                        hovers.push(HoverEntry {
                            range,
                            contents: format_sig_hover(rec_name, summary, doc.as_deref()),
                        });
                        if range != *target {
                            definitions.push(DefinitionLink {
                                origin: range,
                                target: *target,
                                target_path: None,
                            });
                        }
                    }
                }
                for (_, v) in fs {
                    collect_hovers_and_refs(
                        v,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                    );
                }
            }
            Base::RecordUpdate(b, fs) => {
                collect_hovers_and_refs(b, user_source, names, schemes, index, hovers, definitions);
                for (_, v) in fs {
                    collect_hovers_and_refs(
                        v,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                    );
                }
            }
            Base::NominalRecordUpdate(rec_name, b, fs) => {
                if is_user_span(&node.span, user_source) {
                    if let Some((target, summary, doc)) = index.type_defs.get(rec_name) {
                        let range = find_ident_subrange(&node.span, rec_name);
                        hovers.push(HoverEntry {
                            range,
                            contents: format_sig_hover(rec_name, summary, doc.as_deref()),
                        });
                        if range != *target {
                            definitions.push(DefinitionLink {
                                origin: range,
                                target: *target,
                                target_path: None,
                            });
                        }
                    }
                }
                collect_hovers_and_refs(b, user_source, names, schemes, index, hovers, definitions);
                for (_, v) in fs {
                    collect_hovers_and_refs(
                        v,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                    );
                }
            }
            Base::Field(r, field_name) => {
                collect_hovers_and_refs(r, user_source, names, schemes, index, hovers, definitions);
                if is_user_span(&node.span, user_source) {
                    if let Some(mod_sym) = resolve_module_sym(r, index) {
                        if let Some((target, detail, doc)) =
                            index.module_members.get(&(mod_sym, field_name.clone()))
                        {
                            let tail_start = r.span.end().min(node.span.end());
                            let tail_len = node.span.end().saturating_sub(tail_start);
                            let tail_span = Span::new(node.span.source(), tail_start, tail_len);
                            let origin = find_ident_subrange(&tail_span, field_name);
                            definitions.push(DefinitionLink {
                                origin,
                                target: *target,
                                target_path: index
                                    .module_member_paths
                                    .get(&(mod_sym, field_name.clone()))
                                    .cloned(),
                            });
                            if let Some(ref d) = detail {
                                let mod_name =
                                    names.get(&mod_sym).map(String::as_str).unwrap_or("mod");
                                hovers.push(HoverEntry {
                                    range: origin,
                                    contents: format_sig_hover(
                                        &format!("{}.{}", mod_name, field_name),
                                        d,
                                        doc.as_deref(),
                                    ),
                                });
                            }
                        }
                    }
                }
            }
            Base::TypeAscribe(r, ty_expr) => {
                collect_hovers_and_refs(r, user_source, names, schemes, index, hovers, definitions);
                collect_type_expr_refs(ty_expr, user_source, index, hovers, definitions);
            }
            Base::UnaryOp(_, r)
            | Base::Module(r, _)
            | Base::Raise(r)
            | Base::Warn(r)
            | Base::Defer(r) => {
                collect_hovers_and_refs(r, user_source, names, schemes, index, hovers, definitions);
            }
            Base::BinOp(_, l, r) | Base::Call(l, r) => {
                collect_hovers_and_refs(l, user_source, names, schemes, index, hovers, definitions);
                collect_hovers_and_refs(r, user_source, names, schemes, index, hovers, definitions);
            }
            Base::If(c, t, e) => {
                collect_hovers_and_refs(c, user_source, names, schemes, index, hovers, definitions);
                collect_hovers_and_refs(t, user_source, names, schemes, index, hovers, definitions);
                collect_hovers_and_refs(e, user_source, names, schemes, index, hovers, definitions);
            }
            Base::Match(s, arms) => {
                collect_hovers_and_refs(s, user_source, names, schemes, index, hovers, definitions);
                for arm in arms {
                    collect_pattern_hovers(
                        &arm.pattern,
                        false,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                    );
                    if let Some(g) = &arm.guard {
                        collect_hovers_and_refs(
                            g,
                            user_source,
                            names,
                            schemes,
                            index,
                            hovers,
                            definitions,
                        );
                    }
                    collect_hovers_and_refs(
                        &arm.body,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                    );
                }
            }
            Base::Handle { body, arms, .. } => {
                collect_hovers_and_refs(
                    body,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                );
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        collect_hovers_and_refs(
                            g,
                            user_source,
                            names,
                            schemes,
                            index,
                            hovers,
                            definitions,
                        );
                    }
                    collect_hovers_and_refs(
                        &arm.body,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                    );
                }
            }
            Base::Restart { body, arms } => {
                collect_hovers_and_refs(
                    body,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                );
                for arm in arms {
                    collect_hovers_and_refs(
                        &arm.body,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                    );
                }
            }
            Base::Builtin(b) => {
                if is_user_span(&node.span, user_source) {
                    let sig = Unifier::builtin_signature(*b);
                    hovers.push(HoverEntry {
                        range: span_to_text_range(&node.span),
                        contents: format!(
                            "```kk\n{} :: {}\n```\n\nBuilt-in VM primitive.",
                            b.name(),
                            sig
                        ),
                    });
                }
            }
            Base::Label(_, label_name) => {
                if is_user_span(&node.span, user_source) {
                    if let Some(doc) = builtin_condition_hover(label_name) {
                        hovers.push(HoverEntry {
                            range: span_to_text_range(&node.span),
                            contents: doc,
                        });
                    }
                }
            }
            Base::Lit(crate::common::lit::Lit::Keyword(kw)) => {
                if is_user_span(&node.span, user_source) {
                    let full = format!(":{}", kw);
                    if let Some(doc) = builtin_condition_hover(&full) {
                        hovers.push(HoverEntry {
                            range: span_to_text_range(&node.span),
                            contents: doc,
                        });
                    }
                }
            }
            Base::Lit(_)
            | Base::Wildcard
            | Base::Use(_)
            | Base::Pub(_)
            | Base::TypeUse(_) => {}
        },
        SST::ScopedLambda(sl) => {
            collect_pattern_hovers(
                &sl.arg,
                false,
                user_source,
                names,
                schemes,
                index,
                hovers,
                definitions,
            );
            collect_hovers_and_refs(
                &sl.body,
                user_source,
                names,
                schemes,
                index,
                hovers,
                definitions,
            );
        }
        SST::ScopedModule(sm) => {
            collect_hovers_and_refs(
                &sm.body,
                user_source,
                names,
                schemes,
                index,
                hovers,
                definitions,
            );
        }
        SST::ScopedHandle(sh) => {
            collect_hovers_and_refs(
                &sh.body,
                user_source,
                names,
                schemes,
                index,
                hovers,
                definitions,
            );
            for arm in &sh.arms {
                if let HandleArmMatch::Effect(eff_expr) = &arm.matcher {
                    collect_hovers_and_refs(
                        eff_expr,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                    );
                }
                collect_pattern_hovers(
                    &arm.pattern,
                    false,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                );
                if let Some(g) = &arm.guard {
                    collect_hovers_and_refs(
                        g,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                    );
                }
                collect_hovers_and_refs(
                    &arm.body,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                );
            }
        }
        SST::ScopedRestart(sr) => {
            collect_hovers_and_refs(
                &sr.body,
                user_source,
                names,
                schemes,
                index,
                hovers,
                definitions,
            );
            for arm in &sr.arms {
                collect_pattern_hovers(
                    &arm.pattern,
                    false,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                );
                collect_hovers_and_refs(
                    &arm.body,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                );
            }
        }
        SST::ScopedDefer(sd) => {
            collect_hovers_and_refs(
                &sd.body,
                user_source,
                names,
                schemes,
                index,
                hovers,
                definitions,
            );
        }
    }
}

// ---------------------------------------------------------------------------
// Signature Help (`textDocument/signatureHelp`) helpers
// ---------------------------------------------------------------------------

struct CallContext {
    callee: String,
    arg_index: usize,
    in_tuple_call: bool,
}

fn is_ident_char(ch: char) -> bool {
    ch.is_alphanumeric() || ch == '-' || ch == '_' || ch == '.'
}

fn extract_call_context_at(text: &str, target_line: usize, target_col_utf16: usize) -> Option<CallContext> {
    let line_str = text.split('\n').nth(target_line)?;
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

    // Walk left-to-right to track open delimiters and top-level call segments.
    let mut paren_stack: Vec<(usize, usize)> = Vec::new(); // (byte_pos_of_open_paren, comma_count)
    let mut bracket_depth = 0usize;
    let mut brace_depth = 0usize;
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;

    let chars: Vec<(usize, char)> = before.char_indices().collect();
    for &(idx, ch) in &chars {
        if in_double {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_double = false;
            }
            continue;
        }
        if in_single {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '\'' {
                in_single = false;
            }
            continue;
        }
        match ch {
            '"' => in_double = true,
            '\'' => in_single = true,
            '(' => paren_stack.push((idx, 0)),
            ')' => {
                paren_stack.pop();
            }
            '[' => bracket_depth += 1,
            ']' => bracket_depth = bracket_depth.saturating_sub(1),
            '{' => brace_depth += 1,
            '}' => brace_depth = brace_depth.saturating_sub(1),
            ',' if bracket_depth == 0 && brace_depth == 0 => {
                if let Some(top) = paren_stack.last_mut() {
                    top.1 += 1;
                }
            }
            _ => {}
        }
    }

    // Check if cursor is inside an unclosed `callee (a, |)` tuple call first.
    if let Some(&(open_pos, comma_count)) = paren_stack.last() {
        let inner = &before[open_pos + 1..];
        let pre = before[..open_pos].trim_end();
        let ident_start = pre
            .char_indices()
            .rev()
            .take_while(|&(_, c)| is_ident_char(c))
            .last()
            .map(|(i, _)| i)
            .unwrap_or(pre.len());
        let pre_ident = &pre[ident_start..];
        if !pre_ident.is_empty()
            && !is_non_callee_keyword(pre_ident)
            && (comma_count > 0 || inner.trim().is_empty())
        {
            // Verify there is not an inner space-separated call after the last comma.
            let after_comma = inner.rsplit(',').next().unwrap_or(inner);
            if let Some(inner_ctx) = parse_flat_call_segment(after_comma) {
                return Some(inner_ctx);
            }
            return Some(CallContext {
                callee: pre_ident.to_string(),
                arg_index: comma_count,
                in_tuple_call: true,
            });
        }
        // Otherwise treat the slice inside `(` (after last `,`) as a flat call segment.
        let after_comma = inner.rsplit(',').next().unwrap_or(inner);
        return parse_flat_call_segment(after_comma);
    }

    parse_flat_call_segment(before)
}

fn is_non_callee_keyword(s: &str) -> bool {
    matches!(
        s,
        "if" | "then"
            | "else"
            | "match"
            | "type"
            | "record"
            | "opaque"
            | "trait"
            | "impl"
            | "for"
            | "where"
            | "effect"
            | "on-restart"
            | "on-raise"
            | "on-warn"
            | "on-effect"
            | "handle"
            | "handler"
            | "restart"
            | "with"
            | "defer"
            | "do"
            | "end"
            | "mod"
            | "use"
            | "as"
            | "mut"
            | "macro"
            | "quote"
            | "grammar"
            | "include"
            | "and"
            | "or"
    )
}

/// Splits a flat (delimiter-balanced) call segment on the current line into
/// `(callee, arg_index)` for ML curried whitespace application (`map inc |`,
/// `xs |> filter is-odd |`, `net.make |`).
fn parse_flat_call_segment(segment: &str) -> Option<CallContext> {
    // Isolate the rightmost expression clause after statement/operator boundaries.
    let mut start = 0usize;
    let bytes = segment.as_bytes();
    let mut depth_p = 0usize;
    let mut depth_b = 0usize;
    let mut depth_c = 0usize;
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;
    let mut i = 0usize;

    while i < bytes.len() {
        let ch = segment[i..].chars().next().unwrap();
        let cl = ch.len_utf8();
        if in_double {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_double = false;
            }
            i += cl;
            continue;
        }
        if in_single {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '\'' {
                in_single = false;
            }
            i += cl;
            continue;
        }
        match ch {
            '"' => in_double = true,
            '\'' => in_single = true,
            '(' => depth_p += 1,
            ')' => depth_p = depth_p.saturating_sub(1),
            '[' => depth_b += 1,
            ']' => depth_b = depth_b.saturating_sub(1),
            '{' => depth_c += 1,
            '}' => depth_c = depth_c.saturating_sub(1),
            _ if depth_p == 0 && depth_b == 0 && depth_c == 0 => {
                if segment[i..].starts_with("|>")
                    || segment[i..].starts_with("->")
                    || segment[i..].starts_with(":=")
                    || segment[i..].starts_with("==")
                    || segment[i..].starts_with("!=")
                    || segment[i..].starts_with("<=")
                    || segment[i..].starts_with(">=")
                {
                    start = i + 2;
                    i += 2;
                    continue;
                }
                if matches!(ch, '=' | ';' | ',' | '|' | '+' | '*' | '/') {
                    start = i + cl;
                }
            }
            _ => {}
        }
        i += cl;
    }

    let clause = &segment[start..];
    let trailing_ws = clause
        .chars()
        .last()
        .map(|c| c.is_whitespace())
        .unwrap_or(false);

    // Split top-level whitespace-delimited argument atoms inside `clause`.
    let mut parts: Vec<&str> = Vec::new();
    let mut tok_start: Option<usize> = None;
    depth_p = 0;
    depth_b = 0;
    depth_c = 0;
    in_double = false;
    in_single = false;
    escaped = false;
    for (idx, ch) in clause.char_indices() {
        if in_double {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_double = false;
            }
            continue;
        }
        if in_single {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '\'' {
                in_single = false;
            }
            continue;
        }
        if depth_p == 0 && depth_b == 0 && depth_c == 0 && ch.is_whitespace() {
            if let Some(s) = tok_start.take() {
                parts.push(&clause[s..idx]);
            }
            continue;
        }
        if tok_start.is_none() {
            tok_start = Some(idx);
        }
        match ch {
            '"' => in_double = true,
            '\'' => in_single = true,
            '(' => depth_p += 1,
            ')' => depth_p = depth_p.saturating_sub(1),
            '[' => depth_b += 1,
            ']' => depth_b = depth_b.saturating_sub(1),
            '{' => depth_c += 1,
            '}' => depth_c = depth_c.saturating_sub(1),
            _ => {}
        }
    }
    if let Some(s) = tok_start {
        parts.push(&clause[s..]);
    }

    // Strip leading control keywords like `if`, `then`, `else`, `raise`, `warn`, `defer`.
    let mut head_idx = 0usize;
    while head_idx < parts.len() && is_non_callee_keyword(parts[head_idx]) {
        head_idx += 1;
    }
    if head_idx < parts.len() && matches!(parts[head_idx], "raise" | "warn") {
        head_idx += 1;
    }
    let active_parts = &parts[head_idx..];
    if active_parts.is_empty() {
        return None;
    }
    let callee = active_parts[0];
    if !callee.chars().all(is_ident_char) || callee.starts_with('.') {
        return None;
    }

    // Require at least one argument started OR trailing whitespace right after callee.
    let arg_count = active_parts.len().saturating_sub(1);
    if arg_count == 0 && !trailing_ws {
        return None;
    }
    let arg_index = if trailing_ws {
        arg_count
    } else {
        arg_count.saturating_sub(1)
    };
    Some(CallContext {
        callee: callee.to_string(),
        arg_index,
        in_tuple_call: false,
    })
}

fn compute_signature_params(signature: &str, ctx: &CallContext) -> (Vec<String>, usize) {
    // Strip leading trait constraint `Constraint => ` when present.
    let body = split_after_top_level_fat_arrow(signature).unwrap_or(signature);
    let curried = split_curried_params(body);

    if !curried.is_empty() {
        if ctx.in_tuple_call && curried.len() == 1 {
            if let Some(tuple_elems) = split_top_level_tuple(&curried[0]) {
                let active = ctx.arg_index.min(tuple_elems.len().saturating_sub(1));
                return (tuple_elems, active);
            }
        }
        let active = ctx.arg_index.min(curried.len().saturating_sub(1));
        return (curried, active);
    }

    // Condition / restart payload form (e.g. `:use-value replacement` or `:std/contract-failed ...`).
    let mut rest = signature.trim();
    if let Some((_, payload)) = rest.split_once(' ') {
        rest = payload.trim();
        if !rest.is_empty() {
            return (vec![rest.to_string()], 0);
        }
    }
    (Vec::new(), 0)
}

fn split_after_top_level_fat_arrow(sig: &str) -> Option<&str> {
    let bytes = sig.as_bytes();
    let mut depth = 0usize;
    let mut i = 0usize;
    while i + 1 < bytes.len() {
        match bytes[i] {
            b'(' | b'[' | b'{' | b'<' => depth += 1,
            b')' | b']' | b'}' | b'>' => depth = depth.saturating_sub(1),
            b'=' if depth == 0 && bytes[i + 1] == b'>' => {
                return Some(sig[i + 2..].trim());
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// Extracts parameter segments of a curried arrow chain `P0 -> P1 -> Ret / <Eff>`
/// (everything before each top-level `->`).
fn split_curried_params(sig: &str) -> Vec<String> {
    let bytes = sig.as_bytes();
    let mut params = Vec::new();
    let mut depth_p = 0usize;
    let mut depth_b = 0usize;
    let mut depth_c = 0usize;
    let mut depth_a = 0usize;
    let mut seg_start = 0usize;
    let mut i = 0usize;
    while i + 1 < bytes.len() {
        let b = bytes[i];
        if depth_p == 0 && depth_b == 0 && depth_c == 0 && depth_a == 0 && b == b'-' && bytes[i + 1] == b'>'
        {
            let part = sig[seg_start..i].trim();
            if !part.is_empty() {
                params.push(part.to_string());
            }
            i += 2;
            seg_start = i;
            continue;
        }
        match b {
            b'(' => depth_p += 1,
            b')' => depth_p = depth_p.saturating_sub(1),
            b'[' => depth_b += 1,
            b']' => depth_b = depth_b.saturating_sub(1),
            b'{' => depth_c += 1,
            b'}' => depth_c = depth_c.saturating_sub(1),
            b'<' => depth_a += 1,
            b'>' => depth_a = depth_a.saturating_sub(1),
            _ => {}
        }
        i += 1;
    }
    params
}

fn split_top_level_tuple(param: &str) -> Option<Vec<String>> {
    let trimmed = param.trim();
    if !(trimmed.starts_with('(') && trimmed.ends_with(')')) {
        return None;
    }
    let inner = &trimmed[1..trimmed.len() - 1];
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (idx, ch) in inner.char_indices() {
        match ch {
            '(' | '[' | '{' | '<' => depth += 1,
            ')' | ']' | '}' | '>' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                parts.push(inner[start..idx].trim().to_string());
                start = idx + 1;
            }
            _ => {}
        }
    }
    parts.push(inner[start..].trim().to_string());
    if parts.len() >= 2 {
        Some(parts)
    } else {
        None
    }
}

// ---------------------------------------------------------------------------
// Unused lexical binding linter (`kk check`, `kk lsp`, `analyze_document`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
enum LintScope {
    /// Top-level statements in a script/REPL file without `@pub`.
    TopScript,
    /// Top-level statements in a file containing `@pub` directives.
    TopPubModule,
    /// Top-level statements inside a `@pub`-encapsulated `ScopedModule`.
    PubModBody,
    /// Top-level statements inside an open inline `mod do ... end`.
    OpenModBody,
    /// Local lexical scope (function body, `do ... end`, arm body, `impl`, `defer`).
    Local,
}

struct CandidateBinding {
    sym: UniqueSymbol,
    name: String,
    file: String,
    range: TextRange,
    is_record_punning: bool,
}

fn extract_raw_top_level_pub(tree: &Spanned<TokenTree>) -> (bool, HashSet<String>) {
    let mut has_pub = false;
    let mut exported_locals = HashSet::new();
    if let TokenTree::Block(lines) = &tree.item {
        for line in lines {
            if line.item.len() >= 3
                && matches!(&line.item[0].item, TokenTree::Op(op) if op == "@")
                && matches!(&line.item[1].item, TokenTree::Iden(kw) if kw == "pub")
            {
                has_pub = true;
                if let TokenTree::Brace(brace_lines) = &line.item[2].item {
                    for bline in brace_lines {
                        for chunk in bline
                            .item
                            .split(|t| matches!(&t.item, TokenTree::Op(op) if op == ","))
                        {
                            if let Some(first) = chunk.first() {
                                match &first.item {
                                    TokenTree::Iden(name) | TokenTree::Label(name) => {
                                        exported_locals.insert(name.clone());
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                } else if matches!(&line.item[2].item, TokenTree::Iden(kw) if kw == "use") {
                    if let Some(TokenTree::Brace(brace_lines)) =
                        line.item.last().map(|t| &t.item)
                    {
                        for bline in brace_lines {
                            for chunk in bline
                                .item
                                .split(|t| matches!(&t.item, TokenTree::Op(op) if op == ","))
                            {
                                if chunk.len() >= 3
                                    && matches!(&chunk[1].item, TokenTree::Iden(kw) if kw == "as")
                                {
                                    match &chunk[2].item {
                                        TokenTree::Iden(name) | TokenTree::Label(name) => {
                                            exported_locals.insert(name.clone());
                                        }
                                        _ => {}
                                    }
                                } else if let Some(first) = chunk.first() {
                                    match &first.item {
                                        TokenTree::Iden(name) | TokenTree::Label(name) => {
                                            exported_locals.insert(name.clone());
                                        }
                                        _ => {}
                                    }
                                }
                            }
                        }
                    } else if let Some(last) = line.item.last() {
                        match &last.item {
                            TokenTree::Iden(name) | TokenTree::Label(name) => {
                                exported_locals.insert(name.clone());
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
    }
    (has_pub, exported_locals)
}

fn should_skip_lint_name(name: &str) -> bool {
    name.is_empty() || name.starts_with('_') || name.contains('#')
}

fn is_ident_boundary_char(ch: char) -> bool {
    ch.is_alphanumeric() || ch == '_' || ch == '-'
}

fn find_cap_ident_subrange(span: &Span, ident: &str) -> TextRange {
    let contents = &span.source().contents;
    let start = span.start().min(contents.len());
    let end = span.end().min(contents.len());
    if let Some(slice) = contents.get(start..end) {
        for kw in ["on-raise", "on-warn", "on-effect", "handler", "with"] {
            let mut search_from = 0usize;
            while let Some(pos) = slice[search_from..].find(kw) {
                let kw_abs = search_from + pos;
                let before_ok = kw_abs == 0
                    || !slice[..kw_abs]
                        .chars()
                        .next_back()
                        .is_some_and(is_ident_boundary_char);
                let after_kw = kw_abs + kw.len();
                let rest = &slice[after_kw..];
                let ws_len = rest
                    .bytes()
                    .take_while(|b| *b == b' ' || *b == b'\t')
                    .count();
                if before_ok && ws_len > 0 {
                    let candidate_start = after_kw + ws_len;
                    let after_ws = &slice[candidate_start..];
                    if after_ws.starts_with(ident) {
                        let after_ident = &after_ws[ident.len()..];
                        let after_ok = !after_ident
                            .chars()
                            .next()
                            .is_some_and(is_ident_boundary_char);
                        if after_ok {
                            let sub =
                                Span::new(span.source(), start + candidate_start, ident.len());
                            return span_to_text_range(&sub);
                        }
                    }
                }
                search_from = after_kw;
            }
        }
    }
    find_ident_subrange(span, ident)
}

fn collect_used_symbols(node: &Spanned<SST>, used: &mut HashSet<UniqueSymbol>) {
    match &node.item {
        SST::Base(base) => match base {
            Base::Symbol(sym) => {
                used.insert(*sym);
            }
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                for x in xs {
                    collect_used_symbols(x, used);
                }
            }
            Base::Record(fs) | Base::NominalRecord(_, fs) => {
                for (_, v) in fs {
                    collect_used_symbols(v, used);
                }
            }
            Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                collect_used_symbols(b, used);
                for (_, v) in fs {
                    collect_used_symbols(v, used);
                }
            }
            Base::Assign(_, rhs)
            | Base::DeclareMut(_, rhs)
            | Base::MutAssign(_, rhs)
            | Base::Field(rhs, _)
            | Base::UnaryOp(_, rhs)
            | Base::Module(rhs, _)
            | Base::Raise(rhs)
            | Base::Warn(rhs)
            | Base::Defer(rhs)
            | Base::TypeAscribe(rhs, _) => {
                collect_used_symbols(rhs, used);
            }
            Base::TypeUse(tu) => {
                collect_used_symbols(&tu.0, used);
            }
            Base::BinOp(_, l, r) | Base::Call(l, r) => {
                collect_used_symbols(l, used);
                collect_used_symbols(r, used);
            }
            Base::If(c, t, e) => {
                collect_used_symbols(c, used);
                collect_used_symbols(t, used);
                collect_used_symbols(e, used);
            }
            Base::Match(s, arms) => {
                collect_used_symbols(s, used);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        collect_used_symbols(g, used);
                    }
                    collect_used_symbols(&arm.body, used);
                }
            }
            Base::Handle { body, arms, .. } => {
                collect_used_symbols(body, used);
                for arm in arms {
                    if let crate::construct::tree::HandleArmKind::Effect(eff) = &arm.kind {
                        collect_used_symbols(eff, used);
                    }
                    if let Some(g) = &arm.guard {
                        collect_used_symbols(g, used);
                    }
                    collect_used_symbols(&arm.body, used);
                }
            }
            Base::Restart { body, arms } => {
                collect_used_symbols(body, used);
                for arm in arms {
                    collect_used_symbols(&arm.body, used);
                }
            }
            Base::TypeDecl(td) => match &td.body {
                TypeDeclBody::Contract { predicate, .. } => {
                    collect_used_symbols(predicate, used);
                }
                TypeDeclBody::Record {
                    contract: Some(c), ..
                } => {
                    collect_used_symbols(&c.predicate, used);
                }
                _ => {}
            },
            Base::Impl(imp) => {
                for (_, _, body) in &imp.methods {
                    collect_used_symbols(body, used);
                }
            }
            Base::Wildcard
            | Base::Label(_, _)
            | Base::Lit(_)
            | Base::Effect(_, _)
            | Base::EffectAlias(_, _)
            | Base::Builtin(_)
            | Base::Trait(_)
            | Base::Use(_)
            | Base::Pub(_) => {}
        },
        SST::ScopedLambda(sl) => {
            collect_used_symbols(&sl.body, used);
        }
        SST::ScopedModule(sm) => {
            for (_, sym) in &sm.exports {
                used.insert(*sym);
            }
            collect_used_symbols(&sm.body, used);
        }
        SST::ScopedHandle(sh) => {
            collect_used_symbols(&sh.body, used);
            for arm in &sh.arms {
                if let HandleArmMatch::Effect(eff) = &arm.matcher {
                    collect_used_symbols(eff, used);
                }
                if let Some(g) = &arm.guard {
                    collect_used_symbols(g, used);
                }
                collect_used_symbols(&arm.body, used);
            }
        }
        SST::ScopedRestart(sr) => {
            collect_used_symbols(&sr.body, used);
            for arm in &sr.arms {
                collect_used_symbols(&arm.body, used);
            }
        }
        SST::ScopedDefer(sd) => {
            collect_used_symbols(&sd.body, used);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn record_pattern_candidates(
    pat: &Spanned<Pattern<UniqueSymbol>>,
    in_nominal_record_field: Option<&str>,
    skip_capitalized: bool,
    skip_names: Option<&HashSet<String>>,
    source_filter: &dyn Fn(&Span) -> bool,
    names: &HashMap<UniqueSymbol, String>,
    out: &mut Vec<CandidateBinding>,
) {
    match &pat.item {
        Pattern::Symbol(sym) => {
            if !source_filter(&pat.span) {
                return;
            }
            let Some(name) = names.get(sym) else {
                return;
            };
            if should_skip_lint_name(name) {
                return;
            }
            if skip_capitalized && name.chars().next().is_some_and(|c| c.is_uppercase()) {
                return;
            }
            if skip_names.is_some_and(|s| s.contains(name)) {
                return;
            }
            let is_record_punning = in_nominal_record_field == Some(name.as_str());
            out.push(CandidateBinding {
                sym: *sym,
                name: name.clone(),
                file: pat.span.source().path_display(),
                range: span_to_text_range(&pat.span),
                is_record_punning,
            });
        }
        Pattern::Typed(inner, _) | Pattern::Label(_, inner) => {
            record_pattern_candidates(
                inner,
                None,
                skip_capitalized,
                skip_names,
                source_filter,
                names,
                out,
            );
        }
        Pattern::As(alias, inner) => {
            if source_filter(&alias.span) {
                if let Some(name) = names.get(&alias.item) {
                    if !should_skip_lint_name(name)
                        && !(skip_capitalized
                            && name.chars().next().is_some_and(|c| c.is_uppercase()))
                        && !skip_names.is_some_and(|s| s.contains(name))
                    {
                        out.push(CandidateBinding {
                            sym: alias.item,
                            name: name.clone(),
                            file: alias.span.source().path_display(),
                            range: span_to_text_range(&alias.span),
                            is_record_punning: false,
                        });
                    }
                }
            }
            record_pattern_candidates(
                inner,
                None,
                skip_capitalized,
                skip_names,
                source_filter,
                names,
                out,
            );
        }
        Pattern::Tuple(items) => {
            for item in items {
                record_pattern_candidates(
                    item,
                    None,
                    skip_capitalized,
                    skip_names,
                    source_filter,
                    names,
                    out,
                );
            }
        }
        Pattern::List { head, rest } => {
            for item in head {
                record_pattern_candidates(
                    item,
                    None,
                    skip_capitalized,
                    skip_names,
                    source_filter,
                    names,
                    out,
                );
            }
            if let Some(r) = rest {
                record_pattern_candidates(
                    r,
                    None,
                    skip_capitalized,
                    skip_names,
                    source_filter,
                    names,
                    out,
                );
            }
        }
        Pattern::Record {
            name: rec_name,
            fields,
        } => {
            for (fname, fpat) in fields {
                let pun_field = if rec_name.is_some() {
                    Some(fname.as_str())
                } else {
                    None
                };
                record_pattern_candidates(
                    fpat,
                    pun_field,
                    skip_capitalized,
                    skip_names,
                    source_filter,
                    names,
                    out,
                );
            }
        }
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

fn is_wildcard_use_pattern(pat: &Spanned<Pattern<UniqueSymbol>>, stmt_span: &Span) -> bool {
    if let Pattern::Record {
        name: None, fields, ..
    } = &pat.item
    {
        !fields.is_empty() && fields.iter().all(|(_, fpat)| fpat.span == *stmt_span)
    } else {
        false
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_candidate_bindings(
    node: &Spanned<SST>,
    scope_mode: LintScope,
    is_root_block: bool,
    doc_pub_locals: &HashSet<String>,
    source_filter: &dyn Fn(&Span) -> bool,
    names: &HashMap<UniqueSymbol, String>,
    out: &mut Vec<CandidateBinding>,
) {
    match &node.item {
        SST::Base(base) => match base {
            Base::Block(stmts) => {
                let child_scope = if is_root_block
                    || span_starts_with_use(&node.span)
                    || span_starts_with_pub_use(&node.span)
                {
                    scope_mode
                } else {
                    LintScope::Local
                };
                for stmt in stmts {
                    collect_candidate_bindings(
                        stmt,
                        child_scope,
                        false,
                        doc_pub_locals,
                        source_filter,
                        names,
                        out,
                    );
                }
            }
            Base::Assign(pat, rhs) | Base::DeclareMut(pat, rhs) => {
                // Walk RHS first (scoped modules establish their own top-level scope).
                collect_candidate_bindings(
                    rhs,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    source_filter,
                    names,
                    out,
                );

                if span_starts_with_pub_use(&node.span) {
                    return;
                }
                let is_use = span_starts_with_use(&node.span);
                if is_use && is_wildcard_use_pattern(pat, &node.span) {
                    return;
                }

                match scope_mode {
                    LintScope::TopScript | LintScope::OpenModBody => {}
                    LintScope::TopPubModule => {
                        record_pattern_candidates(
                            pat,
                            None,
                            is_use,
                            Some(doc_pub_locals),
                            source_filter,
                            names,
                            out,
                        );
                    }
                    LintScope::PubModBody | LintScope::Local => {
                        record_pattern_candidates(
                            pat,
                            None,
                            is_use,
                            None,
                            source_filter,
                            names,
                            out,
                        );
                    }
                }
            }
            Base::MutAssign(_, rhs)
            | Base::Field(rhs, _)
            | Base::UnaryOp(_, rhs)
            | Base::Module(rhs, _)
            | Base::Raise(rhs)
            | Base::Warn(rhs)
            | Base::Defer(rhs)
            | Base::TypeAscribe(rhs, _) => {
                collect_candidate_bindings(
                    rhs,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    source_filter,
                    names,
                    out,
                );
            }
            Base::Tuple(xs) | Base::List(xs) => {
                for x in xs {
                    collect_candidate_bindings(
                        x,
                        LintScope::Local,
                        false,
                        doc_pub_locals,
                        source_filter,
                        names,
                        out,
                    );
                }
            }
            Base::Record(fs) | Base::NominalRecord(_, fs) => {
                for (_, v) in fs {
                    collect_candidate_bindings(
                        v,
                        LintScope::Local,
                        false,
                        doc_pub_locals,
                        source_filter,
                        names,
                        out,
                    );
                }
            }
            Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                collect_candidate_bindings(
                    b,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    source_filter,
                    names,
                    out,
                );
                for (_, v) in fs {
                    collect_candidate_bindings(
                        v,
                        LintScope::Local,
                        false,
                        doc_pub_locals,
                        source_filter,
                        names,
                        out,
                    );
                }
            }
            Base::BinOp(_, l, r) | Base::Call(l, r) => {
                collect_candidate_bindings(
                    l,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    source_filter,
                    names,
                    out,
                );
                collect_candidate_bindings(
                    r,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    source_filter,
                    names,
                    out,
                );
            }
            Base::If(c, t, e) => {
                collect_candidate_bindings(
                    c,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    source_filter,
                    names,
                    out,
                );
                collect_candidate_bindings(
                    t,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    source_filter,
                    names,
                    out,
                );
                collect_candidate_bindings(
                    e,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    source_filter,
                    names,
                    out,
                );
            }
            Base::Match(s, arms) => {
                collect_candidate_bindings(
                    s,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    source_filter,
                    names,
                    out,
                );
                for arm in arms {
                    record_pattern_candidates(
                        &arm.pattern,
                        None,
                        false,
                        None,
                        source_filter,
                        names,
                        out,
                    );
                    if let Some(g) = &arm.guard {
                        collect_candidate_bindings(
                            g,
                            LintScope::Local,
                            false,
                            doc_pub_locals,
                            source_filter,
                            names,
                            out,
                        );
                    }
                    collect_candidate_bindings(
                        &arm.body,
                        LintScope::Local,
                        false,
                        doc_pub_locals,
                        source_filter,
                        names,
                        out,
                    );
                }
            }
            Base::Handle { body, arms, .. } => {
                collect_candidate_bindings(
                    body,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    source_filter,
                    names,
                    out,
                );
                for arm in arms {
                    record_pattern_candidates(
                        &arm.pattern,
                        None,
                        false,
                        None,
                        source_filter,
                        names,
                        out,
                    );
                    if let Some(g) = &arm.guard {
                        collect_candidate_bindings(
                            g,
                            LintScope::Local,
                            false,
                            doc_pub_locals,
                            source_filter,
                            names,
                            out,
                        );
                    }
                    collect_candidate_bindings(
                        &arm.body,
                        LintScope::Local,
                        false,
                        doc_pub_locals,
                        source_filter,
                        names,
                        out,
                    );
                }
            }
            Base::Restart { body, arms } => {
                collect_candidate_bindings(
                    body,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    source_filter,
                    names,
                    out,
                );
                for arm in arms {
                    record_pattern_candidates(
                        &arm.pattern,
                        None,
                        false,
                        None,
                        source_filter,
                        names,
                        out,
                    );
                    collect_candidate_bindings(
                        &arm.body,
                        LintScope::Local,
                        false,
                        doc_pub_locals,
                        source_filter,
                        names,
                        out,
                    );
                }
            }
            Base::TypeDecl(td) => match &td.body {
                TypeDeclBody::Contract { predicate, .. } => {
                    collect_candidate_bindings(
                        predicate,
                        LintScope::Local,
                        false,
                        doc_pub_locals,
                        source_filter,
                        names,
                        out,
                    );
                }
                TypeDeclBody::Record {
                    contract: Some(c), ..
                } => {
                    collect_candidate_bindings(
                        &c.predicate,
                        LintScope::Local,
                        false,
                        doc_pub_locals,
                        source_filter,
                        names,
                        out,
                    );
                }
                _ => {}
            },
            Base::Impl(imp) => {
                for (_, _, body) in &imp.methods {
                    collect_candidate_bindings(
                        body,
                        LintScope::Local,
                        false,
                        doc_pub_locals,
                        source_filter,
                        names,
                        out,
                    );
                }
            }
            Base::Wildcard
            | Base::Symbol(_)
            | Base::Label(_, _)
            | Base::Lit(_)
            | Base::Effect(_, _)
            | Base::EffectAlias(_, _)
            | Base::Builtin(_)
            | Base::Trait(_)
            | Base::Use(_)
            | Base::Pub(_)
            | Base::TypeUse(_) => {}
        },
        SST::ScopedLambda(sl) => {
            record_pattern_candidates(&sl.arg, None, false, None, source_filter, names, out);
            collect_candidate_bindings(
                &sl.body,
                LintScope::Local,
                false,
                doc_pub_locals,
                source_filter,
                names,
                out,
            );
        }
        SST::ScopedModule(sm) => {
            let mod_scope = if sm.type_exports.is_some() {
                LintScope::PubModBody
            } else {
                LintScope::OpenModBody
            };
            collect_candidate_bindings(
                &sm.body,
                mod_scope,
                true,
                doc_pub_locals,
                source_filter,
                names,
                out,
            );
        }
        SST::ScopedHandle(sh) => {
            if let Some(cap_sym) = sh.cap_sym {
                if source_filter(&node.span) {
                    if let Some(cap_name) = names.get(&cap_sym) {
                        if !should_skip_lint_name(cap_name) {
                            out.push(CandidateBinding {
                                sym: cap_sym,
                                name: cap_name.clone(),
                                file: node.span.source().path_display(),
                                range: find_cap_ident_subrange(&node.span, cap_name),
                                is_record_punning: false,
                            });
                        }
                    }
                }
            }
            collect_candidate_bindings(
                &sh.body,
                LintScope::Local,
                false,
                doc_pub_locals,
                source_filter,
                names,
                out,
            );
            for arm in &sh.arms {
                if let HandleArmMatch::Effect(eff) = &arm.matcher {
                    collect_candidate_bindings(
                        eff,
                        LintScope::Local,
                        false,
                        doc_pub_locals,
                        source_filter,
                        names,
                        out,
                    );
                }
                record_pattern_candidates(
                    &arm.pattern,
                    None,
                    false,
                    None,
                    source_filter,
                    names,
                    out,
                );
                if let Some(g) = &arm.guard {
                    collect_candidate_bindings(
                        g,
                        LintScope::Local,
                        false,
                        doc_pub_locals,
                        source_filter,
                        names,
                        out,
                    );
                }
                collect_candidate_bindings(
                    &arm.body,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    source_filter,
                    names,
                    out,
                );
            }
        }
        SST::ScopedRestart(sr) => {
            collect_candidate_bindings(
                &sr.body,
                LintScope::Local,
                false,
                doc_pub_locals,
                source_filter,
                names,
                out,
            );
            for arm in &sr.arms {
                record_pattern_candidates(
                    &arm.pattern,
                    None,
                    false,
                    None,
                    source_filter,
                    names,
                    out,
                );
                collect_candidate_bindings(
                    &arm.body,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    source_filter,
                    names,
                    out,
                );
            }
        }
        SST::ScopedDefer(sd) => {
            collect_candidate_bindings(
                &sd.body,
                LintScope::Local,
                false,
                doc_pub_locals,
                source_filter,
                names,
                out,
            );
        }
    }
}

#[inline(never)]
fn collect_unused_binding_warnings_with_filter(
    sst: &Spanned<SST>,
    names: &HashMap<UniqueSymbol, String>,
    doc_has_pub: bool,
    doc_pub_locals: &HashSet<String>,
    source_filter: &dyn Fn(&Span) -> bool,
) -> Vec<(String, DiagnosticInfo)> {
    let mut used: HashSet<UniqueSymbol> = HashSet::new();
    collect_used_symbols(sst, &mut used);

    let initial_scope = if doc_has_pub {
        LintScope::TopPubModule
    } else {
        LintScope::TopScript
    };
    let mut candidates = Vec::new();
    collect_candidate_bindings(
        sst,
        initial_scope,
        true,
        doc_pub_locals,
        source_filter,
        names,
        &mut candidates,
    );

    let mut seen: HashSet<UniqueSymbol> = HashSet::new();
    let mut warnings = Vec::new();
    for cand in candidates {
        if used.contains(&cand.sym) || !seen.insert(cand.sym) {
            continue;
        }
        let hint = if cand.is_record_punning {
            format!(
                "Replace `{}` with `{} = _` to discard it, or bind `{} = _{}`",
                cand.name, cand.name, cand.name, cand.name
            )
        } else {
            format!("Prefix with `_{}` or replace with `_`", cand.name)
        };
        warnings.push((
            cand.file,
            DiagnosticInfo {
                message: format!("Unused variable `{}`", cand.name),
                range: cand.range,
                hint: Some(hint),
                macro_trace: Vec::new(),
            },
        ));
    }

    warnings.sort_by(|(fa, da), (fb, db)| {
        fa.cmp(fb)
            .then_with(|| da.range.start_byte.cmp(&db.range.start_byte))
            .then_with(|| da.range.end_byte.cmp(&db.range.end_byte))
    });
    warnings
}

fn collect_unused_binding_warnings_for_source(
    sst: &Spanned<SST>,
    user_source: &Arc<Source>,
    names: &HashMap<UniqueSymbol, String>,
    doc_has_pub: bool,
    doc_pub_locals: &HashSet<String>,
) -> Vec<DiagnosticInfo> {
    let filter = |span: &Span| is_user_span(span, user_source);
    collect_unused_binding_warnings_with_filter(sst, names, doc_has_pub, doc_pub_locals, &filter)
        .into_iter()
        .map(|(_, diag)| diag)
        .collect()
}

/// Runs the unused lexical binding linter across an entire multi-file
/// [`Module`] package, returning `(file_path, DiagnosticInfo)` warning pairs.
pub fn lint_module_with_prelude(module: &Module) -> Vec<(String, DiagnosticInfo)> {
    let (doc_has_pub, doc_pub_locals) = Lexer::lex(Arc::clone(module.source()))
        .ok()
        .and_then(|toks| Reader::read(toks).ok())
        .map(|tree| extract_raw_top_level_pub(&tree))
        .unwrap_or_default();

    let Ok((ast, symbols)) = build_module_ast_with_options(module, true, &[]) else {
        return Vec::new();
    };
    let Ok(cst) = Desugarer::desugar(ast) else {
        return Vec::new();
    };
    let Ok((sst, _, meta)) = Hoister::hoist_with_meta(cst, symbols) else {
        return Vec::new();
    };

    let filter = |span: &Span| {
        if span.macro_origin().is_some() {
            return false;
        }
        let path = span.source().path_display();
        path != "<prelude>" && !is_std_source_path(&path)
    };
    collect_unused_binding_warnings_with_filter(
        &sst,
        &meta.symbol_names,
        doc_has_pub,
        &doc_pub_locals,
        &filter,
    )
}
