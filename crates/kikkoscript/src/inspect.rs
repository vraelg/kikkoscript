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
        span::Span,
        ty::Scheme,
        Source, Spanned,
    },
    compat::*,
    compiler::{syntax::Syntax, Lexer, Reader},
    construct::{
        symbol::UniqueSymbol,
        token::TokenTree,
        tree::{Base, HandleArmMatch, Pattern, SST},
    },
    prelude::{inspect_user_tree_with_prelude, tokens_std_needs},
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

/// A top-level declaration exposed to editor outlines (`documentSymbol`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DocumentSymbolInfo {
    pub name: String,
    pub kind: DocumentSymbolKind,
    pub detail: Option<String>,
    pub range: TextRange,
    pub selection_range: TextRange,
}

/// Hover documentation bound to a source span.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HoverEntry {
    pub range: TextRange,
    pub contents: String,
}

/// Same-document go-to-definition mapping from an identifier reference span to
/// its declaration span.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DefinitionLink {
    pub origin: TextRange,
    pub target: TextRange,
}

/// Complete static inspection snapshot for a single KikkoScript document.
#[derive(Debug, Clone, Default)]
pub struct DocumentAnalysis {
    pub diagnostics: Vec<DiagnosticInfo>,
    pub symbols: Vec<DocumentSymbolInfo>,
    pub hovers: Vec<HoverEntry>,
    pub definitions: Vec<DefinitionLink>,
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
/// prelude, returning diagnostics, document symbols, hover signatures, and
/// go-to-definition links.
pub fn analyze_document(source: Arc<Source>) -> DocumentAnalysis {
    let mut analysis = DocumentAnalysis::default();

    let tokens = match Lexer::lex(Arc::clone(&source)) {
        Ok(toks) => toks,
        Err(err) => {
            analysis.diagnostics = syntax_to_diagnostics(&err, &source);
            return analysis;
        }
    };
    let std_needs = tokens_std_needs(&tokens);

    let user_tree = match Reader::read(tokens) {
        Ok(tree) => tree,
        Err(err) => {
            analysis.diagnostics = syntax_to_diagnostics(&err, &source);
            return analysis;
        }
    };

    // Collect `macro name = ...` symbols before macro expansion strips them.
    let (macro_symbols, macro_defs) = extract_raw_macro_symbols(&user_tree, &source);
    analysis.symbols.extend(macro_symbols);
    for (mname, mrange) in &macro_defs {
        analysis.hovers.push(HoverEntry {
            range: *mrange,
            contents: format!("```kk\nmacro {}\n```", mname),
        });
    }

    let pipeline = match inspect_user_tree_with_prelude(user_tree, std_needs) {
        Ok(out) => out,
        Err(err) => {
            analysis.diagnostics = syntax_to_diagnostics(&err, &source);
            return analysis;
        }
    };

    match &pipeline.result {
        Ok(inferred) => {
            analysis.document_type = Some(inferred.to_string());
        }
        Err(err) => {
            analysis.diagnostics = syntax_to_diagnostics(err, &source);
        }
    }

    let mut def_spans: HashMap<UniqueSymbol, TextRange> = HashMap::new();
    collect_defs_and_symbols(
        &pipeline.sst,
        true,
        &source,
        &pipeline.meta.symbol_names,
        &pipeline.env_schemes,
        &mut def_spans,
        &mut analysis.symbols,
    );
    collect_hovers_and_refs(
        &pipeline.sst,
        &source,
        &pipeline.meta.symbol_names,
        &pipeline.env_schemes,
        &def_spans,
        &mut analysis.hovers,
        &mut analysis.definitions,
    );

    analysis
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

fn extract_raw_macro_symbols(
    tree: &Spanned<TokenTree>,
    user_source: &Arc<Source>,
) -> (Vec<DocumentSymbolInfo>, Vec<(String, TextRange)>) {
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
                        symbols.push(DocumentSymbolInfo {
                            name: name.clone(),
                            kind: DocumentSymbolKind::Macro,
                            detail: Some("macro".to_string()),
                            range: full,
                            selection_range: sel,
                        });
                        defs.push((name.clone(), sel));
                    }
                }
            }
        }
    }
    (symbols, defs)
}

fn collect_pattern_defs(
    pat: &Spanned<Pattern<UniqueSymbol>>,
    user_source: &Arc<Source>,
    def_spans: &mut HashMap<UniqueSymbol, TextRange>,
    top_level_sink: Option<(&HashMap<UniqueSymbol, String>, &HashMap<UniqueSymbol, Scheme>, DocumentSymbolKind, TextRange, &mut Vec<DocumentSymbolInfo>)>,
) {
    match &pat.item {
        Pattern::Symbol(sym) => {
            if is_user_span(&pat.span, user_source) {
                let sel = span_to_text_range(&pat.span);
                def_spans.entry(*sym).or_insert(sel);
                if let Some((names, schemes, kind, full_range, out)) = top_level_sink {
                    if let Some(name) = names.get(sym) {
                        out.push(DocumentSymbolInfo {
                            name: name.clone(),
                            kind,
                            detail: schemes.get(sym).map(|s| s.to_string()),
                            range: full_range,
                            selection_range: sel,
                        });
                    }
                }
            }
        }
        Pattern::Typed(inner, _) | Pattern::Label(_, inner) => {
            collect_pattern_defs(inner, user_source, def_spans, top_level_sink);
        }
        Pattern::As(alias, inner) => {
            if let Some((names, schemes, kind, full_range, out)) = top_level_sink {
                if is_user_span(&alias.span, user_source) {
                    let sel = span_to_text_range(&alias.span);
                    def_spans.entry(alias.item).or_insert(sel);
                    if let Some(name) = names.get(&alias.item) {
                        out.push(DocumentSymbolInfo {
                            name: name.clone(),
                            kind,
                            detail: schemes.get(&alias.item).map(|s| s.to_string()),
                            range: full_range,
                            selection_range: sel,
                        });
                    }
                }
                collect_pattern_defs(
                    inner,
                    user_source,
                    def_spans,
                    Some((names, schemes, kind, full_range, out)),
                );
            } else {
                if is_user_span(&alias.span, user_source) {
                    let sel = span_to_text_range(&alias.span);
                    def_spans.entry(alias.item).or_insert(sel);
                }
                collect_pattern_defs(inner, user_source, def_spans, None);
            }
        }
        Pattern::Tuple(items) => {
            if let Some((names, schemes, kind, full_range, out)) = top_level_sink {
                for item in items {
                    collect_pattern_defs(
                        item,
                        user_source,
                        def_spans,
                        Some((names, schemes, kind, full_range, out)),
                    );
                }
            } else {
                for item in items {
                    collect_pattern_defs(item, user_source, def_spans, None);
                }
            }
        }
        Pattern::List { head, rest } => {
            if let Some((names, schemes, kind, full_range, out)) = top_level_sink {
                for item in head {
                    collect_pattern_defs(
                        item,
                        user_source,
                        def_spans,
                        Some((names, schemes, kind, full_range, out)),
                    );
                }
                if let Some(r) = rest {
                    collect_pattern_defs(
                        r,
                        user_source,
                        def_spans,
                        Some((names, schemes, kind, full_range, out)),
                    );
                }
            } else {
                for item in head {
                    collect_pattern_defs(item, user_source, def_spans, None);
                }
                if let Some(r) = rest {
                    collect_pattern_defs(r, user_source, def_spans, None);
                }
            }
        }
        Pattern::Record { fields, rest } => {
            if let Some((names, schemes, kind, full_range, out)) = top_level_sink {
                for (_, p) in fields {
                    collect_pattern_defs(
                        p,
                        user_source,
                        def_spans,
                        Some((names, schemes, kind, full_range, out)),
                    );
                }
                if let Some(r) = rest {
                    collect_pattern_defs(
                        r,
                        user_source,
                        def_spans,
                        Some((names, schemes, kind, full_range, out)),
                    );
                }
            } else {
                for (_, p) in fields {
                    collect_pattern_defs(p, user_source, def_spans, None);
                }
                if let Some(r) = rest {
                    collect_pattern_defs(r, user_source, def_spans, None);
                }
            }
        }
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

fn collect_defs_and_symbols(
    node: &Spanned<SST>,
    is_top_level: bool,
    user_source: &Arc<Source>,
    names: &HashMap<UniqueSymbol, String>,
    schemes: &HashMap<UniqueSymbol, Scheme>,
    def_spans: &mut HashMap<UniqueSymbol, TextRange>,
    symbols: &mut Vec<DocumentSymbolInfo>,
) {
    match &node.item {
        SST::Base(base) => match base {
            Base::Block(stmts) => {
                for stmt in stmts {
                    collect_defs_and_symbols(
                        stmt,
                        is_top_level,
                        user_source,
                        names,
                        schemes,
                        def_spans,
                        symbols,
                    );
                }
            }
            Base::Assign(pat, rhs) | Base::DeclareMut(pat, rhs) => {
                let kind = match &rhs.item {
                    SST::ScopedLambda(_) => DocumentSymbolKind::Function,
                    SST::ScopedModule(_) => DocumentSymbolKind::Module,
                    _ => DocumentSymbolKind::Variable,
                };
                if is_top_level && is_user_span(&node.span, user_source) {
                    let full_range = span_to_text_range(&node.span);
                    collect_pattern_defs(
                        pat,
                        user_source,
                        def_spans,
                        Some((names, schemes, kind, full_range, symbols)),
                    );
                } else {
                    collect_pattern_defs(pat, user_source, def_spans, None);
                }
                collect_defs_and_symbols(rhs, false, user_source, names, schemes, def_spans, symbols);
            }
            Base::MutAssign(_, rhs) => {
                collect_defs_and_symbols(rhs, false, user_source, names, schemes, def_spans, symbols);
            }
            Base::Effect(sym, name) => {
                if is_user_span(&node.span, user_source) {
                    let range = span_to_text_range(&node.span);
                    def_spans.entry(*sym).or_insert(range);
                    if is_top_level {
                        symbols.push(DocumentSymbolInfo {
                            name: name.clone(),
                            kind: DocumentSymbolKind::Effect,
                            detail: schemes.get(sym).map(|s| s.to_string()),
                            range,
                            selection_range: range,
                        });
                    }
                }
            }
            Base::TypeDecl(td) => {
                if is_top_level && is_user_span(&node.span, user_source) {
                    let range = span_to_text_range(&node.span);
                    let detail = if td.is_opaque {
                        format!("opaque type {}", td.name)
                    } else {
                        format!("type {}", td.name)
                    };
                    symbols.push(DocumentSymbolInfo {
                        name: td.name.clone(),
                        kind: DocumentSymbolKind::Type,
                        detail: Some(detail),
                        range,
                        selection_range: range,
                    });
                }
                if let crate::construct::tree::TypeDeclBody::Contract { predicate, .. } = &td.body {
                    collect_defs_and_symbols(
                        predicate,
                        false,
                        user_source,
                        names,
                        schemes,
                        def_spans,
                        symbols,
                    );
                }
            }
            Base::Trait(tr) => {
                if is_user_span(&node.span, user_source) {
                    let range = span_to_text_range(&node.span);
                    if is_top_level {
                        symbols.push(DocumentSymbolInfo {
                            name: tr.name.clone(),
                            kind: DocumentSymbolKind::Trait,
                            detail: Some(format!("trait {}", tr.name)),
                            range,
                            selection_range: range,
                        });
                    }
                    for m in &tr.methods {
                        if is_user_span(&m.sym.span, user_source) {
                            let mrange = span_to_text_range(&m.sym.span);
                            def_spans.entry(m.sym.item).or_insert(mrange);
                        }
                    }
                }
            }
            Base::Impl(imp) => {
                for (_, _, body) in &imp.methods {
                    collect_defs_and_symbols(
                        body,
                        false,
                        user_source,
                        names,
                        schemes,
                        def_spans,
                        symbols,
                    );
                }
            }
            Base::Tuple(xs) | Base::List(xs) => {
                for x in xs {
                    collect_defs_and_symbols(x, false, user_source, names, schemes, def_spans, symbols);
                }
            }
            Base::Record(fs) => {
                for (_, v) in fs {
                    collect_defs_and_symbols(v, false, user_source, names, schemes, def_spans, symbols);
                }
            }
            Base::RecordUpdate(b, fs) => {
                collect_defs_and_symbols(b, false, user_source, names, schemes, def_spans, symbols);
                for (_, v) in fs {
                    collect_defs_and_symbols(v, false, user_source, names, schemes, def_spans, symbols);
                }
            }
            Base::Field(r, _)
            | Base::UnaryOp(_, r)
            | Base::Module(r)
            | Base::Raise(r)
            | Base::Warn(r)
            | Base::Defer(r)
            | Base::TypeAscribe(r, _) => {
                collect_defs_and_symbols(r, false, user_source, names, schemes, def_spans, symbols);
            }
            Base::BinOp(_, l, r) | Base::Call(l, r) => {
                collect_defs_and_symbols(l, false, user_source, names, schemes, def_spans, symbols);
                collect_defs_and_symbols(r, false, user_source, names, schemes, def_spans, symbols);
            }
            Base::If(c, t, e) => {
                collect_defs_and_symbols(c, false, user_source, names, schemes, def_spans, symbols);
                collect_defs_and_symbols(t, false, user_source, names, schemes, def_spans, symbols);
                collect_defs_and_symbols(e, false, user_source, names, schemes, def_spans, symbols);
            }
            Base::Match(s, arms) => {
                collect_defs_and_symbols(s, false, user_source, names, schemes, def_spans, symbols);
                for arm in arms {
                    collect_pattern_defs(&arm.pattern, user_source, def_spans, None);
                    if let Some(g) = &arm.guard {
                        collect_defs_and_symbols(
                            g,
                            false,
                            user_source,
                            names,
                            schemes,
                            def_spans,
                            symbols,
                        );
                    }
                    collect_defs_and_symbols(
                        &arm.body,
                        false,
                        user_source,
                        names,
                        schemes,
                        def_spans,
                        symbols,
                    );
                }
            }
            Base::Handle { body, arms, .. } => {
                collect_defs_and_symbols(body, false, user_source, names, schemes, def_spans, symbols);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        collect_defs_and_symbols(
                            g,
                            false,
                            user_source,
                            names,
                            schemes,
                            def_spans,
                            symbols,
                        );
                    }
                    collect_defs_and_symbols(
                        &arm.body,
                        false,
                        user_source,
                        names,
                        schemes,
                        def_spans,
                        symbols,
                    );
                }
            }
            Base::Restart { body, arms } => {
                collect_defs_and_symbols(body, false, user_source, names, schemes, def_spans, symbols);
                for arm in arms {
                    collect_defs_and_symbols(
                        &arm.body,
                        false,
                        user_source,
                        names,
                        schemes,
                        def_spans,
                        symbols,
                    );
                }
            }
            Base::Lit(_)
            | Base::Wildcard
            | Base::Symbol(_)
            | Base::Builtin(_)
            | Base::Label(_, _)
            | Base::Use(_) => {}
        },
        SST::ScopedLambda(sl) => {
            collect_pattern_defs(&sl.arg, user_source, def_spans, None);
            collect_defs_and_symbols(
                &sl.body,
                false,
                user_source,
                names,
                schemes,
                def_spans,
                symbols,
            );
        }
        SST::ScopedModule(sm) => {
            collect_defs_and_symbols(
                &sm.body,
                false,
                user_source,
                names,
                schemes,
                def_spans,
                symbols,
            );
        }
        SST::ScopedHandle(sh) => {
            collect_defs_and_symbols(
                &sh.body,
                false,
                user_source,
                names,
                schemes,
                def_spans,
                symbols,
            );
            for arm in &sh.arms {
                if let HandleArmMatch::Effect(eff_expr) = &arm.matcher {
                    collect_defs_and_symbols(
                        eff_expr,
                        false,
                        user_source,
                        names,
                        schemes,
                        def_spans,
                        symbols,
                    );
                }
                collect_pattern_defs(&arm.pattern, user_source, def_spans, None);
                if let Some(g) = &arm.guard {
                    collect_defs_and_symbols(
                        g,
                        false,
                        user_source,
                        names,
                        schemes,
                        def_spans,
                        symbols,
                    );
                }
                collect_defs_and_symbols(
                    &arm.body,
                    false,
                    user_source,
                    names,
                    schemes,
                    def_spans,
                    symbols,
                );
            }
        }
        SST::ScopedRestart(sr) => {
            collect_defs_and_symbols(
                &sr.body,
                false,
                user_source,
                names,
                schemes,
                def_spans,
                symbols,
            );
            for arm in &sr.arms {
                collect_pattern_defs(&arm.pattern, user_source, def_spans, None);
                collect_defs_and_symbols(
                    &arm.body,
                    false,
                    user_source,
                    names,
                    schemes,
                    def_spans,
                    symbols,
                );
            }
        }
        SST::ScopedDefer(sd) => {
            collect_defs_and_symbols(
                &sd.body,
                false,
                user_source,
                names,
                schemes,
                def_spans,
                symbols,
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
    hovers: &mut Vec<HoverEntry>,
) {
    if !is_user_span(span, user_source) {
        return;
    }
    if let Some(scheme) = schemes.get(&sym) {
        let name = names
            .get(&sym)
            .map(String::as_str)
            .unwrap_or("_");
        hovers.push(HoverEntry {
            range: span_to_text_range(span),
            contents: format!("```kk\n{}: {}\n```", name, scheme),
        });
    }
}

fn collect_pattern_hovers(
    pat: &Spanned<Pattern<UniqueSymbol>>,
    user_source: &Arc<Source>,
    names: &HashMap<UniqueSymbol, String>,
    schemes: &HashMap<UniqueSymbol, Scheme>,
    hovers: &mut Vec<HoverEntry>,
) {
    match &pat.item {
        Pattern::Symbol(sym) => {
            push_symbol_hover(*sym, &pat.span, user_source, names, schemes, hovers);
        }
        Pattern::Typed(inner, _) | Pattern::Label(_, inner) => {
            collect_pattern_hovers(inner, user_source, names, schemes, hovers);
        }
        Pattern::As(alias, inner) => {
            push_symbol_hover(alias.item, &alias.span, user_source, names, schemes, hovers);
            collect_pattern_hovers(inner, user_source, names, schemes, hovers);
        }
        Pattern::Tuple(xs) => {
            for x in xs {
                collect_pattern_hovers(x, user_source, names, schemes, hovers);
            }
        }
        Pattern::List { head, rest } => {
            for x in head {
                collect_pattern_hovers(x, user_source, names, schemes, hovers);
            }
            if let Some(r) = rest {
                collect_pattern_hovers(r, user_source, names, schemes, hovers);
            }
        }
        Pattern::Record { fields, rest } => {
            for (_, p) in fields {
                collect_pattern_hovers(p, user_source, names, schemes, hovers);
            }
            if let Some(r) = rest {
                collect_pattern_hovers(r, user_source, names, schemes, hovers);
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
    def_spans: &HashMap<UniqueSymbol, TextRange>,
    hovers: &mut Vec<HoverEntry>,
    definitions: &mut Vec<DefinitionLink>,
) {
    match &node.item {
        SST::Base(base) => match base {
            Base::Symbol(sym) => {
                push_symbol_hover(*sym, &node.span, user_source, names, schemes, hovers);
                if is_user_span(&node.span, user_source) {
                    if let Some(&target) = def_spans.get(sym) {
                        definitions.push(DefinitionLink {
                            origin: span_to_text_range(&node.span),
                            target,
                        });
                    }
                }
            }
            Base::Effect(sym, _) => {
                push_symbol_hover(*sym, &node.span, user_source, names, schemes, hovers);
            }
            Base::TypeDecl(td) => {
                if is_user_span(&node.span, user_source) {
                    let kw = if td.is_opaque { "opaque type" } else { "type" };
                    hovers.push(HoverEntry {
                        range: span_to_text_range(&node.span),
                        contents: format!("```kk\n{} {}\n```", kw, td.name),
                    });
                }
                if let crate::construct::tree::TypeDeclBody::Contract { predicate, .. } = &td.body {
                    collect_hovers_and_refs(
                        predicate,
                        user_source,
                        names,
                        schemes,
                        def_spans,
                        hovers,
                        definitions,
                    );
                }
            }
            Base::Trait(tr) => {
                if is_user_span(&node.span, user_source) {
                    hovers.push(HoverEntry {
                        range: span_to_text_range(&node.span),
                        contents: format!("```kk\ntrait {}\n```", tr.name),
                    });
                    for m in &tr.methods {
                        push_symbol_hover(
                            m.sym.item,
                            &m.sym.span,
                            user_source,
                            names,
                            schemes,
                            hovers,
                        );
                    }
                }
            }
            Base::Impl(imp) => {
                for (_, _, body) in &imp.methods {
                    collect_hovers_and_refs(
                        body,
                        user_source,
                        names,
                        schemes,
                        def_spans,
                        hovers,
                        definitions,
                    );
                }
            }
            Base::Assign(pat, rhs) | Base::DeclareMut(pat, rhs) | Base::MutAssign(pat, rhs) => {
                collect_pattern_hovers(pat, user_source, names, schemes, hovers);
                collect_hovers_and_refs(rhs, user_source, names, schemes, def_spans, hovers, definitions);
            }
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                for x in xs {
                    collect_hovers_and_refs(
                        x,
                        user_source,
                        names,
                        schemes,
                        def_spans,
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
                        def_spans,
                        hovers,
                        definitions,
                    );
                }
            }
            Base::RecordUpdate(b, fs) => {
                collect_hovers_and_refs(b, user_source, names, schemes, def_spans, hovers, definitions);
                for (_, v) in fs {
                    collect_hovers_and_refs(
                        v,
                        user_source,
                        names,
                        schemes,
                        def_spans,
                        hovers,
                        definitions,
                    );
                }
            }
            Base::Field(r, _)
            | Base::UnaryOp(_, r)
            | Base::Module(r)
            | Base::Raise(r)
            | Base::Warn(r)
            | Base::Defer(r)
            | Base::TypeAscribe(r, _) => {
                collect_hovers_and_refs(r, user_source, names, schemes, def_spans, hovers, definitions);
            }
            Base::BinOp(_, l, r) | Base::Call(l, r) => {
                collect_hovers_and_refs(l, user_source, names, schemes, def_spans, hovers, definitions);
                collect_hovers_and_refs(r, user_source, names, schemes, def_spans, hovers, definitions);
            }
            Base::If(c, t, e) => {
                collect_hovers_and_refs(c, user_source, names, schemes, def_spans, hovers, definitions);
                collect_hovers_and_refs(t, user_source, names, schemes, def_spans, hovers, definitions);
                collect_hovers_and_refs(e, user_source, names, schemes, def_spans, hovers, definitions);
            }
            Base::Match(s, arms) => {
                collect_hovers_and_refs(s, user_source, names, schemes, def_spans, hovers, definitions);
                for arm in arms {
                    collect_pattern_hovers(&arm.pattern, user_source, names, schemes, hovers);
                    if let Some(g) = &arm.guard {
                        collect_hovers_and_refs(
                            g,
                            user_source,
                            names,
                            schemes,
                            def_spans,
                            hovers,
                            definitions,
                        );
                    }
                    collect_hovers_and_refs(
                        &arm.body,
                        user_source,
                        names,
                        schemes,
                        def_spans,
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
                    def_spans,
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
                            def_spans,
                            hovers,
                            definitions,
                        );
                    }
                    collect_hovers_and_refs(
                        &arm.body,
                        user_source,
                        names,
                        schemes,
                        def_spans,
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
                    def_spans,
                    hovers,
                    definitions,
                );
                for arm in arms {
                    collect_hovers_and_refs(
                        &arm.body,
                        user_source,
                        names,
                        schemes,
                        def_spans,
                        hovers,
                        definitions,
                    );
                }
            }
            Base::Lit(_)
            | Base::Wildcard
            | Base::Builtin(_)
            | Base::Label(_, _)
            | Base::Use(_) => {}
        },
        SST::ScopedLambda(sl) => {
            collect_pattern_hovers(&sl.arg, user_source, names, schemes, hovers);
            collect_hovers_and_refs(
                &sl.body,
                user_source,
                names,
                schemes,
                def_spans,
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
                def_spans,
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
                def_spans,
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
                        def_spans,
                        hovers,
                        definitions,
                    );
                }
                collect_pattern_hovers(&arm.pattern, user_source, names, schemes, hovers);
                if let Some(g) = &arm.guard {
                    collect_hovers_and_refs(
                        g,
                        user_source,
                        names,
                        schemes,
                        def_spans,
                        hovers,
                        definitions,
                    );
                }
                collect_hovers_and_refs(
                    &arm.body,
                    user_source,
                    names,
                    schemes,
                    def_spans,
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
                def_spans,
                hovers,
                definitions,
            );
            for arm in &sr.arms {
                collect_pattern_hovers(&arm.pattern, user_source, names, schemes, hovers);
                collect_hovers_and_refs(
                    &arm.body,
                    user_source,
                    names,
                    schemes,
                    def_spans,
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
                def_spans,
                hovers,
                definitions,
            );
        }
    }
}
