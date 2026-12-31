//! Markdown API documentation generator (`kk doc`).
//!
//! Extracts module-level (`;;;;`) and declaration-attached (`;;;`) doc comments paired with
//! inferred and annotated Hindley-Milner / Castagna / Koka effect-row
//! signatures via [`crate::inspect::analyze_document`], rendering Markdown
//! tables and reference sections matching `docs/api.md`.
//!
//! Works under `#![no_std] + alloc` with zero external crate dependencies.

use core::fmt::Write as _;

use crate::{
    common::{Module, Source},
    compat::*,
    inspect::{
        analyze_document, analyze_module_document, docs::is_synthetic_sym_name,
        highlight_kk_ansi_with_shared_budget, push_sanitized_terminal_text, DiagnosticInfo,
        DocumentSymbolInfo, DocumentSymbolKind, DEFAULT_HIGHLIGHT_STEP_BUDGET,
        MAX_HIGHLIGHT_RENDER_BYTES,
    },
};

pub use crate::inspect::{highlight_kk_ansi, highlight_kk_html};

/// Extracted documentation model for a single KikkoScript `.kk` module.
#[derive(Debug, Clone)]
pub struct ModuleDoc {
    pub title: String,
    pub path: String,
    pub module_doc: Option<String>,
    pub symbols: Vec<DocumentSymbolInfo>,
    pub diagnostics: Vec<DiagnosticInfo>,
}

fn source_path_string(source: &Source) -> String {
    source.path_str().to_string()
}

/// Maximum total projected symbol nodes allocated during `kk doc` alias expansion.
const MAX_DOCGEN_SYMBOLS: usize = 4_096;
/// Maximum cumulative byte budget for `kk doc` symbol projection clones (2 MiB).
const MAX_DOCGEN_PROJECTION_BYTES: usize = 2 * 1024 * 1024;

#[derive(Debug, Clone, Copy)]
struct ProjectionBudget {
    remaining_nodes: usize,
    remaining_bytes: usize,
}

impl ProjectionBudget {
    fn new(max_nodes: usize, max_bytes: usize) -> Self {
        Self {
            remaining_nodes: max_nodes,
            remaining_bytes: max_bytes,
        }
    }

    fn debit_primary(&mut self, nodes: usize, bytes: usize) {
        self.remaining_nodes = self.remaining_nodes.saturating_sub(nodes);
        self.remaining_bytes = self.remaining_bytes.saturating_sub(bytes);
    }

    fn try_consume(&mut self, nodes: usize, bytes: usize) -> bool {
        if nodes > self.remaining_nodes || bytes > self.remaining_bytes {
            return false;
        }
        self.remaining_nodes -= nodes;
        self.remaining_bytes -= bytes;
        true
    }
}

fn symbol_parts_bytes(name: &str, detail: Option<&str>, doc: Option<&str>) -> usize {
    core::mem::size_of::<DocumentSymbolInfo>()
        .saturating_add(name.len())
        .saturating_add(detail.map_or(0, str::len))
        .saturating_add(doc.map_or(0, str::len))
}

fn is_ident_continue(ch: char) -> bool {
    ch.is_alphanumeric() || ch == '-' || ch == '_'
}

fn rewrite_projected_detail(
    detail: &str,
    local_name: &str,
    exp_name: &str,
    kind: DocumentSymbolKind,
) -> String {
    if local_name == exp_name {
        return detail.to_string();
    }
    if let Some(rest) = detail
        .strip_prefix(local_name)
        .and_then(|s| s.strip_prefix(" :: "))
    {
        return format!("{} :: {}", exp_name, rest);
    }
    let prefixes: &[&str] = match kind {
        DocumentSymbolKind::Type => &["opaque record ", "opaque type ", "record ", "type "],
        DocumentSymbolKind::Trait => &["trait "],
        DocumentSymbolKind::Effect => &["effect "],
        _ => &[],
    };
    for prefix in prefixes {
        if let Some(after_prefix) = detail.strip_prefix(prefix) {
            if let Some(rest) = after_prefix.strip_prefix(local_name) {
                if rest.chars().next().is_none_or(|c| !is_ident_continue(c)) {
                    return format!("{}{}{}", prefix, exp_name, rest);
                }
            }
        }
    }
    detail.to_string()
}

fn filter_public_symbols(symbols: Vec<DocumentSymbolInfo>) -> Vec<DocumentSymbolInfo> {
    let mut budget = ProjectionBudget::new(MAX_DOCGEN_SYMBOLS, MAX_DOCGEN_PROJECTION_BYTES);
    filter_public_symbols_budgeted(symbols, &mut budget).0
}

fn filter_public_symbols_budgeted(
    symbols: Vec<DocumentSymbolInfo>,
    budget: &mut ProjectionBudget,
) -> (Vec<DocumentSymbolInfo>, usize, usize) {
    let mut out = Vec::new();
    let mut out_nodes = 0usize;
    let mut out_bytes = 0usize;

    for mut sym in symbols {
        if !sym.is_public || is_synthetic_sym_name(&sym.name) {
            continue;
        }
        let raw_exported = core::mem::take(&mut sym.exported_names);

        if raw_exported.is_empty() {
            let own_bytes =
                symbol_parts_bytes(&sym.name, sym.detail.as_deref(), sym.doc.as_deref());
            budget.debit_primary(1, own_bytes);
            let (children, children_nodes, children_bytes) = if sym.children.is_empty() {
                (Vec::new(), 0, 0)
            } else {
                filter_public_symbols_budgeted(sym.children, budget)
            };
            sym.children = children;
            out.push(sym);
            out_nodes = out_nodes.saturating_add(1).saturating_add(children_nodes);
            out_bytes = out_bytes
                .saturating_add(own_bytes)
                .saturating_add(children_bytes);
            continue;
        }

        // Deduplicate and filter synthetic export aliases in O(K).
        let mut valid_exports: Vec<&str> = Vec::with_capacity(raw_exported.len());
        let mut seen_exp: HashSet<&str> = HashSet::new();
        for exp in &raw_exported {
            if !is_synthetic_sym_name(exp) && seen_exp.insert(exp.as_str()) {
                valid_exports.push(exp.as_str());
            }
        }
        if valid_exports.is_empty() {
            continue;
        }

        if valid_exports.len() == 1 {
            let exp = valid_exports[0];
            if exp != sym.name {
                sym.detail = sym
                    .detail
                    .as_deref()
                    .map(|d| rewrite_projected_detail(d, &sym.name, exp, sym.kind));
                sym.name = exp.to_string();
            }
            let own_bytes =
                symbol_parts_bytes(&sym.name, sym.detail.as_deref(), sym.doc.as_deref());
            budget.debit_primary(1, own_bytes);
            let (children, children_nodes, children_bytes) = if sym.children.is_empty() {
                (Vec::new(), 0, 0)
            } else {
                filter_public_symbols_budgeted(sym.children, budget)
            };
            sym.children = children;
            out.push(sym);
            out_nodes = out_nodes.saturating_add(1).saturating_add(children_nodes);
            out_bytes = out_bytes
                .saturating_add(own_bytes)
                .saturating_add(children_bytes);
            continue;
        }

        // Multi-alias export (`valid_exports.len() >= 2`):
        // 1. Pre-compute primary entry metadata and debit its primary node.
        let primary_exp = valid_exports[0];
        let primary_detail = if primary_exp != sym.name {
            sym.detail
                .as_deref()
                .map(|d| rewrite_projected_detail(d, &sym.name, primary_exp, sym.kind))
        } else {
            None
        };
        let primary_own_bytes = symbol_parts_bytes(
            primary_exp,
            primary_detail.as_deref().or(sym.detail.as_deref()),
            sym.doc.as_deref(),
        );
        budget.debit_primary(1, primary_own_bytes);

        // 2. Recursively project children once before considering alias clones.
        let (children, children_nodes, children_bytes) = if sym.children.is_empty() {
            (Vec::new(), 0, 0)
        } else {
            filter_public_symbols_budgeted(sym.children, budget)
        };
        sym.children = children;

        // 3. Emit additional alias clones strictly within remaining node and byte budgets.
        let subtree_nodes = 1usize.saturating_add(children_nodes);
        let detail_min_len = sym
            .detail
            .as_deref()
            .map_or(0, |d| d.len().saturating_sub(sym.name.len()));
        let doc_len = sym.doc.as_deref().map_or(0, str::len);
        let mut extras = Vec::new();
        let mut extras_nodes = 0usize;
        let mut extras_bytes = 0usize;

        for &exp in &valid_exports[1..] {
            let min_clone_bytes = core::mem::size_of::<DocumentSymbolInfo>()
                .saturating_add(exp.len())
                .saturating_add(detail_min_len)
                .saturating_add(doc_len)
                .saturating_add(children_bytes);
            if subtree_nodes > budget.remaining_nodes || min_clone_bytes > budget.remaining_bytes {
                break;
            }
            let alias_detail = if exp != sym.name {
                sym.detail
                    .as_deref()
                    .map(|d| rewrite_projected_detail(d, &sym.name, exp, sym.kind))
            } else {
                None
            };
            let alias_own_bytes = symbol_parts_bytes(
                exp,
                alias_detail.as_deref().or(sym.detail.as_deref()),
                sym.doc.as_deref(),
            );
            let clone_bytes = alias_own_bytes.saturating_add(children_bytes);
            if !budget.try_consume(subtree_nodes, clone_bytes) {
                break;
            }
            let mut cloned = sym.clone();
            if let Some(d) = alias_detail {
                cloned.detail = Some(d);
            }
            cloned.name = exp.to_string();
            extras.push(cloned);
            extras_nodes = extras_nodes.saturating_add(subtree_nodes);
            extras_bytes = extras_bytes.saturating_add(clone_bytes);
        }

        // 4. Finalize primary entry in place (preserving `@pub` declaration order).
        if let Some(d) = primary_detail {
            sym.detail = Some(d);
        }
        if primary_exp != sym.name {
            sym.name = primary_exp.to_string();
        }
        out.push(sym);
        out.extend(extras);
        out_nodes = out_nodes
            .saturating_add(subtree_nodes)
            .saturating_add(extras_nodes);
        out_bytes = out_bytes
            .saturating_add(primary_own_bytes)
            .saturating_add(children_bytes)
            .saturating_add(extras_bytes);
    }

    (out, out_nodes, out_bytes)
}

fn format_module_summary(sym: &DocumentSymbolInfo) -> String {
    if sym.children.is_empty() {
        "module do ... end".to_string()
    } else if sym.children.len() <= 4 {
        let names: Vec<&str> = sym.children.iter().map(|c| c.name.as_str()).collect();
        format!("module {{ {} }}", names.join(", "))
    } else {
        format!("module ({} public exports)", sym.children.len())
    }
}

/// Extracts module-level and public symbol-level documentation plus inferred
/// and annotated type/effect signatures from a KikkoScript [`Source`].
///
/// When a file or nested `module do ... end` declares `@pub`, private helpers are
/// omitted from the extracted API documentation.
pub fn extract_module_doc(source: Arc<Source>) -> ModuleDoc {
    let path = source_path_string(&source);
    let title = derive_module_title(&path);
    let analysis = analyze_document(source);
    ModuleDoc {
        title,
        path,
        module_doc: analysis.module_doc,
        symbols: filter_public_symbols(analysis.symbols),
        diagnostics: analysis.diagnostics,
    }
}

/// Extracts public API documentation for the root [`Source`] of a multi-file
/// [`Module`] tree with all sibling/dependency modules in scope so cross-module
/// `use` imports resolve cleanly.
pub fn extract_module_doc_in_module(module: &Module) -> ModuleDoc {
    let path = source_path_string(module.source());
    let title = derive_module_title(&path);
    let analysis = analyze_module_document(module);
    ModuleDoc {
        title,
        path,
        module_doc: analysis.module_doc,
        symbols: filter_public_symbols(analysis.symbols),
        diagnostics: analysis.diagnostics,
    }
}

/// Renders a single [`ModuleDoc`] to clean Markdown matching `docs/api.md`.
pub fn render_module_markdown(doc: &ModuleDoc) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "# {}\n", doc.title);
    render_module_body(doc, 2, &mut out);
    out
}

/// Renders multiple [`ModuleDoc`]s into a single combined Markdown reference
/// document with a table of contents.
pub fn render_package_markdown(package_title: &str, modules: &[ModuleDoc]) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "# {}\n", package_title);
    if modules.len() > 1 {
        let _ = writeln!(out, "## Modules\n");
        let _ = writeln!(out, "| Module | Source | Symbols |");
        let _ = writeln!(out, "|---|---|---|");
        for m in modules {
            let _ = writeln!(
                out,
                "| `{}` | `{}` | {} |",
                escape_md_cell(&m.title),
                escape_md_cell(&m.path),
                m.symbols.len()
            );
        }
        out.push('\n');
    }
    for (idx, m) in modules.iter().enumerate() {
        if idx > 0 {
            let _ = writeln!(out, "---\n");
        }
        if modules.len() > 1 {
            let _ = writeln!(out, "## Module `{}`\n", m.title);
            render_module_body(m, 3, &mut out);
        } else {
            render_module_body(m, 2, &mut out);
        }
    }
    out
}

fn strip_commonmark_fence_indent(line: &str) -> Option<&str> {
    let spaces = line.bytes().take_while(|&b| b == b' ').count();
    if spaces <= 3 {
        Some(&line[spaces..])
    } else {
        None
    }
}

fn is_commonmark_closing_fence(line: &str, fence_char: u8, fence_len: usize) -> bool {
    let Some(after_indent) = strip_commonmark_fence_indent(line) else {
        return false;
    };
    let count = after_indent.bytes().take_while(|&b| b == fence_char).count();
    count >= fence_len
        && after_indent[count..]
            .bytes()
            .all(|b| b == b' ' || b == b'\t')
}

/// Optionally colorizes fenced ```` ```kk ```` / ```` ```kikkoscript ````
/// code blocks inside rendered `markdown` using [`highlight_kk_ansi`].
///
/// When `use_color` is `false`, returns `markdown` verbatim with zero changes.
/// When `use_color` is `true`, recognizes CommonMark fenced blocks strictly
/// with `0..=3` leading spaces, enforces a single cumulative step budget
/// ([`DEFAULT_HIGHLIGHT_STEP_BUDGET`]) and highlighted byte budget
/// ([`MAX_HIGHLIGHT_RENDER_BYTES`]) across all `kk` blocks in the document, and
/// neutralizes raw terminal control and Unicode BiDi override characters on
/// both Markdown prose lines and code blocks.
pub fn render_markdown_ansi(markdown: &str, use_color: bool) -> String {
    render_markdown_ansi_budgeted(
        markdown,
        use_color,
        DEFAULT_HIGHLIGHT_STEP_BUDGET,
        MAX_HIGHLIGHT_RENDER_BYTES,
    )
}

fn render_markdown_ansi_budgeted(
    markdown: &str,
    use_color: bool,
    mut step_budget: usize,
    mut remaining_render_bytes: usize,
) -> String {
    if !use_color || markdown.is_empty() {
        return markdown.to_string();
    }

    enum FenceMode {
        None,
        NonKk { fence_char: u8, fence_len: usize },
        Kk { fence_char: u8, fence_len: usize },
    }

    let mut mode = FenceMode::None;
    let mut out = String::with_capacity(markdown.len().saturating_add(markdown.len() / 4));
    let mut kk_block = String::new();

    for segment in markdown.split_inclusive('\n') {
        let (line, ending) = match segment.strip_suffix('\n') {
            Some(before_nl) => match before_nl.strip_suffix('\r') {
                Some(before_cr) => (before_cr, "\r\n"),
                None => (before_nl, "\n"),
            },
            None => (segment, ""),
        };

        match mode {
            FenceMode::None => {
                if let Some(after_indent) = strip_commonmark_fence_indent(line) {
                    if let Some(first) = after_indent.bytes().next() {
                        if first == b'`' || first == b'~' {
                            let count = after_indent.bytes().take_while(|&b| b == first).count();
                            if count >= 3 {
                                let info = after_indent[count..].trim();
                                if !(first == b'`' && info.contains('`')) {
                                    let lang = info
                                        .split(|c: char| c == ',' || c.is_ascii_whitespace())
                                        .find(|s| !s.is_empty());
                                    if matches!(lang, Some("kk" | "kikkoscript")) {
                                        mode = FenceMode::Kk {
                                            fence_char: first,
                                            fence_len: count,
                                        };
                                        kk_block.clear();
                                    } else {
                                        mode = FenceMode::NonKk {
                                            fence_char: first,
                                            fence_len: count,
                                        };
                                    }
                                }
                            }
                        }
                    }
                }
                push_sanitized_terminal_text(&mut out, line);
                out.push_str(ending);
            }
            FenceMode::NonKk {
                fence_char,
                fence_len,
            } => {
                if is_commonmark_closing_fence(line, fence_char, fence_len) {
                    mode = FenceMode::None;
                }
                push_sanitized_terminal_text(&mut out, line);
                out.push_str(ending);
            }
            FenceMode::Kk {
                fence_char,
                fence_len,
            } => {
                if is_commonmark_closing_fence(line, fence_char, fence_len) {
                    highlight_kk_ansi_with_shared_budget(
                        &kk_block,
                        true,
                        &mut step_budget,
                        &mut remaining_render_bytes,
                        &mut out,
                    );
                    kk_block.clear();
                    mode = FenceMode::None;
                    push_sanitized_terminal_text(&mut out, line);
                    out.push_str(ending);
                } else {
                    kk_block.push_str(line);
                    kk_block.push_str(ending);
                }
            }
        }
    }

    if !kk_block.is_empty() {
        highlight_kk_ansi_with_shared_budget(
            &kk_block,
            true,
            &mut step_budget,
            &mut remaining_render_bytes,
            &mut out,
        );
    }

    out
}

fn render_module_body(doc: &ModuleDoc, base_level: usize, out: &mut String) {
    if let Some(ref intro) = doc.module_doc {
        let _ = writeln!(out, "{}\n", intro.trim());
    }

    if doc.symbols.is_empty() {
        let _ = writeln!(out, "*No public declarations found.*\n");
        return;
    }

    // Overview index table matching `docs/api.md`.
    let _ = writeln!(out, "| Symbol | Kind | Signature |");
    let _ = writeln!(out, "|---|---|---|");
    for sym in &doc.symbols {
        let sig_cell = if sym.kind == DocumentSymbolKind::Module {
            format!("`{}`", escape_md_cell(&format_module_summary(sym)))
        } else {
            match &sym.detail {
                Some(d) => format!("`{}`", escape_md_cell(d)),
                None => "—".to_string(),
            }
        };
        let _ = writeln!(
            out,
            "| `{}` | {} | {} |",
            escape_md_cell(&sym.name),
            kind_label(sym.kind),
            sig_cell
        );
    }
    out.push('\n');

    let types: Vec<&DocumentSymbolInfo> = doc
        .symbols
        .iter()
        .filter(|s| s.kind == DocumentSymbolKind::Type)
        .collect();
    let effects: Vec<&DocumentSymbolInfo> = doc
        .symbols
        .iter()
        .filter(|s| s.kind == DocumentSymbolKind::Effect)
        .collect();
    let traits: Vec<&DocumentSymbolInfo> = doc
        .symbols
        .iter()
        .filter(|s| s.kind == DocumentSymbolKind::Trait)
        .collect();
    let funcs_and_vals: Vec<&DocumentSymbolInfo> = doc
        .symbols
        .iter()
        .filter(|s| {
            matches!(
                s.kind,
                DocumentSymbolKind::Function
                    | DocumentSymbolKind::Variable
                    | DocumentSymbolKind::Macro
            )
        })
        .collect();
    let modules: Vec<&DocumentSymbolInfo> = doc
        .symbols
        .iter()
        .filter(|s| s.kind == DocumentSymbolKind::Module)
        .collect();

    render_section("Types", &types, base_level, None, out);
    render_section("Effects", &effects, base_level, None, out);
    render_section("Traits", &traits, base_level, None, out);
    render_section("Functions & Values", &funcs_and_vals, base_level, None, out);
    render_section("Modules", &modules, base_level, None, out);
}

fn render_section(
    heading: &str,
    items: &[&DocumentSymbolInfo],
    level: usize,
    prefix: Option<&str>,
    out: &mut String,
) {
    if items.is_empty() {
        return;
    }
    write_heading(out, level, heading);
    for sym in items {
        render_symbol_entry(sym, level + 1, prefix, out);
    }
}

fn render_symbol_entry(
    sym: &DocumentSymbolInfo,
    level: usize,
    prefix: Option<&str>,
    out: &mut String,
) {
    let display_name = match prefix {
        Some(p) => format!("{}.{}", p, sym.name),
        None => sym.name.clone(),
    };
    write_heading(out, level, &format!("`{}`", display_name));

    let code_sig = format_symbol_code_block(sym, &display_name);
    let _ = writeln!(out, "```kk,ignore\n{}\n```\n", code_sig);

    if let Some(ref doc) = sym.doc {
        if !doc.trim().is_empty() {
            let _ = writeln!(out, "{}\n", doc.trim());
        }
    }

    if sym.kind == DocumentSymbolKind::Trait && !sym.children.is_empty() {
        let has_docs = sym
            .children
            .iter()
            .any(|m| m.doc.as_deref().is_some_and(|d| !d.trim().is_empty()));
        if has_docs {
            let _ = writeln!(out, "| Method | Signature | Description |");
            let _ = writeln!(out, "|---|---|---|");
            for m in &sym.children {
                let sig = m
                    .detail
                    .as_deref()
                    .map(|d| format!("`{}`", escape_md_cell(d)))
                    .unwrap_or_else(|| "—".to_string());
                let desc = m
                    .doc
                    .as_deref()
                    .map(|d| escape_md_cell(d.trim()))
                    .filter(|d| !d.is_empty())
                    .unwrap_or_else(|| "—".to_string());
                let _ = writeln!(
                    out,
                    "| `{}` | {} | {} |",
                    escape_md_cell(&m.name),
                    sig,
                    desc
                );
            }
        } else {
            let _ = writeln!(out, "| Method | Signature |");
            let _ = writeln!(out, "|---|---|");
            for m in &sym.children {
                let sig = m
                    .detail
                    .as_deref()
                    .map(|d| format!("`{}`", escape_md_cell(d)))
                    .unwrap_or_else(|| "—".to_string());
                let _ = writeln!(out, "| `{}` | {} |", escape_md_cell(&m.name), sig);
            }
        }
        out.push('\n');
    }

    if sym.kind == DocumentSymbolKind::Module && !sym.children.is_empty() {
        let _ = writeln!(out, "| Member | Kind | Signature |");
        let _ = writeln!(out, "|---|---|---|");
        for child in &sym.children {
            let sig = if child.kind == DocumentSymbolKind::Module {
                format!("`{}`", escape_md_cell(&format_module_summary(child)))
            } else {
                child
                    .detail
                    .as_deref()
                    .map(|d| format!("`{}`", escape_md_cell(d)))
                    .unwrap_or_else(|| "—".to_string())
            };
            let _ = writeln!(
                out,
                "| `{}.{}` | {} | {} |",
                escape_md_cell(&display_name),
                escape_md_cell(&child.name),
                kind_label(child.kind),
                sig
            );
        }
        out.push('\n');
        for child in &sym.children {
            render_symbol_entry(child, level + 1, Some(&display_name), out);
        }
    }
}

fn format_symbol_code_block(sym: &DocumentSymbolInfo, display_name: &str) -> String {
    match sym.kind {
        DocumentSymbolKind::Type | DocumentSymbolKind::Trait => sym
            .detail
            .clone()
            .unwrap_or_else(|| format!("{} {}", kind_label(sym.kind).to_ascii_lowercase(), display_name)),
        DocumentSymbolKind::Macro => format!("macro {}", display_name),
        DocumentSymbolKind::Effect => match &sym.detail {
            Some(sig) if sig.starts_with("effect ") => sig.clone(),
            Some(sig) => format!("effect {}\n{} :: {}", display_name, display_name, sig),
            None => format!("effect {}", display_name),
        },
        DocumentSymbolKind::Module => format!("{} = module do ... end", display_name),
        DocumentSymbolKind::Function | DocumentSymbolKind::Variable => match &sym.detail {
            Some(sig) => format!("{} :: {}", display_name, sig),
            None => display_name.to_string(),
        },
    }
}

fn kind_label(kind: DocumentSymbolKind) -> &'static str {
    match kind {
        DocumentSymbolKind::Function => "Function",
        DocumentSymbolKind::Variable => "Value",
        DocumentSymbolKind::Module => "Module",
        DocumentSymbolKind::Type => "Type",
        DocumentSymbolKind::Trait => "Trait",
        DocumentSymbolKind::Effect => "Effect",
        DocumentSymbolKind::Macro => "Macro",
    }
}

fn write_heading(out: &mut String, level: usize, title: &str) {
    let clamped = level.clamp(1, 6);
    for _ in 0..clamped {
        out.push('#');
    }
    let _ = writeln!(out, " {}\n", title);
}

fn escape_md_cell(s: &str) -> String {
    s.replace('|', "\\|").replace('\n', " ")
}

fn derive_module_title(path: &str) -> String {
    let base = path
        .rsplit(['/', '\\'])
        .next()
        .unwrap_or(path);
    let stem = base.strip_suffix(".kk").unwrap_or(base);
    if stem.is_empty() || stem == "<anonymous>" {
        "Module".to_string()
    } else {
        stem.to_string()
    }
}

fn is_docgen_reserved_keyword(ident: &str) -> bool {
    matches!(
        ident,
        "use"
            | "module"
            | "do"
            | "end"
            | "if"
            | "else"
            | "match"
            | "for"
            | "in"
            | "while"
            | "type"
            | "record"
            | "opaque"
            | "trait"
            | "impl"
            | "effect"
            | "macro"
            | "mut"
            | "and"
            | "or"
            | "mod"
            | "rem"
            | "not"
            | "is"
            | "as"
            | "can"
            | "where"
            | "true"
            | "false"
            | "defer"
            | "raise"
            | "warn"
            | "with"
            | "on-effect"
            | "on-raise"
            | "on-restart"
            | "on-warn"
            | "handle"
            | "restart"
            | "quote"
            | "grammar"
            | "actions"
            | "rule"
            | "token"
            | "regex"
            | "std"
            | "_"
    )
}

fn scope_contains(scopes: &[BTreeSet<String>], name: &str) -> bool {
    scopes.iter().rev().any(|s| s.contains(name))
}

fn tt_is_op(tt: &crate::common::Spanned<crate::construct::token::TokenTree>, target: &str) -> bool {
    matches!(&tt.item, crate::construct::token::TokenTree::Op(op, _) if op == target)
}

fn tt_is_iden(
    tt: &crate::common::Spanned<crate::construct::token::TokenTree>,
    target: &str,
) -> bool {
    matches!(&tt.item, crate::construct::token::TokenTree::Iden(s) if s == target)
}

/// Extracts bound variable names from a pattern token-tree slice (LHS of `=`,
/// lambda parameters before `->`, `match`/`on-effect` patterns, or `for ... in`),
/// while recording any free qualified module references such as `sibling.Ctor`.
fn collect_pattern_bindings(
    seq: &[crate::common::Spanned<crate::construct::token::TokenTree>],
    scopes: &mut Vec<BTreeSet<String>>,
    out_bound: &mut BTreeSet<String>,
    referenced_mods: &mut BTreeSet<String>,
    depth: usize,
) {
    use crate::construct::token::TokenTree;
    if depth > 64 {
        return;
    }
    let mut i = 0usize;
    while i < seq.len() {
        // Stop before `::` type annotation inside `(x :: Type)` pattern.
        if tt_is_op(&seq[i], "::") {
            scan_expr_seq(&seq[i + 1..], scopes, referenced_mods, depth + 1, true);
            break;
        }
        match &seq[i].item {
            TokenTree::Iden(name) => {
                // Qualified constructor/type pattern (`sibling.Some x`) references
                // a module rather than binding `sibling` as a local variable.
                if matches!(seq.get(i + 1), Some(t) if tt_is_op(t, "."))
                    && matches!(
                        seq.get(i + 2).map(|t| &t.item),
                        Some(TokenTree::Iden(_) | TokenTree::Label(_))
                    )
                {
                    if !is_docgen_reserved_keyword(name) && !scope_contains(scopes, name) {
                        referenced_mods.insert(name.clone());
                    }
                    // Skip the entire dotted chain (`a.b.Ctor`).
                    i += 3;
                    while matches!(seq.get(i), Some(t) if tt_is_op(t, ".")) {
                        i += 2;
                    }
                    continue;
                }
                if !is_docgen_reserved_keyword(name) {
                    out_bound.insert(name.clone());
                }
            }
            TokenTree::Form(inner) | TokenTree::List(inner) | TokenTree::Set(inner) => {
                collect_pattern_bindings(inner, scopes, out_bound, referenced_mods, depth + 1);
            }
            TokenTree::Brace(lines) => {
                // Record destructuring pattern: `{ a, b = c, ..rest }`.
                for line in lines {
                    for entry in line.item.split(|t| tt_is_op(t, ",")) {
                        if entry.is_empty() {
                            continue;
                        }
                        if let Some(eq_idx) = entry.iter().position(|t| tt_is_op(t, "=")) {
                            collect_pattern_bindings(
                                &entry[eq_idx + 1..],
                                scopes,
                                out_bound,
                                referenced_mods,
                                depth + 1,
                            );
                        } else {
                            collect_pattern_bindings(
                                entry,
                                scopes,
                                out_bound,
                                referenced_mods,
                                depth + 1,
                            );
                        }
                    }
                }
            }
            _ => {}
        }
        i += 1;
    }
}

/// Processes a `use <mod>...` (or `@pub use <mod>...`) statement, recording its
/// root external module (when not `"std"`) and adding imported local bindings
/// to `current_scope`.
fn process_use_stmt(
    seq: &[crate::common::Spanned<crate::construct::token::TokenTree>],
    current_scope: &mut BTreeSet<String>,
    referenced_mods: &mut BTreeSet<String>,
) -> bool {
    use crate::construct::token::TokenTree;
    let start = if matches!(seq.first(), Some(t) if tt_is_op(t, "@"))
        && matches!(seq.get(1), Some(t) if tt_is_iden(t, "pub"))
        && matches!(seq.get(2), Some(t) if tt_is_iden(t, "use"))
    {
        3
    } else if matches!(seq.first(), Some(t) if tt_is_iden(t, "use")) {
        1
    } else {
        return false;
    };
    let rest = &seq[start..];
    if let Some(TokenTree::Iden(root_mod)) = rest.first().map(|t| &t.item) {
        if root_mod != "std" && !is_docgen_reserved_keyword(root_mod) {
            referenced_mods.insert(root_mod.clone());
        }
    }
    // Check if there is a trailing `{ a, b as c, .. }` import list.
    if let Some(TokenTree::Brace(lines)) = rest.last().map(|t| &t.item) {
        for line in lines {
            for entry in line.item.split(|t| tt_is_op(t, ",")) {
                if entry.is_empty() {
                    continue;
                }
                if let Some(as_pos) = entry.iter().position(|t| tt_is_iden(t, "as")) {
                    if let Some(TokenTree::Iden(alias)) = entry.get(as_pos + 1).map(|t| &t.item) {
                        if !is_docgen_reserved_keyword(alias) {
                            current_scope.insert(alias.clone());
                        }
                    }
                } else if let Some(TokenTree::Iden(item)) = entry.first().map(|t| &t.item) {
                    if !is_docgen_reserved_keyword(item) {
                        current_scope.insert(item.clone());
                    }
                }
            }
        }
    } else {
        // Bare `use foo` or `use a.b` binds the final identifier locally.
        if let Some(TokenTree::Iden(last_seg)) = rest.last().map(|t| &t.item) {
            if !is_docgen_reserved_keyword(last_seg) {
                current_scope.insert(last_seg.clone());
            }
        }
    }
    true
}

fn is_type_or_decl_stmt(seq: &[crate::common::Spanned<crate::construct::token::TokenTree>]) -> bool {
    matches!(
        seq.first().map(|t| &t.item),
        Some(crate::construct::token::TokenTree::Iden(kw))
            if matches!(kw.as_str(), "type" | "record" | "opaque" | "trait" | "effect")
    )
}

fn prebind_block_stmt(
    seq: &[crate::common::Spanned<crate::construct::token::TokenTree>],
    scopes: &mut Vec<BTreeSet<String>>,
    block_scope: &mut BTreeSet<String>,
    referenced_mods: &mut BTreeSet<String>,
    depth: usize,
) {
    if seq.is_empty() || depth > 64 {
        return;
    }
    if process_use_stmt(seq, block_scope, referenced_mods) {
        return;
    }
    if is_type_or_decl_stmt(seq) {
        return;
    }
    // Check for top-level `=` binding (`x = ...`, `mut x = ...`, `macro x = ...`,
    // `x :: Ty = ...`, `(a, b) = ...`).
    if let Some(eq_idx) = seq.iter().position(|t| tt_is_op(t, "=")) {
        let mut lhs = &seq[..eq_idx];
        if matches!(lhs.first(), Some(t) if tt_is_iden(t, "mut") || tt_is_iden(t, "macro")) {
            lhs = &lhs[1..];
        }
        let pat_part = match lhs.iter().position(|t| tt_is_op(t, "::")) {
            Some(col_idx) => &lhs[..col_idx],
            None => lhs,
        };
        collect_pattern_bindings(pat_part, scopes, block_scope, referenced_mods, depth + 1);
    }
}

fn scan_block_lines(
    lines: &[crate::common::Spanned<crate::construct::token::TokenTrees>],
    scopes: &mut Vec<BTreeSet<String>>,
    extra_bindings: Option<BTreeSet<String>>,
    referenced_mods: &mut BTreeSet<String>,
    depth: usize,
) {
    if depth > 64 {
        return;
    }
    let mut block_scope = extra_bindings.unwrap_or_default();
    // Pass 1: pre-bind all block-level declarations (`=`, `use`) so mutual
    // recursion and local submodules are recognized before scanning bodies.
    for line in lines {
        prebind_block_stmt(&line.item, scopes, &mut block_scope, referenced_mods, depth + 1);
    }
    scopes.push(block_scope);
    // Pass 2: scan every statement expression/body with block bindings in scope.
    for line in lines {
        scan_stmt(&line.item, scopes, referenced_mods, depth + 1);
    }
    scopes.pop();
}

fn scan_stmt(
    seq: &[crate::common::Spanned<crate::construct::token::TokenTree>],
    scopes: &mut Vec<BTreeSet<String>>,
    referenced_mods: &mut BTreeSet<String>,
    depth: usize,
) {
    use crate::construct::token::TokenTree;
    if seq.is_empty() || depth > 64 {
        return;
    }
    // Skip `use` and `@pub` statements (already processed in Pass 1).
    if matches!(seq.first(), Some(t) if tt_is_iden(t, "use"))
        || (matches!(seq.first(), Some(t) if tt_is_op(t, "@"))
            && matches!(seq.get(1), Some(t) if tt_is_iden(t, "pub")))
    {
        return;
    }
    // Match / handler arm starting with `|`: `| pat [if guard] -> body`.
    if matches!(seq.first(), Some(t) if tt_is_op(t, "|")) {
        scan_arm_or_expr(&seq[1..], scopes, referenced_mods, depth + 1);
        return;
    }
    // Type/record/trait/effect declarations: only scan type annotations (no value
    // `->` lambda binding) except after `where` which introduces a predicate lambda.
    if is_type_or_decl_stmt(seq) {
        if let Some(where_idx) = seq.iter().position(|t| tt_is_iden(t, "where")) {
            scan_expr_seq(&seq[..where_idx], scopes, referenced_mods, depth + 1, true);
            scan_expr_seq(&seq[where_idx + 1..], scopes, referenced_mods, depth + 1, false);
        } else {
            scan_expr_seq(seq, scopes, referenced_mods, depth + 1, true);
        }
        return;
    }
    // Pure type signature (`f :: A -> B`) without `=`: scan in type mode.
    let eq_idx = seq.iter().position(|t| tt_is_op(t, "="));
    let colon_idx = seq.iter().position(|t| tt_is_op(t, "::"));
    if let Some(eq_i) = eq_idx {
        if let Some(col_i) = colon_idx {
            if col_i < eq_i {
                scan_expr_seq(&seq[col_i + 1..eq_i], scopes, referenced_mods, depth + 1, true);
            }
        }
        scan_expr_seq(&seq[eq_i + 1..], scopes, referenced_mods, depth + 1, false);
        return;
    }
    if let Some(col_i) = colon_idx {
        scan_expr_seq(&seq[col_i + 1..], scopes, referenced_mods, depth + 1, true);
        return;
    }
    // Handle `for pat in iter do ... end` or general expression statement.
    if matches!(seq.first(), Some(t) if tt_is_iden(t, "for")) {
        if let Some(in_idx) = seq.iter().position(|t| tt_is_iden(t, "in")) {
            let mut pat_scope = BTreeSet::new();
            collect_pattern_bindings(
                &seq[1..in_idx],
                scopes,
                &mut pat_scope,
                referenced_mods,
                depth + 1,
            );
            let after_in = &seq[in_idx + 1..];
            if let Some(TokenTree::Block(lines)) = after_in.last().map(|t| &t.item) {
                scan_expr_seq(
                    &after_in[..after_in.len() - 1],
                    scopes,
                    referenced_mods,
                    depth + 1,
                    false,
                );
                scan_block_lines(lines, scopes, Some(pat_scope), referenced_mods, depth + 1);
            } else {
                scopes.push(pat_scope);
                scan_expr_seq(after_in, scopes, referenced_mods, depth + 1, false);
                scopes.pop();
            }
            return;
        }
    }
    scan_expr_seq(seq, scopes, referenced_mods, depth + 1, false);
}

fn scan_arm_or_expr(
    seq: &[crate::common::Spanned<crate::construct::token::TokenTree>],
    scopes: &mut Vec<BTreeSet<String>>,
    referenced_mods: &mut BTreeSet<String>,
    depth: usize,
) {
    if depth > 64 {
        return;
    }
    if let Some(arrow_idx) = seq.iter().position(|t| tt_is_op(t, "->")) {
        let lhs = &seq[..arrow_idx];
        let rhs = &seq[arrow_idx + 1..];
        let mut arm_scope = BTreeSet::new();
        if let Some(if_idx) = lhs.iter().position(|t| tt_is_iden(t, "if")) {
            collect_pattern_bindings(&lhs[..if_idx], scopes, &mut arm_scope, referenced_mods, depth + 1);
            scopes.push(arm_scope);
            scan_expr_seq(&lhs[if_idx + 1..], scopes, referenced_mods, depth + 1, false);
        } else {
            collect_pattern_bindings(lhs, scopes, &mut arm_scope, referenced_mods, depth + 1);
            scopes.push(arm_scope);
        }
        scan_expr_seq(rhs, scopes, referenced_mods, depth + 1, false);
        scopes.pop();
    } else {
        scan_expr_seq(seq, scopes, referenced_mods, depth + 1, false);
    }
}

fn scan_expr_seq(
    seq: &[crate::common::Spanned<crate::construct::token::TokenTree>],
    scopes: &mut Vec<BTreeSet<String>>,
    referenced_mods: &mut BTreeSet<String>,
    depth: usize,
    in_type_expr: bool,
) {
    use crate::construct::token::TokenTree;
    if seq.is_empty() || depth > 64 {
        return;
    }

    // Inline match arms written on a single line (`| a -> ... | b -> ...`).
    if !in_type_expr && matches!(seq.first(), Some(t) if tt_is_op(t, "|")) {
        for part in seq.split(|t| tt_is_op(t, "|")) {
            if !part.is_empty() {
                scan_arm_or_expr(part, scopes, referenced_mods, depth + 1);
            }
        }
        return;
    }

    // Comprehension syntax `[body for pat in iter ...]` inside List/Set/Brace.
    if !in_type_expr {
        if let Some(for_idx) = seq.iter().position(|t| tt_is_iden(t, "for")) {
            if let Some(rel_in) = seq[for_idx + 1..].iter().position(|t| tt_is_iden(t, "in")) {
                let in_idx = for_idx + 1 + rel_in;
                let mut comp_scope = BTreeSet::new();
                collect_pattern_bindings(
                    &seq[for_idx + 1..in_idx],
                    scopes,
                    &mut comp_scope,
                    referenced_mods,
                    depth + 1,
                );
                scan_expr_seq(&seq[in_idx + 1..], scopes, referenced_mods, depth + 1, false);
                scopes.push(comp_scope);
                scan_expr_seq(&seq[..for_idx], scopes, referenced_mods, depth + 1, false);
                scopes.pop();
                return;
            }
        }
    }

    // Lambda expression `params -> body` in value context.
    if !in_type_expr {
        if let Some(arrow_idx) = seq.iter().position(|t| tt_is_op(t, "->")) {
            // Only treat as a lambda when no control keyword (`if`, `match`, `else`)
            // precedes `->` at this level.
            let has_ctrl_before = seq[..arrow_idx]
                .iter()
                .any(|t| tt_is_iden(t, "if") || tt_is_iden(t, "match") || tt_is_iden(t, "else"));
            if !has_ctrl_before {
                let mut param_scope = BTreeSet::new();
                collect_pattern_bindings(
                    &seq[..arrow_idx],
                    scopes,
                    &mut param_scope,
                    referenced_mods,
                    depth + 1,
                );
                scopes.push(param_scope);
                scan_expr_seq(&seq[arrow_idx + 1..], scopes, referenced_mods, depth + 1, false);
                scopes.pop();
                return;
            }
        }
    }

    let mut i = 0usize;
    while i < seq.len() {
        // `on-effect k do ... end` / `on-raise k do ... end` / `on-warn k do ... end` /
        // `handle k do ... end`: bind continuation `k` inside the handler block so
        // `k.resume` is not flagged as a sibling module.
        if !in_type_expr
            && (tt_is_iden(&seq[i], "on-effect")
                || tt_is_iden(&seq[i], "on-raise")
                || tt_is_iden(&seq[i], "on-warn")
                || tt_is_iden(&seq[i], "handle"))
        {
            if let (Some(TokenTree::Iden(cont)), Some(TokenTree::Block(lines))) = (
                seq.get(i + 1).map(|t| &t.item),
                seq.get(i + 2).map(|t| &t.item),
            ) {
                let mut extra = BTreeSet::new();
                if !is_docgen_reserved_keyword(cont) {
                    extra.insert(cont.clone());
                }
                scan_block_lines(lines, scopes, Some(extra), referenced_mods, depth + 1);
                i += 3;
                continue;
            }
        }

        match &seq[i].item {
            TokenTree::Iden(mod_name) => {
                let preceded_by_dot = i > 0 && tt_is_op(&seq[i - 1], ".");
                if !preceded_by_dot
                    && !is_docgen_reserved_keyword(mod_name)
                    && !scope_contains(scopes, mod_name)
                    && matches!(seq.get(i + 1), Some(t) if tt_is_op(t, "."))
                    && matches!(
                        seq.get(i + 2).map(|t| &t.item),
                        Some(TokenTree::Iden(_) | TokenTree::Label(_))
                    )
                {
                    referenced_mods.insert(mod_name.clone());
                }
            }
            TokenTree::Block(lines) => {
                scan_block_lines(lines, scopes, None, referenced_mods, depth + 1);
            }
            TokenTree::Form(inner) | TokenTree::FnForm(inner) => {
                for part in inner.split(|t| tt_is_op(t, ",")) {
                    scan_expr_seq(part, scopes, referenced_mods, depth + 1, in_type_expr);
                }
            }
            TokenTree::List(inner) | TokenTree::Set(inner) => {
                // Keep whole list intact if it's a comprehension (`for ... in`),
                // otherwise split elements by `,`.
                let is_comp = inner.iter().any(|t| tt_is_iden(t, "for"))
                    && inner.iter().any(|t| tt_is_iden(t, "in"));
                if is_comp {
                    scan_expr_seq(inner, scopes, referenced_mods, depth + 1, in_type_expr);
                } else {
                    for part in inner.split(|t| tt_is_op(t, ",")) {
                        scan_expr_seq(part, scopes, referenced_mods, depth + 1, in_type_expr);
                    }
                }
            }
            TokenTree::Brace(lines) => {
                for line in lines {
                    for entry in line.item.split(|t| tt_is_op(t, ",")) {
                        if entry.is_empty() {
                            continue;
                        }
                        if in_type_expr {
                            if let Some(col_i) = entry.iter().position(|t| tt_is_op(t, "::")) {
                                scan_expr_seq(&entry[col_i + 1..], scopes, referenced_mods, depth + 1, true);
                            } else {
                                scan_expr_seq(entry, scopes, referenced_mods, depth + 1, true);
                            }
                        } else if let Some(eq_i) = entry.iter().position(|t| tt_is_op(t, "=")) {
                            // Record literal `{ field = expr }`: scan RHS only.
                            scan_expr_seq(&entry[eq_i + 1..], scopes, referenced_mods, depth + 1, false);
                        } else {
                            scan_expr_seq(entry, scopes, referenced_mods, depth + 1, false);
                        }
                    }
                }
            }
            _ => {}
        }
        i += 1;
    }
}

/// Extracts sibling module names referenced by `source` via `use <mod>...` or
/// free qualified `<mod>.<member>` references (excluding built-in `std`,
/// dotted chained segments after `.`, and locally bound variables/parameters).
pub fn extract_referenced_modules(source: &Arc<Source>) -> BTreeSet<String> {
    use crate::{
        compiler::{Lexer, Reader},
        construct::token::{Token, TokenTree},
    };
    let mut names = BTreeSet::new();
    let Ok(tokens) = Lexer::lex(Arc::clone(source)) else {
        return names;
    };

    if let Ok(tree) = Reader::read(tokens.clone()) {
        if let TokenTree::Block(lines) = &tree.item {
            let mut scopes: Vec<BTreeSet<String>> = Vec::new();
            scan_block_lines(lines, &mut scopes, None, &mut names, 0);
            return names;
        }
    }

    // Best-effort token-level fallback for incomplete buffers that fail Reader::read:
    // still excludes chained `.member` tokens and obvious local bindings.
    let toks = &tokens.item;
    let mut local_bound: BTreeSet<String> = BTreeSet::new();
    for i in 0..toks.len() {
        if let Token::Iden(name) = &toks[i].item {
            if matches!(name.as_str(), "on-effect" | "on-raise" | "on-warn" | "handle") {
                if let Some(Token::Iden(cont)) = toks.get(i + 1).map(|t| &t.item) {
                    if !is_docgen_reserved_keyword(cont) {
                        local_bound.insert(cont.clone());
                    }
                }
            }
            if !is_docgen_reserved_keyword(name)
                && matches!(
                    toks.get(i + 1).map(|t| &t.item),
                    Some(Token::Op(op, _)) if op == "=" || op == "->"
                )
            {
                let prev_is_dot = i > 0
                    && matches!(&toks[i - 1].item, Token::Op(op, _) if op == ".");
                if !prev_is_dot {
                    local_bound.insert(name.clone());
                }
            }
        }
    }
    for i in 0..toks.len() {
        if matches!(&toks[i].item, Token::Iden(kw) if kw == "use") {
            if let Some(Token::Iden(mod_name)) = toks.get(i + 1).map(|t| &t.item) {
                if mod_name != "std" && !is_docgen_reserved_keyword(mod_name) {
                    names.insert(mod_name.clone());
                }
            }
        } else if let Token::Iden(mod_name) = &toks[i].item {
            let prev_is_dot = i > 0
                && matches!(&toks[i - 1].item, Token::Op(op, _) if op == ".");
            if !prev_is_dot
                && mod_name != "std"
                && !is_docgen_reserved_keyword(mod_name)
                && !local_bound.contains(mod_name)
                && matches!(toks.get(i + 1).map(|t| &t.item), Some(Token::Op(op, _)) if op == ".")
                && matches!(
                    toks.get(i + 2).map(|t| &t.item),
                    Some(Token::Iden(_) | Token::Label(_))
                )
            {
                names.insert(mod_name.clone());
            }
        }
    }
    names
}

#[cfg(test)]
mod tests {
    use super::*;

    fn strip_sgr(s: &str) -> String {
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
    fn render_markdown_ansi_neutralizes_terminal_escapes_in_prose_and_code() {
        let md = concat!(
            "# Title \x1b]52;c;YWJj\x07 \u{202E}rtl\n\n",
            "Prose \x1b[2J clear \rspoof \x7f\u{009B}31m \u{2066}iso\u{2069}\u{061C}\n\n",
            "```kk\n",
            "; \x1b]52;c;ZGF0YQ==\x07\n",
            "s = \"\x1b[2J\"\n",
            "```\n\n",
            "```text\n",
            "raw \x1b[31m text\n",
            "```\n",
        );

        // Plain mode stays 100% verbatim pure Markdown.
        assert_eq!(render_markdown_ansi(md, false), md);

        let colored = render_markdown_ansi(md, true);
        assert!(colored.contains("\x1b["), "expected SGR highlighting inside kk block");
        assert!(!colored.contains("\x1b]52;"), "raw OSC 52 leaked: {:?}", colored);
        assert!(!colored.contains("\x1b[2J"), "raw CSI 2J leaked: {:?}", colored);
        assert!(!colored.contains('\x07'), "raw BEL leaked: {:?}", colored);
        assert!(!colored.contains('\x7f'), "raw DEL leaked: {:?}", colored);
        assert!(!colored.contains('\u{009B}'), "raw C1 CSI leaked: {:?}", colored);
        assert!(!colored.contains('\u{202E}'), "raw BiDi RLO leaked: {:?}", colored);
        assert!(!colored.contains('\u{2066}'), "raw BiDi LRI leaked: {:?}", colored);
        assert!(!colored.contains('\u{061C}'), "raw BiDi ALM leaked: {:?}", colored);
        assert!(!colored.contains('\r'), "raw standalone CR leaked: {:?}", colored);

        let stripped = strip_sgr(&colored);
        assert!(!stripped.contains('\x1b'), "raw ESC survived SGR stripping: {:?}", stripped);
        assert!(stripped.contains("\\x1B]52;c;YWJj\\x07 \\u{202E}rtl"));
        assert!(stripped.contains("\\x1B[2J clear \\x0Dspoof \\x7F\\x9B31m \\u{2066}iso\\u{2069}\\u{061C}"));
        assert!(stripped.contains("; \\x1B]52;c;ZGF0YQ==\\x07"));
        assert!(stripped.contains("raw \\x1B[31m text"));
    }

    #[test]
    fn render_markdown_ansi_respects_commonmark_fence_indentation_rules() {
        // 4 leading spaces or a leading tab denote indented code blocks, NOT fenced blocks.
        let indented_4 = "    ```kk\n    if true do 42 end\n    ```\n";
        let rendered_4 = render_markdown_ansi(indented_4, true);
        assert!(
            !rendered_4.contains("\x1b["),
            "4-space indented fence must not trigger kk highlighting: {:?}",
            rendered_4
        );
        assert_eq!(rendered_4, indented_4);

        let indented_tab = "\t```kk\n\tif true do 42 end\n\t```\n";
        let rendered_tab = render_markdown_ansi(indented_tab, true);
        assert!(
            !rendered_tab.contains("\x1b["),
            "tab-indented fence must not trigger kk highlighting: {:?}",
            rendered_tab
        );
        assert_eq!(rendered_tab, indented_tab);

        // 0..=3 leading spaces DO trigger CommonMark fenced kk highlighting.
        let indented_3 = "   ```kk\n   if true do 42 end\n   ```\n";
        let rendered_3 = render_markdown_ansi(indented_3, true);
        assert!(
            rendered_3.contains("\x1b["),
            "3-space indented fence must trigger kk highlighting: {:?}",
            rendered_3
        );
        assert_eq!(strip_sgr(&rendered_3), indented_3);

        // A 4-space indented closing fence inside a kk block does not close it early.
        let nested_4 = "```kk\n    ```\nif true do 1 end\n```\n";
        let rendered_nested = render_markdown_ansi(nested_4, true);
        assert!(
            rendered_nested.contains("\x1b[1;35mif\x1b[0m"),
            "4-space indented ``` must not prematurely close kk fence: {:?}",
            rendered_nested
        );
        assert_eq!(strip_sgr(&rendered_nested), nested_4);
    }

    #[test]
    fn render_markdown_ansi_enforces_cumulative_byte_and_step_budgets_across_blocks() {
        // 1. Cumulative render byte budget across multiple fenced kk blocks.
        let block = "```kk\nif true do 42 end\n```\n";
        let doc = format!("{}{}{}", block, block, block);
        // Budget enough for 1 block (~18 bytes), not 2.
        let capped_bytes = render_markdown_ansi_budgeted(&doc, true, DEFAULT_HIGHLIGHT_STEP_BUDGET, 24);
        assert_eq!(strip_sgr(&capped_bytes), doc);
        let first_end = capped_bytes.find("```\n").unwrap() + 4;
        assert!(
            capped_bytes[..first_end].contains("\x1b["),
            "first block within byte cap must be highlighted"
        );
        assert!(
            !capped_bytes[first_end..].contains("\x1b["),
            "subsequent blocks after cumulative byte cap must fall back to plain text: {:?}",
            &capped_bytes[first_end..]
        );

        // 2. Cumulative step budget across multiple fenced kk blocks.
        let capped_steps = render_markdown_ansi_budgeted(&doc, true, 40, MAX_HIGHLIGHT_RENDER_BYTES);
        assert_eq!(strip_sgr(&capped_steps), doc);
        let parts: Vec<&str> = capped_steps.split("```kk\n").skip(1).collect();
        assert_eq!(parts.len(), 3);
        assert!(
            parts[0].contains("\x1b["),
            "first block must consume initial step budget"
        );
        assert!(
            !parts[2].contains("\x1b["),
            "final block must fall back once cumulative step budget is exhausted: {:?}",
            parts[2]
        );

        // 3. Default MAX_HIGHLIGHT_RENDER_BYTES cap across many small kk blocks,
        //    plus sanitization on post-budget unhighlighted blocks.
        let small_block = format!("```kk\n{}\n```\n", "x = 1 + 2; ".repeat(100));
        let mut many_blocks = String::new();
        for _ in 0..550 {
            many_blocks.push_str(&small_block);
        }
        many_blocks.push_str("```kk\n; \x1b]52;c;cHdu\x07\nif true do 1 end\n```\n");
        let rendered_many = render_markdown_ansi(&many_blocks, true);
        assert!(
            !rendered_many.contains("\x1b]52;"),
            "post-budget kk block must still sanitize raw OSC 52"
        );
        let tail_marker = rendered_many.rfind("```kk\n").unwrap();
        let tail_block = &rendered_many[tail_marker..];
        assert!(
            !tail_block.contains("\x1b["),
            "tail block past cumulative MAX_HIGHLIGHT_RENDER_BYTES must not be highlighted: {:?}",
            tail_block
        );
        assert!(
            tail_block.contains("\\x1B]52;c;cHdu\\x07"),
            "tail block must escape raw OSC 52: {:?}",
            tail_block
        );
    }

    #[test]
    fn extract_referenced_modules_ignores_local_record_fields_and_keeps_real_modules() {
        let src = Source::source(
            r#"
use std.json.{ parse }
use sibling
use alpha.beta.{ item as renamed }

record Cfg = { host :: String, port :: Int }

local-mod = module do
    @pub { run }
    run = x -> x + 1
end

rec = Cfg { host = "localhost", port = 8080 }
a = { b = { c = 42 } }

f = param -> do
    direct = rec.host
    chained = a.b.c
    param-field = param.name
    from-local = local-mod.run 1
    from-sibling = sibling.helper 2
    from-free = ext-mod.sub.call 3
    from-renamed = renamed.field
    from-match = match Some rec do
        | Some r if r.port > 0 -> r.host
        | None -> ""
    end
    from-eff = do
        on-effect k do
            | Ask req -> k.resume req.key
        end
        Ask { key = "k", extra = other-mod.val }
    end
    (direct, chained, param-field, from-local, from-sibling, from-free, from-renamed, from-match, from-eff)
end
"#,
        );
        let mods = extract_referenced_modules(&src);
        let expected: BTreeSet<String> = ["sibling", "alpha", "ext-mod", "other-mod"]
            .into_iter()
            .map(String::from)
            .collect();
        assert_eq!(
            mods, expected,
            "must include only external modules (not local bindings, chained `.member`, or `std`)"
        );
    }

    #[test]
    fn extract_referenced_modules_binds_on_raise_and_on_warn_continuations() {
        let src = Source::source(
            r#"
f = () -> do
    on-raise r do
        | (:std/invalid-arg, info) -> r.resume (helper-mod.recover info.message)
        | _ -> r.decline ()
    end
    on-warn w do
        | (:std/deprecated, _) -> w.resume (warn-mod.fallback ())
    end
    1
end
"#,
        );
        let mods = extract_referenced_modules(&src);
        let expected: BTreeSet<String> = ["helper-mod", "warn-mod"]
            .into_iter()
            .map(String::from)
            .collect();
        assert_eq!(
            mods, expected,
            "on-raise / on-warn continuation binders (`r`, `w`) must not be treated as sibling modules"
        );
    }

    #[test]
    fn docgen_and_hover_render_effect_alias_without_duplication() {
        let src = Source::source(
            r#"
effect Tcp-Open
effect Tcp-Write
;;; Combined network IO effect alias.
effect Net-IO = (Tcp-Open, Tcp-Write)
"#,
        );
        let doc = extract_module_doc(Arc::clone(&src));
        let md = render_module_markdown(&doc);
        assert!(
            md.contains("```kk,ignore\neffect Net-IO = (Tcp-Open, Tcp-Write)\n```"),
            "docgen must render effect alias directly: {}",
            md
        );
        assert!(
            !md.contains("Net-IO :: effect Net-IO"),
            "docgen must not duplicate effect alias header: {}",
            md
        );

        let analysis = crate::inspect::analyze_document(src);
        let alias_hover = analysis
            .hovers
            .iter()
            .find(|h| h.contents.contains("effect Net-IO"))
            .expect("hover entry for Net-IO effect alias");
        assert!(
            alias_hover
                .contents
                .contains("```kk\neffect Net-IO = (Tcp-Open, Tcp-Write)\n```"),
            "hover must render effect alias directly: {}",
            alias_hover.contents
        );
        assert!(
            !alias_hover.contents.contains("Net-IO :: effect Net-IO"),
            "hover must not duplicate effect alias header: {}",
            alias_hover.contents
        );
    }

    #[test]
    fn rewrite_projected_detail_handles_signature_and_header_prefixes() {
        assert_eq!(
            rewrite_projected_detail(
                "mk-pred :: Keyword -> String -> (a -> Bool) -> Spec[a]",
                "mk-pred",
                "pred",
                DocumentSymbolKind::Function,
            ),
            "pred :: Keyword -> String -> (a -> Bool) -> Spec[a]"
        );
        assert_eq!(
            rewrite_projected_detail(
                "Keyword -> String -> (a -> Bool) -> Spec[a]",
                "mk-pred",
                "pred",
                DocumentSymbolKind::Function,
            ),
            "Keyword -> String -> (a -> Bool) -> Spec[a]"
        );
        assert_eq!(
            rewrite_projected_detail(
                "opaque record Secret-Box[a]",
                "Secret-Box",
                "Public-Box",
                DocumentSymbolKind::Type,
            ),
            "opaque record Public-Box[a]"
        );
        assert_eq!(
            rewrite_projected_detail(
                "type Foo-Bar = Int",
                "Foo",
                "Baz",
                DocumentSymbolKind::Type,
            ),
            "type Foo-Bar = Int"
        );
    }

    #[test]
    fn filter_public_symbols_filters_synthetics_and_enforces_projection_budgets() {
        use crate::inspect::TextRange;

        let dummy_range = TextRange {
            start_line: 0,
            start_col: 0,
            end_line: 0,
            end_col: 1,
            start_byte: 0,
            end_byte: 1,
        };
        let mk_sym = |name: &str, doc: Option<String>, exported: Vec<&str>, children: Vec<DocumentSymbolInfo>| {
            DocumentSymbolInfo {
                name: name.to_string(),
                kind: if children.is_empty() {
                    DocumentSymbolKind::Function
                } else {
                    DocumentSymbolKind::Module
                },
                detail: Some("Int -> Int".to_string()),
                doc,
                range: dummy_range,
                selection_range: dummy_range,
                children,
                is_public: true,
                exported_names: exported.into_iter().map(String::from).collect(),
            }
        };

        // 1. Synthetic local names and synthetic export aliases are both filtered.
        let syms = vec![
            mk_sym("__priv", None, vec![], vec![]),
            mk_sym("helper#mh", None, vec![], vec![]),
            mk_sym("gen#m12", None, vec![], vec![]),
            mk_sym("ns#mod", None, vec![], vec![]),
            mk_sym(
                "real-fn",
                None,
                vec!["good-pub", "__bad", "leak#mh", "hyg#m3", "mod#mod", "good-pub"],
                vec![],
            ),
            mk_sym("only-synth-alias", None, vec!["__x", "y#m7"], vec![]),
        ];
        let filtered = filter_public_symbols(syms);
        let names: Vec<&str> = filtered.iter().map(|s| s.name.as_str()).collect();
        assert_eq!(names, vec!["good-pub"]);

        // 2. Flat large-doc symbol with 200 aliases stops deterministically at byte cap.
        let big_doc = "x".repeat(128 * 1024);
        let aliases: Vec<String> = (0..200).map(|i| format!("alias-{}", i)).collect();
        let flat_sym = DocumentSymbolInfo {
            name: "big-fn".to_string(),
            kind: DocumentSymbolKind::Function,
            detail: Some("Int -> Int".to_string()),
            doc: Some(big_doc),
            range: dummy_range,
            selection_range: dummy_range,
            children: Vec::new(),
            is_public: true,
            exported_names: aliases,
        };
        let mut byte_budget = ProjectionBudget::new(MAX_DOCGEN_SYMBOLS, MAX_DOCGEN_PROJECTION_BYTES);
        let (flat_out, flat_nodes, flat_bytes) =
            filter_public_symbols_budgeted(vec![flat_sym], &mut byte_budget);
        assert!(
            flat_out.len() > 1 && flat_out.len() <= 17,
            "expected byte budget to cap 128 KiB doc clones to <= 17 entries, got {}",
            flat_out.len()
        );
        assert_eq!(flat_out.len(), flat_nodes);
        assert!(
            flat_bytes <= MAX_DOCGEN_PROJECTION_BYTES + 256 * 1024,
            "projected bytes must stay bounded, got {}",
            flat_bytes
        );
        assert_eq!(flat_out[0].name, "alias-0");

        // 3. 12-deep 4-alias billion-laughs symbol tree stays strictly within MAX_DOCGEN_SYMBOLS.
        let mut node = mk_sym("leaf", None, vec!["l1", "l2", "l3", "l4"], vec![]);
        for depth in (1..=12).rev() {
            let a1 = format!("m{}-a1", depth);
            let a2 = format!("m{}-a2", depth);
            let a3 = format!("m{}-a3", depth);
            let a4 = format!("m{}-a4", depth);
            node = DocumentSymbolInfo {
                name: format!("m{}", depth),
                kind: DocumentSymbolKind::Module,
                detail: None,
                doc: None,
                range: dummy_range,
                selection_range: dummy_range,
                children: vec![node],
                is_public: true,
                exported_names: vec![a1, a2, a3, a4],
            };
        }
        let mut node_budget = ProjectionBudget::new(MAX_DOCGEN_SYMBOLS, MAX_DOCGEN_PROJECTION_BYTES);
        let (nested_out, nested_nodes, nested_bytes) =
            filter_public_symbols_budgeted(vec![node], &mut node_budget);
        assert!(!nested_out.is_empty());
        assert!(
            nested_nodes <= MAX_DOCGEN_SYMBOLS,
            "billion-laughs projection must stay <= {} nodes, got {}",
            MAX_DOCGEN_SYMBOLS,
            nested_nodes
        );
        assert!(
            nested_bytes <= MAX_DOCGEN_PROJECTION_BYTES,
            "billion-laughs projection must stay <= {} bytes, got {}",
            MAX_DOCGEN_PROJECTION_BYTES,
            nested_bytes
        );
    }
}
