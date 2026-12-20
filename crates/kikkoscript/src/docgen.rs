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
        analyze_document, analyze_module_document, DiagnosticInfo, DocumentSymbolInfo,
        DocumentSymbolKind,
    },
};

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

fn filter_public_symbols(symbols: Vec<DocumentSymbolInfo>) -> Vec<DocumentSymbolInfo> {
    symbols
        .into_iter()
        .filter(|sym| {
            sym.is_public && !sym.name.starts_with("__") && !sym.name.ends_with("#mh")
        })
        .map(|mut sym| {
            if !sym.children.is_empty() {
                sym.children = filter_public_symbols(sym.children);
            }
            sym
        })
        .collect()
}

fn format_module_summary(sym: &DocumentSymbolInfo) -> String {
    if sym.children.is_empty() {
        "mod do ... end".to_string()
    } else if sym.children.len() <= 4 {
        let names: Vec<&str> = sym.children.iter().map(|c| c.name.as_str()).collect();
        format!("mod {{ {} }}", names.join(", "))
    } else {
        format!("mod ({} public exports)", sym.children.len())
    }
}

/// Extracts module-level and public symbol-level documentation plus inferred
/// and annotated type/effect signatures from a KikkoScript [`Source`].
///
/// When a file or nested `mod do ... end` declares `@pub`, private helpers are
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
            Some(sig) => format!("effect {}\n{} :: {}", display_name, display_name, sig),
            None => format!("effect {}", display_name),
        },
        DocumentSymbolKind::Module => format!("{} = mod do ... end", display_name),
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

/// Extracts module names referenced by `source` via `use <mod>...` or
/// `<mod>.<member>` (excluding built-in `std`).
pub fn extract_referenced_modules(source: &Arc<Source>) -> BTreeSet<String> {
    use crate::{compiler::Lexer, construct::token::Token};
    let mut names = BTreeSet::new();
    let Ok(tokens) = Lexer::lex(Arc::clone(source)) else {
        return names;
    };
    let toks = &tokens.item;
    for i in 0..toks.len() {
        if matches!(&toks[i].item, Token::Iden(kw) if kw == "use") {
            if let Some(Token::Iden(mod_name)) = toks.get(i + 1).map(|t| &t.item) {
                if mod_name != "std" {
                    names.insert(mod_name.clone());
                }
            }
        } else if let Token::Iden(mod_name) = &toks[i].item {
            if mod_name != "std"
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
