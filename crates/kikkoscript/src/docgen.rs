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
        analyze_document, analyze_module_document, highlight_kk_ansi_with_shared_budget,
        push_sanitized_terminal_text, DiagnosticInfo, DocumentSymbolInfo, DocumentSymbolKind,
        DEFAULT_HIGHLIGHT_STEP_BUDGET, MAX_HIGHLIGHT_RENDER_BYTES,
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
}
