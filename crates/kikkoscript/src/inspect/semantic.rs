//! LSP 3.16 semantic token classification and delta encoding (`textDocument/semanticTokens/full`).
//!
//! Works under `#![no_std] + alloc` with zero external dependencies.

use crate::{
    common::{Lit, Source, Spanned},
    compat::*,
    construct::token::{Delim, DoEndElseTracker, Token, Tokens},
};

use super::{OccurrenceRole, SymbolKindTag, SymbolOccurrence};

/// Ordered LSP semantic token type legend advertised in `initialize`.
pub const SEMANTIC_TOKEN_TYPES: &[&str] = &[
    "keyword",    // 0
    "type",       // 1
    "struct",     // 2
    "interface",  // 3
    "enumMember", // 4
    "event",      // 5
    "namespace",  // 6
    "function",   // 7
    "parameter",  // 8
    "variable",   // 9
    "property",   // 10
    "macro",      // 11
    "string",     // 12
    "regexp",     // 13
    "number",     // 14
    "operator",   // 15
    "comment",    // 16
];

/// Ordered LSP semantic token modifier legend advertised in `initialize`.
pub const SEMANTIC_TOKEN_MODIFIERS: &[&str] = &[
    "declaration",    // bit 0
    "definition",     // bit 1
    "readonly",       // bit 2
    "modification",   // bit 3
    "documentation",  // bit 4
    "defaultLibrary", // bit 5
];

pub const TOK_KEYWORD: u32 = 0;
pub const TOK_TYPE: u32 = 1;
pub const TOK_STRUCT: u32 = 2;
pub const TOK_INTERFACE: u32 = 3;
pub const TOK_ENUM_MEMBER: u32 = 4;
pub const TOK_EVENT: u32 = 5;
pub const TOK_NAMESPACE: u32 = 6;
pub const TOK_FUNCTION: u32 = 7;
pub const TOK_PARAMETER: u32 = 8;
pub const TOK_VARIABLE: u32 = 9;
pub const TOK_PROPERTY: u32 = 10;
pub const TOK_MACRO: u32 = 11;
pub const TOK_STRING: u32 = 12;
pub const TOK_REGEXP: u32 = 13;
pub const TOK_NUMBER: u32 = 14;
pub const TOK_OPERATOR: u32 = 15;
pub const TOK_COMMENT: u32 = 16;

pub const MOD_DECLARATION: u32 = 1 << 0;
pub const MOD_DEFINITION: u32 = 1 << 1;
pub const MOD_READONLY: u32 = 1 << 2;
pub const MOD_MODIFICATION: u32 = 1 << 3;
pub const MOD_DOCUMENTATION: u32 = 1 << 4;
pub const MOD_DEFAULT_LIBRARY: u32 = 1 << 5;

/// A single-line, UTF-16-positioned semantic token ready for LSP delta encoding.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SemanticTokenInfo {
    pub line: u32,
    pub start_char: u32,
    pub length: u32,
    pub token_type: u32,
    pub modifiers: u32,
}

fn is_keyword_ident(name: &str) -> bool {
    matches!(
        name,
        "if" | "if-let"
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
            | "handle"
            | "handler"
            | "restart"
            | "on-restart"
            | "on-raise"
            | "on-warn"
            | "on-effect"
            | "raise"
            | "warn"
            | "defer"
            | "while"
            | "for"
            | "in"
            | "do"
            | "end"
            | "mod"
            | "use"
            | "as"
            | "type"
            | "record"
            | "opaque"
            | "trait"
            | "impl"
            | "where"
            | "effect"
            | "can"
            | "grammar"
            | "actions"
            | "proto"
            | "multi"
            | "token"
            | "rule"
            | "regex"
            | "macro"
            | "quote"
            | "mut"
            | "and"
            | "or"
            | "not"
            | "@pub"
    )
}

fn is_builtin_type_label(name: &str) -> bool {
    matches!(
        name,
        "Int"
            | "Float"
            | "Rat"
            | "Bool"
            | "String"
            | "Keyword"
            | "Bytes"
            | "Regex"
            | "F64Array"
            | "Option"
            | "Result"
            | "List"
            | "Set"
            | "Map"
            | "Never"
            | "Condition"
            | "Warn"
            | "II"
            | "Spec"
            | "Sink"
            | "Stream-Step"
            | "Int-Range"
    )
}

fn is_builtin_ctor_label(name: &str) -> bool {
    matches!(
        name,
        "Some" | "None" | "Ok" | "Err" | "Continue" | "Reduced"
    )
}

fn classify_occurrence(occ: &SymbolOccurrence) -> (u32, u32) {
    let mut mods = 0u32;
    if occ.role == OccurrenceRole::Declaration {
        mods |= MOD_DECLARATION | MOD_DEFINITION;
    }
    if occ.is_builtin {
        mods |= MOD_DEFAULT_LIBRARY;
    }
    let ty = match occ.kind {
        SymbolKindTag::Value => {
            mods |= MOD_READONLY;
            TOK_VARIABLE
        }
        SymbolKindTag::Mutable => {
            mods |= MOD_MODIFICATION;
            TOK_VARIABLE
        }
        SymbolKindTag::Function => TOK_FUNCTION,
        SymbolKindTag::Parameter => TOK_PARAMETER,
        SymbolKindTag::Module => TOK_NAMESPACE,
        SymbolKindTag::Type => TOK_TYPE,
        SymbolKindTag::Record => TOK_STRUCT,
        SymbolKindTag::Trait => TOK_INTERFACE,
        SymbolKindTag::Effect => TOK_EVENT,
        SymbolKindTag::Constructor => TOK_ENUM_MEMBER,
        SymbolKindTag::Macro => TOK_MACRO,
        SymbolKindTag::Field => TOK_PROPERTY,
    };
    (ty, mods)
}

/// Precomputed $O(N)$ line-start index enabling $O(\log L)$ byte-to-UTF-16
/// coordinate lookups without rescanning from byte 0 per token.
struct LineIndex<'a> {
    contents: &'a str,
    line_starts: Vec<usize>,
    line_is_ascii: Vec<bool>,
}

impl<'a> LineIndex<'a> {
    fn new(contents: &'a str) -> Self {
        let mut line_starts = vec![0usize];
        let mut line_is_ascii = Vec::new();
        let mut cur_ascii = true;
        for (i, b) in contents.bytes().enumerate() {
            if b == b'\n' {
                line_is_ascii.push(cur_ascii);
                line_starts.push(i + 1);
                cur_ascii = true;
            } else if b >= 0x80 {
                cur_ascii = false;
            }
        }
        line_is_ascii.push(cur_ascii);
        Self {
            contents,
            line_starts,
            line_is_ascii,
        }
    }

    fn byte_to_utf16(&self, byte_offset: usize) -> (usize, usize) {
        let mut clamped = byte_offset.min(self.contents.len());
        while clamped > 0 && !self.contents.is_char_boundary(clamped) {
            clamped -= 1;
        }
        let line = self
            .line_starts
            .partition_point(|&start| start <= clamped)
            .saturating_sub(1);
        let line_start = self.line_starts[line];
        let col = if self.line_is_ascii[line] {
            clamped - line_start
        } else {
            self.contents[line_start..clamped]
                .chars()
                .map(char::len_utf16)
                .sum()
        };
        (line, col)
    }

    /// Pushes one or more single-line UTF-16 semantic tokens covering
    /// `byte_start..byte_end`.
    fn push_byte_range_tokens(
        &self,
        byte_start: usize,
        byte_end: usize,
        token_type: u32,
        modifiers: u32,
        out: &mut Vec<SemanticTokenInfo>,
    ) {
        let contents = self.contents;
        let start = byte_start.min(contents.len());
        let end = byte_end.min(contents.len());
        if start >= end || !contents.is_char_boundary(start) || !contents.is_char_boundary(end) {
            return;
        }
        let (mut line, mut col) = self.byte_to_utf16(start);
        for seg in contents[start..end].split('\n') {
            let seg_clean = seg.strip_suffix('\r').unwrap_or(seg);
            let len_u16: usize = seg_clean.chars().map(char::len_utf16).sum();
            if len_u16 > 0 {
                out.push(SemanticTokenInfo {
                    line: line as u32,
                    start_char: col as u32,
                    length: len_u16 as u32,
                    token_type,
                    modifiers,
                });
            }
            line += 1;
            col = 0;
        }
    }
}

/// Builds a sorted, non-overlapping, single-line semantic token stream for
/// `source` from its lexed `tokens` and resolved `occurrences`.
pub(super) fn build_semantic_tokens(
    source: &Arc<Source>,
    tokens: &Spanned<Tokens>,
    occurrences: &[SymbolOccurrence],
) -> Vec<SemanticTokenInfo> {
    let contents = &source.contents;
    let line_idx = LineIndex::new(contents);
    let mut occ_by_start: HashMap<usize, &SymbolOccurrence> = HashMap::new();
    for occ in occurrences {
        occ_by_start
            .entry(occ.range.start_byte)
            .and_modify(|existing| {
                // Prefer narrower / more specific occurrences (e.g. Declaration or Field).
                if occ.range.byte_len() < existing.range.byte_len()
                    || (occ.range.byte_len() == existing.range.byte_len()
                        && occ.role == OccurrenceRole::Declaration)
                {
                    *existing = occ;
                }
            })
            .or_insert(occ);
    }

    let mut raw: Vec<SemanticTokenInfo> = Vec::new();
    let mut occupied_ranges: Vec<(usize, usize)> = Vec::new();
    enum DelimFrame {
        Curly,
        DoEnd(DoEndElseTracker),
        Other,
    }
    let mut delim_stack: Vec<DelimFrame> = Vec::new();

    // 1. Classify lexed tokens, preferring resolved SST/symbol occurrences when available.
    for (idx, tok) in tokens.item.iter().enumerate() {
        if !Arc::ptr_eq(tok.span.source(), source) {
            continue;
        }
        let b_start = tok.span.start();
        let b_end = tok.span.end();
        if b_start >= b_end {
            if matches!(tok.item, Token::Sep) {
                if let Some(DelimFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                    tracker.on_sep();
                }
            }
            continue;
        }
        occupied_ranges.push((b_start, b_end));

        let prev_is_dot = idx > 0
            && matches!(&tokens.item[idx - 1].item, Token::Op(op, _) if op == ".");
        let next_tok = tokens.item.get(idx + 1).map(|t| &t.item);

        match &tok.item {
            Token::Open(Delim::DoEnd) => {
                let is_chain = match delim_stack.last_mut() {
                    Some(DelimFrame::DoEnd(tracker)) => tracker.on_do(),
                    _ => false,
                };
                if !is_chain {
                    delim_stack.push(DelimFrame::DoEnd(DoEndElseTracker::default()));
                }
                line_idx.push_byte_range_tokens(b_start, b_end, TOK_KEYWORD, 0, &mut raw);
            }
            Token::Close(Delim::DoEnd) => {
                if matches!(delim_stack.last(), Some(DelimFrame::DoEnd(_))) {
                    delim_stack.pop();
                    if let Some(DelimFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                        tracker.on_nested_group_complete();
                    }
                }
                line_idx.push_byte_range_tokens(b_start, b_end, TOK_KEYWORD, 0, &mut raw);
            }
            Token::Discard => {
                line_idx.push_byte_range_tokens(b_start, b_end, TOK_COMMENT, 0, &mut raw);
            }
            Token::Open(Delim::NsCurly(_)) => {
                delim_stack.push(DelimFrame::Curly);
                // Highlight `#:ns` prefix cleanly as namespace.
                let prefix_end = b_end.saturating_sub(1);
                if prefix_end > b_start {
                    line_idx.push_byte_range_tokens(b_start, prefix_end, TOK_NAMESPACE, 0, &mut raw);
                }
            }
            Token::Open(Delim::Curly | Delim::Set) => {
                delim_stack.push(DelimFrame::Curly);
            }
            Token::Open(_) => {
                delim_stack.push(DelimFrame::Other);
            }
            Token::Close(Delim::Curly | Delim::Set) => {
                if matches!(delim_stack.last(), Some(DelimFrame::Curly)) {
                    delim_stack.pop();
                    if let Some(DelimFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                        tracker.on_nested_group_complete();
                    }
                }
            }
            Token::Close(_) => {
                if matches!(delim_stack.last(), Some(DelimFrame::Other)) {
                    delim_stack.pop();
                    if let Some(DelimFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                        tracker.on_nested_group_complete();
                    }
                }
            }
            Token::Sep => {
                if let Some(DelimFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                    tracker.on_sep();
                }
            }
            Token::Lit(lit) => {
                if let Some(DelimFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                    tracker.on_atom();
                }
                match lit {
                Lit::Integer(_) if prev_is_dot => {
                    line_idx.push_byte_range_tokens(b_start, b_end, TOK_PROPERTY, 0, &mut raw);
                }
                Lit::Integer(_) | Lit::Float(_) | Lit::Rat(_) | Lit::Decimal(_) => {
                    line_idx.push_byte_range_tokens(b_start, b_end, TOK_NUMBER, 0, &mut raw);
                }
                Lit::String(_) => {
                    line_idx.push_byte_range_tokens(b_start, b_end, TOK_STRING, 0, &mut raw);
                }
                Lit::Regex(_) => {
                    line_idx.push_byte_range_tokens(b_start, b_end, TOK_REGEXP, 0, &mut raw);
                }
                Lit::Keyword(_) => {
                    line_idx.push_byte_range_tokens(
                        b_start,
                        b_end,
                        TOK_ENUM_MEMBER,
                        MOD_READONLY,
                        &mut raw,
                    );
                }
                Lit::Boolean(_) => {
                    line_idx.push_byte_range_tokens(
                        b_start,
                        b_end,
                        TOK_KEYWORD,
                        MOD_READONLY,
                        &mut raw,
                    );
                }
                Lit::Unit => {}
                }
            }
            Token::Op(op, _) => {
                if let Some(DelimFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                    tracker.on_op(op);
                }
                if op == "," {
                    continue;
                }
                if op == "@pub" {
                    line_idx.push_byte_range_tokens(b_start, b_end, TOK_KEYWORD, 0, &mut raw);
                } else {
                    line_idx.push_byte_range_tokens(b_start, b_end, TOK_OPERATOR, 0, &mut raw);
                }
            }
            Token::Iden(name) => {
                let in_curly = matches!(delim_stack.last(), Some(DelimFrame::Curly));
                let is_contextual_has = name == "has"
                    && !prev_is_dot
                    && !occ_by_start.contains_key(&b_start)
                    && matches!(next_tok, Some(Token::Open(Delim::Curly)));
                let is_do_or_end_field_or_var = (name == "do" || name == "end")
                    && !prev_is_dot
                    && (occ_by_start.contains_key(&b_start)
                        || matches!(next_tok, Some(Token::Op(op, _)) if op == "=" || (op == "::" && in_curly)));
                if is_contextual_has
                    || (is_keyword_ident(name) && !prev_is_dot && !is_do_or_end_field_or_var)
                {
                    if name == "do" {
                        let is_chain = match delim_stack.last_mut() {
                            Some(DelimFrame::DoEnd(tracker)) => tracker.on_do(),
                            _ => false,
                        };
                        if !is_chain {
                            delim_stack.push(DelimFrame::DoEnd(DoEndElseTracker::default()));
                        }
                    } else if name == "end" && matches!(delim_stack.last(), Some(DelimFrame::DoEnd(_))) {
                        delim_stack.pop();
                        if let Some(DelimFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                            tracker.on_nested_group_complete();
                        }
                    } else if let Some(DelimFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                        let next_is_field_op = matches!(
                            next_tok,
                            Some(Token::Op(op, _)) if op == "=" || op == "::"
                        );
                        tracker.on_word(name, prev_is_dot, next_is_field_op);
                    }
                    line_idx.push_byte_range_tokens(b_start, b_end, TOK_KEYWORD, 0, &mut raw);
                } else {
                    if let Some(DelimFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                        let next_is_field_op = matches!(
                            next_tok,
                            Some(Token::Op(op, _)) if op == "=" || op == "::"
                        );
                        tracker.on_word(name, prev_is_dot, next_is_field_op);
                    }
                    if let Some(occ) = occ_by_start.get(&b_start) {
                        let (ty, mods) = classify_occurrence(occ);
                        line_idx.push_byte_range_tokens(b_start, b_end, ty, mods, &mut raw);
                    } else if is_do_or_end_field_or_var {
                        line_idx.push_byte_range_tokens(b_start, b_end, TOK_PROPERTY, 0, &mut raw);
                    } else if name.contains(":sym<") {
                        line_idx.push_byte_range_tokens(
                            b_start,
                            b_end,
                            TOK_FUNCTION,
                            MOD_DECLARATION | MOD_DEFINITION,
                            &mut raw,
                        );
                    } else if prev_is_dot {
                        line_idx.push_byte_range_tokens(b_start, b_end, TOK_PROPERTY, 0, &mut raw);
                    } else if name == "std" {
                        line_idx.push_byte_range_tokens(
                            b_start,
                            b_end,
                            TOK_NAMESPACE,
                            MOD_DEFAULT_LIBRARY,
                            &mut raw,
                        );
                    } else {
                        line_idx.push_byte_range_tokens(b_start, b_end, TOK_VARIABLE, 0, &mut raw);
                    }
                }
            }
            Token::Label(name) => {
                if let Some(DelimFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                    tracker.on_atom();
                }
                if let Some(occ) = occ_by_start.get(&b_start) {
                    let (ty, mods) = classify_occurrence(occ);
                    line_idx.push_byte_range_tokens(b_start, b_end, ty, mods, &mut raw);
                } else if name.contains(":sym<") {
                    line_idx.push_byte_range_tokens(
                        b_start,
                        b_end,
                        TOK_FUNCTION,
                        MOD_DECLARATION | MOD_DEFINITION,
                        &mut raw,
                    );
                } else if is_builtin_ctor_label(name) {
                    line_idx.push_byte_range_tokens(
                        b_start,
                        b_end,
                        TOK_ENUM_MEMBER,
                        MOD_DEFAULT_LIBRARY,
                        &mut raw,
                    );
                } else if is_builtin_type_label(name) {
                    line_idx.push_byte_range_tokens(
                        b_start,
                        b_end,
                        TOK_TYPE,
                        MOD_DEFAULT_LIBRARY,
                        &mut raw,
                    );
                } else {
                    line_idx.push_byte_range_tokens(b_start, b_end, TOK_TYPE, 0, &mut raw);
                }
            }
        }
    }

    // 2. Scan line comments (`;` and `#!` shebang) strictly in byte gaps outside
    //    lexed tokens so `;` inside strings or regexes is never misclassified.
    occupied_ranges.sort_by_key(|&(s, e)| (s, e));
    let mut merged: Vec<(usize, usize)> = Vec::with_capacity(occupied_ranges.len());
    for (s, e) in occupied_ranges {
        if let Some(last) = merged.last_mut() {
            if s <= last.1 {
                if e > last.1 {
                    last.1 = e;
                }
                continue;
            }
        }
        merged.push((s, e));
    }

    let scan_gap = |gap_start: usize, gap_end: usize, out: &mut Vec<SemanticTokenInfo>| {
        if gap_start >= gap_end
            || !contents.is_char_boundary(gap_start)
            || !contents.is_char_boundary(gap_end)
        {
            return;
        }
        let slice = &contents[gap_start..gap_end];
        let mut off = 0usize;
        for line_raw in slice.split('\n') {
            let line_clean = line_raw.strip_suffix('\r').unwrap_or(line_raw);
            let trimmed_start = line_clean.len() - line_clean.trim_start().len();
            let rest = &line_clean[trimmed_start..];
            if rest.starts_with(';') {
                let c_start = gap_start + off + trimmed_start;
                let c_end = gap_start + off + line_clean.len();
                let mods = if rest.starts_with(";;;") {
                    MOD_DOCUMENTATION
                } else {
                    0
                };
                line_idx.push_byte_range_tokens(c_start, c_end, TOK_COMMENT, mods, out);
            } else if gap_start + off == 0 && rest.starts_with("#!") {
                let c_start = gap_start + off + trimmed_start;
                let c_end = gap_start + off + line_clean.len();
                line_idx.push_byte_range_tokens(c_start, c_end, TOK_COMMENT, 0, out);
            }
            off += line_raw.len() + 1;
        }
    };

    let mut cursor = 0usize;
    for (s, e) in merged {
        if cursor < s {
            scan_gap(cursor, s, &mut raw);
        }
        if e > cursor {
            cursor = e;
        }
    }
    if cursor < contents.len() {
        scan_gap(cursor, contents.len(), &mut raw);
    }

    // 3. Sort and drop any overlapping tokens to satisfy LSP 3.16 strict monotonicity.
    raw.sort_by_key(|t| (t.line, t.start_char, core::cmp::Reverse(t.length)));
    let mut clean: Vec<SemanticTokenInfo> = Vec::with_capacity(raw.len());
    for tok in raw {
        if let Some(prev) = clean.last() {
            if prev.line == tok.line && tok.start_char < prev.start_char + prev.length {
                continue;
            }
        }
        clean.push(tok);
    }
    clean
}

/// Encodes sorted [`SemanticTokenInfo`] items into the flat LSP 3.16 relative
/// integer array `[deltaLine, deltaStartChar, length, tokenType, tokenModifiers, ...]`.
pub fn encode_semantic_tokens(tokens: &[SemanticTokenInfo]) -> Vec<u32> {
    let mut data = Vec::with_capacity(tokens.len() * 5);
    let mut prev_line = 0u32;
    let mut prev_start = 0u32;
    for t in tokens {
        let delta_line = t.line.saturating_sub(prev_line);
        let delta_start = if delta_line == 0 {
            t.start_char.saturating_sub(prev_start)
        } else {
            t.start_char
        };
        data.push(delta_line);
        data.push(delta_start);
        data.push(t.length);
        data.push(t.token_type);
        data.push(t.modifiers);
        prev_line = t.line;
        prev_start = t.start_char;
    }
    data
}
