//! LSP 3.16 semantic token classification and delta encoding (`textDocument/semanticTokens/full`).
//!
//! Works under `#![no_std] + alloc` with zero external dependencies.

use crate::{
    common::{Lit, Source, Spanned},
    compat::*,
    construct::token::{
        next_non_sep_is_bar_cached, Delim, DoEndElseTracker, Token, TokenLookaheadCache, Tokens,
    },
};

use super::{OccurrenceRole, SymbolKindTag, SymbolOccurrence};

/// Ordered LSP semantic token type legend advertised in `initialize`.
pub const SEMANTIC_TOKEN_TYPES: &[&str] = &[
    "keyword",       // 0
    "type",          // 1
    "struct",        // 2
    "interface",     // 3
    "enumMember",    // 4
    "event",         // 5
    "namespace",     // 6
    "function",      // 7
    "parameter",     // 8
    "variable",      // 9
    "property",      // 10
    "macro",         // 11
    "string",        // 12
    "regexp",        // 13
    "number",        // 14
    "operator",      // 15
    "comment",       // 16
    "typeParameter", // 17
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
pub const TOK_TYPE_PARAMETER: u32 = 17;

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
            | "module"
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
            | "mod"
            | "rem"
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
            | "Secret-Bytes"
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

struct TypeContextMap {
    /// Byte start offset -> semantic modifiers (`MOD_DECLARATION | MOD_DEFINITION`
    /// for declared generic/effect parameters, `0` for type-variable references).
    type_params: HashMap<usize, u32>,
    /// Byte start offsets of field labels inside type-mode record braces
    /// (`{ host :: String }`, `record Pair[a, b] = { first :: a, second :: b }`)
    /// so they classify as `TOK_PROPERTY` rather than `TOK_TYPE_PARAMETER`.
    type_record_fields: HashSet<usize>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TypeStopMode {
    ColonColon {
        in_bar_pattern: bool,
    },
    ImplHeader,
    TypeAliasOrContract,
    AdtBody {
        in_do_end: bool,
    },
}

fn is_type_var_ident(name: &str) -> bool {
    name != "_" && name != "has" && (name == "multi" || !is_keyword_ident(name))
}

fn is_module_path_seg(tokens: &[Spanned<Token>], idx: usize) -> bool {
    let prev_is_dot = idx > 0
        && matches!(&tokens[idx - 1].item, Token::Op(op, _) if op == ".");
    let next_is_dot = tokens
        .get(idx + 1)
        .is_some_and(|t| matches!(&t.item, Token::Op(op, _) if op == "."));
    prev_is_dot || next_is_dot
}

fn next_non_sep_idx(tokens: &[Spanned<Token>], mut i: usize) -> Option<usize> {
    while i < tokens.len() {
        if !matches!(tokens[i].item, Token::Sep) {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn scan_decl_type_params(
    tokens: &[Spanned<Token>],
    open_sq_idx: usize,
    source: &Arc<Source>,
    out: &mut TypeContextMap,
) -> usize {
    let mut i = open_sq_idx + 1;
    let mut depth = 1usize;
    while i < tokens.len() {
        match &tokens[i].item {
            Token::Open(Delim::Square) => depth += 1,
            Token::Close(Delim::Square) => {
                depth -= 1;
                if depth == 0 {
                    return i + 1;
                }
            }
            Token::Iden(name)
                if depth == 1
                    && is_type_var_ident(name)
                    && Arc::ptr_eq(tokens[i].span.source(), source) =>
            {
                out.type_params
                    .insert(tokens[i].span.start(), MOD_DECLARATION | MOD_DEFINITION);
            }
            _ => {}
        }
        i += 1;
    }
    i
}

const MAX_SEMANTIC_SCAN_DEPTH: usize = 128;

fn skip_curly_group(tokens: &[Spanned<Token>], open_curly_idx: usize) -> usize {
    let mut i = open_curly_idx + 1;
    let mut depth = 1usize;
    while i < tokens.len() && depth > 0 {
        match tokens[i].item {
            Token::Open(Delim::Curly | Delim::Set) => depth += 1,
            Token::Close(Delim::Curly | Delim::Set) => depth -= 1,
            _ => {}
        }
        i += 1;
    }
    i
}

fn scan_record_type_brace(
    tokens: &[Spanned<Token>],
    open_curly_idx: usize,
    source: &Arc<Source>,
    out: &mut TypeContextMap,
    depth: usize,
) -> usize {
    if depth >= MAX_SEMANTIC_SCAN_DEPTH {
        return skip_curly_group(tokens, open_curly_idx);
    }
    let mut i = open_curly_idx + 1;
    while i < tokens.len() {
        match &tokens[i].item {
            Token::Sep => {
                i += 1;
            }
            Token::Op(op, _) if op == "," || op == ".." => {
                i += 1;
            }
            Token::Close(Delim::Curly) => {
                return i + 1;
            }
            Token::Iden(_) | Token::Label(_)
                if tokens
                    .get(i + 1)
                    .is_some_and(|t| matches!(&t.item, Token::Op(op, _) if op == "::")) =>
            {
                if matches!(tokens[i].item, Token::Iden(_))
                    && Arc::ptr_eq(tokens[i].span.source(), source)
                {
                    out.type_record_fields.insert(tokens[i].span.start());
                }
                i = scan_type_expr_region(
                    tokens,
                    i + 2,
                    TypeStopMode::ColonColon {
                        in_bar_pattern: false,
                    },
                    source,
                    out,
                    depth + 1,
                );
            }
            Token::Open(Delim::Curly) => {
                i = scan_record_type_brace(tokens, i, source, out, depth + 1);
            }
            _ => {
                i += 1;
            }
        }
    }
    i
}

fn scan_type_expr_region(
    tokens: &[Spanned<Token>],
    start: usize,
    mode: TypeStopMode,
    source: &Arc<Source>,
    out: &mut TypeContextMap,
    depth: usize,
) -> usize {
    let mut i = start;
    let mut paren_depth = 0usize;
    let mut square_depth = 0usize;
    let mut after_cont_op = true;

    while i < tokens.len() {
        let at_top = paren_depth == 0 && square_depth == 0;
        if at_top {
            let prev_is_dot = i > 0
                && matches!(&tokens[i - 1].item, Token::Op(op, _) if op == ".");
            match &tokens[i].item {
                Token::Close(Delim::DoEnd) => {
                    return if matches!(mode, TypeStopMode::AdtBody { in_do_end: true }) {
                        i + 1
                    } else {
                        i
                    };
                }
                Token::Iden(s) if s == "end" => {
                    return if matches!(mode, TypeStopMode::AdtBody { in_do_end: true }) {
                        i + 1
                    } else {
                        i
                    };
                }
                Token::Close(_) | Token::Semi => return i,
                Token::Open(Delim::DoEnd) => return i,
                Token::Iden(s) if s == "do" => return i,
                Token::Op(op, _) if op == "=" || op == ":=" => return i,
                Token::Op(op, _) if op == "," && matches!(mode, TypeStopMode::ColonColon { .. }) => {
                    return i;
                }
                Token::Op(op, _)
                    if op == "->"
                        && matches!(
                            mode,
                            TypeStopMode::ColonColon {
                                in_bar_pattern: true,
                                ..
                            }
                        ) =>
                {
                    return i;
                }
                Token::Iden(s)
                    if !prev_is_dot
                        && s == "if"
                        && matches!(
                            mode,
                            TypeStopMode::ColonColon {
                                in_bar_pattern: true,
                                ..
                            }
                        ) =>
                {
                    return i;
                }
                Token::Iden(s)
                    if !prev_is_dot
                        && s == "where"
                        && matches!(
                            mode,
                            TypeStopMode::TypeAliasOrContract | TypeStopMode::ColonColon { .. }
                        ) =>
                {
                    return i;
                }
                Token::Iden(s)
                    if !prev_is_dot
                        && matches!(mode, TypeStopMode::ColonColon { .. })
                        && matches!(
                            s.as_str(),
                            "else" | "and" | "or" | "mod" | "rem" | "with" | "as"
                        ) =>
                {
                    return i;
                }
                Token::Op(op, spacing)
                    if matches!(mode, TypeStopMode::ColonColon { .. })
                        && (matches!(
                            op.as_str(),
                            "*" | "/"
                                | "**"
                                | "~"
                                | "++"
                                | "|>"
                                | "|?>"
                                | "=="
                                | "!="
                                | "<"
                                | "<="
                                | ">"
                                | ">="
                                | "~~"
                        ) || (matches!(op.as_str(), "+" | "-") && !spacing.is_prefix())) =>
                {
                    return i;
                }
                Token::Sep => {
                    match mode {
                        TypeStopMode::AdtBody { in_do_end: true } => {
                            i += 1;
                            continue;
                        }
                        TypeStopMode::AdtBody { in_do_end: false } => {
                            let Some(next_i) = next_non_sep_idx(tokens, i + 1) else {
                                return tokens.len();
                            };
                            if after_cont_op {
                                i = next_i;
                                continue;
                            }
                            let continues = match &tokens[next_i].item {
                                Token::Op(op, _) => {
                                    matches!(op.as_str(), "|" | "->" | "=>" | "&")
                                }
                                Token::Iden(kw) => kw == "can",
                                _ => false,
                            };
                            if continues {
                                i = next_i;
                                continue;
                            }
                            return next_i - 1;
                        }
                        TypeStopMode::ImplHeader => {
                            let Some(next_i) = next_non_sep_idx(tokens, i + 1) else {
                                return tokens.len();
                            };
                            if matches!(
                                &tokens[next_i].item,
                                Token::Iden(kw)
                                    if matches!(
                                        kw.as_str(),
                                        "type"
                                            | "record"
                                            | "opaque"
                                            | "trait"
                                            | "impl"
                                            | "effect"
                                            | "macro"
                                            | "use"
                                    )
                            ) {
                                return next_i - 1;
                            }
                            i = next_i;
                            continue;
                        }
                        TypeStopMode::ColonColon { .. }
                        | TypeStopMode::TypeAliasOrContract => {
                            let Some(next_i) = next_non_sep_idx(tokens, i + 1) else {
                                return tokens.len();
                            };
                            if after_cont_op {
                                i = next_i;
                                continue;
                            }
                            let is_bar = matches!(
                                mode,
                                TypeStopMode::ColonColon {
                                    in_bar_pattern: true,
                                }
                            );
                            let continues = match &tokens[next_i].item {
                                Token::Op(op, _) => {
                                    matches!(op.as_str(), "->" | "=>" | "&")
                                        || (op == "|" && !is_bar)
                                }
                                Token::Iden(kw) => kw == "can",
                                _ => false,
                            };
                            if continues {
                                i = next_i;
                                continue;
                            }
                            return next_i - 1;
                        }
                    }
                }
                _ => {}
            }
        }

        match &tokens[i].item {
            Token::Open(Delim::Curly) => {
                i = scan_record_type_brace(tokens, i, source, out, depth + 1);
                after_cont_op = false;
                continue;
            }
            Token::Open(Delim::Paren | Delim::FnParen) => {
                paren_depth += 1;
                after_cont_op = false;
            }
            Token::Close(Delim::Paren) => {
                paren_depth = paren_depth.saturating_sub(1);
                after_cont_op = false;
            }
            Token::Open(Delim::Square) => {
                square_depth += 1;
                after_cont_op = false;
            }
            Token::Close(Delim::Square) => {
                square_depth = square_depth.saturating_sub(1);
                after_cont_op = false;
            }
            Token::Iden(name) => {
                let next_is_curly = tokens
                    .get(i + 1)
                    .is_some_and(|t| matches!(t.item, Token::Open(Delim::Curly)));
                if (name == "has" && next_is_curly)
                    || matches!(
                        name.as_str(),
                        "can" | "not" | "for" | "where" | "raise" | "warn"
                    )
                {
                    after_cont_op = true;
                } else if is_type_var_ident(name)
                    && !is_module_path_seg(tokens, i)
                    && Arc::ptr_eq(tokens[i].span.source(), source)
                {
                    out.type_params.entry(tokens[i].span.start()).or_insert(0);
                    after_cont_op = false;
                } else {
                    after_cont_op = false;
                }
            }
            Token::Op(op, _) => {
                after_cont_op = matches!(op.as_str(), "->" | "=>" | "|" | "&" | "::" | "," | "..");
            }
            Token::Label(_) | Token::Lit(_) => {
                after_cont_op = false;
            }
            _ => {}
        }
        i += 1;
    }
    i
}

fn classify_type_context(tokens: &[Spanned<Token>], source: &Arc<Source>) -> TypeContextMap {
    let mut out = TypeContextMap {
        type_params: HashMap::new(),
        type_record_fields: HashSet::new(),
    };
    let mut i = 0usize;
    let mut delim_depth = 0usize;
    let mut bar_depth: Option<usize> = None;
    while i < tokens.len() {
        let prev_is_dot = i > 0
            && matches!(&tokens[i - 1].item, Token::Op(op, _) if op == ".");
        match &tokens[i].item {
            Token::Sep | Token::Semi => {
                bar_depth = None;
                i += 1;
                continue;
            }
            Token::Open(Delim::DoEnd) | Token::Close(Delim::DoEnd) => {
                bar_depth = None;
                i += 1;
                continue;
            }
            Token::Open(_) => {
                delim_depth += 1;
                i += 1;
                continue;
            }
            Token::Close(_) => {
                delim_depth = delim_depth.saturating_sub(1);
                if bar_depth.is_some_and(|d| delim_depth < d) {
                    bar_depth = None;
                }
                i += 1;
                continue;
            }
            Token::Iden(kw)
                if !prev_is_dot
                    && (kw == "do" || kw == "end")
                    && !tokens.get(i + 1).is_some_and(|t| {
                        matches!(&t.item, Token::Op(op, _) if op == "=" || op == "::")
                    }) =>
            {
                bar_depth = None;
                i += 1;
                continue;
            }
            Token::Op(op, _) if op == "|" => {
                bar_depth = Some(delim_depth);
                i += 1;
                continue;
            }
            Token::Op(op, _) if op == "->" => {
                if bar_depth == Some(delim_depth) {
                    bar_depth = None;
                }
                i += 1;
                continue;
            }
            Token::Iden(kw)
                if !prev_is_dot
                    && kw == "type"
                    && matches!(tokens.get(i + 1).map(|t| &t.item), Some(Token::Label(_))) =>
            {
                let mut j = i + 2;
                if matches!(tokens.get(j).map(|t| &t.item), Some(Token::Open(Delim::Square))) {
                    j = scan_decl_type_params(tokens, j, source, &mut out);
                }
                if matches!(tokens.get(j).map(|t| &t.item), Some(Token::Op(op, _)) if op == "=") {
                    j += 1;
                    if let Some(body_start) = next_non_sep_idx(tokens, j) {
                        j = match &tokens[body_start].item {
                            Token::Open(Delim::DoEnd) => scan_type_expr_region(
                                tokens,
                                body_start + 1,
                                TypeStopMode::AdtBody { in_do_end: true },
                                source,
                                &mut out,
                                0,
                            ),
                            Token::Iden(s) if s == "do" => scan_type_expr_region(
                                tokens,
                                body_start + 1,
                                TypeStopMode::AdtBody { in_do_end: true },
                                source,
                                &mut out,
                                0,
                            ),
                            Token::Op(op, _) if op == "|" => scan_type_expr_region(
                                tokens,
                                body_start,
                                TypeStopMode::AdtBody { in_do_end: false },
                                source,
                                &mut out,
                                0,
                            ),
                            _ => scan_type_expr_region(
                                tokens,
                                body_start,
                                TypeStopMode::TypeAliasOrContract,
                                source,
                                &mut out,
                                0,
                            ),
                        };
                    }
                }
                i = j;
                continue;
            }
            Token::Iden(kw)
                if !prev_is_dot
                    && kw == "record"
                    && matches!(tokens.get(i + 1).map(|t| &t.item), Some(Token::Label(_)))
                    && matches!(
                        tokens.get(i + 2).map(|t| &t.item),
                        Some(Token::Open(Delim::Square))
                            | Some(Token::Op(_, _))
                    ) =>
            {
                let is_decl = match tokens.get(i + 2).map(|t| &t.item) {
                    Some(Token::Op(op, _)) if op == "=" => true,
                    Some(Token::Open(Delim::Square)) => true,
                    _ => false,
                };
                if is_decl {
                    let mut j = i + 2;
                    if matches!(tokens.get(j).map(|t| &t.item), Some(Token::Open(Delim::Square))) {
                        j = scan_decl_type_params(tokens, j, source, &mut out);
                    }
                    if matches!(tokens.get(j).map(|t| &t.item), Some(Token::Op(op, _)) if op == "=") {
                        j += 1;
                        if let Some(brace_start) = next_non_sep_idx(tokens, j) {
                            if matches!(tokens[brace_start].item, Token::Open(Delim::Curly)) {
                                j = scan_record_type_brace(tokens, brace_start, source, &mut out, 0);
                            }
                        }
                    }
                    i = j;
                    continue;
                }
            }
            Token::Iden(kw)
                if !prev_is_dot
                    && kw == "trait"
                    && matches!(tokens.get(i + 1).map(|t| &t.item), Some(Token::Label(_))) =>
            {
                let mut j = i + 2;
                if matches!(tokens.get(j).map(|t| &t.item), Some(Token::Open(Delim::Square))) {
                    j = scan_decl_type_params(tokens, j, source, &mut out);
                }
                if matches!(tokens.get(j).map(|t| &t.item), Some(Token::Iden(s)) if s == "can") {
                    if let Some(ep_tok) = tokens.get(j + 1) {
                        if let Token::Iden(ep_name) = &ep_tok.item {
                            if is_type_var_ident(ep_name)
                                && Arc::ptr_eq(ep_tok.span.source(), source)
                            {
                                out.type_params
                                    .insert(ep_tok.span.start(), MOD_DECLARATION | MOD_DEFINITION);
                                j += 2;
                            }
                        }
                    }
                }
                i = j;
                continue;
            }
            Token::Iden(kw) if !prev_is_dot && kw == "impl" => {
                i = scan_type_expr_region(
                    tokens,
                    i + 1,
                    TypeStopMode::ImplHeader,
                    source,
                    &mut out,
                    0,
                );
                continue;
            }
            Token::Op(op, _) if op == "::" => {
                let is_multi_decl = matches!(
                    tokens.get(i + 1).map(|t| &t.item),
                    Some(Token::Iden(w)) if w == "multi"
                ) && match tokens.get(i + 2).map(|t| &t.item) {
                    None | Some(Token::Sep | Token::Semi) => true,
                    Some(Token::Op(op, _)) if op == "|" => true,
                    _ => false,
                };
                if is_multi_decl {
                    i += 2;
                    continue;
                }
                i = scan_type_expr_region(
                    tokens,
                    i + 1,
                    TypeStopMode::ColonColon {
                        in_bar_pattern: bar_depth == Some(delim_depth),
                    },
                    source,
                    &mut out,
                    0,
                );
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    out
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
    let type_ctx = classify_type_context(&tokens.item, source);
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
    let mut lookahead_cache = TokenLookaheadCache::default();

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
                    Some(DelimFrame::DoEnd(tracker)) => {
                        tracker.resolve_do_in_tokens(&tokens.item, idx + 1, 0, &mut lookahead_cache)
                    }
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
            Token::Placeholder(_) => {
                if let Some(DelimFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                    tracker.on_nested_group_complete();
                }
                line_idx.push_byte_range_tokens(b_start, b_end, TOK_PARAMETER, 0, &mut raw);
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
            Token::Semi => {
                if let Some(DelimFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                    tracker.on_semi();
                }
            }
            Token::Lit(lit) => {
                if let Some(DelimFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                    tracker.on_nested_group_complete();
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
            Token::Op(op, spacing) => {
                if let Some(DelimFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                    tracker.on_op_with_spacing(op, *spacing);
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
                let is_contextual_flags = name == "flags"
                    && !prev_is_dot
                    && !occ_by_start.contains_key(&b_start)
                    && matches!(next_tok, Some(Token::Open(Delim::Set)));
                let is_contextual_cond = name == "cond"
                    && !prev_is_dot
                    && !occ_by_start.contains_key(&b_start)
                    && matches!(next_tok, Some(Token::Iden(s)) if s == "do")
                    && next_non_sep_is_bar_cached(&tokens.item, idx + 1, &mut lookahead_cache);
                let is_do_or_end_field_or_var = (name == "do" || name == "end")
                    && !prev_is_dot
                    && (occ_by_start.contains_key(&b_start)
                        || matches!(next_tok, Some(Token::Op(op, _)) if op == "=" || (op == "::" && in_curly)));
                let is_contextual_multi_var_or_tp = name == "multi"
                    && (occ_by_start.contains_key(&b_start)
                        || type_ctx.type_params.contains_key(&b_start));
                if is_contextual_has
                    || is_contextual_flags
                    || is_contextual_cond
                    || (is_keyword_ident(name)
                        && !prev_is_dot
                        && !is_do_or_end_field_or_var
                        && !is_contextual_multi_var_or_tp)
                {
                    if name == "do" {
                        let is_chain = match delim_stack.last_mut() {
                            Some(DelimFrame::DoEnd(tracker)) => tracker.resolve_do_in_tokens(
                                &tokens.item,
                                idx + 1,
                                0,
                                &mut lookahead_cache,
                            ),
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
                    } else if type_ctx.type_record_fields.contains(&b_start) {
                        line_idx.push_byte_range_tokens(b_start, b_end, TOK_PROPERTY, 0, &mut raw);
                    } else if let Some(&tp_mods) = type_ctx.type_params.get(&b_start) {
                        line_idx.push_byte_range_tokens(
                            b_start,
                            b_end,
                            TOK_TYPE_PARAMETER,
                            tp_mods,
                            &mut raw,
                        );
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

    // 2. Scan line comments (`;;` and `#!` shebang) strictly in byte gaps outside
    //    lexed tokens so `;;` inside strings or regexes is never misclassified.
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
            if rest.starts_with(";;") {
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

/// Filters sorted [`SemanticTokenInfo`] items overlapping the inclusive 0-based
/// line range `start_line..=end_line` and encodes them into the flat LSP 3.17
/// `textDocument/semanticTokens/range` delta integer array.
pub fn encode_semantic_tokens_range(
    tokens: &[SemanticTokenInfo],
    start_line: u32,
    end_line: u32,
) -> Vec<u32> {
    if start_line > end_line {
        return Vec::new();
    }
    let mut data = Vec::new();
    let mut prev_line = 0u32;
    let mut prev_start = 0u32;
    for t in tokens {
        if t.line < start_line || t.line > end_line {
            continue;
        }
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::inspect::{analyze_document, DocumentSymbolKind};

    #[test]
    fn wave13b15_semantic_tokens_and_symbols_cover_multi_cond_semi_and_comments() {
        let src = "\
;; leading note
tier-port :: multi
    | :dev -> 8080
    | :prod -> 443

x = 1; y = 2
cond = true
v1 = if cond do 1 else 2 end
v2 = cond do
    | cond -> 10
    | else -> 20
end
";
        let analysis = analyze_document(Source::named(src, "wave13b15.kk"));
        assert!(
            analysis.diagnostics.is_empty(),
            "unexpected diagnostics: {:?}",
            analysis.diagnostics
        );
        assert!(
            analysis
                .symbols
                .iter()
                .any(|s| s.name == "tier-port" && s.kind == DocumentSymbolKind::Function),
            "tier-port :: multi must appear as a Function document symbol: {:?}",
            analysis.symbols
        );

        let lines: Vec<&str> = src.lines().collect();
        let tok_slice = |t: &SemanticTokenInfo| -> &str {
            let line = lines[t.line as usize];
            &line[t.start_char as usize..(t.start_char + t.length) as usize]
        };

        // Line 0: `;; leading note` is TOK_COMMENT.
        assert!(analysis
            .semantic_tokens
            .iter()
            .any(|t| t.line == 0 && t.token_type == TOK_COMMENT && tok_slice(t) == ";; leading note"));

        // Line 5: `x = 1; y = 2` has NO TOK_COMMENT (single `;` is a statement separator).
        assert!(
            !analysis
                .semantic_tokens
                .iter()
                .any(|t| t.line == 5 && t.token_type == TOK_COMMENT),
            "single `;` must not emit TOK_COMMENT"
        );

        // Line 1: `multi` is TOK_KEYWORD; `tier-port` is declared.
        assert!(analysis
            .semantic_tokens
            .iter()
            .any(|t| t.line == 1 && t.token_type == TOK_KEYWORD && tok_slice(t) == "multi"));

        // Line 7: `cond` in `if cond do` is a variable, NOT TOK_KEYWORD.
        assert!(analysis
            .semantic_tokens
            .iter()
            .any(|t| t.line == 7 && t.token_type == TOK_VARIABLE && tok_slice(t) == "cond"));

        // Line 8: `cond` in `cond do` is TOK_KEYWORD.
        assert!(analysis
            .semantic_tokens
            .iter()
            .any(|t| t.line == 8 && t.token_type == TOK_KEYWORD && tok_slice(t) == "cond"));

        // Line 9: `cond` inside `| cond -> 10` is a variable, NOT TOK_KEYWORD.
        assert!(analysis
            .semantic_tokens
            .iter()
            .any(|t| t.line == 9 && t.token_type == TOK_VARIABLE && tok_slice(t) == "cond"));

        // `multi` as polymorphic type variable (`f :: multi -> multi`) and value
        // binding (`multi = 1`) must NOT be hijacked as TOK_KEYWORD.
        let poly_src = "\
f :: multi -> multi
f = x -> x
multi = 1
used = multi + 2
";
        let poly = analyze_document(Source::named(poly_src, "multi_poly.kk"));
        assert!(
            poly.diagnostics.is_empty(),
            "unexpected diagnostics: {:?}",
            poly.diagnostics
        );
        let poly_lines: Vec<&str> = poly_src.lines().collect();
        let poly_slice = |t: &SemanticTokenInfo| -> &str {
            let line = poly_lines[t.line as usize];
            &line[t.start_char as usize..(t.start_char + t.length) as usize]
        };
        let line0_multis: Vec<u32> = poly
            .semantic_tokens
            .iter()
            .filter(|t| t.line == 0 && poly_slice(t) == "multi")
            .map(|t| t.token_type)
            .collect();
        assert_eq!(
            line0_multis,
            vec![TOK_TYPE_PARAMETER, TOK_TYPE_PARAMETER],
            "f :: multi -> multi must classify both `multi` tokens as TOK_TYPE_PARAMETER"
        );
        let line2_multi: Vec<u32> = poly
            .semantic_tokens
            .iter()
            .filter(|t| t.line == 2 && poly_slice(t) == "multi")
            .map(|t| t.token_type)
            .collect();
        assert_eq!(
            line2_multi,
            vec![TOK_VARIABLE],
            "multi = 1 must classify `multi` as TOK_VARIABLE"
        );
        let line3_multi: Vec<u32> = poly
            .semantic_tokens
            .iter()
            .filter(|t| t.line == 3 && poly_slice(t) == "multi")
            .map(|t| t.token_type)
            .collect();
        assert_eq!(
            line3_multi,
            vec![TOK_VARIABLE],
            "multi + 2 must classify `multi` as TOK_VARIABLE"
        );
    }

    #[test]
    fn secret_bytes_is_classified_as_builtin_type_token() {
        assert!(is_builtin_type_label("Secret-Bytes"));
        let src = Source::named("f :: Secret-Bytes -> Int\nf = s -> secret-len s\n", "test.kk");
        let report = crate::inspect::analyze_document(src);
        let tok = report
            .semantic_tokens
            .iter()
            .find(|t| t.line == 0 && t.start_char == 5 && t.length == "Secret-Bytes".len() as u32)
            .expect("expected semantic token for Secret-Bytes annotation");
        assert_eq!(tok.token_type, TOK_TYPE);
        assert_eq!(tok.modifiers & MOD_DEFAULT_LIBRARY, MOD_DEFAULT_LIBRARY);
    }

    #[test]
    fn wave13b15_audit_r1_recited_multi_lsp_and_else_if_cond_regressions() {
        // R1-B-MED-2: recited `name | pat -> body` clause heads emit SymbolOccurrence
        // references bound to the same symbol key, TOK_FUNCTION semantic tokens,
        // hover entries, and go-to-definition links, while ignoring comments,
        // strings, `#_` discards, and nested blocks.
        let src = "\
tier-port :: multi
;; tier-port | :fake -> 0
#_ (tier-port | :discarded -> 0)
tier-port | :dev -> do
    s = \"tier-port | :str -> 0\"
    8080
end
tier-port | :prod -> 443
p = tier-port :dev
";
        let analysis = analyze_document(Source::named(src, "recited_multi.kk"));
        assert!(
            analysis.diagnostics.is_empty(),
            "unexpected diagnostics: {:?}",
            analysis.diagnostics
        );

        let decl_occ = analysis
            .occurrences
            .iter()
            .find(|o| o.name == "tier-port" && o.range.start_line == 0)
            .expect("expected declaration occurrence on line 0");
        assert_eq!(decl_occ.kind, crate::inspect::SymbolKindTag::Function);

        let matching_lines: Vec<usize> = analysis
            .occurrences
            .iter()
            .filter(|o| o.key == decl_occ.key)
            .map(|o| o.range.start_line)
            .collect();
        // Line 0 (decl), line 3 (recited :dev), line 7 (recited :prod), line 8 (call).
        assert!(
            matching_lines.contains(&0)
                && matching_lines.contains(&3)
                && matching_lines.contains(&7)
                && matching_lines.contains(&8),
            "expected occurrences on lines 0, 3, 7, 8 with shared key, got lines: {:?}",
            matching_lines
        );
        assert!(
            !matching_lines.contains(&1)
                && !matching_lines.contains(&2)
                && !matching_lines.contains(&4),
            "comment/discard/string must not emit false recited multi occurrences: {:?}",
            matching_lines
        );

        // TOK_FUNCTION semantic tokens on both recited clause heads (lines 3 and 7).
        for rec_line in [3usize, 7usize] {
            assert!(
                analysis.semantic_tokens.iter().any(|t| {
                    t.line == rec_line as u32
                        && t.start_char == 0
                        && t.length == "tier-port".len() as u32
                        && t.token_type == TOK_FUNCTION
                }),
                "expected TOK_FUNCTION on recited clause head at line {rec_line}"
            );
            assert!(
                analysis
                    .hovers
                    .iter()
                    .any(|h| h.range.start_line == rec_line && h.range.start_col == 0),
                "expected hover entry on recited clause head at line {rec_line}"
            );
            assert!(
                analysis.definitions.iter().any(|d| {
                    d.origin.start_line == rec_line
                        && d.origin.start_col == 0
                        && d.target.start_line == 0
                }),
                "expected go-to-definition link on recited clause head at line {rec_line}"
            );
        }

        // R1-B-HIGH-3 & R1-B-LOW-1: inspect analyzer handles `else if match cond`
        // and `#_` after `cond do` with zero diagnostics.
        let cond_src = "\
b = true
r1 = if false do 1 else if match cond do | b -> 1 | else -> 2 end do | 1 -> true | _ -> false end do 2 else 3 end
r2 = if false do 1 else if if match cond do | b -> 1 | else -> 2 end do | 1 -> true | _ -> false end do true else false end do 2 else 3 end
r3 = if false do 1 else if cond do #_ note | true -> true | else -> false end do 2 else 3 end
(r1, r2, r3)
";
        let cond_analysis = analyze_document(Source::named(cond_src, "else_if_cond.kk"));
        assert!(
            cond_analysis.diagnostics.is_empty(),
            "unexpected diagnostics on else-if cond/match/discard cases: {:?}",
            cond_analysis.diagnostics
        );
    }
}
