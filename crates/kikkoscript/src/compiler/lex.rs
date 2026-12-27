use core::{f64, str::FromStr};

use crate::{
    common::{
        Lit,
        Rat,
        regex::{split_inline_regex_adverbs, RegexFlags, RegexProgram},
        Source,
        Span, Spanned,
    },
    compat::*,
    compiler::syntax::{Note, Syntax},
    construct::token::{Delim, DoEndElseTracker, OpSpacing, Token, Tokens},
};

const MAX_INTERPOLATION_DEPTH: usize = 64;
const MAX_INTERP_SCAN_DEPTH: usize = 32;

#[inline]
const fn is_op_byte(b: u8) -> bool {
    matches!(
        b,
        b'!' | b'$'
            | b'%'
            | b'&'
            | b'*'
            | b'+'
            | b','
            | b'-'
            | b'.'
            | b'/'
            | b':'
            | b'<'
            | b'='
            | b'>'
            | b'?'
            | b'@'
            | b'^'
            | b'|'
            | b'~'
    )
}

#[inline]
const fn is_ascii_ws_non_nl(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\r' | 0x0B | 0x0C)
}

#[inline]
const fn is_ascii_ws(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\r' | 0x0B | 0x0C)
}

#[derive(Debug)]
enum LexDelim {
    DoEnd(DoEndElseTracker),
    Other,
}

#[derive(Debug)]
pub struct Lexer {
    source: Arc<Source>,
    range_start: usize,
    index: usize,
    end: usize,
    depth: usize,
    tokens: Tokens,
    do_depth: usize,
    curly_depth: usize,
    delim_stack: Vec<LexDelim>,
    grammar_depths: Vec<usize>,
    actions_depths: Vec<usize>,
}

impl Lexer {
    /// Lexes a source file into a stream of tokens.
    pub fn lex(source: Arc<Source>) -> Result<Spanned<Tokens>, Syntax> {
        let len = source.contents.len();
        let span = Span::new(&source, 0, len);
        let tokens = Self::lex_range(source, 0, len, 0)?;
        Ok(Spanned::new(tokens, span))
    }

    /// Lexes byte slice `start..end` of `source`, preserving exact original
    /// source spans (used recursively for `${expr}` string interpolation).
    fn lex_range(
        source: Arc<Source>,
        start: usize,
        end: usize,
        depth: usize,
    ) -> Result<Tokens, Syntax> {
        if depth > MAX_INTERPOLATION_DEPTH {
            return Err(Syntax::error(
                &format!(
                    "Maximum string interpolation nesting depth ({}) exceeded",
                    MAX_INTERPOLATION_DEPTH
                ),
                &Span::point(&source, start),
            ));
        }
        let cap_limit = if depth == 0 { 4096 } else { 64 };
        let mut lexer = Lexer {
            source,
            range_start: start,
            index: start,
            end,
            depth,
            tokens: Vec::with_capacity((end.saturating_sub(start) / 4).min(cap_limit)),
            do_depth: 0,
            curly_depth: 0,
            delim_stack: vec![],
            grammar_depths: vec![],
            actions_depths: vec![],
        };

        // Skip POSIX `#!...` executable script shebang on line 1.
        if lexer.index == 0
            && lexer.depth == 0
            && lexer.source.contents[..lexer.end].starts_with("#!")
        {
            let rest = &lexer.source.contents[..lexer.end];
            lexer.index = rest.find('\n').map(|nl| nl + 1).unwrap_or(lexer.end);
        }

        lexer.strip();

        while lexer.index < lexer.end {
            let first_byte = lexer.source.contents.as_bytes()[lexer.index];

            if lexer.in_grammar_body()
                && lexer.at_grammar_stmt_start()
                && looks_like_grammar_rule(&lexer.source.contents[lexer.index..lexer.end])
            {
                lexer.lex_grammar_rule()?;
            } else if lexer.in_actions_body()
                && lexer.at_grammar_stmt_start()
                && looks_like_actions_sym_name(&lexer.source.contents[lexer.index..lexer.end])
            {
                lexer.lex_actions_sym_name()?;
            } else if first_byte == b'"' {
                let qcount = count_leading_byte(&lexer.source.contents[lexer.index..lexer.end], b'"');
                if qcount >= 3 {
                    lexer.lex_multi_double_string(qcount)?;
                } else if qcount == 2 {
                    let sp = Span::new(&lexer.source, lexer.index, 2);
                    lexer
                        .tokens
                        .push(Spanned::new(Token::Lit(Lit::String(String::new())), sp));
                    lexer.index += 2;
                } else {
                    lexer.lex_single_double_string()?;
                }
                lexer.on_lexed_atom();
            } else if first_byte == b'\'' {
                let qcount =
                    count_leading_byte(&lexer.source.contents[lexer.index..lexer.end], b'\'');
                if qcount >= 3 {
                    let (tok, len) = lexer.lex_multi_single_string(qcount)?;
                    let sp = Span::new(&lexer.source, lexer.index, len);
                    lexer.tokens.push(Spanned::new(tok, sp));
                    lexer.index += len;
                } else if qcount == 2 {
                    let sp = Span::new(&lexer.source, lexer.index, 2);
                    lexer
                        .tokens
                        .push(Spanned::new(Token::Lit(Lit::String(String::new())), sp));
                    lexer.index += 2;
                } else {
                    let (tok, len) = lexer.single_quoted_string()?;
                    let sp = Span::new(&lexer.source, lexer.index, len);
                    lexer.tokens.push(Spanned::new(tok, sp));
                    lexer.index += len;
                }
                lexer.on_lexed_atom();
            } else if first_byte == b'/' && lexer.can_start_ad_hoc_regex() {
                let (tok, len) = lexer.lex_ad_hoc_regex()?;
                let sp = Span::new(&lexer.source, lexer.index, len);
                lexer.tokens.push(Spanned::new(tok, sp));
                lexer.index += len;
                lexer.on_lexed_atom();
            } else {
                let token = lexer.next_token()?;
                lexer.track_do_end(&token);
                lexer.tokens.push(token);
            }
            lexer.strip();
        }

        Ok(lexer.tokens)
    }

    fn in_grammar_body(&self) -> bool {
        self.do_depth > 0 && self.grammar_depths.last() == Some(&self.do_depth)
    }

    fn in_actions_body(&self) -> bool {
        self.do_depth > 0 && self.actions_depths.last() == Some(&self.do_depth)
    }

    /// Inside `actions Name for Grammar do ... end`, scans an unquoted Raku
    /// `:sym<...>` or `:sym('...')` rule name on the LHS of an action binding
    /// (e.g. `lit:sym<int> = ctx -> ...` or `op:sym('->') = ctx -> ...`),
    /// emitting a single `Token::Iden` / `Token::Label` canonicalized identically
    /// to `lex_grammar_rule`.
    fn lex_actions_sym_name(&mut self) -> Result<(), Syntax> {
        let rest = &self.source.contents[self.index..self.end];
        let first_ch = rest.chars().next().unwrap();
        let name_start = self.index;
        let name_len = take_ident_len_at(&self.source.contents, name_start, self.end, first_ch);
        let after_name = name_start + name_len;
        let tail = &self.source.contents[after_name..self.end];
        let base_name = &self.source.contents[name_start..after_name];
        let mut full_name = String::from(base_name);
        let bytes = self.source.contents.as_bytes();
        let pos = if tail.starts_with(":sym<") {
            let sym_open = after_name + 5;
            let mut sym_end = sym_open;
            while sym_end < self.end && bytes[sym_end] != b'>' && bytes[sym_end] != b'\n' {
                sym_end += 1;
            }
            if sym_end >= self.end || bytes[sym_end] != b'>' {
                return Err(Syntax::error(
                    &format!("Unterminated `:sym<...>` in action `{}`", base_name),
                    &Span::new(&self.source, after_name, (sym_end - after_name).max(1)),
                ));
            }
            let after_gt = self.source.contents[sym_end + 1..self.end]
                .trim_start_matches([' ', '\t']);
            let followed_by_eq = after_gt.starts_with('=')
                && !after_gt.starts_with("==")
                && !after_gt.starts_with("=>");
            if !followed_by_eq {
                return Err(Syntax::error(
                    &format!("Unterminated `:sym<...>` in action `{}`", base_name),
                    &Span::new(&self.source, after_name, (sym_end - after_name).max(1)),
                ));
            }
            let sym_val = &self.source.contents[sym_open..sym_end];
            if sym_val.is_empty() {
                return Err(Syntax::error(
                    &format!(
                        "Empty `:sym<>` variant in action `{}` (for variants containing `>`, use single-quoted `:sym('>')`)",
                        base_name
                    ),
                    &Span::new(&self.source, after_name, sym_end + 1 - after_name),
                ));
            }
            if sym_val.len() > 1_024 {
                return Err(Syntax::error(
                    &format!(
                        "`:sym<...>` variant in action `{}` exceeds maximum length of 1024 bytes",
                        base_name
                    ),
                    &Span::new(&self.source, after_name, sym_end + 1 - after_name),
                ));
            }
            full_name.push_str(&self.source.contents[after_name..=sym_end]);
            sym_end + 1
        } else {
            let paren_start = after_name + 5;
            if paren_start >= self.end {
                return Err(Syntax::error(
                    &format!("Unterminated `:sym('...')` in action `{}`", base_name),
                    &Span::new(&self.source, after_name, self.end - after_name),
                ));
            }
            if bytes[paren_start] == b'"' {
                return Err(Syntax::error(
                    &format!(
                        "`:sym(...)` in action `{}` requires a single-quoted raw string literal (e.g. `:sym('->')`)",
                        base_name
                    ),
                    &Span::new(&self.source, after_name, (paren_start + 1) - after_name),
                ));
            }
            if bytes[paren_start] != b'\'' {
                return Err(Syntax::error(
                    &format!(
                        "Expected single-quoted raw string literal inside `:sym('...')` in action `{}`",
                        base_name
                    ),
                    &Span::new(
                        &self.source,
                        after_name,
                        (paren_start + 1).min(self.end) - after_name,
                    ),
                ));
            }
            let mut cur = paren_start + 1;
            let mut sym_val = String::new();
            let mut closed_quote = false;
            while cur < self.end {
                match bytes[cur] {
                    b'\n' | b'\r' => {
                        return Err(Syntax::error(
                            &format!(
                                "Unterminated `:sym('...')` in action `{}` (newlines are not allowed inside `:sym`)",
                                base_name
                            ),
                            &Span::new(&self.source, after_name, cur - after_name),
                        ));
                    }
                    b'\\' => {
                        if cur + 1 < self.end && matches!(bytes[cur + 1], b'\'' | b'\\') {
                            sym_val.push(bytes[cur + 1] as char);
                            cur += 2;
                        } else {
                            sym_val.push('\\');
                            cur += 1;
                        }
                    }
                    b'\'' => {
                        cur += 1;
                        closed_quote = true;
                        break;
                    }
                    _ => {
                        let ch = self.source.contents[cur..self.end].chars().next().unwrap();
                        sym_val.push(ch);
                        cur += ch.len_utf8();
                    }
                }
            }
            if !closed_quote || cur >= self.end || bytes[cur] != b')' {
                return Err(Syntax::error(
                    &format!(
                        "Unterminated `:sym('...')` in action `{}` (expected closing `')`)",
                        base_name
                    ),
                    &Span::new(&self.source, after_name, (cur - after_name).max(1)),
                ));
            }
            let close_end = cur + 1;
            if sym_val.is_empty() {
                return Err(Syntax::error(
                    &format!("Empty `:sym('')` variant in action `{}`", base_name),
                    &Span::new(&self.source, after_name, close_end - after_name),
                ));
            }
            if sym_val.len() > 1_024 {
                return Err(Syntax::error(
                    &format!(
                        "`:sym('...')` variant in action `{}` exceeds maximum length of 1024 bytes",
                        base_name
                    ),
                    &Span::new(&self.source, after_name, close_end - after_name),
                ));
            }
            full_name.push_str(":sym<");
            full_name.push_str(&sym_val);
            full_name.push('>');
            close_end
        };
        let sp = Span::new(&self.source, name_start, pos - name_start);
        let tok = if first_ch.is_uppercase() {
            Token::Label(full_name)
        } else {
            Token::Iden(full_name)
        };
        self.tokens.push(Spanned::new(tok, sp));
        self.index = pos;
        Ok(())
    }

    fn at_grammar_stmt_start(&self) -> bool {
        match self.tokens.last().map(|t| &t.item) {
            None | Some(Token::Sep) => true,
            Some(Token::Iden(s)) => s == "do",
            _ => false,
        }
    }

    fn on_lexed_atom(&mut self) {
        if let Some(LexDelim::DoEnd(tracker)) = self.delim_stack.last_mut() {
            tracker.on_atom();
        }
    }

    /// Inspects tokens immediately preceding `do` to detect a `grammar [Name]`
    /// header (excluding field accesses such as `obj.grammar`).
    fn is_grammar_header(&self) -> bool {
        let toks = self.tokens.as_slice();
        if toks.is_empty() {
            return false;
        }
        let is_grammar_kw_at = |kw_idx: usize| -> bool {
            matches!(&toks[kw_idx].item, Token::Iden(k) if k == "grammar")
                && !(kw_idx > 0
                    && matches!(&toks[kw_idx - 1].item, Token::Op(op, _) if op == "."))
        };
        if is_grammar_kw_at(toks.len() - 1) {
            return true;
        }
        toks.len() >= 2
            && matches!(toks[toks.len() - 1].item, Token::Label(_) | Token::Iden(_))
            && is_grammar_kw_at(toks.len() - 2)
    }

    /// Inspects tokens immediately preceding `do` to detect an
    /// `actions Name for seg(.seg)*` header while rejecting call expressions
    /// such as `f actions a for b do ... end`.
    fn is_actions_header(&self) -> bool {
        let toks = self.tokens.as_slice();
        if toks.len() < 4 {
            return false;
        }
        let mut idx = toks.len() - 1;
        if !matches!(toks[idx].item, Token::Label(_) | Token::Iden(_)) {
            return false;
        }
        while idx >= 2
            && matches!(
                &toks[idx - 1].item,
                Token::Op(op, spacing) if op == "." && (spacing.is_tight() || spacing.is_synthetic())
            )
            && matches!(toks[idx - 2].item, Token::Label(_) | Token::Iden(_))
        {
            idx -= 2;
        }
        if idx < 3 {
            return false;
        }
        let kw_for = &toks[idx - 1];
        let name = &toks[idx - 2];
        let kw_act = &toks[idx - 3];
        if !(matches!(&kw_act.item, Token::Iden(k) if k == "actions")
            && matches!(name.item, Token::Label(_) | Token::Iden(_))
            && matches!(&kw_for.item, Token::Iden(k) if k == "for"))
        {
            return false;
        }
        let prev = idx.checked_sub(4).map(|p| &toks[p].item);
        matches!(prev, None | Some(Token::Sep))
            || matches!(
                prev,
                Some(Token::Iden(k)) if matches!(k.as_str(), "do" | "else")
            )
            || matches!(
                prev,
                Some(Token::Op(op, _)) if op == "=" || op == "->"
            )
    }

    /// Tracks `do ... end` nesting in the lexer strictly to know when we are
    /// inside a `grammar [Name] do ... end` or
    /// `actions Name for Grammar do ... end` body.
    fn track_do_end(&mut self, tok: &Spanned<Token>) {
        match &tok.item {
            Token::Open(delim) => {
                if matches!(delim, Delim::Curly | Delim::NsCurly(_)) {
                    self.curly_depth += 1;
                }
                self.delim_stack.push(LexDelim::Other);
            }
            Token::Close(delim) => {
                if matches!(delim, Delim::Curly) {
                    self.curly_depth = self.curly_depth.saturating_sub(1);
                }
                if matches!(self.delim_stack.last(), Some(LexDelim::Other)) {
                    self.delim_stack.pop();
                    if let Some(LexDelim::DoEnd(tracker)) = self.delim_stack.last_mut() {
                        tracker.on_nested_group_complete();
                    }
                }
            }
            Token::Sep => {
                if let Some(LexDelim::DoEnd(tracker)) = self.delim_stack.last_mut() {
                    tracker.on_sep();
                }
            }
            Token::Op(op, _) => {
                if let Some(LexDelim::DoEnd(tracker)) = self.delim_stack.last_mut() {
                    tracker.on_op(op);
                }
            }
            Token::Label(_) | Token::Lit(_) => {
                if let Some(LexDelim::DoEnd(tracker)) = self.delim_stack.last_mut() {
                    tracker.on_atom();
                }
            }
            Token::Discard => {}
            Token::Iden(s) => {
                let prev_is_dot = self
                    .tokens
                    .last()
                    .is_some_and(|t| matches!(&t.item, Token::Op(op, _) if op == "."));
                // Look ahead past horizontal whitespace to avoid misclassifying field or
                // action rule names such as `end = ...` or `{ end :: Int }`. Note that
                // `end :: Type` outside `{ ... }` is a block type ascription and MUST close `do`.
                let bytes = self.source.contents.as_bytes();
                let mut p = self.index;
                while p < self.end && matches!(bytes[p], b' ' | b'\t') {
                    p += 1;
                }
                let followed_by_field_op = if p >= self.end {
                    false
                } else {
                    match bytes[p] {
                        b':' => {
                            self.curly_depth > 0 && p + 1 < self.end && bytes[p + 1] == b':'
                        }
                        b'=' => p + 1 >= self.end || !matches!(bytes[p + 1], b'=' | b'>'),
                        _ => false,
                    }
                };
                if !prev_is_dot && !followed_by_field_op {
                    if s == "do" {
                        let is_chain_do = match self.delim_stack.last_mut() {
                            Some(LexDelim::DoEnd(tracker)) => tracker.on_do(),
                            _ => false,
                        };
                        if is_chain_do {
                            return;
                        }
                        let is_grammar = self.is_grammar_header();
                        let is_actions = self.is_actions_header();
                        self.do_depth += 1;
                        self.delim_stack
                            .push(LexDelim::DoEnd(DoEndElseTracker::default()));
                        if is_grammar {
                            self.grammar_depths.push(self.do_depth);
                        }
                        if is_actions {
                            self.actions_depths.push(self.do_depth);
                        }
                        return;
                    } else if s == "end" && self.do_depth > 0 {
                        if self.grammar_depths.last() == Some(&self.do_depth) {
                            self.grammar_depths.pop();
                        }
                        if self.actions_depths.last() == Some(&self.do_depth) {
                            self.actions_depths.pop();
                        }
                        self.do_depth -= 1;
                        if matches!(self.delim_stack.last(), Some(LexDelim::DoEnd(_))) {
                            let started_with_bar = match self.delim_stack.pop() {
                                Some(LexDelim::DoEnd(closed)) => closed.started_with_bar(),
                                _ => false,
                            };
                            if let Some(LexDelim::DoEnd(tracker)) = self.delim_stack.last_mut() {
                                tracker.on_nested_do_end_complete(started_with_bar);
                            }
                        }
                        return;
                    }
                }
                if let Some(LexDelim::DoEnd(tracker)) = self.delim_stack.last_mut() {
                    tracker.on_token(&tok.item, prev_is_dot, followed_by_field_op);
                }
            }
        }
    }

    /// Ruby-style whitespace disambiguation for ad-hoc `/regex/` literals:
    /// - `/` followed by whitespace, newline, `;`, EOF, or `/` is division / operator.
    /// - `/` immediately attached to a preceding non-delimiter token (`a/b`, `10/2`)
    ///   is division.
    /// - Otherwise (`= /pat/`, `rx-test /:i cat/ s`, `(/pat/)`, `[/pat/]`), starts a regex.
    fn can_start_ad_hoc_regex(&self) -> bool {
        let rest = &self.source.contents[self.index..self.end];
        let mut chars = rest.chars();
        if chars.next() != Some('/') {
            return false;
        }
        let Some(after) = chars.next() else {
            return false;
        };
        if after.is_whitespace() || after == ';' || after == '/' {
            return false;
        }
        if self.index == 0 {
            return true;
        }
        let prev_byte = self.source.contents.as_bytes()[self.index - 1];
        if prev_byte.is_ascii_whitespace()
            || matches!(prev_byte, b'(' | b'[' | b'{' | b',' | b';')
        {
            return true;
        }
        matches!(
            self.tokens.last().map(|t| &t.item),
            Some(Token::Op(_, _) | Token::Open(_) | Token::Sep | Token::Discard)
        )
    }

    /// Selects a range of a string of length `len` from the current index position.
    fn grab_from_index(&self, len: usize) -> &str {
        &self.source.contents[self.index..self.index + len]
    }

    fn strip(&mut self) {
        let bytes = self.source.contents.as_bytes();
        let end = self.end;
        let mut idx = self.index;
        while idx < end {
            let b = bytes[idx];
            if is_ascii_ws_non_nl(b) {
                idx += 1;
            } else if b == b';' {
                // Strip single-line Lisp comment (`; ...` to end of line, keeping `#` free).
                idx += 1;
                while idx < end && bytes[idx] != b'\n' {
                    idx += 1;
                }
                break;
            } else if b >= 0x80 {
                let c = self.source.contents[idx..end].chars().next().unwrap();
                if c.is_whitespace() {
                    idx += c.len_utf8();
                } else {
                    break;
                }
            } else {
                break;
            }
        }
        self.index = idx;
    }

    /// Decodes a string escape sequence starting immediately after `\` at byte
    /// offset `pos`, returning `(decoded_char, next_byte_pos)`.
    /// Supports `\"`, `\\`, `\$`, `\n`, `\r`, `\t`, `\0`, `\xHH`, and `\u{H...}`.
    fn decode_escape(&self, pos: usize) -> Result<(char, usize), Syntax> {
        self.decode_escape_within(pos, self.end)
    }

    fn decode_escape_within(&self, pos: usize, limit: usize) -> Result<(char, usize), Syntax> {
        decode_escape_at(&self.source.contents, pos.saturating_sub(1), limit, false).map_err(
            |err| match err {
                EscapeError::Invalid { pos, len, msg } => {
                    Syntax::error(&msg, &Span::new(&self.source, pos, len))
                }
                EscapeError::Unknown { pos, ch } => Syntax::error_with_note(
                    &format!("Unknown escape code `\\{}` in string literal", ch),
                    Note::new_with_hint(
                        "To include a single backslash `\\`, escape it first: `\\\\`",
                        &Span::new(&self.source, pos, ch.len_utf8()),
                    ),
                ),
            },
        )
    }

    fn string(&self) -> Result<(Token, usize), Syntax> {
        let mut pos = self.index + 1; // skip opening '"'
        let mut string = String::new();

        while pos < self.end {
            let c = self.source.contents[pos..self.end].chars().next().unwrap();
            let bytes = c.len_utf8();
            if c == '\\' {
                let (decoded, next_pos) = self.decode_escape(pos + 1)?;
                string.push(decoded);
                pos = next_pos;
            } else if c == '"' {
                return Ok((Token::Lit(Lit::String(string)), (pos + 1) - self.index));
            } else {
                string.push(c);
                pos += bytes;
            }
        }

        Err(Syntax::error(
            "Unexpected end of source while parsing string literal",
            &Span::point(&self.source, pos),
        ))
    }

    /// Lexes a Raku-style single-quoted string literal (`'...'`).
    ///
    /// Performs zero interpolation (`${...}` is kept verbatim) and recognizes
    /// only `\'` and `\\`; every other backslash sequence is preserved literally.
    fn single_quoted_string(&self) -> Result<(Token, usize), Syntax> {
        let mut pos = self.index + 1; // skip opening '\''
        let bytes = self.source.contents.as_bytes();

        // Fast single-pass slice copy when no backslash appears before the closing quote.
        while pos < self.end {
            match bytes[pos] {
                b'\'' => {
                    let s = self.source.contents[self.index + 1..pos].to_string();
                    return Ok((Token::Lit(Lit::String(s)), (pos + 1) - self.index));
                }
                b'\\' => break,
                _ => pos += 1,
            }
        }

        if pos >= self.end {
            return Err(Syntax::error(
                "Unexpected end of source while parsing single-quoted string literal",
                &Span::point(&self.source, pos),
            ));
        }

        let mut string = self.source.contents[self.index + 1..pos].to_string();
        while pos < self.end {
            match bytes[pos] {
                b'\\' => {
                    if pos + 1 < self.end && matches!(bytes[pos + 1], b'\'' | b'\\') {
                        string.push(bytes[pos + 1] as char);
                        pos += 2;
                    } else {
                        string.push('\\');
                        pos += 1;
                    }
                }
                b'\'' => {
                    return Ok((Token::Lit(Lit::String(string)), (pos + 1) - self.index));
                }
                b if b < 0x80 => {
                    string.push(b as char);
                    pos += 1;
                }
                _ => {
                    let c = self.source.contents[pos..self.end].chars().next().unwrap();
                    string.push(c);
                    pos += c.len_utf8();
                }
            }
        }

        Err(Syntax::error(
            "Unexpected end of source while parsing single-quoted string literal",
            &Span::point(&self.source, pos),
        ))
    }

    /// Lexes a Janet/Raku multi-quote verbatim string (`'''...'''`, `''''...''''`,
    /// `N >= 3`), performing zero escaping and zero interpolation and automatically
    /// dedenting lines by the closing delimiter's leading indentation.
    fn lex_multi_single_string(&self, qcount: usize) -> Result<(Token, usize), Syntax> {
        let open_end = self.index + qcount;
        let Some((body_end, close_end)) = find_multi_quote_close(
            &self.source.contents,
            open_end,
            self.end,
            b'\'',
            qcount,
            false,
            false,
        ) else {
            let quotes: String = core::iter::repeat_n('\'', qcount).collect();
            return Err(Syntax::error(
                &format!(
                    "Unterminated multi-quote string literal: expected closing `{}`",
                    quotes
                ),
                &Span::new(&self.source, self.index, qcount),
            ));
        };

        let (content_start, content_end, indent) =
            compute_multiquote_dedent(&self.source.contents, open_end, body_end);
        let raw_body = &self.source.contents[content_start..content_end];
        let dedented = dedent_verbatim_body(raw_body, indent);
        Ok((Token::Lit(Lit::String(dedented)), close_end - self.index))
    }

    /// Lexes a Janet/Raku multi-quote interpolated string (`"""..."""`,
    /// `""""...""""`, `N >= 3`) with automatic closing-delimiter dedenting,
    /// backslash escapes, and `${expr}` / `${= expr =}` interpolation.
    fn lex_multi_double_string(&mut self, qcount: usize) -> Result<(), Syntax> {
        let start_idx = self.index;
        let open_end = start_idx + qcount;
        let Some((body_end, close_end)) = find_multi_quote_close(
            &self.source.contents,
            open_end,
            self.end,
            b'"',
            qcount,
            true,
            true,
        ) else {
            let quotes: String = core::iter::repeat_n('"', qcount).collect();
            return Err(Syntax::error(
                &format!(
                    "Unterminated multi-quote string literal: expected closing `{}`",
                    quotes
                ),
                &Span::new(&self.source, start_idx, qcount),
            ));
        };

        let (content_start, content_end, indent) =
            compute_multiquote_dedent(&self.source.contents, open_end, body_end);

        // Fast path: if there is no unescaped `${` interpolation inside `content_start..content_end`,
        // emit a single `Token::Lit(Lit::String(...))` token without wrapping parens.
        let has_interp = slice_has_dollar_interp(&self.source.contents, content_start, content_end);
        if !has_interp {
            let mut lit_buf = String::new();
            let mut pos = content_start;
            let mut at_line_start = true;
            while pos < content_end {
                if at_line_start {
                    at_line_start = false;
                    pos += matched_indent_len(&self.source.contents[pos..content_end], indent);
                    if pos >= content_end {
                        break;
                    }
                }
                let ch = self.source.contents[pos..content_end]
                    .chars()
                    .next()
                    .unwrap();
                let ch_len = ch.len_utf8();
                if ch == '\r'
                    && pos + 1 < content_end
                    && self.source.contents.as_bytes()[pos + 1] == b'\n'
                {
                    lit_buf.push('\n');
                    pos += 2;
                    at_line_start = true;
                    continue;
                }
                if ch == '\n' {
                    lit_buf.push('\n');
                    pos += 1;
                    at_line_start = true;
                    continue;
                }
                if ch == '\\' {
                    let (decoded, next_pos) = self.decode_escape_within(pos + 1, content_end)?;
                    lit_buf.push(decoded);
                    pos = next_pos;
                    continue;
                }
                lit_buf.push(ch);
                pos += ch_len;
            }
            let sp = Span::new(&self.source, start_idx, close_end - start_idx);
            self.tokens
                .push(Spanned::new(Token::Lit(Lit::String(lit_buf)), sp));
            self.index = close_end;
            return Ok(());
        }

        let indent = indent.to_string();

        let open_span = Span::new(&self.source, start_idx, qcount);
        self.tokens
            .push(Spanned::new(Token::Open(Delim::Paren), open_span.clone()));
        self.tokens.push(Spanned::new(
            Token::Iden("str-concat".to_string()),
            open_span.clone(),
        ));
        self.tokens
            .push(Spanned::new(Token::Open(Delim::Square), open_span));

        let mut pos = content_start;
        let mut at_line_start = true;
        let mut lit_buf = String::new();
        let mut lit_start = pos;
        let mut part_count = 0usize;

        while pos < content_end {
            if at_line_start {
                at_line_start = false;
                pos += matched_indent_len(&self.source.contents[pos..content_end], &indent);
                if pos >= content_end {
                    break;
                }
            }
            let ch = self.source.contents[pos..content_end]
                .chars()
                .next()
                .unwrap();
            let ch_len = ch.len_utf8();

            if ch == '\r'
                && pos + 1 < content_end
                && self.source.contents.as_bytes()[pos + 1] == b'\n'
            {
                lit_buf.push('\n');
                pos += 2;
                at_line_start = true;
                continue;
            }
            if ch == '\n' {
                lit_buf.push('\n');
                pos += 1;
                at_line_start = true;
                continue;
            }
            if ch == '\\' {
                let (unescaped, next_pos) = self.decode_escape_within(pos + 1, content_end)?;
                lit_buf.push(unescaped);
                pos = next_pos;
                continue;
            }
            if ch == '$' && self.source.contents[pos + 1..content_end].starts_with('{') {
                Self::push_lit_part(
                    &mut self.tokens,
                    &self.source,
                    &mut lit_buf,
                    lit_start,
                    pos,
                    &mut part_count,
                );
                pos = self.lex_interpolation_splice(pos, content_end, &mut part_count)?;
                lit_start = pos;
                continue;
            }
            lit_buf.push(ch);
            pos += ch_len;
        }

        Self::push_lit_part(
            &mut self.tokens,
            &self.source,
            &mut lit_buf,
            lit_start,
            content_end,
            &mut part_count,
        );
        let close_span = Span::new(&self.source, close_end - qcount, qcount);
        self.tokens
            .push(Spanned::new(Token::Close(Delim::Square), close_span.clone()));
        self.tokens
            .push(Spanned::new(Token::Close(Delim::Paren), close_span));
        self.index = close_end;
        Ok(())
    }

    /// Lexes a single-delimiter `"..."` literal in one byte pass when no `\`
    /// escape or `${` interpolation is present, falling back to
    /// `lex_interpolated_string` or `string` only when needed.
    fn lex_single_double_string(&mut self) -> Result<(), Syntax> {
        let bytes = self.source.contents.as_bytes();
        let mut pos = self.index + 1;
        let mut has_escape = false;
        let mut has_interp = false;
        while pos < self.end {
            match bytes[pos] {
                b'"' => break,
                b'\\' => {
                    has_escape = true;
                    pos += 1;
                    if pos < self.end {
                        if bytes[pos] < 0x80 {
                            pos += 1;
                        } else {
                            pos += self.source.contents[pos..self.end]
                                .chars()
                                .next()
                                .unwrap()
                                .len_utf8();
                        }
                    }
                }
                b'$' if pos + 1 < self.end && bytes[pos + 1] == b'{' => {
                    has_interp = true;
                    break;
                }
                _ => pos += 1,
            }
        }

        if !has_interp && !has_escape && pos < self.end && bytes[pos] == b'"' {
            let content = self.source.contents[self.index + 1..pos].to_string();
            let len = (pos + 1) - self.index;
            let sp = Span::new(&self.source, self.index, len);
            self.tokens
                .push(Spanned::new(Token::Lit(Lit::String(content)), sp));
            self.index = pos + 1;
            Ok(())
        } else if has_interp {
            self.lex_interpolated_string()
        } else {
            let (tok, len) = self.string()?;
            let sp = Span::new(&self.source, self.index, len);
            self.tokens.push(Spanned::new(tok, sp));
            self.index += len;
            Ok(())
        }
    }

    /// Parses a `${expr}` or custom-delimiter `${= expr =}` / `${== expr ==}`
    /// interpolation splice starting at `splice_start` within `limit`, emitting
    /// `, (to-string (<inner_tokens>))`, and returning the byte offset immediately
    /// after the closing delimiter.
    fn lex_interpolation_splice(
        &mut self,
        splice_start: usize,
        limit: usize,
        part_count: &mut usize,
    ) -> Result<usize, Syntax> {
        let (expr_start, expr_end, after_close) =
            match find_interpolation_close(&self.source.contents, splice_start, limit) {
                Ok(triple) => triple,
                Err((eq_count, open_len)) => {
                    if eq_count == 0 {
                        return Err(Syntax::error(
                            "Unclosed `${...}` interpolation inside string literal",
                            &Span::new(&self.source, splice_start, open_len),
                        ));
                    } else {
                        let eqs: String = core::iter::repeat_n('=', eq_count).collect();
                        return Err(Syntax::error(
                            &format!(
                                "Unclosed `${{{} ... {}}}` interpolation inside string literal",
                                eqs, eqs
                            ),
                            &Span::new(&self.source, splice_start, open_len),
                        ));
                    }
                }
            };

        let expr_span = Span::new(&self.source, expr_start, expr_end - expr_start);
        if self.source.contents[expr_start..expr_end].trim().is_empty() {
            return Err(Syntax::error(
                "Empty `${}` interpolation inside string literal",
                &Span::new(&self.source, splice_start, after_close - splice_start),
            ));
        }

        let inner_tokens =
            Self::lex_range(Arc::clone(&self.source), expr_start, expr_end, self.depth + 1)?;
        if *part_count > 0 {
            self.tokens.push(Spanned::new(
                Token::Op(",".to_string(), OpSpacing::Postfix),
                expr_span.clone(),
            ));
        }
        self.tokens
            .push(Spanned::new(Token::Open(Delim::Paren), expr_span.clone()));
        self.tokens.push(Spanned::new(
            Token::Iden("to-string".to_string()),
            expr_span.clone(),
        ));
        self.tokens
            .push(Spanned::new(Token::Open(Delim::Paren), expr_span.clone()));
        self.tokens.extend(inner_tokens);
        self.tokens
            .push(Spanned::new(Token::Close(Delim::Paren), expr_span.clone()));
        self.tokens
            .push(Spanned::new(Token::Close(Delim::Paren), expr_span));
        *part_count += 1;

        Ok(after_close)
    }

    /// Lexes an interpolated string literal `"prefix ${expr} suffix"` directly into
    /// a single-pass `str-concat` token stream:
    /// `(str-concat ["prefix ", (to-string (expr)), " suffix"])`.
    fn lex_interpolated_string(&mut self) -> Result<(), Syntax> {
        let start_idx = self.index;
        let open_span = Span::new(&self.source, start_idx, 1);
        self.tokens
            .push(Spanned::new(Token::Open(Delim::Paren), open_span.clone()));
        self.tokens.push(Spanned::new(
            Token::Iden("str-concat".to_string()),
            open_span.clone(),
        ));
        self.tokens
            .push(Spanned::new(Token::Open(Delim::Square), open_span));

        let mut pos = start_idx + 1; // skip opening '"'
        let mut lit_buf = String::new();
        let mut lit_start = pos;
        let mut part_count = 0usize;

        while pos < self.end {
            let ch = self.source.contents[pos..self.end].chars().next().unwrap();
            let ch_len = ch.len_utf8();

            if ch == '\\' {
                let (unescaped, next_pos) = self.decode_escape(pos + 1)?;
                lit_buf.push(unescaped);
                pos = next_pos;
                continue;
            }

            if ch == '"' {
                Self::push_lit_part(
                    &mut self.tokens,
                    &self.source,
                    &mut lit_buf,
                    lit_start,
                    pos,
                    &mut part_count,
                );
                let close_span = Span::new(&self.source, pos, 1);
                self.tokens.push(Spanned::new(
                    Token::Close(Delim::Square),
                    close_span.clone(),
                ));
                self.tokens
                    .push(Spanned::new(Token::Close(Delim::Paren), close_span));
                self.index = pos + 1;
                return Ok(());
            }

            if ch == '$' && self.source.contents[pos + 1..self.end].starts_with('{') {
                Self::push_lit_part(
                    &mut self.tokens,
                    &self.source,
                    &mut lit_buf,
                    lit_start,
                    pos,
                    &mut part_count,
                );
                pos = self.lex_interpolation_splice(pos, self.end, &mut part_count)?;
                lit_start = pos;
                continue;
            }

            lit_buf.push(ch);
            pos += ch_len;
        }

        Err(Syntax::error(
            "Unexpected end of source while parsing interpolated string literal",
            &Span::point(&self.source, pos),
        ))
    }

    fn push_lit_part(
        tokens: &mut Tokens,
        source: &Arc<Source>,
        buf: &mut String,
        lstart: usize,
        lend: usize,
        parts: &mut usize,
    ) {
        if buf.is_empty() {
            return;
        }
        let sp = Span::new(source, lstart, lend.saturating_sub(lstart));
        if *parts > 0 {
            tokens.push(Spanned::new(
                Token::Op(",".to_string(), OpSpacing::Postfix),
                sp.clone(),
            ));
        }
        tokens.push(Spanned::new(
            Token::Lit(Lit::String(core::mem::take(buf))),
            sp,
        ));
        *parts += 1;
    }

    /// Lexes an ad-hoc Raku regex `/pattern/` or `/:i:a pattern/` with
    /// `'...'` literal support (so `/^'/nix/store/' .../` needs zero `\/` escaping).
    fn lex_ad_hoc_regex(&self) -> Result<(Token, usize), Syntax> {
        let start = self.index;
        let Some((body_end, close_end)) = scan_ad_hoc_regex_body(&self.source.contents, start + 1, self.end)
        else {
            return Err(Syntax::error(
                "Unterminated `/regex/` literal: expected closing `/`",
                &Span::new(&self.source, start, 1),
            ));
        };

        let raw_body = &self.source.contents[start + 1..body_end];
        let (adverbs_str, pattern_slice) = split_inline_regex_adverbs(raw_body);
        let flags = RegexFlags::parse_adverbs(adverbs_str).map_err(|err| {
            Syntax::error(
                err.message(),
                &Span::new(&self.source, start, close_end - start),
            )
        })?;
        let pattern = pattern_slice.replace("\r\n", "\n");
        let prev_is_val = matches!(
            self.tokens.last().map(|t| &t.item),
            Some(
                Token::Iden(_)
                    | Token::Lit(Lit::Integer(_) | Lit::Float(_) | Lit::Decimal(_))
                    | Token::Close(Delim::Paren)
            )
        );
        let compiled = RegexProgram::compile(&pattern, flags).map_err(|msg| {
            let msg_str = msg.to_string();
            let div_hint = if prev_is_val && !pattern.is_empty() && !msg_str.contains("PCRE") {
                " (if you intended division `/`, add spaces around `/` like `a / b` so `/.../` is not lexed as a regex literal)"
            } else {
                ""
            };
            Syntax::error(
                &format!("Invalid regex pattern: {}{}", msg_str, div_hint),
                &Span::new(&self.source, start, close_end - start),
            )
        })?;
        if compiled.contains_proto_dispatch() {
            return Err(Syntax::error(
                "`<*>` proto dispatch is only valid inside a `proto` grammar rule",
                &Span::new(&self.source, start, close_end - start),
            ));
        }
        Ok((Token::Lit(Lit::Regex(Arc::new(compiled))), close_end - start))
    }

    /// Lexes one `[proto|multi] token|rule|regex[:adverbs] name[:sym<...>|:sym('...')][($p1, ...)] { ... }`
    /// declaration inside a `grammar ... do ... end` body.
    fn lex_grammar_rule(&mut self) -> Result<(), Syntax> {
        let start = self.index;
        let bytes = self.source.contents.as_bytes();
        let mut pos = start;

        // Optional Raku `proto` or `multi` dispatch modifier.
        let mut is_proto = false;
        let mut is_multi = false;
        let rest_initial = &self.source.contents[pos..self.end];
        if let Some(after) = rest_initial.strip_prefix("proto") {
            if after.starts_with(' ') || after.starts_with('\t') {
                is_proto = true;
                pos += 5;
                while pos < self.end && matches!(bytes[pos], b' ' | b'\t') {
                    pos += 1;
                }
            }
        } else if let Some(after) = rest_initial.strip_prefix("multi") {
            if after.starts_with(' ') || after.starts_with('\t') {
                is_multi = true;
                pos += 5;
                while pos < self.end && matches!(bytes[pos], b' ' | b'\t') {
                    pos += 1;
                }
            }
        }

        let rest = &self.source.contents[pos..self.end];

        let (kind, kw_len, base_flags) = if rest.starts_with("token") {
            (
                "token",
                5usize,
                RegexFlags {
                    ratchet: true,
                    ..RegexFlags::default()
                },
            )
        } else if rest.starts_with("rule") {
            (
                "rule",
                4usize,
                RegexFlags {
                    ratchet: true,
                    sigspace: true,
                    ..RegexFlags::default()
                },
            )
        } else {
            ("regex", 5usize, RegexFlags::default())
        };

        pos += kw_len;

        // Parse optional attached `:adverb` flags (`token:a`, `rule:i:a`, etc.).
        let adv_start = pos;
        while pos < self.end && bytes[pos] == b':' {
            let mut j = pos + 1;
            while j < self.end && bytes[j].is_ascii_alphabetic() {
                j += 1;
            }
            if j == pos + 1 {
                return Err(Syntax::error(
                    &format!("Expected adverb name after `:` on `{}`", kind),
                    &Span::new(&self.source, pos, 1),
                ));
            }
            pos = j;
        }
        let extra_flags = RegexFlags::parse_adverbs(&self.source.contents[adv_start..pos])
            .map_err(|err| {
                Syntax::error(err.message(), &Span::new(&self.source, start, pos - start))
            })?;
        let flags = RegexFlags {
            ignore_case: base_flags.ignore_case || extra_flags.ignore_case,
            ratchet: base_flags.ratchet || extra_flags.ratchet,
            sigspace: base_flags.sigspace || extra_flags.sigspace,
            ascii: base_flags.ascii || extra_flags.ascii,
        };

        let kw_span = Span::new(&self.source, start, pos - start);

        // Skip horizontal whitespace before rule name.
        while pos < self.end && matches!(bytes[pos], b' ' | b'\t') {
            pos += 1;
        }
        if pos >= self.end {
            return Err(Syntax::error(
                &format!("Expected rule name after `{}` in `grammar`", kind),
                &kw_span,
            ));
        }
        let first_ch = self.source.contents[pos..self.end].chars().next().unwrap();
        if !(first_ch.is_alphabetic() || first_ch == '_') {
            return Err(Syntax::error(
                &format!("Expected identifier rule name after `{}` in `grammar`", kind),
                &Span::point(&self.source, pos),
            ));
        }
        let name_start = pos;
        let name_len = take_ident_len_at(&self.source.contents, pos, self.end, first_ch);
        let mut rule_name = self.source.contents[pos..pos + name_len].to_string();
        pos += name_len;

        // Optional Raku `:sym<variant>` or single-quoted raw `:sym('variant')`
        // suffix (e.g., `multi token term:sym<num> { ... }` or
        // `multi token op:sym('->') { <sym> }` for operators containing `>`).
        let mut sym_lit: Option<String> = None;
        let mut sym_used_angle = false;
        if self.source.contents[pos..self.end].starts_with(":sym<") {
            sym_used_angle = true;
            let sym_open = pos + 5;
            let mut sym_end = sym_open;
            while sym_end < self.end && bytes[sym_end] != b'>' && bytes[sym_end] != b'\n' {
                sym_end += 1;
            }
            if sym_end >= self.end || bytes[sym_end] != b'>' {
                return Err(Syntax::error(
                    &format!("Unterminated `:sym<...>` on `{} {}`", kind, rule_name),
                    &Span::new(&self.source, pos, (sym_end - pos).max(1)),
                ));
            }
            let sym_val = self.source.contents[sym_open..sym_end].to_string();
            if sym_val.is_empty() {
                return Err(Syntax::error(
                    &format!(
                        "Empty `:sym<>` variant on `{} {}` (for variants containing `>`, use single-quoted `:sym('>')`)",
                        kind, rule_name
                    ),
                    &Span::new(&self.source, pos, sym_end + 1 - pos),
                ));
            }
            if sym_val.len() > 1_024 {
                return Err(Syntax::error(
                    &format!(
                        "`:sym<...>` variant on `{} {}` exceeds maximum length of 1024 bytes",
                        kind, rule_name
                    ),
                    &Span::new(&self.source, pos, sym_end + 1 - pos),
                ));
            }
            rule_name.push_str(&self.source.contents[pos..=sym_end]);
            sym_lit = Some(sym_val);
            pos = sym_end + 1;
        } else if self.source.contents[pos..self.end].starts_with(":sym(") {
            let paren_start = pos + 5;
            if paren_start >= self.end {
                return Err(Syntax::error(
                    &format!("Unterminated `:sym('...')` on `{} {}`", kind, rule_name),
                    &Span::new(&self.source, pos, self.end - pos),
                ));
            }
            if bytes[paren_start] == b'"' {
                return Err(Syntax::error(
                    &format!(
                        "`:sym(...)` on `{} {}` requires a single-quoted raw string literal (e.g. `:sym('->')`); double-quoted strings are interpolated in KikkoScript",
                        kind, rule_name
                    ),
                    &Span::new(&self.source, pos, (paren_start + 1) - pos),
                ));
            }
            if bytes[paren_start] != b'\'' {
                return Err(Syntax::error(
                    &format!(
                        "Expected single-quoted raw string literal inside `:sym('...')` on `{} {}`",
                        kind, rule_name
                    ),
                    &Span::new(&self.source, pos, (paren_start + 1).min(self.end) - pos),
                ));
            }
            let mut cur = paren_start + 1; // skip opening '\''
            let mut sym_val = String::new();
            let mut closed_quote = false;
            while cur < self.end {
                match bytes[cur] {
                    b'\n' | b'\r' => {
                        return Err(Syntax::error(
                            &format!(
                                "Unterminated `:sym('...')` on `{} {}` (newlines are not allowed inside `:sym`)",
                                kind, rule_name
                            ),
                            &Span::new(&self.source, pos, cur - pos),
                        ));
                    }
                    b'\\' => {
                        if cur + 1 < self.end && matches!(bytes[cur + 1], b'\'' | b'\\') {
                            sym_val.push(bytes[cur + 1] as char);
                            cur += 2;
                        } else {
                            sym_val.push('\\');
                            cur += 1;
                        }
                    }
                    b'\'' => {
                        cur += 1;
                        closed_quote = true;
                        break;
                    }
                    _ => {
                        let ch = self.source.contents[cur..self.end].chars().next().unwrap();
                        sym_val.push(ch);
                        cur += ch.len_utf8();
                    }
                }
            }
            if !closed_quote || cur >= self.end || bytes[cur] != b')' {
                return Err(Syntax::error(
                    &format!(
                        "Unterminated `:sym('...')` on `{} {}` (expected closing `')`)",
                        kind, rule_name
                    ),
                    &Span::new(&self.source, pos, (cur - pos).max(1)),
                ));
            }
            let close_end = cur + 1;
            if sym_val.is_empty() {
                return Err(Syntax::error(
                    &format!("Empty `:sym('')` variant on `{} {}`", kind, rule_name),
                    &Span::new(&self.source, pos, close_end - pos),
                ));
            }
            if sym_val.len() > 1_024 {
                return Err(Syntax::error(
                    &format!(
                        "`:sym('...')` variant on `{} {}` exceeds maximum length of 1024 bytes",
                        kind, rule_name
                    ),
                    &Span::new(&self.source, pos, close_end - pos),
                ));
            }
            // Canonicalize to `{rule}:sym<{sym_val}>` so `<*>` proto dispatch,
            // `CompiledGrammar`, left-recursion checks, and duplicate detection
            // treat `:sym<fn>` and `:sym('fn')` uniformly.
            rule_name.push_str(":sym<");
            rule_name.push_str(&sym_val);
            rule_name.push('>');
            sym_lit = Some(sym_val);
            pos = close_end;
        } else if is_multi {
            return Err(Syntax::error(
                &format!(
                    "`multi {} {}` requires a `:sym<...>` or `:sym('...')` variant suffix (e.g. `multi {} {}:sym<name> {{ ... }}` or `multi {} {}:sym('->') {{ ... }}`)",
                    kind, rule_name, kind, rule_name, kind, rule_name
                ),
                &Span::new(&self.source, name_start, pos - name_start),
            ));
        }
        if sym_lit.is_some() {
            if is_proto {
                return Err(Syntax::error(
                    &format!(
                        "`proto {} {}` cannot declare a `:sym` variant suffix (use `multi` for `:sym` variants)",
                        kind, rule_name
                    ),
                    &Span::new(&self.source, name_start, pos - name_start),
                ));
            }
            if !is_multi {
                return Err(Syntax::error(
                    &format!(
                        "`:sym` variant `{} {}` requires the `multi` modifier (write `multi {} {} {{ ... }}`)",
                        kind, rule_name, kind, rule_name
                    ),
                    &Span::new(&self.source, name_start, pos - name_start),
                ));
            }
        }
        // Optional named rule parameter list: `token hclose($delim) { ... }`,
        // `rule pair($open, $close) { $open ~ $close <ident> }`, or
        // `proto token op($mode) { <*> }` with `multi token op:sym<x>($mode) { ... }`.
        let mut rule_params: Vec<String> = Vec::new();
        if pos < self.end && bytes[pos] == b'(' {
            let params_open = pos;
            pos += 1; // skip '('
            loop {
                while pos < self.end && matches!(bytes[pos], b' ' | b'\t') {
                    pos += 1;
                }
                if pos >= self.end {
                    return Err(Syntax::error(
                        &format!(
                            "Unterminated parameter list on `{} {}` (expected `)`)",
                            kind, rule_name
                        ),
                        &Span::new(&self.source, params_open, pos - params_open),
                    ));
                }
                if bytes[pos] == b')' {
                    if rule_params.is_empty() {
                        return Err(Syntax::error(
                            &format!(
                                "Empty parameter list `()` on `{} {}` (omit `()` when a rule takes no parameters)",
                                kind, rule_name
                            ),
                            &Span::new(&self.source, params_open, pos + 1 - params_open),
                        ));
                    }
                    pos += 1;
                    break;
                }
                if bytes[pos] != b'$' {
                    return Err(Syntax::error(
                        &format!(
                            "Grammar rule parameter names must start with `$` on `{} {}` (e.g. `{} {}($delim) {{ ... }}`)",
                            kind, rule_name, kind, rule_name
                        ),
                        &Span::point(&self.source, pos),
                    ));
                }
                let p_dollar = pos;
                pos += 1;
                if pos >= self.end {
                    return Err(Syntax::error(
                        &format!("Expected parameter name after `$` on `{} {}`", kind, rule_name),
                        &Span::point(&self.source, p_dollar),
                    ));
                }
                let first_p = self.source.contents[pos..self.end].chars().next().unwrap();
                if !(first_p.is_alphabetic() || first_p == '_') {
                    return Err(Syntax::error(
                        &format!(
                            "Expected alphabetic or `_` parameter name after `$` on `{} {}` (numeric `$0` is reserved for capture backreferences)",
                            kind, rule_name
                        ),
                        &Span::new(&self.source, p_dollar, 1 + first_p.len_utf8()),
                    ));
                }
                let plen = take_ident_len_at(&self.source.contents, pos, self.end, first_p);
                let pname = self.source.contents[pos..pos + plen].to_string();
                if pname.len() > 128 {
                    return Err(Syntax::error(
                        &format!(
                            "Grammar rule parameter `${}` exceeds maximum length of 128 bytes",
                            pname
                        ),
                        &Span::new(&self.source, p_dollar, 1 + plen),
                    ));
                }
                if rule_params.iter().any(|prev| prev == &pname) {
                    return Err(Syntax::error(
                        &format!(
                            "Duplicate grammar rule parameter `${}` on `{} {}`",
                            pname, kind, rule_name
                        ),
                        &Span::new(&self.source, p_dollar, 1 + plen),
                    ));
                }
                if rule_params.len() >= 32 {
                    return Err(Syntax::error(
                        &format!(
                            "Grammar rule `{} {}` declares more than 32 parameters",
                            kind, rule_name
                        ),
                        &Span::new(&self.source, p_dollar, 1 + plen),
                    ));
                }
                rule_params.push(pname);
                pos += plen;

                while pos < self.end && matches!(bytes[pos], b' ' | b'\t') {
                    pos += 1;
                }
                if pos >= self.end {
                    return Err(Syntax::error(
                        &format!(
                            "Unterminated parameter list on `{} {}` (expected `,` or `)`)",
                            kind, rule_name
                        ),
                        &Span::new(&self.source, params_open, pos - params_open),
                    ));
                }
                match bytes[pos] {
                    b',' => {
                        pos += 1;
                    }
                    b')' => {
                        pos += 1;
                        break;
                    }
                    _ => {
                        return Err(Syntax::error(
                            &format!(
                                "Expected `,` or `)` in parameter list on `{} {}`",
                                kind, rule_name
                            ),
                            &Span::point(&self.source, pos),
                        ));
                    }
                }
            }
        }
        let name_span = Span::new(&self.source, name_start, pos - name_start);

        // Skip horizontal whitespace before `{`.
        while pos < self.end && matches!(bytes[pos], b' ' | b'\t') {
            pos += 1;
        }
        if pos >= self.end || bytes[pos] != b'{' {
            let hint = if sym_used_angle && pos < self.end && bytes[pos] == b'>' {
                " (for `:sym` variants containing `>`, use single-quoted `:sym('->')`)"
            } else {
                ""
            };
            return Err(Syntax::error(
                &format!(
                    "Expected `{{ ... }}` pattern body for `{} {}` in `grammar`{}",
                    kind, rule_name, hint
                ),
                &Span::point(&self.source, pos),
            ));
        }

        let body_open = pos;
        let Some((body_start, body_end, close_end)) =
            scan_grammar_brace_body(&self.source.contents, body_open, self.end)
        else {
            return Err(Syntax::error(
                &format!("Unterminated `{{ ... }}` pattern body for `{} {}`", kind, rule_name),
                &Span::new(&self.source, body_open, 1),
            ));
        };

        let pattern = self.source.contents[body_start..body_end].replace("\r\n", "\n");
        let compiled =
            RegexProgram::compile_full(&pattern, flags, sym_lit.as_deref(), &rule_params).map_err(
                |msg| {
                    Syntax::error(
                        &format!("Invalid regex in `{} {}`: {}", kind, rule_name, msg),
                        &Span::new(&self.source, body_open, close_end - body_open),
                    )
                },
            )?;
        if is_proto && !compiled.contains_proto_dispatch() {
            return Err(Syntax::error(
                &format!(
                    "`proto {} {}` body must contain `<*>` to dispatch to `multi` `:sym` variants",
                    kind, rule_name
                ),
                &Span::new(&self.source, body_open, close_end - body_open),
            ));
        }
        if !is_proto && compiled.contains_proto_dispatch() {
            return Err(Syntax::error(
                &format!(
                    "`<*>` proto dispatch in `{} {}` requires the `proto` modifier (write `proto {} {} {{ ... }}`)",
                    kind, rule_name, kind, rule_name
                ),
                &Span::new(&self.source, body_open, close_end - body_open),
            ));
        }

        self.tokens
            .push(Spanned::new(Token::Iden(kind.to_string()), kw_span));
        self.tokens
            .push(Spanned::new(Token::Iden(rule_name), name_span));
        self.tokens.push(Spanned::new(
            Token::Lit(Lit::Regex(Arc::new(compiled))),
            Span::new(&self.source, body_open, close_end - body_open),
        ));
        self.index = close_end;
        Ok(())
    }

    /// Returns `true` when the immediately preceding token is a tight or prefix `.`
    /// (`t.0.1` or `.0.1`), so a following digit sequence lexes as an integer tuple
    /// projection index rather than consuming `.1` as a decimal fraction.
    fn is_after_field_dot(&self) -> bool {
        matches!(
            self.tokens.last().map(|t| &t.item),
            Some(Token::Op(op, spacing)) if op == "." && (spacing.is_tight() || spacing.is_prefix())
        )
    }

    /// Must start with two-byte prefix `0?`, where `?` indicates radix.
    fn integer_literal(&self, radix: u32) -> Result<(Token, usize), Syntax> {
        let bytes = self.source.contents.as_bytes();
        let mut pos = self.index + 2;
        let mut has_digit = false;
        let mut has_underscore = false;
        while pos < self.end {
            let b = bytes[pos];
            let is_digit = match radix {
                2 => matches!(b, b'0' | b'1'),
                8 => matches!(b, b'0'..=b'7'),
                10 => b.is_ascii_digit(),
                16 => b.is_ascii_hexdigit(),
                _ => false,
            };
            if is_digit {
                has_digit = true;
                pos += 1;
            } else if b == b'_' {
                has_underscore = true;
                pos += 1;
            } else {
                break;
            }
        }
        let len = pos - self.index;
        if !has_digit {
            return Err(Syntax::error(
                "Expected digits after integer radix prefix",
                &Span::new(&self.source, self.index, len),
            ));
        }

        let raw_digits = &self.source.contents[self.index + 2..pos];
        let integer = if has_underscore {
            let cleaned: String = raw_digits.chars().filter(|&c| c != '_').collect();
            i64::from_str_radix(&cleaned, radix)
        } else {
            i64::from_str_radix(raw_digits, radix)
        }
        .map_err(|_| {
            Syntax::error(
                "Integer literal too large to fit in a signed 64-bit integer",
                &Span::new(&self.source, self.index, len),
            )
        });

        Ok((Token::Lit(Lit::Integer(integer?)), len))
    }

    fn decimal_literal(&self) -> Result<(Token, usize), Syntax> {
        let bytes = self.source.contents.as_bytes();
        let mut pos = self.index;
        let mut has_underscore = false;
        while pos < self.end {
            let b = bytes[pos];
            if b.is_ascii_digit() {
                pos += 1;
            } else if b == b'_' {
                has_underscore = true;
                pos += 1;
            } else {
                break;
            }
        }

        let mut has_dot = false;
        let mut has_exp = false;

        if pos < self.end && bytes[pos] == b'.' {
            let after_dot_pos = pos + 1;
            let allow_dot = if after_dot_pos >= self.end {
                true
            } else {
                let nb = bytes[after_dot_pos];
                if nb < 0x80 {
                    nb != b'.' && nb != b'_' && !nb.is_ascii_alphabetic()
                } else {
                    !self.source.contents[after_dot_pos..self.end]
                        .chars()
                        .next()
                        .is_some_and(|c| c.is_alphabetic())
                }
            };
            if allow_dot {
                pos += 1; // consume '.'
                while pos < self.end {
                    let b = bytes[pos];
                    if b.is_ascii_digit() {
                        pos += 1;
                    } else if b == b'_' {
                        has_underscore = true;
                        pos += 1;
                    } else {
                        break;
                    }
                }
                has_dot = true;
            }
        }

        if pos < self.end && matches!(bytes[pos], b'e' | b'E') {
            pos += 1;
            if pos < self.end && matches!(bytes[pos], b'+' | b'-') {
                pos += 1;
            }
            let mut has_exp_digit = false;
            while pos < self.end {
                let b = bytes[pos];
                if b.is_ascii_digit() {
                    has_exp_digit = true;
                    pos += 1;
                } else if b == b'_' {
                    has_underscore = true;
                    pos += 1;
                } else {
                    break;
                }
            }
            if !has_exp_digit {
                return Err(Syntax::error(
                    "Expected exponent digits in floating-point literal",
                    &Span::new(&self.source, self.index, pos - self.index),
                ));
            }
            has_exp = true;
        }

        let len = pos - self.index;
        let raw = &self.source.contents[self.index..pos];
        let cleaned_buf;
        let num_str: &str = if has_underscore {
            cleaned_buf = raw.chars().filter(|&c| c != '_').collect::<String>();
            &cleaned_buf
        } else {
            raw
        };
        if has_exp {
            let float = f64::from_str(num_str).ok().filter(|f| f.is_finite()).ok_or_else(|| {
                Syntax::error(
                    "Float literal does not fit in a finite 64-bit floating-point number",
                    &Span::new(&self.source, self.index, len),
                )
            })?;
            Ok((Token::Lit(Lit::Float(float)), len))
        } else if has_dot {
            let float = f64::from_str(num_str).ok().filter(|f| f.is_finite()).ok_or_else(|| {
                Syntax::error(
                    "Decimal literal does not fit in a finite 64-bit floating-point number",
                    &Span::new(&self.source, self.index, len),
                )
            })?;
            match Rat::from_decimal_str(num_str) {
                Ok(rat) => Ok((Token::Lit(Lit::decimal(rat, float)), len)),
                Err(_) => Ok((Token::Lit(Lit::Float(float)), len)),
            }
        } else {
            let integer = i64::from_str(num_str).map_err(|_| {
                Syntax::error(
                    "Decimal literal too large to fit in a signed 64-bit integer",
                    &Span::new(&self.source, self.index, len),
                )
            })?;
            Ok((Token::Lit(Lit::Integer(integer)), len))
        }
    }

    fn take_ident_len(&self, first: char) -> usize {
        take_ident_len_at(&self.source.contents, self.index, self.end, first)
    }

    /// Computes whitespace adjacency around an operator covering `start..end`.
    fn op_spacing_for(&self, start: usize, end: usize) -> OpSpacing {
        let bytes = self.source.contents.as_bytes();
        let space_before = if start <= self.range_start
            || matches!(self.tokens.last().map(|t| &t.item), Some(Token::Discard))
        {
            true
        } else {
            let prev_b = bytes[start - 1];
            if prev_b < 0x80 {
                is_ascii_ws(prev_b) || matches!(prev_b, b'(' | b'[' | b'{' | b',' | b';')
            } else {
                self.source.contents[self.range_start..start]
                    .chars()
                    .next_back()
                    .is_none_or(|c| c.is_whitespace())
            }
        };
        let space_after = if end >= self.end {
            true
        } else {
            let next_b = bytes[end];
            if next_b < 0x80 {
                is_ascii_ws(next_b) || matches!(next_b, b')' | b']' | b'}' | b',' | b';')
            } else {
                self.source.contents[end..self.end]
                    .chars()
                    .next()
                    .is_none_or(|c| c.is_whitespace())
            }
        };
        OpSpacing::from_adj(space_before, space_after)
    }

    /// Parses the next token. Expects horizontal whitespace and comments to be stripped.
    fn next_token(&mut self) -> Result<Spanned<Token>, Syntax> {
        let bytes = self.source.contents.as_bytes();
        let b = bytes[self.index];

        let (token, len) = match b {
            b'\n' => {
                let mut pos = self.index + 1;
                while pos < self.end {
                    let nb = bytes[pos];
                    if is_ascii_ws(nb) {
                        pos += 1;
                    } else if nb >= 0x80 {
                        let ch = self.source.contents[pos..self.end].chars().next().unwrap();
                        if ch.is_whitespace() {
                            pos += ch.len_utf8();
                        } else {
                            break;
                        }
                    } else {
                        break;
                    }
                }
                (Token::Sep, pos - self.index)
            }

            b'(' if self.index + 1 < self.end && bytes[self.index + 1] == b')' => {
                (Token::Lit(Lit::Unit), 2)
            }

            b'#' if self.index + 1 < self.end && bytes[self.index + 1] == b'{' => {
                (Token::Open(Delim::Set), 2)
            }

            b'#' if self.index + 1 < self.end && bytes[self.index + 1] == b'_' => {
                (Token::Discard, 2)
            }

            b'#' if self.index + 1 < self.end && bytes[self.index + 1] == b':' => {
                let after_colon = self.index + 2;
                let rest_after = &self.source.contents[after_colon..self.end];
                let Some(first_ns) = rest_after
                    .chars()
                    .next()
                    .filter(|c| c.is_alphabetic() || *c == '_')
                else {
                    return Err(Syntax::error(
                        "Expected a namespace name after `#:` (e.g. `#:db{ :host \"localhost\" }`)",
                        &Span::new(&self.source, self.index, 2),
                    ));
                };
                let mut scan = after_colon
                    + take_ident_len_at(&self.source.contents, after_colon, self.end, first_ns);
                while let Some(after_dot) = self.source.contents[scan..self.end].strip_prefix('.') {
                    if let Some(ch) = after_dot
                        .chars()
                        .next()
                        .filter(|c| c.is_alphabetic() || *c == '_')
                    {
                        scan += 1 + take_ident_len_at(&self.source.contents, scan + 1, self.end, ch);
                    } else {
                        break;
                    }
                }
                let ns = self.source.contents[after_colon..scan].to_string();
                if ns == "_" {
                    return Err(Syntax::error(
                        "Map namespace after `#:` cannot be `_` (use `:_/key` inside a namespaced map to opt out)",
                        &Span::new(&self.source, self.index, scan - self.index),
                    ));
                }
                if !self.source.contents[scan..self.end].starts_with('{') {
                    return Err(Syntax::error(
                        &format!(
                            "Expected `{{` immediately after `#:{}` in namespaced map literal (e.g. `#:{}{{ :key val }}`)",
                            ns, ns
                        ),
                        &Span::new(&self.source, self.index, scan - self.index),
                    ));
                }
                let total_len = (scan + 1) - self.index;
                (Token::Open(Delim::NsCurly(ns)), total_len)
            }

            b'(' => (Token::Open(Delim::Paren), 1),
            b'{' => (Token::Open(Delim::Curly), 1),
            b'[' => (Token::Open(Delim::Square), 1),
            b')' => (Token::Close(Delim::Paren), 1),
            b'}' => (Token::Close(Delim::Curly), 1),
            b']' => (Token::Close(Delim::Square), 1),
            b',' => (
                Token::Op(",".to_string(), self.op_spacing_for(self.index, self.index + 1)),
                1,
            ),

            // First-class `:keyword` and qualified `:ns/name` / `:net.tls/verify`
            // literals, keeping `::` (type signature) and `:=` (mutation) as operators.
            b':' if self.index + 1 < self.end
                && {
                    let nb = bytes[self.index + 1];
                    if nb < 0x80 {
                        nb.is_ascii_alphabetic() || nb == b'_'
                    } else {
                        self.source.contents[self.index + 1..self.end]
                            .chars()
                            .next()
                            .is_some_and(|c| c.is_alphabetic())
                    }
                } =>
            {
                let first_kw_len = if bytes[self.index + 1] < 0x80 {
                    1
                } else {
                    self.source.contents[self.index + 1..self.end]
                        .chars()
                        .next()
                        .unwrap()
                        .len_utf8()
                };
                let mut total = take_ident_len_from(
                    &self.source.contents,
                    self.index + 1,
                    self.end,
                    first_kw_len,
                );
                let after_first = self.index + 1 + total;

                let mut scan = after_first;
                let mut found_slash = false;
                loop {
                    if scan >= self.end {
                        break;
                    }
                    if bytes[scan] == b'/' {
                        found_slash = true;
                        break;
                    }
                    if bytes[scan] == b'.' && scan + 1 < self.end {
                        let nb = bytes[scan + 1];
                        if nb < 0x80 {
                            if nb.is_ascii_alphabetic() || nb == b'_' {
                                let seg_len = take_ident_len_from(
                                    &self.source.contents,
                                    scan + 1,
                                    self.end,
                                    1,
                                );
                                scan += 1 + seg_len;
                                continue;
                            }
                        } else if let Some(ch) = self.source.contents[scan + 1..self.end].chars().next() {
                            if ch.is_alphabetic() {
                                let seg_len = take_ident_len_from(
                                    &self.source.contents,
                                    scan + 1,
                                    self.end,
                                    ch.len_utf8(),
                                );
                                scan += 1 + seg_len;
                                continue;
                            }
                        }
                    }
                    break;
                }

                if found_slash {
                    let slash_pos = scan;
                    let after_slash = &self.source.contents[slash_pos + 1..self.end];
                    let Some(first_local) = after_slash
                        .chars()
                        .next()
                        .filter(|c| c.is_alphabetic() || *c == '_')
                    else {
                        return Err(Syntax::error(
                            "Expected a keyword name after `/` in qualified keyword (e.g. `:db/host`)",
                            &Span::new(&self.source, self.index, (slash_pos + 1) - self.index),
                        ));
                    };
                    let local_len = take_ident_len_at(
                        &self.source.contents,
                        slash_pos + 1,
                        self.end,
                        first_local,
                    );
                    let end_pos = slash_pos + 1 + local_len;
                    if end_pos < self.end && bytes[end_pos] == b'/' {
                        return Err(Syntax::error(
                            "Qualified keyword may contain at most one `/` separator (use dots for nested namespaces, e.g. `:net.tls/verify`)",
                            &Span::new(&self.source, self.index, (end_pos + 1) - self.index),
                        ));
                    }
                    total = end_pos - (self.index + 1);
                }

                let name = self.source.contents[self.index + 1..self.index + 1 + total]
                    .to_string();
                (Token::Lit(Lit::Keyword(name)), 1 + total)
            }

            // ASCII Label (PascalCase / Title-Kebab, e.g. `Some`, `Zero-Div`, `Server-Cfg`)
            b'A'..=b'Z' => {
                let len = take_ident_len_from(&self.source.contents, self.index, self.end, 1);
                let text = self.grab_from_index(len);
                (Token::Label(text.to_string()), len)
            }

            // ASCII Identifier (snake_case / kebab-case) and lowercase booleans (`true`, `false`).
            b'a'..=b'z' | b'_' => {
                let len = take_ident_len_from(&self.source.contents, self.index, self.end, 1);
                let text = self.grab_from_index(len);
                let tok = match text {
                    "true" => Token::Lit(Lit::Boolean(true)),
                    "false" => Token::Lit(Lit::Boolean(false)),
                    _ => Token::Iden(text.to_string()),
                };
                (tok, len)
            }

            b'0'..=b'9' => {
                if self.is_after_field_dot() {
                    let mut pos = self.index + 1;
                    while pos < self.end && bytes[pos].is_ascii_digit() {
                        pos += 1;
                    }
                    let len = pos - self.index;
                    let raw = self.grab_from_index(len);
                    let integer = i64::from_str(raw).map_err(|_| {
                        Syntax::error(
                            "Tuple index literal too large to fit in a signed 64-bit integer",
                            &Span::new(&self.source, self.index, len),
                        )
                    })?;
                    (Token::Lit(Lit::Integer(integer)), len)
                } else if b == b'0' && self.index + 1 < self.end {
                    match bytes[self.index + 1] {
                        b'b' => self.integer_literal(2)?,
                        b'o' => self.integer_literal(8)?,
                        b'd' => self.integer_literal(10)?,
                        b'x' => self.integer_literal(16)?,
                        _ => self.decimal_literal()?,
                    }
                } else {
                    self.decimal_literal()?
                }
            }

            b'"' => self.string()?,
            b'\'' => self.single_quoted_string()?,

            b if is_op_byte(b) => {
                let mut end_pos = self.index + 1;
                while end_pos < self.end {
                    let nb = bytes[end_pos];
                    if nb == b',' || !is_op_byte(nb) {
                        break;
                    }
                    end_pos += 1;
                }
                let len = end_pos - self.index;
                let op_str = self.source.contents[self.index..end_pos].to_string();
                let spacing = self.op_spacing_for(self.index, end_pos);
                (Token::Op(op_str, spacing), len)
            }

            b if b >= 0x80 => {
                let c = self.source.contents[self.index..self.end]
                    .chars()
                    .next()
                    .unwrap();
                if c.is_alphabetic() && c.is_uppercase() {
                    let len = self.take_ident_len(c);
                    let text = self.grab_from_index(len);
                    (Token::Label(text.to_string()), len)
                } else if c.is_alphabetic() {
                    let len = self.take_ident_len(c);
                    let text = self.grab_from_index(len);
                    (Token::Iden(text.to_string()), len)
                } else {
                    return Err(Syntax::error(
                        &format!(
                            "Hmm... The character `{}` is not recognized in this context - check for encoding issues or typos",
                            c,
                        ),
                        &Span::point(&self.source, self.index),
                    ));
                }
            }

            unknown => {
                return Err(Syntax::error(
                    &format!(
                        "Hmm... The character `{}` is not recognized in this context - check for encoding issues or typos",
                        unknown as char,
                    ),
                    &Span::point(&self.source, self.index),
                ))
            }
        };

        let spanned = Spanned::new(token, Span::new(&self.source, self.index, len));

        self.index += len;
        Ok(spanned)
    }
}

fn count_leading_byte(s: &str, byte: u8) -> usize {
    s.bytes().take_while(|&b| b == byte).count()
}

fn take_ident_len_from(contents: &str, start: usize, end: usize, first_len: usize) -> usize {
    let bytes = contents.as_bytes();
    let mut pos = start + first_len;
    while pos < end {
        let b = bytes[pos];
        if b < 0x80 {
            if b.is_ascii_alphanumeric() || b == b'_' {
                pos += 1;
            } else if b == b'-' {
                if pos + 1 < end {
                    let next = bytes[pos + 1];
                    if next < 0x80 {
                        if next.is_ascii_alphanumeric() {
                            pos += 2;
                            continue;
                        }
                    } else if let Some(ch) = contents[pos + 1..end].chars().next() {
                        if ch.is_alphanumeric() {
                            pos += 1 + ch.len_utf8();
                            continue;
                        }
                    }
                }
                break;
            } else {
                break;
            }
        } else {
            let ch = contents[pos..end].chars().next().unwrap();
            if ch.is_alphanumeric() {
                pos += ch.len_utf8();
            } else {
                break;
            }
        }
    }
    pos - start
}

fn take_ident_len_at(contents: &str, start: usize, end: usize, first: char) -> usize {
    take_ident_len_from(contents, start, end, first.len_utf8())
}

fn looks_like_actions_sym_name(rest: &str) -> bool {
    let Some(first_ch) = rest.chars().next() else {
        return false;
    };
    if !(first_ch.is_alphabetic() || first_ch == '_') {
        return false;
    }
    let name_len = take_ident_len_at(rest, 0, rest.len(), first_ch);
    let tail = &rest[name_len..];
    let after_sym = if let Some(inner) = tail.strip_prefix(":sym<") {
        let line = inner.split('\n').next().unwrap_or(inner);
        match line.find('>') {
            Some(gt) => {
                let tail_after = line[gt + 1..].trim_start_matches([' ', '\t']);
                if tail_after.starts_with('=')
                    && !tail_after.starts_with("==")
                    && !tail_after.starts_with("=>")
                {
                    return true;
                }
                // Unterminated `:sym<int = ctx -> ...` where `>` only appeared later inside `->`.
                return line[..gt].contains(" = ");
            }
            // Still trigger on unterminated `:sym<... = ...` so the lexer
            // reports a crisp unterminated `:sym<...>` diagnostic.
            None => return line.contains(" = "),
        }
    } else if let Some(inner) = tail.strip_prefix(":sym(") {
        let bytes = inner.as_bytes();
        let scan_limit = bytes.len().min(2048);
        let mut i = 0usize;
        let mut in_quote: Option<u8> = None;
        let mut close_idx = None;
        while i < scan_limit {
            let b = bytes[i];
            if let Some(q) = in_quote {
                if b == b'\\' && i + 1 < scan_limit {
                    i += 2;
                    continue;
                }
                if b == q {
                    in_quote = None;
                }
            } else if b == b'\n' || b == b'\r' {
                break;
            } else if b == b'\'' || b == b'"' {
                in_quote = Some(b);
            } else if b == b')' {
                close_idx = Some(i);
                break;
            }
            i += 1;
        }
        match close_idx {
            Some(rp) => {
                let tail_line = inner[rp + 1..].split('\n').next().unwrap_or("");
                tail_line
            }
            None => {
                let line = inner.split('\n').next().unwrap_or(inner);
                return line.contains(" = ");
            }
        }
    } else {
        return false;
    };
    let after_ws = after_sym.trim_start_matches([' ', '\t']);
    after_ws.starts_with('=') && !after_ws.starts_with("==") && !after_ws.starts_with("=>")
}

fn looks_like_grammar_rule(rest: &str) -> bool {
    let mut s = rest;
    for prefix in ["proto", "multi"] {
        if let Some(after) = s.strip_prefix(prefix) {
            if after.starts_with(' ') || after.starts_with('\t') {
                s = after.trim_start_matches([' ', '\t']);
                break;
            }
        }
    }
    for kw in ["token", "rule", "regex"] {
        if let Some(after) = s.strip_prefix(kw) {
            if let Some(next) = after.chars().next() {
                if next == ':' || next == ' ' || next == '\t' {
                    return true;
                }
            }
        }
    }
    false
}

pub(crate) enum EscapeError {
    Invalid { pos: usize, len: usize, msg: String },
    Unknown { pos: usize, ch: char },
}

fn parse_escape_hex4(
    src: &str,
    pos: usize,
    limit: usize,
    esc_pos: usize,
) -> Result<(u16, usize), EscapeError> {
    let bytes = src.as_bytes();
    if pos + 4 > limit {
        return Err(EscapeError::Invalid {
            pos: esc_pos,
            len: limit.saturating_sub(esc_pos).max(1),
            msg: "Incomplete `\\uXXXX` Unicode escape".into(),
        });
    }
    let mut val: u16 = 0;
    for i in 0..4 {
        let b = bytes[pos + i];
        let d = match b {
            b'0'..=b'9' => (b - b'0') as u16,
            b'a'..=b'f' => (b - b'a' + 10) as u16,
            b'A'..=b'F' => (b - b'A' + 10) as u16,
            _ => {
                let bad_ch = src[pos + i..limit].chars().next().unwrap_or('\u{FFFD}');
                return Err(EscapeError::Invalid {
                    pos: pos + i,
                    len: bad_ch.len_utf8(),
                    msg: format!("Invalid hex digit `{}` in `\\uXXXX` escape", bad_ch),
                });
            }
        };
        val = (val << 4) | d;
    }
    Ok((val, pos + 4))
}

/// Decodes a backslash escape starting at `backslash_pos` within `limit`,
/// returning `(decoded_char, next_byte_pos)`. Shared between the `.kk` lexer
/// (`is_ii == false`: supports `\xHH` and `\u{H...}`) and the `.ii` parser
/// (`is_ii == true`: supports `\/`, `\b`, `\f`, `\u{H...}`, and JSON `\uXXXX`
/// UTF-16 surrogate pairs).
pub(crate) fn decode_escape_at(
    src: &str,
    backslash_pos: usize,
    limit: usize,
    is_ii: bool,
) -> Result<(char, usize), EscapeError> {
    let pos = backslash_pos + 1;
    if pos >= limit {
        return Err(EscapeError::Invalid {
            pos: if is_ii { backslash_pos } else { pos },
            len: 0,
            msg: if is_ii {
                "Unterminated escape sequence in string literal".into()
            } else {
                "Unexpected end of source after `\\` in string literal".into()
            },
        });
    }
    let ch = src[pos..limit].chars().next().unwrap();
    match ch {
        '"' => Ok(('"', pos + 1)),
        '\\' => Ok(('\\', pos + 1)),
        '$' => Ok(('$', pos + 1)),
        'n' => Ok(('\n', pos + 1)),
        'r' => Ok(('\r', pos + 1)),
        't' => Ok(('\t', pos + 1)),
        '0' => Ok(('\0', pos + 1)),
        '/' if is_ii => Ok(('/', pos + 1)),
        'b' if is_ii => Ok(('\u{0008}', pos + 1)),
        'f' if is_ii => Ok(('\u{000C}', pos + 1)),
        'x' if !is_ii => {
            let hex_start = pos + 1;
            let hex_end = hex_start.saturating_add(2);
            if hex_end > limit || !src.is_char_boundary(hex_end) {
                return Err(EscapeError::Invalid {
                    pos: backslash_pos,
                    len: limit - backslash_pos,
                    msg: "Expected 2 hexadecimal digits after `\\x` escape".into(),
                });
            }
            let hex = &src[hex_start..hex_end];
            let byte = u8::from_str_radix(hex, 16).map_err(|_| EscapeError::Invalid {
                pos: backslash_pos,
                len: 4,
                msg: format!("Invalid hexadecimal escape `\\x{}`", hex),
            })?;
            Ok((char::from(byte), hex_end))
        }
        'u' => {
            const MAX_UNICODE_ESCAPE_SCAN: usize = 32;
            const MAX_UNICODE_ESCAPE_SNIPPET: usize = 16;
            let brace_pos = pos + 1;
            if brace_pos < limit && src.as_bytes()[brace_pos] == b'{' {
                let hex_start = brace_pos + 1;
                let scan_end = limit.min(hex_start.saturating_add(MAX_UNICODE_ESCAPE_SCAN));
                let close_rel = src.as_bytes()[hex_start..scan_end]
                    .iter()
                    .position(|&b| b == b'}');
                let Some(close_rel) = close_rel else {
                    if scan_end < limit {
                        return Err(EscapeError::Invalid {
                            pos: backslash_pos,
                            len: 3,
                            msg: "Invalid Unicode escape `\\u{...}` (expected 1 to 6 hex digits)"
                                .into(),
                        });
                    }
                    return Err(EscapeError::Invalid {
                        pos: backslash_pos,
                        len: 3,
                        msg: if is_ii {
                            "Unterminated `\\u{...}` Unicode escape".into()
                        } else {
                            "Unclosed `\\u{...}` Unicode escape in string literal".into()
                        },
                    });
                };
                let hex = &src[hex_start..hex_start + close_rel];
                if hex.is_empty() || hex.len() > 6 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
                    let msg = if hex.len() <= MAX_UNICODE_ESCAPE_SNIPPET {
                        format!(
                            "Invalid Unicode escape `\\u{{{}}}` (expected 1 to 6 hex digits)",
                            hex
                        )
                    } else {
                        "Invalid Unicode escape `\\u{...}` (expected 1 to 6 hex digits)".into()
                    };
                    return Err(EscapeError::Invalid {
                        pos: backslash_pos,
                        len: 4 + close_rel,
                        msg,
                    });
                }
                let code = u32::from_str_radix(hex, 16).unwrap();
                let decoded = char::from_u32(code).ok_or_else(|| EscapeError::Invalid {
                    pos: backslash_pos,
                    len: 4 + close_rel,
                    msg: format!("Invalid Unicode scalar value `\\u{{{}}}`", hex),
                })?;
                Ok((decoded, hex_start + close_rel + 1))
            } else if is_ii {
                let (first, next_pos) = parse_escape_hex4(src, brace_pos, limit, backslash_pos)?;
                if (0xD800..=0xDBFF).contains(&first) {
                    let bytes = src.as_bytes();
                    if next_pos + 6 > limit
                        || bytes[next_pos] != b'\\'
                        || bytes[next_pos + 1] != b'u'
                    {
                        return Err(EscapeError::Invalid {
                            pos: backslash_pos,
                            len: next_pos - backslash_pos,
                            msg: "Unpaired high UTF-16 surrogate in `\\uXXXX` escape".into(),
                        });
                    }
                    let (second, after_pair) =
                        parse_escape_hex4(src, next_pos + 2, limit, backslash_pos)?;
                    if !(0xDC00..=0xDFFF).contains(&second) {
                        return Err(EscapeError::Invalid {
                            pos: backslash_pos,
                            len: after_pair - backslash_pos,
                            msg: "Invalid low UTF-16 surrogate in `\\uXXXX` escape".into(),
                        });
                    }
                    let cp = 0x10000 + (((first as u32 - 0xD800) << 10) | (second as u32 - 0xDC00));
                    let decoded = char::from_u32(cp).ok_or_else(|| EscapeError::Invalid {
                        pos: backslash_pos,
                        len: after_pair - backslash_pos,
                        msg: "Invalid UTF-16 surrogate codepoint".into(),
                    })?;
                    Ok((decoded, after_pair))
                } else if (0xDC00..=0xDFFF).contains(&first) {
                    Err(EscapeError::Invalid {
                        pos: backslash_pos,
                        len: next_pos - backslash_pos,
                        msg: "Unpaired low UTF-16 surrogate in `\\uXXXX` escape".into(),
                    })
                } else {
                    let decoded =
                        char::from_u32(first as u32).ok_or_else(|| EscapeError::Invalid {
                            pos: backslash_pos,
                            len: next_pos - backslash_pos,
                            msg: "Invalid Unicode codepoint in `\\uXXXX`".into(),
                        })?;
                    Ok((decoded, next_pos))
                }
            } else {
                Err(EscapeError::Invalid {
                    pos: backslash_pos,
                    len: 2,
                    msg: "Expected `{...}` after `\\u` Unicode escape (e.g. `\\u{1F600}`)".into(),
                })
            }
        }
        other => Err(EscapeError::Unknown { pos, ch: other }),
    }
}

pub(crate) fn matched_indent_len(line: &str, indent: &str) -> usize {
    let mut matched = 0;
    for (a, b) in line.bytes().zip(indent.bytes()) {
        if a == b {
            matched += 1;
        } else {
            break;
        }
    }
    matched
}

pub(crate) fn compute_multiquote_dedent(
    contents: &str,
    open_end: usize,
    body_end: usize,
) -> (usize, usize, &str) {
    let mut content_start = open_end;
    if content_start < body_end {
        if contents[content_start..body_end].starts_with("\r\n") {
            content_start += 2;
        } else if contents.as_bytes()[content_start] == b'\n' {
            content_start += 1;
        }
    }
    let mut content_end = body_end;
    let mut indent = "";
    if let Some(last_nl_rel) = contents[content_start..body_end].rfind('\n') {
        let last_line_start = content_start + last_nl_rel + 1;
        let trailing = &contents[last_line_start..body_end];
        if trailing.bytes().all(|b| b == b' ' || b == b'\t') {
            indent = trailing;
            content_end = content_start + last_nl_rel;
            if content_end > content_start && contents.as_bytes()[content_end - 1] == b'\r' {
                content_end -= 1;
            }
        }
    } else if content_start > open_end {
        // Closing delimiter appeared on the line immediately after opening newline.
        let trailing = &contents[content_start..body_end];
        if trailing.bytes().all(|b| b == b' ' || b == b'\t') {
            indent = trailing;
            content_end = content_start;
        }
    }
    (content_start, content_end, indent)
}

fn dedent_verbatim_body(raw_body: &str, indent: &str) -> String {
    if raw_body.is_empty() {
        return String::new();
    }
    let mut lines = Vec::new();
    let mut pos = 0;
    while pos <= raw_body.len() {
        let (line_end, next_pos) = match raw_body[pos..].find('\n') {
            Some(off) => (pos + off, pos + off + 1),
            None => (raw_body.len(), raw_body.len() + 1),
        };
        let raw_line = raw_body[pos..line_end]
            .strip_suffix('\r')
            .unwrap_or(&raw_body[pos..line_end]);
        lines.push(strip_indent_prefix(raw_line, indent));
        if next_pos > raw_body.len() {
            break;
        }
        pos = next_pos;
    }
    lines.join("\n")
}

fn strip_indent_prefix<'a>(body_line: &'a str, indent: &str) -> &'a str {
    if let Some(stripped) = body_line.strip_prefix(indent) {
        stripped
    } else {
        let matched = matched_indent_len(body_line, indent);
        &body_line[matched..]
    }
}

fn slice_has_dollar_interp(contents: &str, start: usize, end: usize) -> bool {
    let bytes = contents.as_bytes();
    let mut pos = start;
    while pos < end {
        if bytes[pos] == b'\\' {
            pos = (pos + 1).min(end);
            if pos < end {
                pos += contents[pos..end].chars().next().unwrap().len_utf8();
            }
        } else if bytes[pos] == b'$' && pos + 1 < end && bytes[pos + 1] == b'{' {
            return true;
        } else {
            pos += contents[pos..end].chars().next().unwrap().len_utf8();
        }
    }
    false
}

/// Finds the closing run of `qcount` quote bytes (`b'"'` or `b'\''`) starting at
/// `body_start` within `limit`, returning `Some((body_end, close_end))`.
/// If a run of `m >= qcount` quotes closes the literal, the first `m - qcount`
/// quotes belong to the body and the final `qcount` quotes close the delimiter.
pub(crate) fn find_multi_quote_close(
    contents: &str,
    body_start: usize,
    limit: usize,
    quote: u8,
    qcount: usize,
    escaped: bool,
    allow_interp: bool,
) -> Option<(usize, usize)> {
    find_multi_quote_close_inner(
        contents,
        body_start,
        limit,
        quote,
        qcount,
        escaped,
        allow_interp,
        0,
    )
}

#[allow(clippy::too_many_arguments)]
fn find_multi_quote_close_inner(
    contents: &str,
    body_start: usize,
    limit: usize,
    quote: u8,
    qcount: usize,
    escaped: bool,
    allow_interp: bool,
    rec_depth: usize,
) -> Option<(usize, usize)> {
    if rec_depth >= MAX_INTERP_SCAN_DEPTH {
        return None;
    }
    let bytes = contents.as_bytes();
    let mut pos = body_start;
    while pos < limit {
        if escaped && bytes[pos] == b'\\' {
            pos = (pos + 1).min(limit);
            if pos < limit {
                pos += contents[pos..limit].chars().next().unwrap().len_utf8();
            }
            continue;
        }
        if allow_interp && bytes[pos] == b'$' && pos + 1 < limit && bytes[pos + 1] == b'{' {
            let (_, _, after) =
                find_interpolation_close_inner(contents, pos, limit, rec_depth + 1).ok()?;
            pos = after;
            continue;
        }
        if bytes[pos] == quote {
            let run_start = pos;
            while pos < limit && bytes[pos] == quote {
                pos += 1;
            }
            let run_len = pos - run_start;
            if run_len >= qcount {
                let extra = run_len - qcount;
                return Some((run_start + extra, pos));
            }
            continue;
        }
        pos += contents[pos..limit].chars().next().unwrap().len_utf8();
    }
    None
}

/// Scans an ad-hoc `/regex/` body starting immediately after the opening `/` at
/// `body_start` within `limit`, returning `Some((body_end, close_end))`.
/// Respects `\\`, `\/`, Raku `'...'` / `"..."` string literals, and `<[...]>` char classes.
fn scan_ad_hoc_regex_body(contents: &str, body_start: usize, limit: usize) -> Option<(usize, usize)> {
    let bytes = contents.as_bytes();
    let mut pos = body_start;
    let mut in_char_class = false;
    while pos < limit {
        let b = bytes[pos];
        if b == b'\\' {
            pos = (pos + 1).min(limit);
            if pos < limit {
                pos += contents[pos..limit].chars().next().unwrap().len_utf8();
            }
            continue;
        }
        if in_char_class {
            if b == b']' {
                in_char_class = false;
            }
            pos += contents[pos..limit].chars().next().unwrap().len_utf8();
            continue;
        }
        if b == b'\'' || b == b'"' {
            let q = b;
            pos += 1;
            let mut closed = false;
            while pos < limit {
                if bytes[pos] == b'\\' {
                    pos = (pos + 1).min(limit);
                    if pos < limit {
                        pos += contents[pos..limit].chars().next().unwrap().len_utf8();
                    }
                } else if bytes[pos] == q {
                    pos += 1;
                    closed = true;
                    break;
                } else {
                    pos += contents[pos..limit].chars().next().unwrap().len_utf8();
                }
            }
            if !closed {
                return None;
            }
            continue;
        }
        if b == b'<'
            && ((pos + 1 < limit && bytes[pos + 1] == b'[')
                || (pos + 2 < limit && bytes[pos + 1] == b'-' && bytes[pos + 2] == b'['))
        {
            in_char_class = true;
            pos += if bytes[pos + 1] == b'-' { 3 } else { 2 };
            continue;
        }
        if b == b'/' {
            return Some((pos, pos + 1));
        }
        if b == b'\n' {
            // Ad-hoc `/.../` literals do not silently swallow entire files on typo.
            return None;
        }
        pos += contents[pos..limit].chars().next().unwrap().len_utf8();
    }
    None
}

/// Scans a `grammar` rule body starting at `{` (supporting both balanced `{ ... }`
/// and custom `{=...={ ... }=...=}`), respecting Raku `'...'` / `"..."` literals,
/// `<[...]>` char classes, and `\\` escapes so `'{'` / `'}'` inside regex literals
/// never miscount brace depth.
fn scan_grammar_brace_body(
    contents: &str,
    open_pos: usize,
    limit: usize,
) -> Option<(usize, usize, usize)> {
    let bytes = contents.as_bytes();
    if open_pos >= limit || bytes[open_pos] != b'{' {
        return None;
    }
    // Support optional custom `{=...={ ... }=...=}` delimiters too.
    let mut eq_scan = open_pos + 1;
    let mut eq_count = 0usize;
    while eq_scan < limit && bytes[eq_scan] == b'=' {
        eq_count += 1;
        eq_scan += 1;
    }
    if eq_count >= 1 && eq_scan < limit && bytes[eq_scan] == b'{' {
        let mut body_start = eq_scan + 1;
        let close_len = eq_count + 2;
        let mut i = body_start;
        while i + close_len <= limit {
            if bytes[i] == b'}'
                && bytes[i + close_len - 1] == b'}'
                && bytes[i + 1..i + 1 + eq_count].iter().all(|&b| b == b'=')
            {
                if body_start < i {
                    if contents[body_start..i].starts_with("\r\n") {
                        body_start += 2;
                    } else if bytes[body_start] == b'\n' {
                        body_start += 1;
                    }
                }
                return Some((body_start, i, i + close_len));
            }
            i += contents[i..limit].chars().next().unwrap().len_utf8();
        }
        return None;
    }

    let body_start = open_pos + 1;
    let mut pos = body_start;
    let mut depth = 1usize;
    let mut in_angle_cc = false;
    let mut in_bracket = false;
    while pos < limit {
        let b = bytes[pos];
        if b == b'\\' {
            pos = (pos + 1).min(limit);
            if pos < limit {
                pos += contents[pos..limit].chars().next().unwrap().len_utf8();
            }
            continue;
        }
        if in_bracket {
            if b == b']' {
                in_bracket = false;
            }
            pos += contents[pos..limit].chars().next().unwrap().len_utf8();
            continue;
        }
        if in_angle_cc {
            if b == b'[' {
                in_bracket = true;
                pos += 1;
                continue;
            }
            if b == b'>' {
                in_angle_cc = false;
                pos += 1;
                continue;
            }
        }
        if b == b'\'' || b == b'"' {
            let q = b;
            pos += 1;
            let mut closed = false;
            while pos < limit {
                if bytes[pos] == b'\\' {
                    pos = (pos + 1).min(limit);
                    if pos < limit {
                        pos += contents[pos..limit].chars().next().unwrap().len_utf8();
                    }
                } else if bytes[pos] == q {
                    pos += 1;
                    closed = true;
                    break;
                } else {
                    pos += contents[pos..limit].chars().next().unwrap().len_utf8();
                }
            }
            if !closed {
                return None;
            }
            continue;
        }
        if !in_angle_cc && b == b'<' {
            if pos + 1 < limit && bytes[pos + 1] == b'[' {
                in_angle_cc = true;
                in_bracket = true;
                pos += 2;
                continue;
            }
            if pos + 2 < limit && bytes[pos + 1] == b'-' && bytes[pos + 2] == b'[' {
                in_angle_cc = true;
                in_bracket = true;
                pos += 3;
                continue;
            }
            if pos + 1 < limit && (bytes[pos + 1].is_ascii_alphabetic() || bytes[pos + 1] == b'_') {
                in_angle_cc = true;
                pos += 1;
                continue;
            }
        }
        if b == b';' {
            // Lisp `;` comment to end of line inside regex body.
            while pos < limit && bytes[pos] != b'\n' {
                pos += contents[pos..limit].chars().next().unwrap().len_utf8();
            }
            continue;
        }
        if b == b'{' {
            depth += 1;
            pos += 1;
        } else if b == b'}' {
            depth -= 1;
            if depth == 0 {
                return Some((body_start, pos, pos + 1));
            }
            pos += 1;
        } else {
            pos += contents[pos..limit].chars().next().unwrap().len_utf8();
        }
    }
    None
}

/// Scans `contents[splice_start..limit]` starting at `${` (supporting both
/// `${expr}` and custom-delimiter `${= expr =}` / `${== expr ==}`), returning
/// `Ok((expr_start, expr_end, after_close))` or `Err((eq_count, open_len))`.
pub fn find_interpolation_close(
    contents: &str,
    splice_start: usize,
    limit: usize,
) -> Result<(usize, usize, usize), (usize, usize)> {
    find_interpolation_close_inner(contents, splice_start, limit, 0)
}

fn find_interpolation_close_inner(
    contents: &str,
    splice_start: usize,
    limit: usize,
    rec_depth: usize,
) -> Result<(usize, usize, usize), (usize, usize)> {
    if rec_depth >= MAX_INTERP_SCAN_DEPTH {
        return Err((0, 2));
    }
    let bytes = contents.as_bytes();
    let mut eq_count = 0usize;
    let mut scan = splice_start + 2;
    while scan < limit && bytes[scan] == b'=' {
        eq_count += 1;
        scan += 1;
    }
    let expr_start = scan;
    if eq_count == 0 {
        let mut cur = expr_start;
        let mut depth = 1usize;
        let mut in_comment = false;

        while cur < limit && depth > 0 {
            let c = contents[cur..limit].chars().next().unwrap();
            let cl = c.len_utf8();
            if in_comment {
                if c == '\n' {
                    in_comment = false;
                }
                cur += cl;
                continue;
            }
            match c {
                '"' => match scan_double_quoted_string_end_inner(contents, cur, limit, rec_depth + 1)
                {
                    Some(end_off) => {
                        cur = end_off;
                        continue;
                    }
                    None => return Err((0, 2)),
                },
                '\'' => match scan_single_quoted_string_end(contents, cur, limit) {
                    Some(end_off) => {
                        cur = end_off;
                        continue;
                    }
                    None => return Err((0, 2)),
                },
                ';' => in_comment = true,
                '{' => depth += 1,
                '}' => depth -= 1,
                _ => {}
            }
            cur += cl;
        }
        if depth != 0 {
            return Err((0, 2));
        }
        Ok((expr_start, cur - 1, cur))
    } else {
        let mut cur = expr_start;
        let mut in_comment = false;
        while cur < limit {
            if in_comment {
                let c = contents[cur..limit].chars().next().unwrap();
                cur += c.len_utf8();
                if c == '\n' {
                    in_comment = false;
                }
                continue;
            }
            if cur + eq_count < limit
                && bytes[cur..cur + eq_count].iter().all(|&b| b == b'=')
                && bytes[cur + eq_count] == b'}'
            {
                return Ok((expr_start, cur, cur + eq_count + 1));
            }
            let c = contents[cur..limit].chars().next().unwrap();
            match c {
                '"' => match scan_double_quoted_string_end_inner(contents, cur, limit, rec_depth + 1)
                {
                    Some(end_off) => {
                        cur = end_off;
                        continue;
                    }
                    None => return Err((eq_count, 2 + eq_count)),
                },
                '\'' => match scan_single_quoted_string_end(contents, cur, limit) {
                    Some(end_off) => {
                        cur = end_off;
                        continue;
                    }
                    None => return Err((eq_count, 2 + eq_count)),
                },
                ';' => in_comment = true,
                _ => {}
            }
            cur += c.len_utf8();
        }
        Err((eq_count, 2 + eq_count))
    }
}

/// Scans a single-quoted (`'...'`) or multi-quote verbatim (`'''...'''`, `N >= 3`)
/// string literal starting at byte offset `start` within `limit`, returning the
/// byte offset immediately after the closing quote(s) or `None` if unterminated.
pub fn scan_single_quoted_string_end(contents: &str, start: usize, limit: usize) -> Option<usize> {
    let bytes = contents.as_bytes();
    if start >= limit || bytes[start] != b'\'' {
        return None;
    }
    let qcount = count_leading_byte(&contents[start..limit], b'\'');
    if qcount >= 3 {
        let (_, close_end) =
            find_multi_quote_close(contents, start + qcount, limit, b'\'', qcount, false, false)?;
        return Some(close_end);
    }
    if qcount == 2 {
        return Some(start + 2);
    }
    let mut pos = start + 1;
    while pos < limit {
        match bytes[pos] {
            b'\\' => {
                if pos + 1 < limit && matches!(bytes[pos + 1], b'\'' | b'\\') {
                    pos += 2;
                } else {
                    pos += 1;
                }
            }
            b'\'' => return Some(pos + 1),
            _ => {
                let ch = contents[pos..limit].chars().next().unwrap();
                pos += ch.len_utf8();
            }
        }
    }
    None
}

/// Scans a double-quoted (`"..."`) or multi-quote interpolated (`"""..."""`, `N >= 3`)
/// string literal starting at `start` within `limit` (skipping nested `${...}`),
/// returning the byte offset immediately after the closing quote(s) or `None`.
pub fn scan_double_quoted_string_end(contents: &str, start: usize, limit: usize) -> Option<usize> {
    scan_double_quoted_string_end_inner(contents, start, limit, 0)
}

fn scan_double_quoted_string_end_inner(
    contents: &str,
    start: usize,
    limit: usize,
    rec_depth: usize,
) -> Option<usize> {
    if rec_depth >= MAX_INTERP_SCAN_DEPTH {
        return None;
    }
    let bytes = contents.as_bytes();
    if start >= limit || bytes[start] != b'"' {
        return None;
    }
    let qcount = count_leading_byte(&contents[start..limit], b'"');
    if qcount >= 3 {
        let (_, close_end) = find_multi_quote_close_inner(
            contents,
            start + qcount,
            limit,
            b'"',
            qcount,
            true,
            true,
            rec_depth + 1,
        )?;
        return Some(close_end);
    }
    if qcount == 2 {
        return Some(start + 2);
    }
    let mut pos = start + 1;
    while pos < limit {
        match bytes[pos] {
            b'\\' => {
                pos = (pos + 1).min(limit);
                if pos < limit {
                    pos += contents[pos..limit].chars().next().unwrap().len_utf8();
                }
            }
            b'$' if pos + 1 < limit && bytes[pos + 1] == b'{' => {
                let (_, _, after) =
                    find_interpolation_close_inner(contents, pos, limit, rec_depth + 1).ok()?;
                pos = after;
            }
            b'"' => return Some(pos + 1),
            _ => {
                pos += contents[pos..limit].chars().next().unwrap().len_utf8();
            }
        }
    }
    None
}

/// Shared scanner helper for `format.rs`, `doctest.rs`, and `repl.rs`:
/// if `src[start..]` begins an ad-hoc `/regex/` literal (following the Ruby
/// whitespace rule), returns `Some(Some(end_offset))` if closed or `Some(None)`
/// if unclosed; returns `None` if `/` is division/operator.
pub fn scan_ad_hoc_regex_span(src: &str, start: usize) -> Option<Option<usize>> {
    let bytes = src.as_bytes();
    if start >= bytes.len() || bytes[start] != b'/' {
        return None;
    }
    let after = src[start + 1..].chars().next()?;
    if after.is_whitespace() || after == ';' || after == '/' {
        return None;
    }
    if start > 0 {
        let prev = bytes[start - 1];
        if !(prev.is_ascii_whitespace() || matches!(prev, b'(' | b'[' | b'{' | b',' | b';' | b'=' | b'|' | b'>')) {
            return None;
        }
    }
    match scan_ad_hoc_regex_body(src, start + 1, src.len()) {
        Some((_, close_end)) => Some(Some(close_end)),
        None => Some(None),
    }
}

/// Shared scanner helper for `format.rs`, `doctest.rs`, and `repl.rs`:
/// scans a `{ ... }` grammar rule body starting at `{` (at `open_pos`), returning
/// `Some(close_end)` or `None` if unclosed.
pub fn scan_grammar_rule_body_end(src: &str, open_pos: usize) -> Option<usize> {
    scan_grammar_brace_body(src, open_pos, src.len()).map(|(_, _, close_end)| close_end)
}

#[cfg(test)]
mod test {
    use proptest::prelude::*;

    use super::*;
    use crate::common::Lit;

    proptest! {
        #[test]
        fn doesnt_crash(s in "\\PC*") {
            let result = Lexer::lex(Source::source(&s));
            let _ = format!("{:?}", result);
        }

        #[test]
        fn integers(s in "-?[0-9]+") {
            let result = Lexer::lex(Source::source(&s));
            let (neg, digits) = match s.strip_prefix('-') {
                Some(d) => (true, d),
                None => (false, s.as_str()),
            };
            match digits.parse::<i64>() {
                Ok(expected) => {
                    let toks = result.expect("valid integer digits must lex cleanly").item;
                    if neg {
                        prop_assert_eq!(toks.len(), 2);
                        prop_assert!(matches!(&toks[0].item, Token::Op(op, _) if op == "-"));
                        prop_assert_eq!(&toks[1].item, &Token::Lit(Lit::Integer(expected)));
                    } else {
                        prop_assert_eq!(toks.len(), 1);
                        prop_assert_eq!(&toks[0].item, &Token::Lit(Lit::Integer(expected)));
                    }
                }
                Err(_) => {
                    prop_assert!(result.is_err(), "overflowing integer `{}` must error", s);
                }
            }
        }

        #[test]
        fn operators(s in "[!$%&*+\\-.:<=>?@^|~]+") {
            let result = Lexer::lex(Source::source(&s));
            prop_assert!(result.is_ok());
            if let Token::Op(op, _) = &result.unwrap().item[0].item {
                prop_assert_eq!(op, &s);
            }
        }

        #[test]
        fn small_positive_floats(x in 0.0..1000000.0) {
            let formatted = format!("{:?}", x);
            let result = Lexer::lex(Source::source(&formatted));
            prop_assert!(result.is_ok());
            let unwrapped = result.unwrap().item;
            prop_assert!(unwrapped.len() == 1);
            match &unwrapped[0].item {
                Token::Lit(Lit::Decimal(pair)) => {
                    prop_assert_eq!(pair.1, x);
                }
                Token::Lit(Lit::Float(f)) => {
                    prop_assert_eq!(*f, x);
                }
                other => prop_assert!(false, "expected decimal/float literal, got {:?}", other),
            }
        }
    }

    #[test]
    fn decimal_float() {
        let x = 38328388.30363078;
        let formatted = format!("{:?}", x);
        let result = Lexer::lex(Source::source(&formatted));
        assert!(result.is_ok());
        let unwrapped = result.unwrap().item;
        assert!(unwrapped.len() == 1);
        assert!(matches!(
            &unwrapped[0].item,
            Token::Lit(Lit::Decimal(pair)) if pair.1 == x
        ));
    }

    #[test]
    fn zero_float() {
        let result = Lexer::lex(Source::source("0.0"));
        assert!(matches!(
            &result.unwrap().item[0].item,
            Token::Lit(Lit::Decimal(pair)) if pair.1 == 0.0
        ));
        let sci = Lexer::lex(Source::source("0e0"));
        assert_eq!(sci.unwrap().item[0].item, Token::Lit(Lit::Float(0.0)));
    }

    #[test]
    fn brackets() {
        let result = Lexer::lex(Source::source("{[(])}()")).unwrap().item;
        assert_eq!(result[0].item, Token::Open(Delim::Curly));
        assert_eq!(result[1].item, Token::Open(Delim::Square));
        assert_eq!(result[2].item, Token::Open(Delim::Paren));
        assert_eq!(result[3].item, Token::Close(Delim::Square));
        assert_eq!(result[4].item, Token::Close(Delim::Paren));
        assert_eq!(result[5].item, Token::Close(Delim::Curly));
        assert_eq!(result[6].item, Token::Lit(Lit::Unit));
    }

    #[test]
    fn unclosed_string() {
        let result = Lexer::lex(Source::source("\"asdf\"\"qwerty"));
        assert!(result.is_err());
    }

    #[test]
    fn escape_code() {
        let s = "\"\\᪠\u{16f4f}";
        let result = Lexer::lex(Source::source(s));
        let _ = format!("{:?}", result);
    }

    #[test]
    fn new_empty() {
        Lexer::lex(Source::source("")).unwrap();
    }

    #[test]
    fn v2_keywords_strings_regexes_and_freed_idents() {
        // Keywords vs `::` and `:=`
        let toks = Lexer::lex(Source::source(":host :exit-code :: :=")).unwrap().item;
        assert_eq!(toks[0].item, Token::Lit(Lit::Keyword("host".into())));
        assert_eq!(toks[1].item, Token::Lit(Lit::Keyword("exit-code".into())));
        assert_eq!(toks[2].item, Token::Op("::".into(), OpSpacing::Spaced));
        assert_eq!(toks[3].item, Token::Op(":=".into(), OpSpacing::Spaced));

        // Freed identifiers `q`, `qq`, `qx`, `qqx`, `rx`
        let ids = Lexer::lex(Source::source("q qq qx qqx rx")).unwrap().item;
        assert_eq!(ids[0].item, Token::Iden("q".into()));
        assert_eq!(ids[1].item, Token::Iden("qq".into()));
        assert_eq!(ids[2].item, Token::Iden("qx".into()));
        assert_eq!(ids[3].item, Token::Iden("qqx".into()));
        assert_eq!(ids[4].item, Token::Iden("rx".into()));

        // Multi-quote dedenting verbatim and interpolated strings
        let mq = Lexer::lex(Source::source("'''\n  hello\n    world\n  '''")).unwrap().item;
        assert_eq!(mq[0].item, Token::Lit(Lit::String("hello\n  world".into())));

        let bare_dollar = Lexer::lex(Source::source("\"$5 \\${x} #free\"")).unwrap().item;
        assert_eq!(bare_dollar[0].item, Token::Lit(Lit::String("$5 ${x} #free".into())));

        // Ruby whitespace rule: division vs ad-hoc regex
        let div = Lexer::lex(Source::source("a / b")).unwrap().item;
        assert_eq!(div[1].item, Token::Op("/".into(), OpSpacing::Spaced));
        let compact_div = Lexer::lex(Source::source("10/2")).unwrap().item;
        assert_eq!(compact_div[1].item, Token::Op("/".into(), OpSpacing::Tight));
        let rx = Lexer::lex(Source::source("r = /:i '/nix/store/' \\w+/")).unwrap().item;
        assert!(matches!(rx[2].item, Token::Lit(Lit::Regex(_))));
    }

    #[test]
    fn actions_sym_token_isolation() {
        // 1. Inside `actions A for G do ... end`, LHS `:sym<...>` and `:sym('...')`
        //    before `=` lex as a single `Token::Iden` canonicalized to `:sym<...>`,
        //    while continuation lines without `=` (e.g. `foo:sym('x')` or `==`) lex
        //    normally without triggering `:sym` LHS lexing.
        let inside = Lexer::lex(Source::source(
            "actions A for G do\n    lit:sym<int> = ctx ->\n        foo:sym('x')\n    op:sym('->') = _ ->\n        bar:sym<y> == 1\nend",
        ))
        .unwrap()
        .item;
        assert!(inside.iter().any(|t| t.item == Token::Iden("lit:sym<int>".into())));
        assert!(inside.iter().any(|t| t.item == Token::Iden("op:sym<->".to_string() + ">")));
        assert!(!inside.iter().any(|t| t.item == Token::Iden("foo:sym<x>".into())));
        assert!(!inside.iter().any(|t| t.item == Token::Iden("bar:sym<y>".into())));

        // 2. Outside `actions`, `lit:sym<int> = 1` never produces a combined `:sym<int>` ident.
        let outside = Lexer::lex(Source::source("lit:sym<int> = 1")).unwrap().item;
        assert!(!outside.iter().any(|t| t.item == Token::Iden("lit:sym<int>".into())));

        // 3. Call expression `f actions a for b do ... end` does NOT enter `actions_depths`.
        let fake_call = Lexer::lex(Source::source(
            "f actions a for b do\n    lit:sym<int> = 1\nend",
        ))
        .unwrap()
        .item;
        assert!(!fake_call.iter().any(|t| t.item == Token::Iden("lit:sym<int>".into())));

        // 4. Dotted target paths `actions A for mod.sub.G do ... end` enter `actions_depths`.
        let dotted = Lexer::lex(Source::source(
            "actions A for mod.sub.G do\n    lit:sym<int> = ctx -> ctx.text\nend",
        ))
        .unwrap()
        .item;
        assert!(dotted.iter().any(|t| t.item == Token::Iden("lit:sym<int>".into())));
    }

    #[test]
    fn grammar_rule_adverbs_lex_and_header_adverbs_do_not_enter_grammar_mode() {
        // Per-rule adverbs (`token:a`, `rule:a:i`, `regex:a`, `proto token:a`,
        // `multi token:a`) inside `grammar [Name] do ... end` lex cleanly.
        let ok = Lexer::lex(Source::source(
            "grammar G do\n    token:a num { \\d+ }\n    rule:a:i kw { 'hi' }\n    regex:a sp { \\s+ }\n    proto token:a lit { <*> }\n    multi token:a lit:sym<d> { \\d+ }\nend",
        ))
        .expect("per-rule grammar adverbs must lex cleanly")
        .item;
        let rx_count = ok
            .iter()
            .filter(|t| matches!(&t.item, Token::Lit(Lit::Regex(_))))
            .count();
        assert_eq!(rx_count, 5, "expected five compiled regex rules");

        let anon_ok = Lexer::lex(Source::source(
            "grammar do\n    token:a:i word { 'hi' }\nend",
        ))
        .expect("anonymous grammar with per-rule adverbs must lex cleanly")
        .item;
        assert!(anon_ok
            .iter()
            .any(|t| matches!(&t.item, Token::Lit(Lit::Regex(_)))));

        // Unknown per-rule adverb still fails lexing cleanly.
        let err = Lexer::lex(Source::source(
            "grammar G do\n    token:bogus num { \\d+ }\nend",
        ))
        .expect_err("unknown rule adverb must fail lexing");
        let msg = format!("{}", err);
        assert!(msg.contains("bogus"), "got: {}", msg);

        // Grammar-header adverbs (`grammar:a`, `grammar:a:i`, `grammar:bogus`,
        // and spaced `grammar :a`) must NOT enter grammar mode.
        for header in [
            "grammar:a G do\n    token num { 1 }\nend",
            "grammar:a:i do\n    token num { 1 }\nend",
            "grammar:bogus G do\n    token num { 1 }\nend",
            "grammar :a G do\n    token num { 1 }\nend",
        ] {
            let toks = Lexer::lex(Source::source(header))
                .expect("non-grammar header still lexes as plain tokens")
                .item;
            assert!(
                !toks
                    .iter()
                    .any(|t| matches!(&t.item, Token::Lit(Lit::Regex(_)))),
                "header must not enter grammar mode: {header}"
            );
        }
    }

    #[test]
    fn lex_range_bounds_initial_token_capacity_by_depth() {
        let padding: String = core::iter::repeat_n('a', 262_144).collect();

        // Depth 0 caps initial capacity at 4096 even for large single-comment files.
        let comment_src = format!("; {}\n1", padding);
        let root_tokens = Lexer::lex(Source::source(&comment_src))
            .expect("large comment source must lex cleanly")
            .item;
        assert_eq!(root_tokens.len(), 2); // Newline + Lit(1)
        assert!(
            root_tokens.capacity() <= 4096,
            "root token capacity must be bounded to <= 4096, got {}",
            root_tokens.capacity()
        );

        // Nested interpolation at depth > 0 caps initial capacity at 64.
        let nested_src = Source::source(&comment_src);
        let deep_tokens = Lexer::lex_range(Arc::clone(&nested_src), 0, nested_src.contents.len(), 60)
            .expect("lex_range at depth 60 must succeed");
        assert_eq!(deep_tokens.len(), 2); // Newline + Lit(1)
        assert!(
            deep_tokens.capacity() <= 64,
            "nested token capacity at depth 60 must be bounded to <= 64, got {}",
            deep_tokens.capacity()
        );

        // Valid nested `"${...}"` interpolations wrapping a large comment and literal
        // lex cleanly without quadratic or OOM preallocation.
        let valid_depth = 15usize;
        let mut valid_nested = String::with_capacity(padding.len() + valid_depth * 6 + 16);
        for _ in 0..valid_depth {
            valid_nested.push_str("\"${");
        }
        valid_nested.push_str("; ");
        valid_nested.push_str(&padding);
        valid_nested.push_str("\n1");
        for _ in 0..valid_depth {
            valid_nested.push_str("}\"");
        }
        let nested_ok = Lexer::lex(Source::source(&valid_nested))
            .expect("15-level nested interpolation around large comment must lex cleanly")
            .item;
        assert!(
            nested_ok.capacity() <= 4096,
            "nested interpolation output capacity must stay bounded, got {}",
            nested_ok.capacity()
        );

        // 60-level nested `"${...}"` around a large comment fails cleanly at the
        // scanner depth cap without panic or large preallocation.
        let deep_depth = 60usize;
        let mut deep_nested = String::with_capacity(padding.len() + deep_depth * 6 + 16);
        for _ in 0..deep_depth {
            deep_nested.push_str("\"${");
        }
        deep_nested.push_str("; ");
        deep_nested.push_str(&padding);
        deep_nested.push_str("\n1");
        for _ in 0..deep_depth {
            deep_nested.push_str("}\"");
        }
        assert!(
            Lexer::lex(Source::source(&deep_nested)).is_err(),
            "60-level nested interpolation must fail cleanly at scanner depth bound"
        );

        // Unterminated single-quoted string without backslashes fails cleanly at EOF.
        let unterminated = format!("'{}", padding);
        let err = Lexer::lex(Source::source(&unterminated))
            .expect_err("unterminated single-quoted string must fail");
        assert!(
            format!("{}", err).contains("Unexpected end of source while parsing single-quoted string literal"),
            "unexpected error: {}",
            err
        );
    }
}
