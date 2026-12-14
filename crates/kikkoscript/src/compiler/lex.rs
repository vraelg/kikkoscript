use core::{
    f64,
    iter::{once, Iterator, Peekable},
    str::{Chars, FromStr},
};

use crate::{
    common::{
        lit::Lit,
        rat::Rat,
        regex::{RegexFlags, RegexProgram},
        source::Source,
        span::{Span, Spanned},
    },
    compat::*,
    compiler::syntax::{Note, Syntax},
    construct::token::{Delim, Token, Tokens},
};

const OP_CHARS: &str = "!$%&*+,-./:<=>?@^|~";
const MAX_INTERPOLATION_DEPTH: usize = 64;

macro_rules! RemainingIter {
    () => { Peekable<impl Iterator<Item = char>> };
}

#[derive(Debug)]
pub struct Lexer {
    source: Arc<Source>,
    index: usize,
    end: usize,
    depth: usize,
    tokens: Tokens,
}

impl Lexer {
    // TODO: lexer needs to return all macro declarations
    /// Lexes a source file into a stream of tokens.
    pub fn lex(source: Arc<Source>) -> Result<Spanned<Tokens>, Syntax> {
        let len = source.contents.len();
        let span = Span::new(&source, 0, len);
        let tokens = Self::lex_range(source, 0, len, 0)?;
        Ok(Spanned::new(tokens, span))
    }

    /// Lexes byte slice `start..end` of `source`, preserving exact original
    /// source spans (used recursively for `#{expr}` string interpolation).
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
        let mut lexer = Lexer {
            source,
            index: start,
            end,
            depth,
            tokens: vec![],
        };

        lexer.strip();

        while lexer.index < lexer.end {
            // Check for multi-token interpolated strings, heredocs, and shell
            // quotes before taking a single token, since they expand into a
            // parenthesized token stream whose outer `(` span preserves the
            // opening delimiter for lossless formatting.
            let rest = &lexer.source.contents[lexer.index..lexer.end];
            if rest.starts_with('"') && lexer.string_has_interpolation() {
                lexer.lex_interpolated_string()?;
            } else if rest.starts_with("qq:to/") {
                lexer.lex_interpolated_heredoc()?;
            } else if let Some(open) = match_raku_quote_open(rest) {
                match open.kind {
                    QuoteKind::Raw => {
                        let (tok, len) = lexer.lex_raku_raw_quote(open)?;
                        let sp = Span::new(&lexer.source, lexer.index, len);
                        lexer.tokens.push(Spanned::new(tok, sp));
                        lexer.index += len;
                    }
                    QuoteKind::Interpolated => {
                        lexer.lex_raku_interpolated_quote(open, false)?;
                    }
                    QuoteKind::ShellRaw => {
                        lexer.lex_raku_shell_raw(open)?;
                    }
                    QuoteKind::ShellInterp => {
                        lexer.lex_raku_interpolated_quote(open, true)?;
                    }
                    QuoteKind::Regex => {
                        let (tok, len) = lexer.lex_raku_regex(open)?;
                        let sp = Span::new(&lexer.source, lexer.index, len);
                        lexer.tokens.push(Spanned::new(tok, sp));
                        lexer.index += len;
                    }
                }
            } else {
                let token = lexer.next_token()?;
                lexer.tokens.push(token);
            }
            lexer.strip();
        }

        Ok(lexer.tokens)
    }

    /// Selects a range of a string of length `len` from the
    /// current index position.
    fn grab_from_index(&self, len: usize) -> &str {
        &self.source.contents[self.index..self.index + len]
    }

    /// Returns all characters after the current index
    /// position up to `self.end`.
    fn remaining(&self) -> Chars<'_> {
        self.source.contents[self.index..self.end].chars()
    }

    // TODO: use own index instead of self.index
    fn strip(&mut self) {
        loop {
            let mut remaining = self.remaining().peekable();
            let mut new_index = self.index;
            let old_index = new_index;

            // strip whitespace...
            while let Some(c) = remaining.peek() {
                // ...but don't strip newlines.
                if !c.is_whitespace() || *c == '\n' {
                    break;
                }
                new_index += c.len_utf8();
                remaining.next();
            }

            // Strip single line comment
            if let Some('#') = remaining.next() {
                // the comment `#` length
                new_index += 1;
                // eat comment until the end of the line
                for c in remaining {
                    if c == '\n' {
                        break;
                    }
                    new_index += c.len_utf8();
                }
            }

            // If nothing was stripped, we're done
            self.index = new_index;
            if old_index == new_index {
                break;
            }
        }
    }

    /// Starting at the parser's current index.
    /// consumes characters one at a time according to a
    /// `pred`icate. after the predicate returns false,
    /// the string is passed to a `wrap` function, which
    /// converts the string slice of consumed characters
    /// into a type `T`, and returns that type along
    /// with the number of bytes consumed. (The number
    /// of bytes consumed can be used to advance
    /// `self.index`.)
    fn take_while<T>(
        &self,
        remaining: &mut RemainingIter!(),
        wrap: impl Fn(&str) -> T,
        pred: impl Fn(char) -> bool,
    ) -> (T, usize) {
        let mut len = 0;
        while let Some(n) = remaining.peek() {
            if !pred(*n) {
                break;
            }
            len += n.len_utf8();
            remaining.next();
        }
        let inside = &self.grab_from_index(len);
        (wrap(inside), len)
    }

    /// Decodes a string escape sequence starting immediately after `\` at byte
    /// offset `pos`, returning `(decoded_char, next_byte_pos)`.
    /// Supports `\"`, `\\`, `\#`, `\n`, `\r`, `\t`, `\0`, `\xHH`, and `\u{H...}`.
    fn decode_escape(&self, pos: usize) -> Result<(char, usize), Syntax> {
        self.decode_escape_within(pos, self.end)
    }

    fn decode_escape_within(&self, pos: usize, limit: usize) -> Result<(char, usize), Syntax> {
        if pos >= limit {
            return Err(Syntax::error(
                "Unexpected end of source after `\\` in string literal",
                &Span::point(&self.source, pos),
            ));
        }
        let ch = self.source.contents[pos..limit].chars().next().unwrap();
        let ch_len = ch.len_utf8();
        match ch {
            '"' => Ok(('"', pos + 1)),
            '\\' => Ok(('\\', pos + 1)),
            '#' => Ok(('#', pos + 1)),
            'n' => Ok(('\n', pos + 1)),
            'r' => Ok(('\r', pos + 1)),
            't' => Ok(('\t', pos + 1)),
            '0' => Ok(('\0', pos + 1)),
            'x' => {
                let hex_start = pos + 1;
                let hex_end = hex_start.saturating_add(2);
                if hex_end > limit || !self.source.contents.is_char_boundary(hex_end) {
                    return Err(Syntax::error(
                        "Expected 2 hexadecimal digits after `\\x` escape",
                        &Span::new(
                            &self.source,
                            pos.saturating_sub(1),
                            limit - pos.saturating_sub(1),
                        ),
                    ));
                }
                let hex = &self.source.contents[hex_start..hex_end];
                let byte = u8::from_str_radix(hex, 16).map_err(|_| {
                    Syntax::error(
                        &format!("Invalid hexadecimal escape `\\x{}`", hex),
                        &Span::new(&self.source, pos.saturating_sub(1), 4),
                    )
                })?;
                Ok((char::from(byte), hex_end))
            }
            'u' => {
                let brace_pos = pos + 1;
                if brace_pos >= limit || !self.source.contents[brace_pos..limit].starts_with('{') {
                    return Err(Syntax::error(
                        "Expected `{...}` after `\\u` Unicode escape (e.g. `\\u{1F600}`)",
                        &Span::new(&self.source, pos.saturating_sub(1), 2),
                    ));
                }
                let hex_start = brace_pos + 1;
                let rest = &self.source.contents[hex_start..limit];
                let Some(close_rel) = rest.find('}') else {
                    return Err(Syntax::error(
                        "Unclosed `\\u{...}` Unicode escape in string literal",
                        &Span::new(&self.source, pos.saturating_sub(1), 3),
                    ));
                };
                let hex = &rest[..close_rel];
                if hex.is_empty() || hex.len() > 6 || !hex.chars().all(|c| c.is_ascii_hexdigit()) {
                    return Err(Syntax::error(
                        &format!(
                            "Invalid Unicode escape `\\u{{{}}}` (expected 1 to 6 hex digits)",
                            hex
                        ),
                        &Span::new(&self.source, pos.saturating_sub(1), 4 + close_rel),
                    ));
                }
                let code = u32::from_str_radix(hex, 16).unwrap();
                let decoded = char::from_u32(code).ok_or_else(|| {
                    Syntax::error(
                        &format!("Invalid Unicode scalar value `\\u{{{}}}`", hex),
                        &Span::new(&self.source, pos.saturating_sub(1), 4 + close_rel),
                    )
                })?;
                Ok((decoded, hex_start + close_rel + 1))
            }
            o => Err(Syntax::error_with_note(
                &format!("Unknown escape code `\\{}` in string literal", o),
                Note::new_with_hint(
                    "To include a single backslash `\\`, escape it first: `\\\\`",
                    &Span::new(&self.source, pos, ch_len),
                ),
            )),
        }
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
    /// Performs zero interpolation (`#{...}` is kept verbatim) and recognizes
    /// only the minimal escapes `\'` (literal `'`) and `\\` (literal `\`);
    /// every other backslash sequence (such as `\n`, `\t`, `\d`, or Windows
    /// paths) is preserved literally.
    fn single_quoted_string(&self) -> Result<(Token, usize), Syntax> {
        let mut pos = self.index + 1; // skip opening '\''
        let mut string = String::new();
        let bytes = self.source.contents.as_bytes();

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

    /// Lookahead check for whether the string literal starting at `self.index`
    /// contains an unescaped `#{` interpolation splice.
    fn string_has_interpolation(&self) -> bool {
        let slice = &self.source.contents[self.index..self.end];
        let mut chars = slice.chars().peekable();
        if chars.next() != Some('"') {
            return false;
        }
        let mut escape = false;
        while let Some(c) = chars.next() {
            if escape {
                escape = false;
            } else if c == '\\' {
                escape = true;
            } else if c == '"' {
                return false;
            } else if c == '#' && chars.peek() == Some(&'{') {
                return true;
            }
        }
        false
    }

    /// Parses a `#{expr}` or custom-delimiter `#{= expr =}` / `#{== expr ==}`
    /// interpolation splice starting at `splice_start` within `limit`, emitting
    /// `+ (to-string (<inner_tokens>))` (or `+ (__shell-quote (to-string (<inner_tokens>)))`
    /// when `shell_quote` is `true` inside `qqx{...}`), and returning the byte
    /// offset immediately after the closing delimiter.
    fn lex_interpolation_splice(
        &mut self,
        splice_start: usize,
        limit: usize,
        part_count: &mut usize,
    ) -> Result<usize, Syntax> {
        self.lex_interpolation_splice_mode(splice_start, limit, part_count, false)
    }

    fn lex_interpolation_splice_mode(
        &mut self,
        splice_start: usize,
        limit: usize,
        part_count: &mut usize,
        shell_quote: bool,
    ) -> Result<usize, Syntax> {
        let (expr_start, expr_end, after_close) =
            match find_interpolation_close(&self.source.contents, splice_start, limit) {
                Ok(triple) => triple,
                Err((eq_count, open_len)) => {
                    if eq_count == 0 {
                        return Err(Syntax::error(
                            "Unclosed `#{...}` interpolation inside string literal",
                            &Span::new(&self.source, splice_start, open_len),
                        ));
                    } else {
                        let eqs: String = core::iter::repeat('=').take(eq_count).collect();
                        return Err(Syntax::error(
                            &format!(
                                "Unclosed `#{{{} ... {}}}` interpolation inside string literal",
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
                "Empty `#{}` interpolation inside string literal",
                &Span::new(&self.source, splice_start, after_close - splice_start),
            ));
        }

        let inner_tokens =
            Self::lex_range(Arc::clone(&self.source), expr_start, expr_end, self.depth + 1)?;
        if *part_count > 0 {
            self.tokens
                .push(Spanned::new(Token::Op("+".to_string()), expr_span.clone()));
        }
        if shell_quote {
            self.tokens
                .push(Spanned::new(Token::Open(Delim::Paren), expr_span.clone()));
            self.tokens.push(Spanned::new(
                Token::Iden("__shell-quote".to_string()),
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
            .push(Spanned::new(Token::Close(Delim::Paren), expr_span.clone()));
        if shell_quote {
            self.tokens
                .push(Spanned::new(Token::Close(Delim::Paren), expr_span));
        }
        *part_count += 1;

        Ok(after_close)
    }

    /// Lexes an interpolated string literal `"prefix #{expr} suffix"` (or
    /// custom-delimiter `"prefix #{= expr =} suffix"`) directly into a
    /// parenthesized concatenation token stream:
    /// `("prefix " + (to-string (expr)) + " suffix")`.
    fn lex_interpolated_string(&mut self) -> Result<(), Syntax> {
        let start_idx = self.index;
        let open_span = Span::new(&self.source, start_idx, 1);
        self.tokens
            .push(Spanned::new(Token::Open(Delim::Paren), open_span));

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
                if part_count == 0 {
                    let sp = Span::new(&self.source, start_idx, pos + 1 - start_idx);
                    self.tokens
                        .push(Spanned::new(Token::Lit(Lit::String(String::new())), sp));
                }
                let close_span = Span::new(&self.source, pos, 1);
                self.tokens
                    .push(Spanned::new(Token::Close(Delim::Paren), close_span));
                self.index = pos + 1;
                return Ok(());
            }

            if ch == '#' && self.source.contents[pos + 1..self.end].starts_with('{') {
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
            tokens.push(Spanned::new(Token::Op("+".to_string()), sp.clone()));
        }
        tokens.push(Spanned::new(
            Token::Lit(Lit::String(core::mem::take(buf))),
            sp,
        ));
        *parts += 1;
    }

    /// Parses the shared header and closing line of a Raku-style indented heredoc
    /// (`q:to/DELIM/` or `qq:to/DELIM/`), returning:
    /// `(header_len, body_abs_start, body_abs_end, close_end_rel, indent_slice)`.
    fn scan_heredoc_bounds(
        &self,
        prefix: &str,
    ) -> Result<(usize, usize, usize, usize, String), Syntax> {
        let rest = &self.source.contents[self.index..self.end];
        debug_assert!(rest.starts_with(prefix));

        let after_prefix = &rest[prefix.len()..];
        let Some(slash_off) = after_prefix.find('/') else {
            return Err(Syntax::error(
                &format!("Expected closing `/` in heredoc header `{}DELIM/`", prefix),
                &Span::new(&self.source, self.index, prefix.len()),
            ));
        };
        let delim = &after_prefix[..slash_off];
        if delim.is_empty() || delim.contains('\n') || delim.chars().any(char::is_whitespace) {
            return Err(Syntax::error(
                &format!(
                    "Heredoc delimiter in `{}DELIM/` must be a non-empty single-line word",
                    prefix
                ),
                &Span::new(&self.source, self.index, prefix.len() + slash_off + 1),
            ));
        }

        let header_len = prefix.len() + slash_off + 1;
        let mut cursor = header_len;
        while cursor < rest.len() {
            let b = rest.as_bytes()[cursor];
            if b == b' ' || b == b'\t' || b == b'\r' {
                cursor += 1;
            } else if b == b'\n' {
                cursor += 1;
                break;
            } else {
                return Err(Syntax::error(
                    &format!("Unexpected characters after `{}DELIM/` before newline", prefix),
                    &Span::point(&self.source, self.index + cursor),
                ));
            }
        }

        let body_start = cursor;
        let interpolated = prefix.starts_with("qq");
        if !interpolated {
            while cursor <= rest.len() {
                let line_start = cursor;
                let (line_end, next_cursor) = match rest[line_start..].find('\n') {
                    Some(off) => (line_start + off, line_start + off + 1),
                    None => (rest.len(), rest.len() + 1),
                };
                let raw_line = rest[line_start..line_end]
                    .strip_suffix('\r')
                    .unwrap_or(&rest[line_start..line_end]);
                let trimmed_start = raw_line.trim_start_matches([' ', '\t']);
                if trimmed_start.trim_end_matches([' ', '\t']) == delim {
                    let indent_len = raw_line.len() - trimmed_start.len();
                    let indent = raw_line[..indent_len].to_string();
                    return Ok((
                        header_len,
                        self.index + body_start,
                        self.index + line_start,
                        line_end,
                        indent,
                    ));
                }
                if next_cursor > rest.len() {
                    break;
                }
                cursor = next_cursor;
            }
        } else {
            // Interpolated heredoc (`qq:to/DELIM/`): skip over escapes and
            // `#{...}` / `#{= ... =}` splices (including multi-line splices) so
            // a line matching `DELIM` inside an interpolation expression never
            // terminates the heredoc early.
            let bytes = rest.as_bytes();
            let mut pos = body_start;
            let mut at_line_start = true;
            while pos <= bytes.len() {
                if at_line_start {
                    let line_start = pos;
                    let line_end = match rest[line_start..].find('\n') {
                        Some(off) => line_start + off,
                        None => rest.len(),
                    };
                    let raw_line = rest[line_start..line_end]
                        .strip_suffix('\r')
                        .unwrap_or(&rest[line_start..line_end]);
                    let trimmed_start = raw_line.trim_start_matches([' ', '\t']);
                    if trimmed_start.trim_end_matches([' ', '\t']) == delim {
                        let indent_len = raw_line.len() - trimmed_start.len();
                        let indent = raw_line[..indent_len].to_string();
                        return Ok((
                            header_len,
                            self.index + body_start,
                            self.index + line_start,
                            line_end,
                            indent,
                        ));
                    }
                    at_line_start = false;
                }
                if pos >= bytes.len() {
                    break;
                }
                let b = bytes[pos];
                if b == b'\\' {
                    pos = (pos + 1).min(bytes.len());
                    if pos < bytes.len() {
                        let c = rest[pos..].chars().next().unwrap();
                        if c == '\n' {
                            at_line_start = true;
                        }
                        pos += c.len_utf8();
                    }
                } else if b == b'#' && pos + 1 < bytes.len() && bytes[pos + 1] == b'{' {
                    match find_interpolation_close(rest, pos, rest.len()) {
                        Ok((_, _, after_close)) => {
                            pos = after_close;
                        }
                        Err((eq_count, open_len)) => {
                            if eq_count == 0 {
                                return Err(Syntax::error(
                                    "Unclosed `#{...}` interpolation inside heredoc",
                                    &Span::new(&self.source, self.index + pos, open_len),
                                ));
                            } else {
                                let eqs: String = core::iter::repeat('=').take(eq_count).collect();
                                return Err(Syntax::error(
                                    &format!(
                                        "Unclosed `#{{{} ... {}}}` interpolation inside heredoc",
                                        eqs, eqs
                                    ),
                                    &Span::new(&self.source, self.index + pos, open_len),
                                ));
                            }
                        }
                    }
                } else if b == b'\n' {
                    pos += 1;
                    at_line_start = true;
                } else {
                    let c = rest[pos..].chars().next().unwrap();
                    pos += c.len_utf8();
                }
            }
        }

        Err(Syntax::error(
            &format!("Unterminated heredoc: expected closing `{}` line", delim),
            &Span::new(&self.source, self.index, header_len),
        ))
    }

    /// Lexes a Raku-style raw indented heredoc (`q:to/END/\n    ...\n    END`).
    ///
    /// Strips the closing delimiter's exact leading whitespace prefix from
    /// every body line while preserving relative indentation and raw content.
    fn lex_heredoc(&self) -> Result<(Token, usize), Syntax> {
        let (_, body_start, body_end, close_end_rel, indent) =
            self.scan_heredoc_bounds("q:to/")?;
        let body = &self.source.contents[body_start..body_end];
        let mut raw_lines: Vec<&str> = Vec::new();
        let mut pos = 0;
        while pos < body.len() {
            let (line_end, next_pos) = match body[pos..].find('\n') {
                Some(off) => (pos + off, pos + off + 1),
                None => (body.len(), body.len()),
            };
            let raw_line = body[pos..line_end]
                .strip_suffix('\r')
                .unwrap_or(&body[pos..line_end]);
            raw_lines.push(raw_line);
            pos = next_pos;
        }
        let mut dedented = Vec::with_capacity(raw_lines.len());
        for body_line in raw_lines {
            dedented.push(strip_heredoc_indent(body_line, &indent));
        }
        Ok((Token::Lit(Lit::String(dedented.join("\n"))), close_end_rel))
    }

    /// Lexes a Raku-style interpolated indented heredoc (`qq:to/END/\n    ...\n    END`).
    ///
    /// Strips the closing delimiter's leading indentation, evaluates escapes and
    /// recursive `#{expr}` / `#{= expr =}` interpolations, and preserves exact
    /// source spans for diagnostics and formatting.
    fn lex_interpolated_heredoc(&mut self) -> Result<(), Syntax> {
        let start_idx = self.index;
        let (header_len, body_start, body_end, close_end_rel, indent) =
            self.scan_heredoc_bounds("qq:to/")?;
        let close_abs = start_idx + close_end_rel;

        // Strip trailing newline immediately preceding the closing delimiter line.
        let mut content_end = body_end;
        if content_end > body_start && self.source.contents.as_bytes()[content_end - 1] == b'\n' {
            content_end -= 1;
            if content_end > body_start
                && self.source.contents.as_bytes()[content_end - 1] == b'\r'
            {
                content_end -= 1;
            }
        }

        let open_span = Span::new(&self.source, start_idx, header_len);
        self.tokens
            .push(Spanned::new(Token::Open(Delim::Paren), open_span));

        let mut pos = body_start;
        let mut at_line_start = true;
        let mut lit_buf = String::new();
        let mut lit_start = pos;
        let mut part_count = 0usize;

        while pos < content_end {
            if at_line_start {
                at_line_start = false;
                let rest_line = &self.source.contents[pos..content_end];
                let mut matched = 0usize;
                for (a, b) in rest_line.bytes().zip(indent.bytes()) {
                    if a == b {
                        matched += 1;
                    } else {
                        break;
                    }
                }
                pos += matched;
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

            if ch == '#' && self.source.contents[pos + 1..content_end].starts_with('{') {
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
        if part_count == 0 {
            let sp = Span::new(&self.source, start_idx, close_abs - start_idx);
            self.tokens
                .push(Spanned::new(Token::Lit(Lit::String(String::new())), sp));
        }

        let close_span = Span::new(&self.source, close_abs.saturating_sub(1), 1);
        self.tokens
            .push(Spanned::new(Token::Close(Delim::Paren), close_span));
        self.index = close_abs;
        Ok(())
    }

    /// Lexes a Raku-style raw quote (`q{...}`, `q(...)`, `q<...>`, or custom
    /// arbitrary-delimiter `q{={...}=}`, `q{=={...}==}`). For custom `{=...={`
    /// delimiters, skips a single immediate leading newline after the opener.
    fn lex_raku_raw_quote(&self, open: QuoteOpen) -> Result<(Token, usize), Syntax> {
        let mut body_start = self.index + open.open_len;
        let Some((body_end, close_end)) =
            find_raku_quote_close(&self.source.contents, body_start, self.end, open)
        else {
            return Err(Syntax::error(
                &format!(
                    "Unterminated raw quote: expected closing `{}`",
                    open.closing_display()
                ),
                &Span::new(&self.source, self.index, open.open_len),
            ));
        };
        if matches!(open.delim, QuoteDelim::CustomBrace { .. }) && body_start < body_end {
            if self.source.contents[body_start..body_end].starts_with("\r\n") {
                body_start += 2;
            } else if self.source.contents.as_bytes()[body_start] == b'\n' {
                body_start += 1;
            }
        }
        let content = self.source.contents[body_start..body_end].replace("\r\n", "\n");
        Ok((Token::Lit(Lit::String(content)), close_end - self.index))
    }

    /// Lexes and pre-compiles a Raku-style regular expression (`rx{...}`,
    /// `rx:i:r:s{...}`, `rx(...)`, `rx<...>`, `rx{={...}=}`) into an immutable
    /// `Lit::Regex` constant, reporting syntax errors at compile time.
    fn lex_raku_regex(&self, open: QuoteOpen) -> Result<(Token, usize), Syntax> {
        let mut body_start = self.index + open.open_len;
        let Some((body_end, close_end)) =
            find_raku_quote_close(&self.source.contents, body_start, self.end, open)
        else {
            return Err(Syntax::error(
                &format!(
                    "Unterminated regex quote: expected closing `{}`",
                    open.closing_display()
                ),
                &Span::new(&self.source, self.index, open.open_len),
            ));
        };
        let adverbs_start = self.index + 2; // right after "rx"
        let delim_open_len = match open.delim {
            QuoteDelim::Balanced { .. } => 1,
            QuoteDelim::CustomBrace { eq_count } => eq_count + 2,
        };
        let adverbs_end = self.index + open.open_len - delim_open_len;
        let adverbs_str = &self.source.contents[adverbs_start..adverbs_end];
        let flags = RegexFlags::parse_adverbs(adverbs_str).map_err(|msg| {
            Syntax::error(
                &msg,
                &Span::new(&self.source, self.index, open.open_len),
            )
        })?;
        if matches!(open.delim, QuoteDelim::CustomBrace { .. }) && body_start < body_end {
            if self.source.contents[body_start..body_end].starts_with("\r\n") {
                body_start += 2;
            } else if self.source.contents.as_bytes()[body_start] == b'\n' {
                body_start += 1;
            }
        }
        let pattern = self.source.contents[body_start..body_end].replace("\r\n", "\n");
        let compiled = RegexProgram::compile(&pattern, flags).map_err(|msg| {
            Syntax::error(
                &format!("Invalid regex pattern: {}", msg),
                &Span::new(&self.source, self.index, close_end - self.index),
            )
        })?;
        Ok((Token::Lit(Lit::Regex(Arc::new(compiled))), close_end - self.index))
    }

    /// Lexes a raw capability-gated shell quote (`qx{...}`, `qx(...)`, `qx<...>`,
    /// `qx{={...}=}`) desugaring cleanly into `(Exec-Shell "<raw>")`.
    fn lex_raku_shell_raw(&mut self, open: QuoteOpen) -> Result<(), Syntax> {
        let start_idx = self.index;
        let mut body_start = start_idx + open.open_len;
        let Some((body_end, close_end)) =
            find_raku_quote_close(&self.source.contents, body_start, self.end, open)
        else {
            return Err(Syntax::error(
                &format!(
                    "Unterminated shell quote: expected closing `{}`",
                    open.closing_display()
                ),
                &Span::new(&self.source, start_idx, open.open_len),
            ));
        };
        if matches!(open.delim, QuoteDelim::CustomBrace { .. }) && body_start < body_end {
            if self.source.contents[body_start..body_end].starts_with("\r\n") {
                body_start += 2;
            } else if self.source.contents.as_bytes()[body_start] == b'\n' {
                body_start += 1;
            }
        }
        let content = self.source.contents[body_start..body_end].replace("\r\n", "\n");
        let open_span = Span::new(&self.source, start_idx, open.open_len);
        let body_span = Span::new(&self.source, body_start, body_end.saturating_sub(body_start));
        let close_span = Span::new(&self.source, close_end - open.close_len, open.close_len);
        self.tokens
            .push(Spanned::new(Token::Open(Delim::Paren), open_span.clone()));
        self.tokens
            .push(Spanned::new(Token::Label("Exec-Shell".to_string()), open_span));
        self.tokens
            .push(Spanned::new(Token::Lit(Lit::String(content)), body_span));
        self.tokens
            .push(Spanned::new(Token::Close(Delim::Paren), close_span));
        self.index = close_end;
        Ok(())
    }

    /// Lexes a Raku-style interpolated quote (`qq{...}`, `qq(...)`, `qq<...>`,
    /// `qq{={...}=}`) or interpolated shell quote (`qqx{...}`, `qqx{={...}=}`).
    /// When `is_shell` is `true`, wraps the expanded string in `(Exec-Shell (...))`
    /// and automatically POSIX-single-quotes every interpolated value via
    /// `__shell-quote` to prevent shell injection.
    fn lex_raku_interpolated_quote(
        &mut self,
        open: QuoteOpen,
        is_shell: bool,
    ) -> Result<(), Syntax> {
        let start_idx = self.index;
        let mut body_start = start_idx + open.open_len;
        let Some((body_end, close_end)) =
            find_raku_quote_close(&self.source.contents, body_start, self.end, open)
        else {
            return Err(Syntax::error(
                &format!(
                    "Unterminated interpolated quote: expected closing `{}`",
                    open.closing_display()
                ),
                &Span::new(&self.source, start_idx, open.open_len),
            ));
        };
        if matches!(open.delim, QuoteDelim::CustomBrace { .. }) && body_start < body_end {
            if self.source.contents[body_start..body_end].starts_with("\r\n") {
                body_start += 2;
            } else if self.source.contents.as_bytes()[body_start] == b'\n' {
                body_start += 1;
            }
        }

        let open_span = Span::new(&self.source, start_idx, open.open_len);
        let close_span = Span::new(&self.source, close_end - open.close_len, open.close_len);
        self.tokens
            .push(Spanned::new(Token::Open(Delim::Paren), open_span.clone()));
        if is_shell {
            self.tokens.push(Spanned::new(
                Token::Label("Exec-Shell".to_string()),
                open_span.clone(),
            ));
            self.tokens
                .push(Spanned::new(Token::Open(Delim::Paren), open_span));
        }

        let mut pos = body_start;
        let mut lit_buf = String::new();
        let mut lit_start = pos;
        let mut part_count = 0usize;

        while pos < body_end {
            let ch = self.source.contents[pos..body_end].chars().next().unwrap();
            let ch_len = ch.len_utf8();

            if ch == '\r'
                && pos + 1 < body_end
                && self.source.contents.as_bytes()[pos + 1] == b'\n'
            {
                lit_buf.push('\n');
                pos += 2;
                continue;
            }
            if ch == '\\' {
                // Allow escaping the closing delimiter inside balanced `qq{}` / `qq()` / `qq<>`.
                if let QuoteDelim::Balanced { open: ob, close: cb } = open.delim {
                    if pos + 1 < body_end {
                        let next_b = self.source.contents.as_bytes()[pos + 1];
                        if next_b == ob || next_b == cb {
                            lit_buf.push(next_b as char);
                            pos += 2;
                            continue;
                        }
                    }
                }
                let (unescaped, next_pos) = self.decode_escape_within(pos + 1, body_end)?;
                lit_buf.push(unescaped);
                pos = next_pos;
                continue;
            }
            if ch == '#' && self.source.contents[pos + 1..body_end].starts_with('{') {
                Self::push_lit_part(
                    &mut self.tokens,
                    &self.source,
                    &mut lit_buf,
                    lit_start,
                    pos,
                    &mut part_count,
                );
                pos = self.lex_interpolation_splice_mode(pos, body_end, &mut part_count, is_shell)?;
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
            body_end,
            &mut part_count,
        );
        if part_count == 0 {
            let sp = Span::new(&self.source, start_idx, close_end - start_idx);
            self.tokens
                .push(Spanned::new(Token::Lit(Lit::String(String::new())), sp));
        }

        if is_shell {
            self.tokens
                .push(Spanned::new(Token::Close(Delim::Paren), close_span.clone()));
        }
        self.tokens
            .push(Spanned::new(Token::Close(Delim::Paren), close_span));
        self.index = close_end;
        Ok(())
    }

    /// Must start with two-byte prefix `0?`, where `?`
    /// indicates radix.
    fn integer_literal(
        &self,
        radix: u32,
        mut remaining: RemainingIter!(),
    ) -> Result<(Token, usize), Syntax> {
        let digits_len = self
            .take_while(&mut remaining, |_| (), |n| n.is_digit(radix))
            .1;
        let len = 2 + digits_len;
        if digits_len == 0 {
            return Err(Syntax::error(
                "Expected digits after integer radix prefix",
                &Span::new(&self.source, self.index, len),
            ));
        }

        let integer = i64::from_str_radix(&self.grab_from_index(len)[2..], radix).map_err(|_| {
            Syntax::error(
                "Integer literal too large to fit in a signed 64-bit integer",
                // + 2 chars to take the `0?` into account
                &Span::new(&self.source, self.index, len),
            )
        });

        Ok((Token::Lit(Lit::Integer(integer?)), len))
    }

    fn radix_literal(
        &self,
        n: char,
        // remaining does not lead with `n`
        remaining: RemainingIter!(),
    ) -> Result<(Token, usize), Syntax> {
        // TODO: figure out something more elegant than this += 2 -=
        // 2 ordeal
        match n {
            'b' => self.integer_literal(2, remaining),
            'o' => self.integer_literal(8, remaining), // Octal
            // Decimal, for kicks
            'd' => self.integer_literal(10, remaining),
            'x' => self.integer_literal(16, remaining),
            // Decimal literal with a leading zero
            _ => {
                // rebuild the iterator, ugh
                let remaining = once('0').chain(once(n)).chain(remaining);
                self.decimal_literal(remaining.peekable())
            }
        }
    }

    fn decimal_literal(&self, mut remaining: RemainingIter!()) -> Result<(Token, usize), Syntax> {
        let mut len = self
            .take_while(&mut remaining, |_| (), |n| n.is_digit(10))
            .1;

        let mut has_dot = false;
        let mut has_exp = false;

        // Optional decimal fraction (not `..` range and not `.field` access)
        if matches!(remaining.peek(), Some(&'.')) {
            let after_dot = &self.source.contents[self.index + len + 1..self.end];
            let next_after_dot = after_dot.chars().next();
            if !matches!(next_after_dot, Some('.') | Some('_'))
                && !next_after_dot.is_some_and(|c| c.is_alphabetic())
            {
                remaining.next(); // consume '.'
                len += 1;
                len += self
                    .take_while(&mut remaining, |_| (), |n| n.is_digit(10))
                    .1;
                has_dot = true;
            }
        }

        // Optional scientific notation exponent (`e`/`E` with optional `+`/`-` and digits)
        if matches!(remaining.peek(), Some(&'e') | Some(&'E')) {
            remaining.next();
            len += 1;
            if matches!(remaining.peek(), Some(&'+') | Some(&'-')) {
                remaining.next();
                len += 1;
            }
            let exp_digits = self
                .take_while(&mut remaining, |_| (), |n| n.is_digit(10))
                .1;
            if exp_digits == 0 {
                return Err(Syntax::error(
                    "Expected exponent digits in floating-point literal",
                    &Span::new(&self.source, self.index, len),
                ));
            }
            len += exp_digits;
            has_exp = true;
        }

        let raw = self.grab_from_index(len);
        if has_exp {
            let float = f64::from_str(raw).ok().filter(|f| f.is_finite()).ok_or_else(|| {
                Syntax::error(
                    "Float literal does not fit in a finite 64-bit floating-point number",
                    &Span::new(&self.source, self.index, len),
                )
            })?;
            Ok((Token::Lit(Lit::Float(float)), len))
        } else if has_dot {
            let float = f64::from_str(raw).ok().filter(|f| f.is_finite()).ok_or_else(|| {
                Syntax::error(
                    "Decimal literal does not fit in a finite 64-bit floating-point number",
                    &Span::new(&self.source, self.index, len),
                )
            })?;
            match Rat::from_decimal_str(raw) {
                Ok(rat) => Ok((Token::Lit(Lit::decimal(rat, float)), len)),
                Err(_) => Ok((Token::Lit(Lit::Float(float)), len)),
            }
        } else {
            let integer = i64::from_str(raw).map_err(|_| {
                Syntax::error(
                    "Decimal literal too large to fit in a signed 64-bit integer",
                    &Span::new(&self.source, self.index, len),
                )
            })?;
            Ok((Token::Lit(Lit::Integer(integer)), len))
        }
    }

    /// Consumes a kebab-case identifier or nominal label starting with `first`.
    ///
    /// Internal hyphens (`-`) continue the identifier only when immediately
    /// followed by an alphanumeric character, so `my-var`, `utf-8`, and
    /// `Not-Found` lex as single tokens while `a - b`, `x->y`, `foo--`, and
    /// trailing `foo-` leave `-` / `->` as operators.
    fn take_ident_len(&self, first: char) -> usize {
        let mut len = first.len_utf8();
        let mut chars = self.source.contents[self.index + len..self.end]
            .chars()
            .peekable();
        while let Some(&ch) = chars.peek() {
            if ch.is_alphanumeric() || ch == '_' {
                chars.next();
                len += ch.len_utf8();
            } else if ch == '-' {
                let mut lookahead = chars.clone();
                lookahead.next(); // skip '-'
                if lookahead.peek().is_some_and(|next| next.is_alphanumeric()) {
                    chars.next();
                    len += 1;
                } else {
                    break;
                }
            } else {
                break;
            }
        }
        len
    }

    /// Parses the next token.
    /// Expects all whitespace and comments to be stripped.
    fn next_token(&mut self) -> Result<Spanned<Token>, Syntax> {
        let mut remaining = self.remaining().peekable();

        let (token, len) = match remaining.next().unwrap() {
            // Explicit hard statement separator `;` (never merges across lines)
            ';' => (Token::Semi, 1),

            // Soft newline separator
            '\n' => self.take_while(
                &mut once('\n').chain(remaining).peekable(),
                |_| Token::Sep,
                |n| n.is_whitespace()
            ),

            // the unit type, `()`
            '(' if Some(')') == remaining.next() => {
                (Token::Lit(Lit::Unit), 2)
            },

            // Grouping
            '(' => (Token::Open(Delim::Paren), 1),
            '{' => (Token::Open(Delim::Curly), 1),
            '[' => (Token::Open(Delim::Square), 1),
            ')' => (Token::Close(Delim::Paren), 1),
            '}' => (Token::Close(Delim::Curly), 1),
            ']' => (Token::Close(Delim::Square), 1),

            // Raku-style raw indented heredoc (`q:to/END/\n...\nEND`)
            'q' if self.source.contents[self.index..self.end].starts_with("q:to/") => {
                self.lex_heredoc()?
            }

            // Label (supports PascalCase and kebab-case, e.g. `Some`, `Zero-Div`)
            c if c.is_alphabetic() && c.is_uppercase() => {
                let len = self.take_ident_len(c);
                let text = self.grab_from_index(len);
                let tok = match text {
                    // TODO: In the future, booleans in prelude as ADTs
                    "True" => Token::Lit(Lit::Boolean(true)),
                    "False" => Token::Lit(Lit::Boolean(false)),
                    _ => Token::Label(text.to_string()),
                };
                (tok, len)
            },

            // Iden (supports snake_case and kebab-case, e.g. `my-var`, `utf-8`)
            c if c.is_alphabetic() || c == '_' => {
                let len = self.take_ident_len(c);
                let text = self.grab_from_index(len);
                (Token::Iden(text.to_string()), len)
            },

            // Number literal:
            // Integer: 28173908, etc.
            // Radix:   0b1011001011, 0xFF, etc.
            // Float:   420.69, 0.0, etc.
            c @ '0'..='9' => {
                if c == '0' {
                    if let Some(n) = remaining.next() {
                        // Potentially integers in other radixes
                        self.radix_literal(n, remaining)?
                    } else {
                        // End of source, must be just `0`
                        (Token::Lit(Lit::Integer(0)), 1)
                    }
                } else {
                    // parse decimal literal
                    // this could be an integer
                    // but also a floating point number
                    self.decimal_literal(once(c).chain(remaining).peekable())?
                }
            }

            // String (double-quoted with escapes/interpolation, or Raku single-quoted)
            '"' => self.string()?,
            '\'' => self.single_quoted_string()?,

            // TODO: choose characters for operator set
            // don't have both a list and `is_ascii_punctuation`
            // Op
            c if OP_CHARS.contains(c) => {
                self.take_while(
                    &mut once(c).chain(remaining).peekable(),
                    |s| Token::Op(s.to_string()),
                    |n| OP_CHARS.contains(n),
                )
            },

            // Unrecognized char
            unknown => return Err(Syntax::error(
                &format!(
                    "Hmm... The character `{}` is not recognized in this context - check for encoding issues or typos",
                    unknown,
                ),
                &Span::point(&self.source, self.index),
            )),
        };

        let spanned = Spanned::new(token, Span::new(&self.source, self.index, len));

        self.index += len;
        Ok(spanned)
    }
}

/// Quoting mode for Raku-inspired `q` / `qq` / `qx` / `qqx` / `rx` forms.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuoteKind {
    Raw,
    Interpolated,
    ShellRaw,
    ShellInterp,
    Regex,
}

impl QuoteKind {
    pub fn is_interpolated(self) -> bool {
        matches!(self, QuoteKind::Interpolated | QuoteKind::ShellInterp)
    }
}

/// Opening/closing delimiter style for Raku-inspired quoting forms.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuoteDelim {
    /// Balanced single-character delimiters: `{...}`, `(...)`, `<...>`.
    Balanced { open: u8, close: u8 },
    /// Arbitrary `=`-delimited braces congruent with `#{= expr =}`:
    /// `{={...}=}`, `{=={...}==}`, etc.
    CustomBrace { eq_count: usize },
}

/// Parsed Raku-style quote opening header.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct QuoteOpen {
    pub kind: QuoteKind,
    pub delim: QuoteDelim,
    pub open_len: usize,
    pub close_len: usize,
}

impl QuoteOpen {
    pub fn closing_display(self) -> String {
        match self.delim {
            QuoteDelim::Balanced { close, .. } => (close as char).to_string(),
            QuoteDelim::CustomBrace { eq_count } => {
                let mut out = String::with_capacity(eq_count + 2);
                out.push('}');
                for _ in 0..eq_count {
                    out.push('=');
                }
                out.push('}');
                out
            }
        }
    }
}

/// Checks whether `s` begins a Raku-style quoting form (`q{...}`, `q(...)`,
/// `q<...>`, `q{={...}=}`, `qq{...}`, `qx{...}`, `qqx{...}`, `rx{...}`,
/// `rx:i:r:s:a{...}`, etc.).
pub fn match_raku_quote_open(s: &str) -> Option<QuoteOpen> {
    let (kind, mut prefix_len) = if s.starts_with("qqx") {
        (QuoteKind::ShellInterp, 3usize)
    } else if s.starts_with("qq") {
        (QuoteKind::Interpolated, 2usize)
    } else if s.starts_with("qx") {
        (QuoteKind::ShellRaw, 2usize)
    } else if s.starts_with("rx") {
        (QuoteKind::Regex, 2usize)
    } else if s.starts_with('q') {
        (QuoteKind::Raw, 1usize)
    } else {
        return None;
    };

    let bytes = s.as_bytes();
    // Allow optional Raku adverbs (`:i`, `:r`, `:s`, `:a`, `:rule`, `:token`, ...) on `rx`.
    if kind == QuoteKind::Regex {
        while prefix_len < bytes.len() && bytes[prefix_len] == b':' {
            let mut j = prefix_len + 1;
            while j < bytes.len() && bytes[j].is_ascii_alphabetic() {
                j += 1;
            }
            if j == prefix_len + 1 {
                return None;
            }
            prefix_len = j;
        }
    }

    if prefix_len >= bytes.len() {
        return None;
    }

    match bytes[prefix_len] {
        b'{' => {
            // Check for `{=...={` custom delimiter (`eq_count >= 1`).
            let mut i = prefix_len + 1;
            let mut eq_count = 0usize;
            while i < bytes.len() && bytes[i] == b'=' {
                eq_count += 1;
                i += 1;
            }
            if eq_count >= 1 && i < bytes.len() && bytes[i] == b'{' {
                Some(QuoteOpen {
                    kind,
                    delim: QuoteDelim::CustomBrace { eq_count },
                    open_len: i + 1,
                    close_len: eq_count + 2,
                })
            } else {
                Some(QuoteOpen {
                    kind,
                    delim: QuoteDelim::Balanced {
                        open: b'{',
                        close: b'}',
                    },
                    open_len: prefix_len + 1,
                    close_len: 1,
                })
            }
        }
        b'(' => Some(QuoteOpen {
            kind,
            delim: QuoteDelim::Balanced {
                open: b'(',
                close: b')',
            },
            open_len: prefix_len + 1,
            close_len: 1,
        }),
        b'<' => Some(QuoteOpen {
            kind,
            delim: QuoteDelim::Balanced {
                open: b'<',
                close: b'>',
            },
            open_len: prefix_len + 1,
            close_len: 1,
        }),
        _ => None,
    }
}

/// Scans `contents[splice_start..limit]` starting at `#{` (supporting both
/// `#{expr}` and custom-delimiter `#{= expr =}` / `#{== expr ==}`), returning
const MAX_INTERP_SCAN_DEPTH: usize = 32;

/// Returns `true` iff byte offset `start` sits at a valid word boundary where
/// a Raku quote prefix (`q{...}`, `q(...)`, `q<...>`, `qq{...}`, `rx{...}`,
/// etc.) may legally begin (never mid-identifier such as `xq(x)`, `my-q(x)`,
/// or `kv-rx{...}`).
fn is_raku_quote_boundary(contents: &str, start: usize) -> bool {
    if start == 0 {
        return true;
    }
    match contents[..start].chars().next_back() {
        Some(prev) => !(prev.is_alphanumeric() || prev == '_' || prev == '-'),
        None => true,
    }
}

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
        let mut in_str = false;
        let mut str_esc = false;
        let mut in_comment = false;

        while cur < limit && depth > 0 {
            let c = contents[cur..limit].chars().next().unwrap();
            let cl = c.len_utf8();
            if in_comment {
                if c == '\n' {
                    in_comment = false;
                }
            } else if in_str {
                if str_esc {
                    str_esc = false;
                } else if c == '\\' {
                    str_esc = true;
                } else if c == '#' && cur + 1 < limit && bytes[cur + 1] == b'{' {
                    let (_, _, after_close) =
                        find_interpolation_close_inner(contents, cur, limit, rec_depth + 1)?;
                    cur = after_close;
                    continue;
                } else if c == '"' {
                    in_str = false;
                }
            } else if is_raku_quote_boundary(contents, cur)
                && match_raku_quote_open(&contents[cur..limit]).is_some()
            {
                let nested_open = match_raku_quote_open(&contents[cur..limit]).unwrap();
                if let Some((_, close_end)) = find_raku_quote_close_inner(
                    contents,
                    cur + nested_open.open_len,
                    limit,
                    nested_open,
                    rec_depth + 1,
                ) {
                    cur = close_end;
                    continue;
                } else {
                    return Err((0, 2));
                }
            } else {
                match c {
                    '"' => in_str = true,
                    '\'' => match scan_single_quoted_string_end(contents, cur, limit) {
                        Some(end_off) => {
                            cur = end_off;
                            continue;
                        }
                        None => return Err((0, 2)),
                    },
                    '#' => in_comment = true,
                    '{' => depth += 1,
                    '}' => depth -= 1,
                    _ => {}
                }
            }
            cur += cl;
        }
        if depth != 0 {
            return Err((0, 2));
        }
        Ok((expr_start, cur - 1, cur))
    } else {
        let mut cur = expr_start;
        let mut in_str = false;
        let mut str_esc = false;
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
            if in_str {
                let c = contents[cur..limit].chars().next().unwrap();
                if str_esc {
                    str_esc = false;
                    cur += c.len_utf8();
                } else if c == '\\' {
                    str_esc = true;
                    cur += c.len_utf8();
                } else if c == '#' && cur + 1 < limit && bytes[cur + 1] == b'{' {
                    let (_, _, after_close) =
                        find_interpolation_close_inner(contents, cur, limit, rec_depth + 1)?;
                    cur = after_close;
                } else if c == '"' {
                    in_str = false;
                    cur += c.len_utf8();
                } else {
                    cur += c.len_utf8();
                }
                continue;
            }
            if is_raku_quote_boundary(contents, cur) {
                if let Some(nested_open) = match_raku_quote_open(&contents[cur..limit]) {
                    if let Some((_, close_end)) = find_raku_quote_close_inner(
                        contents,
                        cur + nested_open.open_len,
                        limit,
                        nested_open,
                        rec_depth + 1,
                    ) {
                        cur = close_end;
                        continue;
                    } else {
                        return Err((eq_count, 2 + eq_count));
                    }
                }
            }
            if cur + eq_count < limit
                && bytes[cur..cur + eq_count].iter().all(|&b| b == b'=')
                && bytes[cur + eq_count] == b'}'
            {
                return Ok((expr_start, cur, cur + eq_count + 1));
            }
            let c = contents[cur..limit].chars().next().unwrap();
            match c {
                '"' => in_str = true,
                '\'' => match scan_single_quoted_string_end(contents, cur, limit) {
                    Some(end_off) => {
                        cur = end_off;
                        continue;
                    }
                    None => return Err((eq_count, 2 + eq_count)),
                },
                '#' => in_comment = true,
                _ => {}
            }
            cur += c.len_utf8();
        }
        Err((eq_count, 2 + eq_count))
    }
}

/// Scans a Raku-style single-quoted string literal (`'...'`, verbatim except
/// `\'` and `\\`, zero interpolation) starting at byte offset `start` (which
/// must point to `'`) within `limit`, returning the byte offset immediately
/// after the closing `'` or `None` if unterminated.
pub fn scan_single_quoted_string_end(contents: &str, start: usize, limit: usize) -> Option<usize> {
    let bytes = contents.as_bytes();
    if start >= limit || bytes[start] != b'\'' {
        return None;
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

/// Finds the closing delimiter of a Raku-style quote starting at `body_start`
/// within `limit`, returning `Some((body_end, close_end))`.
pub fn find_raku_quote_close(
    contents: &str,
    body_start: usize,
    limit: usize,
    open: QuoteOpen,
) -> Option<(usize, usize)> {
    find_raku_quote_close_inner(contents, body_start, limit, open, 0)
}

fn find_raku_quote_close_inner(
    contents: &str,
    body_start: usize,
    limit: usize,
    open: QuoteOpen,
    rec_depth: usize,
) -> Option<(usize, usize)> {
    if rec_depth >= MAX_INTERP_SCAN_DEPTH {
        return None;
    }
    let bytes = contents.as_bytes();
    let interp = open.kind.is_interpolated();
    match open.delim {
        QuoteDelim::CustomBrace { eq_count } => {
            let close_len = eq_count + 2;
            let mut i = body_start;
            while i < limit {
                if interp {
                    if bytes[i] == b'\\' {
                        i = (i + 1).min(limit);
                        if i < limit {
                            i += contents[i..limit].chars().next().unwrap().len_utf8();
                        }
                        continue;
                    }
                    if bytes[i] == b'#' && i + 1 < limit && bytes[i + 1] == b'{' {
                        let (_, _, after_close) =
                            find_interpolation_close_inner(contents, i, limit, rec_depth + 1)
                                .ok()?;
                        i = after_close;
                        continue;
                    }
                }
                if i + close_len <= limit
                    && bytes[i] == b'}'
                    && bytes[i + close_len - 1] == b'}'
                    && bytes[i + 1..i + 1 + eq_count].iter().all(|&b| b == b'=')
                {
                    return Some((i, i + close_len));
                }
                i += contents[i..limit].chars().next().unwrap().len_utf8();
            }
            None
        }
        QuoteDelim::Balanced { open: ob, close: cb } => {
            let mut depth = 1usize;
            let mut i = body_start;
            while i < limit {
                let b = bytes[i];
                if interp {
                    if b == b'\\' {
                        i = (i + 1).min(limit);
                        if i < limit {
                            i += contents[i..limit].chars().next().unwrap().len_utf8();
                        }
                        continue;
                    }
                    if b == b'#' && i + 1 < limit && bytes[i + 1] == b'{' {
                        let (_, _, after_close) =
                            find_interpolation_close_inner(contents, i, limit, rec_depth + 1)
                                .ok()?;
                        i = after_close;
                        continue;
                    }
                }
                if b == ob {
                    depth += 1;
                    i += 1;
                } else if b == cb {
                    depth -= 1;
                    if depth == 0 {
                        return Some((i, i + 1));
                    }
                    i += 1;
                } else {
                    i += contents[i..limit].chars().next().unwrap().len_utf8();
                }
            }
            None
        }
    }
}

/// Shared single-source-of-truth scanner for `doctest.rs` and `kk repl`:
/// if `src[start..]` begins a Raku quote (`q{...}`, `q{={...}=}`, `qq{...}`,
/// `qx{...}`, `qqx{...}`, `rx{...}`, `q(...)`, `q<...>`) or heredoc
/// (`q:to/DELIM/`, `qq:to/DELIM/`), returns `Some(Some(end_offset))` when
/// properly closed or `Some(None)` when opened but not yet closed; returns
/// `None` otherwise.
pub fn scan_raku_quote_span(src: &str, start: usize) -> Option<Option<usize>> {
    if !is_raku_quote_boundary(src, start) {
        return None;
    }
    let rest = &src[start..];
    for (prefix, interp) in [("qq:to/", true), ("q:to/", false)] {
        if rest.starts_with(prefix) {
            let after = &rest[prefix.len()..];
            let slash_off = after.find('/')?;
            let delim = &after[..slash_off];
            if delim.is_empty() || delim.contains('\n') || delim.chars().any(char::is_whitespace) {
                return None;
            }
            let header_end = prefix.len() + slash_off + 1;
            let nl_off = match rest[header_end..].find('\n') {
                Some(off) => off,
                None => return Some(None),
            };
            let body_start = header_end + nl_off + 1;
            let bytes = rest.as_bytes();
            let mut pos = body_start;
            let mut at_line_start = true;
            while pos <= bytes.len() {
                if at_line_start {
                    let line_start = pos;
                    let (line_end, next_pos) = match rest[line_start..].find('\n') {
                        Some(off) => (line_start + off, line_start + off + 1),
                        None => (rest.len(), rest.len()),
                    };
                    let raw_line = rest[line_start..line_end]
                        .strip_suffix('\r')
                        .unwrap_or(&rest[line_start..line_end]);
                    if raw_line.trim() == delim {
                        return Some(Some(start + next_pos));
                    }
                    at_line_start = false;
                }
                if pos >= bytes.len() {
                    break;
                }
                if interp {
                    if bytes[pos] == b'\\' {
                        pos = (pos + 1).min(bytes.len());
                        if pos < bytes.len() {
                            let c = rest[pos..].chars().next().unwrap();
                            if c == '\n' {
                                at_line_start = true;
                            }
                            pos += c.len_utf8();
                        }
                        continue;
                    }
                    if bytes[pos] == b'#' && pos + 1 < bytes.len() && bytes[pos + 1] == b'{' {
                        match find_interpolation_close(rest, pos, rest.len()) {
                            Ok((_, _, after_close)) => {
                                pos = after_close;
                                continue;
                            }
                            Err(_) => return Some(None),
                        }
                    }
                }
                if bytes[pos] == b'\n' {
                    pos += 1;
                    at_line_start = true;
                } else {
                    pos += rest[pos..].chars().next().unwrap().len_utf8();
                }
            }
            return Some(None);
        }
    }

    if let Some(open) = match_raku_quote_open(rest) {
        return match find_raku_quote_close(src, start + open.open_len, src.len(), open) {
            Some((_, close_end)) => Some(Some(close_end)),
            None => Some(None),
        };
    }

    None
}

fn strip_heredoc_indent<'a>(body_line: &'a str, indent: &str) -> &'a str {
    if let Some(stripped) = body_line.strip_prefix(indent) {
        stripped
    } else {
        let mut matched = 0;
        for (a, b) in body_line.bytes().zip(indent.bytes()) {
            if a == b {
                matched += 1;
            } else {
                break;
            }
        }
        &body_line[matched..]
    }
}

#[cfg(test)]
mod test {
    use proptest::prelude::*;

    use super::*;
    use crate::common::lit::Lit;

    // NOTE: lexing individual tokens is tested in
    // pipeline::token

    proptest! {
        #[test]
        fn doesnt_crash(s in "\\PC*") {
            let result = Lexer::lex(Source::source(&s));
            let _ = format!("{:?}", result);
        }

        #[test]
        fn integers(s in "-?[0-9]+") {
            let result = Lexer::lex(Source::source(&s));
            let _ = format!("{:?}", result);
        }

        #[test]
        fn operators(s in "[!$%&*+,-./:<=>?@^|~]+") {
            let result = Lexer::lex(Source::source(&s));
            prop_assert!(result.is_ok());
            if let Token::Op(op) = &result.unwrap().item[0].item {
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
        let result = Lexer::lex(Source::source(&s));
        let _ = format!("{:?}", result);
    }

    #[test]
    fn new_empty() {
        Lexer::lex(Source::source("")).unwrap();
    }
}
