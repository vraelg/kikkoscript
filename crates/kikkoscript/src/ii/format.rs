//! Comment-preserving, idempotent canonical formatter for `.ii` documents.
//!
//! Validates input with the strict `.ii` parser first (ensuring syntax errors,
//! duplicate keys/elements/fields, invalid built-in tags, and depth limits are
//! never silently mangled), then formats the token stream with 4-space
//! indentation while preserving `;` comments, `#_` discards, `#:ns{...}`
//! prefixes, and literal spellings (`'raw'`, `"""..."""`, `'''...'''`, exact
//! decimals). Enforces strict byte and step budgets across every phase.

use crate::compat::*;

use super::{
    parse::{compute_multiquote_dedent, find_multi_quote_close, parse_ii_value},
    DEFAULT_MAX_II_BYTES, IIError, MAX_II_DEPTH, MAX_SAFE_II_DEPTH,
};

const INDENT_WIDTH: usize = 4;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TokKind {
    OpenCurly,
    OpenNsMap,
    OpenSet,
    OpenSquare,
    OpenParen,
    CloseCurly,
    CloseSquare,
    CloseParen,
    Comma,
    Eq,
    Discard,
    Tag,
    MultiQuoteStr(usize),
    Atom,
}

#[derive(Debug, Clone)]
struct RawTok<'a> {
    kind: TokKind,
    text: &'a str,
    start: usize,
    end: usize,
}

#[derive(Debug, Clone, Copy)]
enum GapEvent<'a> {
    BlankLine,
    Comment(&'a str),
}

#[derive(Debug, Default)]
struct ParsedGap<'a> {
    inline_comment: Option<&'a str>,
    has_newline: bool,
    events: Vec<GapEvent<'a>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ContainerKind {
    Curly,
    NsMap,
    Set,
    Square,
    Paren,
}

#[derive(Debug, Clone, Copy)]
struct OpenContainer {
    kind: ContainerKind,
    close_indent: usize,
    inner_indent: usize,
}

struct FormatBudget {
    max_bytes: usize,
    max_steps: usize,
    used_bytes: usize,
    steps: usize,
}

impl FormatBudget {
    fn new(max_bytes: usize, max_steps: usize, initial_steps: usize) -> Self {
        Self {
            max_bytes,
            max_steps,
            used_bytes: 0,
            steps: initial_steps,
        }
    }

    #[inline]
    fn charge_steps(&mut self, delta: usize) -> Result<(), IIError> {
        self.steps = self.steps.saturating_add(delta);
        if self.steps > self.max_steps {
            return Err(IIError::StepBudget);
        }
        Ok(())
    }

    #[inline]
    fn charge_bytes(&mut self, delta: usize) -> Result<(), IIError> {
        self.used_bytes = self.used_bytes.saturating_add(delta);
        if self.used_bytes > self.max_bytes {
            return Err(IIError::MemoryLimit(self.max_bytes));
        }
        Ok(())
    }

    #[inline]
    fn release_bytes(&mut self, delta: usize) {
        self.used_bytes = self.used_bytes.saturating_sub(delta);
    }
}

fn scan_ident_tail(s: &str, mut pos: usize) -> usize {
    let bytes = s.as_bytes();
    while pos < bytes.len() {
        let ch = s[pos..].chars().next().unwrap();
        if ch.is_alphanumeric() || ch == '_' {
            pos += ch.len_utf8();
        } else if ch == '-' {
            let next_pos = pos + 1;
            if let Some(next_ch) = s[next_pos..].chars().next() {
                if next_ch.is_alphanumeric() {
                    pos = next_pos + next_ch.len_utf8();
                    continue;
                }
            }
            break;
        } else {
            break;
        }
    }
    pos
}

fn tokenize_ii<'a>(src: &'a str, budget: &mut FormatBudget) -> Result<Vec<RawTok<'a>>, IIError> {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut pos = 0usize;
    let mut out = Vec::new();
    let tok_size = core::mem::size_of::<RawTok<'a>>();

    while pos < len {
        let b = bytes[pos];
        if matches!(b, b' ' | b'\t' | b'\n' | b'\r') {
            let ws_start = pos;
            while pos < len && matches!(bytes[pos], b' ' | b'\t' | b'\n' | b'\r') {
                pos += 1;
            }
            budget.charge_steps(pos - ws_start)?;
            continue;
        }
        if b == b';' {
            let c_start = pos;
            while pos < len && bytes[pos] != b'\n' {
                pos += 1;
            }
            budget.charge_steps(pos - c_start)?;
            continue;
        }
        let start = pos;
        let kind = match b {
            b'{' => {
                pos += 1;
                TokKind::OpenCurly
            }
            b'}' => {
                pos += 1;
                TokKind::CloseCurly
            }
            b'[' => {
                pos += 1;
                TokKind::OpenSquare
            }
            b']' => {
                pos += 1;
                TokKind::CloseSquare
            }
            b'(' => {
                if pos + 1 < len && bytes[pos + 1] == b')' {
                    pos += 2;
                    TokKind::Atom
                } else {
                    pos += 1;
                    TokKind::OpenParen
                }
            }
            b')' => {
                pos += 1;
                TokKind::CloseParen
            }
            b',' => {
                pos += 1;
                TokKind::Comma
            }
            b'=' => {
                pos += 1;
                TokKind::Eq
            }
            b'#' => {
                if pos + 1 < len && bytes[pos + 1] == b'{' {
                    pos += 2;
                    TokKind::OpenSet
                } else if pos + 1 < len && bytes[pos + 1] == b'_' {
                    pos += 2;
                    TokKind::Discard
                } else if pos + 1 < len && bytes[pos + 1] == b':' {
                    let mut scan = pos + 2;
                    while scan < len && bytes[scan] != b'{' {
                        scan += src[scan..].chars().next().unwrap().len_utf8();
                    }
                    if scan < len && bytes[scan] == b'{' {
                        scan += 1;
                    }
                    pos = scan;
                    TokKind::OpenNsMap
                } else {
                    let mut scan = pos + 1;
                    if let Some(ch) = src[scan..].chars().next() {
                        scan = scan_ident_tail(src, scan + ch.len_utf8());
                        loop {
                            if src[scan..].starts_with('/') {
                                scan += 1;
                                if let Some(c2) = src[scan..].chars().next() {
                                    scan = scan_ident_tail(src, scan + c2.len_utf8());
                                }
                                break;
                            }
                            if src[scan..].starts_with('.') {
                                scan += 1;
                                if let Some(c2) = src[scan..].chars().next() {
                                    scan = scan_ident_tail(src, scan + c2.len_utf8());
                                    continue;
                                }
                            }
                            break;
                        }
                    }
                    pos = scan;
                    TokKind::Tag
                }
            }
            b'"' | b'\'' => {
                let quote = b;
                let qcount = bytes[pos..].iter().take_while(|&&c| c == quote).count();
                if qcount >= 3 {
                    let (_, close_end) =
                        find_multi_quote_close(src, pos + qcount, quote, qcount, quote == b'"')
                            .ok_or_else(|| {
                                IIError::syntax("Unterminated multi-quote string literal".into())
                            })?;
                    pos = close_end;
                    TokKind::MultiQuoteStr(qcount)
                } else if qcount == 2 {
                    pos += 2;
                    TokKind::Atom
                } else {
                    pos += 1;
                    while pos < len {
                        let c = bytes[pos];
                        if c == b'\\' {
                            if quote == b'"' {
                                pos += 1;
                                if pos < len {
                                    pos += src[pos..].chars().next().unwrap().len_utf8();
                                }
                            } else if pos + 1 < len && matches!(bytes[pos + 1], b'\'' | b'\\') {
                                pos += 2;
                            } else {
                                pos += 1;
                            }
                        } else if c == quote {
                            pos += 1;
                            break;
                        } else {
                            pos += src[pos..].chars().next().unwrap().len_utf8();
                        }
                    }
                    TokKind::Atom
                }
            }
            b':' => {
                let mut scan = pos + 1;
                if let Some(ch) = src[scan..].chars().next() {
                    scan = scan_ident_tail(src, scan + ch.len_utf8());
                    loop {
                        if src[scan..].starts_with('/') {
                            scan += 1;
                            if let Some(c2) = src[scan..].chars().next() {
                                scan = scan_ident_tail(src, scan + c2.len_utf8());
                            }
                            break;
                        }
                        if src[scan..].starts_with('.') {
                            scan += 1;
                            if let Some(c2) = src[scan..].chars().next() {
                                scan = scan_ident_tail(src, scan + c2.len_utf8());
                                continue;
                            }
                        }
                        break;
                    }
                }
                pos = scan;
                TokKind::Atom
            }
            b'-' | b'+' | b'0'..=b'9' => {
                if matches!(bytes[pos], b'-' | b'+') {
                    pos += 1;
                }
                let radix = if pos + 1 < len && bytes[pos] == b'0' {
                    match bytes[pos + 1] {
                        b'x' | b'X' => Some(16u32),
                        b'o' | b'O' => Some(8u32),
                        b'b' | b'B' => Some(2u32),
                        _ => None,
                    }
                } else {
                    None
                };
                if let Some(radix) = radix {
                    pos += 2;
                    while pos < len && (bytes[pos] as char).is_digit(radix) {
                        pos += 1;
                    }
                } else {
                    while pos < len && bytes[pos].is_ascii_digit() {
                        pos += 1;
                    }
                    if pos < len && bytes[pos] == b'.' {
                        pos += 1;
                        while pos < len && bytes[pos].is_ascii_digit() {
                            pos += 1;
                        }
                    }
                    if pos < len && matches!(bytes[pos], b'e' | b'E') {
                        pos += 1;
                        if pos < len && matches!(bytes[pos], b'+' | b'-') {
                            pos += 1;
                        }
                        while pos < len && bytes[pos].is_ascii_digit() {
                            pos += 1;
                        }
                    }
                }
                TokKind::Atom
            }
            _ => {
                let ch = src[pos..].chars().next().unwrap();
                pos = scan_ident_tail(src, pos + ch.len_utf8());
                TokKind::Atom
            }
        };

        budget.charge_steps((pos - start).max(1))?;
        budget.charge_bytes(tok_size)?;
        out.push(RawTok {
            kind,
            text: &src[start..pos],
            start,
            end: pos,
        });
    }
    Ok(out)
}

fn parse_gap<'a>(
    raw: &'a str,
    allow_inline: bool,
    budget: &mut FormatBudget,
) -> Result<(ParsedGap<'a>, usize), IIError> {
    let mut parsed = ParsedGap::default();
    if raw.is_empty() {
        return Ok((parsed, 0));
    }
    budget.charge_steps(raw.len())?;

    let ev_size = core::mem::size_of::<GapEvent<'a>>();
    let mut gap_bytes = 0usize;

    let (first_line, rest_opt) = match raw.split_once('\n') {
        Some((a, b)) => (a, Some(b)),
        None => (raw, None),
    };
    let first_trimmed = first_line.trim();
    if first_trimmed.starts_with(';') {
        if allow_inline {
            parsed.inline_comment = Some(first_trimmed);
        } else {
            budget.charge_bytes(ev_size)?;
            gap_bytes = gap_bytes.saturating_add(ev_size);
            parsed.events.push(GapEvent::Comment(first_trimmed));
        }
    }

    let Some(rest) = rest_opt else {
        return Ok((parsed, gap_bytes));
    };
    parsed.has_newline = true;

    let mut cur = rest;
    let mut blank_emitted = false;
    while let Some((line, tail)) = cur.split_once('\n') {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            if !blank_emitted {
                budget.charge_bytes(ev_size)?;
                gap_bytes = gap_bytes.saturating_add(ev_size);
                parsed.events.push(GapEvent::BlankLine);
                blank_emitted = true;
            }
        } else if trimmed.starts_with(';') {
            budget.charge_bytes(ev_size)?;
            gap_bytes = gap_bytes.saturating_add(ev_size);
            parsed.events.push(GapEvent::Comment(trimmed));
            blank_emitted = false;
        }
        cur = tail;
    }
    let last_trimmed = cur.trim();
    if last_trimmed.starts_with(';') {
        budget.charge_bytes(ev_size)?;
        gap_bytes = gap_bytes.saturating_add(ev_size);
        parsed.events.push(GapEvent::Comment(last_trimmed));
    }

    Ok((parsed, gap_bytes))
}

fn has_bare_cr(s: &str) -> bool {
    let b = s.as_bytes();
    for i in 0..b.len() {
        if b[i] == b'\r' && b.get(i + 1) != Some(&b'\n') {
            return true;
        }
    }
    false
}

fn push_multiquote_reindented(
    out: &mut String,
    raw: &str,
    qcount: usize,
    line_indent: usize,
    budget: &mut FormatBudget,
) -> Result<(), IIError> {
    budget.charge_steps(raw.len().max(1))?;
    if !raw.contains('\n') || has_bare_cr(raw) {
        return push_str_budgeted(out, raw, budget);
    }
    let open_end = qcount;
    let body_end = raw.len().saturating_sub(qcount);
    let (content_start, content_end, old_indent) =
        compute_multiquote_dedent(raw, open_end, body_end);
    // Only re-indent heredocs whose closing delimiter sits on its own indented
    // line and where every non-empty raw body line starts with `old_indent`, so
    // the re-indented heredoc is guaranteed 100% semantically identical.
    if content_end == body_end {
        return push_str_budgeted(out, raw, budget);
    }
    let body = &raw[content_start..content_end];
    if !body.is_empty() {
        for raw_line in body.split('\n') {
            let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
            if !line.is_empty() && !line.starts_with(old_indent) {
                return push_str_budgeted(out, raw, budget);
            }
        }
    }
    let target_cols = line_indent + INDENT_WIDTH;
    let open_delim = &raw[..qcount];
    let close_delim = &raw[raw.len() - qcount..];
    push_str_budgeted(out, open_delim, budget)?;
    push_str_budgeted(out, "\n", budget)?;
    if !body.is_empty() {
        for raw_line in body.split('\n') {
            let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
            if line.is_empty() {
                push_str_budgeted(out, "\n", budget)?;
            } else {
                push_spaces_budgeted(out, target_cols, budget)?;
                push_str_budgeted(out, &line[old_indent.len()..], budget)?;
                push_str_budgeted(out, "\n", budget)?;
            }
        }
    }
    push_spaces_budgeted(out, target_cols, budget)?;
    push_str_budgeted(out, close_delim, budget)
}

fn is_open(kind: TokKind) -> Option<ContainerKind> {
    match kind {
        TokKind::OpenCurly => Some(ContainerKind::Curly),
        TokKind::OpenNsMap => Some(ContainerKind::NsMap),
        TokKind::OpenSet => Some(ContainerKind::Set),
        TokKind::OpenSquare => Some(ContainerKind::Square),
        TokKind::OpenParen => Some(ContainerKind::Paren),
        _ => None,
    }
}

fn is_close(kind: TokKind) -> bool {
    matches!(
        kind,
        TokKind::CloseCurly | TokKind::CloseSquare | TokKind::CloseParen
    )
}

fn needs_space_between(prev: TokKind, next: TokKind) -> bool {
    if matches!(next, TokKind::Comma) {
        return false;
    }
    if matches!(prev, TokKind::Comma | TokKind::Eq | TokKind::Discard | TokKind::Tag) {
        return true;
    }
    if matches!(next, TokKind::Eq) {
        return true;
    }
    match (prev, next) {
        (TokKind::OpenCurly | TokKind::OpenNsMap, TokKind::CloseCurly) => false,
        (TokKind::OpenSet, TokKind::CloseCurly) => false,
        (TokKind::OpenSquare, TokKind::CloseSquare) => false,
        (TokKind::OpenParen, TokKind::CloseParen) => false,
        (TokKind::OpenCurly | TokKind::OpenNsMap, _) => true,
        (_, TokKind::CloseCurly) => true,
        (TokKind::OpenSet | TokKind::OpenSquare | TokKind::OpenParen, _) => false,
        (_, TokKind::CloseSquare | TokKind::CloseParen) => false,
        _ => true,
    }
}

#[inline]
fn push_str_budgeted(out: &mut String, s: &str, budget: &mut FormatBudget) -> Result<(), IIError> {
    budget.charge_bytes(s.len())?;
    budget.charge_steps(s.len().max(1))?;
    out.push_str(s);
    Ok(())
}

#[inline]
fn push_spaces_budgeted(
    out: &mut String,
    cols: usize,
    budget: &mut FormatBudget,
) -> Result<(), IIError> {
    if cols == 0 {
        return Ok(());
    }
    budget.charge_bytes(cols)?;
    budget.charge_steps(cols)?;
    for _ in 0..cols {
        out.push(' ');
    }
    Ok(())
}

/// Formats an inert `.ii` document in canonical 4-space style while preserving
/// `;` comments, `#_` discards, `#:ns{...}` prefixes, and literal spellings.
///
/// Validates the document before formatting and guarantees idempotency
/// (`format(&format(s)?)? == format(s)?`) and semantic preservation
/// (`parse(&format(s)?)? == parse(s)?`).
pub fn format(input: &str) -> Result<String, IIError> {
    let (formatted, _) = format_ii_bounded(input, MAX_II_DEPTH, DEFAULT_MAX_II_BYTES, usize::MAX)?;
    Ok(formatted)
}

pub(crate) fn format_ii_bounded(
    input: &str,
    max_depth: usize,
    max_bytes: usize,
    max_steps: usize,
) -> Result<(String, usize), IIError> {
    let capped_depth = max_depth.min(MAX_SAFE_II_DEPTH);

    // Strict validation pass on the exact unmodified input: never rewrite `\r`
    // inside string literals or format malformed `.ii`.
    let (_, parse_steps, _) = parse_ii_value(input, None, capped_depth, max_bytes, max_steps)?;
    let mut budget = FormatBudget::new(max_bytes, max_steps, parse_steps);

    let tokens = tokenize_ii(input, &mut budget)?;
    if tokens.is_empty() {
        return Err(IIError::syntax("Unexpected end of ii input".into()));
    }

    let mut out = String::new();
    let mut stack: Vec<OpenContainer> = Vec::new();
    let mut line_indent = 0usize;
    let mut at_line_start = true;

    // Leading comments before first token.
    let (leading_gap, leading_bytes) = parse_gap(&input[..tokens[0].start], false, &mut budget)?;
    let mut emitted_leading = false;
    for ev in &leading_gap.events {
        match ev {
            GapEvent::Comment(c) => {
                push_str_budgeted(&mut out, c, &mut budget)?;
                push_str_budgeted(&mut out, "\n", &mut budget)?;
                emitted_leading = true;
            }
            GapEvent::BlankLine => {
                if emitted_leading && !out.ends_with("\n\n") {
                    push_str_budgeted(&mut out, "\n", &mut budget)?;
                }
            }
        }
    }
    drop(leading_gap);
    budget.release_bytes(leading_bytes);

    for i in 0..tokens.len() {
        budget.charge_steps(4)?;
        let tok = &tokens[i];

        if i > 0 {
            let prev = &tokens[i - 1];
            let (gap, gap_bytes) = parse_gap(&input[prev.end..tok.start], true, &mut budget)?;

            if let Some(ic) = gap.inline_comment {
                push_str_budgeted(&mut out, " ", &mut budget)?;
                push_str_budgeted(&mut out, ic, &mut budget)?;
            }

            if gap.has_newline || gap.inline_comment.is_some() {
                push_str_budgeted(&mut out, "\n", &mut budget)?;
                at_line_start = true;

                // Comments inside a container align to its inner_indent.
                let comment_indent = stack.last().map(|c| c.inner_indent).unwrap_or(0);
                for ev in &gap.events {
                    match ev {
                        GapEvent::BlankLine => {
                            if !out.ends_with("\n\n") {
                                push_str_budgeted(&mut out, "\n", &mut budget)?;
                            }
                        }
                        GapEvent::Comment(c) => {
                            push_spaces_budgeted(&mut out, comment_indent, &mut budget)?;
                            push_str_budgeted(&mut out, c, &mut budget)?;
                            push_str_budgeted(&mut out, "\n", &mut budget)?;
                        }
                    }
                }
            } else if needs_space_between(prev.kind, tok.kind) {
                // Keep empty or single-line sets `#{:a}` without inner space
                // while giving `{ :a 1 }` and `#:ns{ :a 1 }` single inner space.
                let suppress_set_close = tok.kind == TokKind::CloseCurly
                    && stack.last().is_some_and(|c| c.kind == ContainerKind::Set);
                if !suppress_set_close {
                    push_str_budgeted(&mut out, " ", &mut budget)?;
                }
            }
            drop(gap);
            budget.release_bytes(gap_bytes);
        }

        if is_close(tok.kind) {
            let popped = stack.pop();
            if at_line_start {
                line_indent = popped.map(|c| c.close_indent).unwrap_or(0);
                push_spaces_budgeted(&mut out, line_indent, &mut budget)?;
                at_line_start = false;
            }
            push_str_budgeted(&mut out, tok.text, &mut budget)?;
            continue;
        }

        if at_line_start {
            line_indent = stack.last().map(|c| c.inner_indent).unwrap_or(0);
            push_spaces_budgeted(&mut out, line_indent, &mut budget)?;
            at_line_start = false;
        }

        if let Some(ckind) = is_open(tok.kind) {
            stack.push(OpenContainer {
                kind: ckind,
                close_indent: line_indent,
                inner_indent: line_indent + INDENT_WIDTH,
            });
            push_str_budgeted(&mut out, tok.text, &mut budget)?;
        } else if let TokKind::MultiQuoteStr(qcount) = tok.kind {
            push_multiquote_reindented(&mut out, tok.text, qcount, line_indent, &mut budget)?;
        } else {
            push_str_budgeted(&mut out, tok.text, &mut budget)?;
        }
    }

    // Trailing comments after last token.
    let (trailing_gap, trailing_bytes) =
        parse_gap(&input[tokens.last().unwrap().end..], true, &mut budget)?;
    if let Some(ic) = trailing_gap.inline_comment {
        push_str_budgeted(&mut out, " ", &mut budget)?;
        push_str_budgeted(&mut out, ic, &mut budget)?;
    }
    push_str_budgeted(&mut out, "\n", &mut budget)?;
    for ev in &trailing_gap.events {
        match ev {
            GapEvent::BlankLine => {
                if !out.ends_with("\n\n") {
                    push_str_budgeted(&mut out, "\n", &mut budget)?;
                }
            }
            GapEvent::Comment(c) => {
                push_str_budgeted(&mut out, c, &mut budget)?;
                push_str_budgeted(&mut out, "\n", &mut budget)?;
            }
        }
    }
    drop(trailing_gap);
    budget.release_bytes(trailing_bytes);

    // Strip any trailing blank lines while keeping exactly one final `\n`.
    while out.ends_with("\n\n") {
        out.pop();
    }

    if out.len() > budget.steps {
        budget.charge_steps(out.len() - budget.steps)?;
    }
    Ok((out, budget.steps))
}
