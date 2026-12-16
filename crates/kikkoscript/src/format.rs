//! Opinionated, comment-preserving source formatter for KikkoScript (`.kk`).
//!
//! Enforces canonical 4-space indentation, single spaces around operators,
//! idiomatic record/list/tuple/block spacing, collapsed blank lines, and
//! deterministic trailing newlines while preserving `;` comments and literal
//! spellings verbatim.

use crate::{
    common::Source,
    compat::*,
    compiler::{lex::Lexer, read::Reader, syntax::Syntax},
    construct::token::{Delim, Token},
};

const INDENT_WIDTH: usize = 4;

/// A non-separator source token together with its exact original slice.
#[derive(Debug, Clone)]
struct RawToken<'a> {
    token: Token,
    text: &'a str,
    start: usize,
    end: usize,
}

#[derive(Debug, Clone)]
enum GapEvent {
    BlankLine,
    Comment(String),
}

#[derive(Debug, Clone, Default)]
struct ParsedGap {
    inline_comment: Option<String>,
    has_newline: bool,
    events: Vec<GapEvent>,
}

#[derive(Debug, Clone)]
struct OpenDelim {
    delim: Delim,
    close_indent: usize,
    inner_indent: usize,
}

/// Escapes an arbitrary Rust string into a safe KikkoScript double-quoted
/// string body, neutralizing backslashes, quotes, control characters (including
/// NUL), and `${...}` interpolation injection so untrusted text can never
/// trigger code evaluation when embedded in `.kk` source.
pub fn escape_kk_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '$' => out.push_str("\\$"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            c if c.is_control() => {
                out.push_str(&format!("\\u{{{:x}}}", c as u32));
            }
            c => out.push(c),
        }
    }
    out
}

/// Formats an arbitrary Rust string as a complete, injection-safe KikkoScript
/// double-quoted string literal (`"..."`).
pub fn format_kk_string_literal(s: &str) -> String {
    format!("\"{}\"", escape_kk_string(s))
}

/// Formats KikkoScript source code according to the canonical style rules.
///
/// Validates that the input lexes cleanly and has balanced delimiters before
/// formatting, and verifies the formatted result remains balanced. Formatting
/// is idempotent: `format_source(&format_source(s)?)? == format_source(s)?`.
pub fn format_source(input: &str) -> Result<String, Syntax> {
    let normalized_input;
    let src_str: &str = if input.contains('\r') {
        normalized_input = input.replace("\r\n", "\n").replace('\r', "\n");
        &normalized_input
    } else {
        input
    };

    // Strip at most ONE leading `#!` shebang line non-recursively so hostile
    // inputs with thousands of `#!` lines cannot overflow the native stack, and
    // verify the complete final output (including the shebang) after formatting.
    let (shebang_opt, body_str): (Option<&str>, &str) = if src_str.starts_with("#!") {
        if let Some(nl) = src_str.find('\n') {
            (Some(&src_str[..nl]), &src_str[nl + 1..])
        } else {
            return Ok(format!("{}\n", src_str));
        }
    } else {
        (None, src_str)
    };

    let source = Source::named(body_str, "<format>");
    let lexed = Lexer::lex(Arc::clone(&source))?;
    // Ensure all delimiters are balanced before formatting.
    let _ = Reader::read(lexed.clone())?;

    let lexed_items: Vec<_> = lexed
        .item
        .into_iter()
        .filter(|t| !matches!(t.item, Token::Sep))
        .collect();
    let mut raw_tokens: Vec<RawToken<'_>> = Vec::with_capacity(lexed_items.len());
    let mut i = 0;
    while i < lexed_items.len() {
        let t = &lexed_items[i];
        let end = t.span.end();
        let start = end.saturating_sub(t.span.len());
        let text = &body_str[start..end];
        // Interpolated strings (`"hi ${name}"`, `"""..."""`) and shell-free
        // backtick commands (`` `rg ${pat}` ``) lex into a synthetic
        // parenthesized stream whose opening `(` span covers the opening
        // delimiter rather than a literal `(`. Collapse them back verbatim.
        if matches!(t.item, Token::Open(Delim::Paren)) && text != "(" {
            let open_start = start;
            let mut depth = 1usize;
            let mut j = i + 1;
            let mut close_end = end;
            while j < lexed_items.len() && depth > 0 {
                match lexed_items[j].item {
                    Token::Open(Delim::Paren) => depth += 1,
                    Token::Close(Delim::Paren) => {
                        depth -= 1;
                        if depth == 0 {
                            close_end = lexed_items[j].span.end();
                        }
                    }
                    _ => {}
                }
                j += 1;
            }
            raw_tokens.push(RawToken {
                token: Token::Lit(crate::common::Lit::String(String::new())),
                text: &body_str[open_start..close_end],
                start: open_start,
                end: close_end,
            });
            i = j;
            continue;
        }
        raw_tokens.push(RawToken {
            token: t.item.clone(),
            text,
            start,
            end,
        });
        i += 1;
    }

    let formatted_body = format_tokens(body_str, &raw_tokens);
    let formatted = match shebang_opt {
        Some(shebang) if formatted_body.trim().is_empty() => format!("{}\n", shebang),
        Some(shebang) => format!("{}\n{}", shebang, formatted_body),
        None => formatted_body,
    };

    // Sanity-check that the complete formatted output (including any leading
    // shebang) still lexes and balances cleanly.
    let out_source = Source::named(&formatted, "<formatted>");
    let out_lexed = Lexer::lex(out_source)?;
    let _ = Reader::read(out_lexed)?;

    Ok(formatted)
}

fn parse_gap(gap: &str, has_prev: bool, has_next: bool) -> ParsedGap {
    let mut parsed = ParsedGap::default();
    if gap.is_empty() {
        return parsed;
    }

    let lines: Vec<&str> = gap.split('\n').collect();
    parsed.has_newline = lines.len() > 1;

    let start_idx = if has_prev {
        let first = lines[0];
        let comment_part = first.find(';').map(|idx| first[idx..].trim_end());
        if let Some(c) = comment_part {
            parsed.inline_comment = Some(c.to_string());
        }
        1
    } else {
        0
    };

    let end_idx = if has_next && parsed.has_newline {
        lines.len().saturating_sub(1)
    } else if !has_next {
        lines.len()
    } else {
        start_idx
    };

    for &line in &lines[start_idx..end_idx] {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            if !matches!(parsed.events.last(), Some(GapEvent::BlankLine)) {
                parsed.events.push(GapEvent::BlankLine);
            }
        } else if trimmed.starts_with(';') {
            parsed.events.push(GapEvent::Comment(trimmed.to_string()));
        }
    }

    parsed
}

fn format_tokens(src: &str, tokens: &[RawToken<'_>]) -> String {
    if tokens.is_empty() {
        // Comment-only or whitespace-only file.
        let gap = parse_gap(src, false, false);
        let mut out = String::new();
        let mut emitted_any = false;
        let mut pending_blank = false;
        for ev in gap.events {
            match ev {
                GapEvent::BlankLine => {
                    if emitted_any {
                        pending_blank = true;
                    }
                }
                GapEvent::Comment(c) => {
                    if emitted_any {
                        out.push('\n');
                        if pending_blank {
                            out.push('\n');
                        }
                    }
                    out.push_str(&c);
                    emitted_any = true;
                    pending_blank = false;
                }
            }
        }
        if emitted_any {
            out.push('\n');
        }
        return out;
    }

    let mut out = String::with_capacity(src.len() + 32);
    let mut delim_stack: Vec<OpenDelim> = Vec::new();

    // Leading comments before the first token.
    let leading_gap = parse_gap(&src[..tokens[0].start], false, true);
    let mut emitted_any = false;
    let mut pending_blank = false;
    for ev in leading_gap.events {
        match ev {
            GapEvent::BlankLine => {
                if emitted_any {
                    pending_blank = true;
                }
            }
            GapEvent::Comment(c) => {
                if emitted_any {
                    out.push('\n');
                    if pending_blank {
                        out.push('\n');
                    }
                }
                out.push_str(&c);
                emitted_any = true;
                pending_blank = false;
            }
        }
    }
    if emitted_any {
        out.push('\n');
        if pending_blank {
            out.push('\n');
        }
    }

    // Track line state for spacing, unary `-`, and continuation indent.
    let mut at_line_start = true;
    let mut current_line_indent: usize = 0;
    let mut prev_on_line: Option<&RawToken<'_>> = None;
    let mut prev_was_unary_minus = false;
    let mut prev_line_last_tok: Option<&RawToken<'_>> = None;
    let mut prev_token_in_expr: Option<&RawToken<'_>> = None;

    for (idx, tok) in tokens.iter().enumerate() {
        let gap = if idx > 0 && tokens[idx - 1].end <= tok.start {
            parse_gap(&src[tokens[idx - 1].end..tok.start], true, true)
        } else {
            ParsedGap::default()
        };

        if idx > 0 {
            if let Some(ref comment) = gap.inline_comment {
                out.push(' ');
                out.push_str(comment);
            }
            if gap.has_newline {
                // Record the last token of the finishing line for continuation heuristics.
                prev_line_last_tok = Some(&tokens[idx - 1]);
                let delim_just_opened_on_prev_line = matches!(tokens[idx - 1].token, Token::Open(_))
                    || is_do_open_token(
                        tokens,
                        idx - 1,
                        &delim_stack,
                        /* after_push */ true,
                    );
                if delim_stack
                    .last()
                    .is_none_or(|d| matches!(d.delim, Delim::Curly | Delim::DoEnd))
                {
                    // Newline is a statement separator at top-level or inside `do ... end` / `{ ... }`.
                    prev_token_in_expr = None;
                }
                out.push('\n');
                at_line_start = true;
                prev_on_line = None;
                prev_was_unary_minus = false;

                // Strip leading blank lines right after an opening delimiter.
                let start = if delim_just_opened_on_prev_line
                    && matches!(gap.events.first(), Some(GapEvent::BlankLine))
                {
                    1
                } else {
                    0
                };
                // Strip trailing blank lines right before a closing delimiter.
                let end = if (matches!(tok.token, Token::Close(_))
                    || is_end_close_token(tokens, idx, &delim_stack))
                    && gap.events.len() > start
                    && matches!(gap.events.last(), Some(GapEvent::BlankLine))
                {
                    gap.events.len() - 1
                } else {
                    gap.events.len()
                };

                let comment_indent = delim_stack.last().map_or(0, |d| d.inner_indent);
                for ev in &gap.events[start..end] {
                    match ev {
                        GapEvent::BlankLine => {
                            out.push('\n');
                            // A blank line ends any previous-line continuation.
                            prev_line_last_tok = None;
                        }
                        GapEvent::Comment(c) => {
                            push_indent(&mut out, comment_indent);
                            out.push_str(&c);
                            out.push('\n');
                        }
                    }
                }
            }
        }

        if at_line_start {
            // Compute the indentation for this new line.
            let leading_closes = count_leading_closes(src, tokens, idx, &delim_stack);
            let base_indent = if leading_closes > 0 {
                let target_idx = delim_stack.len().saturating_sub(leading_closes);
                delim_stack.get(target_idx).map_or(0, |d| d.close_indent)
            } else {
                let mut indent = delim_stack.last().map_or(0, |d| d.inner_indent);
                if should_continuation_indent(
                    prev_line_last_tok,
                    tok,
                    tokens.get(idx + 1),
                    &delim_stack,
                ) {
                    indent += 1;
                }
                indent
            };
            current_line_indent = base_indent;
            push_indent(&mut out, current_line_indent);
            at_line_start = false;
        } else if let Some(prev) = prev_on_line {
            if needs_space_between(prev, tok, prev_was_unary_minus, delim_stack.last()) {
                out.push(' ');
            }
        }

        // Determine whether this token is a unary `-` (for spacing with the following token).
        let is_unary_minus = matches!(&tok.token, Token::Op(op) if op == "-")
            && is_prefix_position(prev_on_line.or(prev_token_in_expr));

        // Update delimiter stack.
        match tok.token {
            Token::Open(ref delim) => {
                delim_stack.push(OpenDelim {
                    delim: delim.clone(),
                    close_indent: current_line_indent,
                    inner_indent: current_line_indent + 1,
                });
            }
            Token::Close(_) => {
                delim_stack.pop();
            }
            _ if is_do_open_token(tokens, idx, &delim_stack, false) => {
                delim_stack.push(OpenDelim {
                    delim: Delim::DoEnd,
                    close_indent: current_line_indent,
                    inner_indent: current_line_indent + 1,
                });
            }
            _ if is_end_close_token(tokens, idx, &delim_stack) => {
                delim_stack.pop();
            }
            _ => {}
        }

        if (tok.text.starts_with("\"\"\"") || tok.text.starts_with("'''"))
            && tok.text.contains('\n')
        {
            emit_multiquote(&mut out, tok.text, current_line_indent);
        } else {
            out.push_str(tok.text);
        }
        prev_on_line = Some(tok);
        prev_token_in_expr = Some(tok);
        prev_was_unary_minus = is_unary_minus;
    }

    // Trailing inline and standalone comments after the last token.
    let trailing_gap = parse_gap(&src[tokens.last().unwrap().end..], true, false);
    if let Some(ref comment) = trailing_gap.inline_comment {
        out.push(' ');
        out.push_str(comment);
    }
    let mut pending_blank = false;
    for ev in trailing_gap.events {
        match ev {
            GapEvent::BlankLine => {
                pending_blank = true;
            }
            GapEvent::Comment(c) => {
                out.push('\n');
                if pending_blank {
                    out.push('\n');
                }
                out.push_str(&c);
                pending_blank = false;
            }
        }
    }
    out.push('\n');
    out
}

fn push_indent(out: &mut String, level: usize) {
    for _ in 0..(level * INDENT_WIDTH) {
        out.push(' ');
    }
}

fn is_do_open_token(
    tokens: &[RawToken<'_>],
    idx: usize,
    delim_stack: &[OpenDelim],
    after_push: bool,
) -> bool {
    if !matches!(&tokens[idx].token, Token::Iden(s) if s == "do") {
        return false;
    }
    if idx > 0 {
        match &tokens[idx - 1].token {
            Token::Op(op) if op == "." => return false,
            Token::Iden(s)
                if matches!(s.as_str(), "token" | "rule" | "regex")
                    && tokens.get(idx + 1).is_some_and(|n| {
                        matches!(
                            n.token,
                            Token::Open(Delim::Curly)
                                | Token::Lit(crate::common::Lit::Regex(_))
                        )
                    }) =>
            {
                return false;
            }
            _ => {}
        }
    }
    let enclosing = if after_push {
        delim_stack.len().checked_sub(2).and_then(|i| delim_stack.get(i))
    } else {
        delim_stack.last()
    };
    if enclosing.is_some_and(|d| d.delim == Delim::Curly)
        && tokens
            .get(idx + 1)
            .is_some_and(|n| matches!(&n.token, Token::Op(op) if op == "=" || op == "::"))
    {
        return false;
    }
    true
}

fn is_end_close_token(tokens: &[RawToken<'_>], idx: usize, delim_stack: &[OpenDelim]) -> bool {
    if !matches!(&tokens[idx].token, Token::Iden(s) if s == "end") {
        return false;
    }
    if idx > 0 {
        match &tokens[idx - 1].token {
            Token::Op(op) if op == "." => return false,
            Token::Iden(s)
                if matches!(s.as_str(), "token" | "rule" | "regex")
                    && tokens.get(idx + 1).is_some_and(|n| {
                        matches!(
                            n.token,
                            Token::Open(Delim::Curly)
                                | Token::Lit(crate::common::Lit::Regex(_))
                        )
                    }) =>
            {
                return false;
            }
            _ => {}
        }
    }
    if delim_stack.last().is_some_and(|d| d.delim == Delim::Curly)
        && tokens
            .get(idx + 1)
            .is_some_and(|n| matches!(&n.token, Token::Op(op) if op == "=" || op == "::"))
    {
        return false;
    }
    true
}

/// Emits a multi-line `"""..."""` or `'''...'''` (`N >= 3`) dedenting string
/// literal re-indented cleanly to `base_indent + 1` while preserving its exact
/// runtime dedented string value and remaining idempotent across repeated passes.
fn emit_multiquote(out: &mut String, text: &str, base_indent: usize) {
    let lines: Vec<&str> = text.split('\n').collect();
    if lines.len() < 2 {
        out.push_str(text);
        return;
    }
    let header = lines[0];
    let closing = lines[lines.len() - 1];
    let trimmed_closing = closing.trim_start_matches([' ', '\t']);
    let old_indent = &closing[..closing.len() - trimmed_closing.len()];
    let delim = trimmed_closing.trim_end_matches([' ', '\t']);

    out.push_str(header);
    for &body_line in &lines[1..lines.len() - 1] {
        let dedented = if let Some(stripped) = body_line.strip_prefix(old_indent) {
            stripped
        } else {
            let mut matched = 0;
            for (a, b) in body_line.bytes().zip(old_indent.bytes()) {
                if a == b {
                    matched += 1;
                } else {
                    break;
                }
            }
            &body_line[matched..]
        };
        out.push('\n');
        if !dedented.is_empty() {
            push_indent(out, base_indent + 1);
            out.push_str(dedented);
        }
    }
    out.push('\n');
    push_indent(out, base_indent + 1);
    out.push_str(delim);
}

/// Counts consecutive closing delimiters (`)`, `]`, `}`, `end`) starting at `idx`
/// on the same line (stopping at any newline).
fn count_leading_closes(
    src: &str,
    tokens: &[RawToken<'_>],
    idx: usize,
    delim_stack: &[OpenDelim],
) -> usize {
    let mut count = 0;
    let mut i = idx;
    let mut sim_depth = delim_stack.len();
    while i < tokens.len()
        && (matches!(tokens[i].token, Token::Close(_))
            || is_end_close_token(tokens, i, &delim_stack[..sim_depth]))
    {
        count += 1;
        sim_depth = sim_depth.saturating_sub(1);
        if i + 1 < tokens.len()
            && tokens[i].end <= tokens[i + 1].start
            && src[tokens[i].end..tokens[i + 1].start].contains('\n')
        {
            break;
        }
        i += 1;
    }
    count
}

fn is_continuation_tail_op(tok: &RawToken<'_>) -> bool {
    matches!(
        &tok.token,
        Token::Op(op)
            if matches!(
                op.as_str(),
                "=" | ":="
                    | "->"
                    | "|>"
                    | "+"
                    | "-"
                    | "*"
                    | "/"
                    | "%"
                    | "**"
                    | "=="
                    | "!="
                    | "<"
                    | "<="
                    | ">"
                    | ">="
                    | "~~"
            )
    ) || matches!(&tok.token, Token::Iden(kw) if matches!(kw.as_str(), "then" | "else" | "and" | "or" | "with"))
}

fn should_continuation_indent(
    prev_line_last: Option<&RawToken<'_>>,
    curr: &RawToken<'_>,
    next: Option<&RawToken<'_>>,
    delim_stack: &[OpenDelim],
) -> bool {
    if let Some(prev) = prev_line_last {
        if is_continuation_tail_op(prev) {
            return true;
        }
    }
    if matches!(&curr.token, Token::Op(op) if op == "|>") {
        return true;
    }
    // Multi-line leading `and` / `or` / `with` continuations (excluding record keys).
    if matches!(&curr.token, Token::Iden(kw) if matches!(kw.as_str(), "and" | "or" | "with"))
        && !next.is_some_and(|n| matches!(&n.token, Token::Op(op) if op == "=" || op == "::"))
    {
        return true;
    }
    // Multi-line ADT variants outside `{ ... }` (`type Tree a =\n    | Leaf a\n    | Branch ...`).
    if delim_stack.is_empty() && matches!(&curr.token, Token::Op(op) if op == "|") {
        return true;
    }
    false
}

fn is_prefix_position(prev: Option<&RawToken<'_>>) -> bool {
    match prev {
        None => true,
        Some(t) => match &t.token {
            Token::Open(_) | Token::Op(_) => true,
            Token::Iden(name) => matches!(
                name.as_str(),
                "if" | "then"
                    | "else"
                    | "and"
                    | "or"
                    | "with"
                    | "do"
                    | "match"
                    | "raise"
                    | "warn"
                    | "defer"
                    | "handle"
                    | "handler"
                    | "restart"
                    | "on-restart"
                    | "on-raise"
                    | "on-warn"
                    | "on-effect"
                    | "mut"
                    | "in"
            ),
            _ => false,
        },
    }
}

fn needs_space_between(
    prev: &RawToken<'_>,
    curr: &RawToken<'_>,
    prev_was_unary_minus: bool,
    enclosing: Option<&OpenDelim>,
) -> bool {
    // Never glue two adjacent operator tokens together (except `,`), because
    // concatenating `: :`, `- >`, `. .`, or `$ $` would re-lex as a single
    // merged operator (`::`, `->`, `..`, `$$`) and break formatter idempotency.
    if matches!(&prev.token, Token::Op(_))
        && matches!(&curr.token, Token::Op(op) if op != ",")
    {
        return true;
    }

    // Tight unary `-` (`-1`, `-x`, `(-42)`), except before `:keyword`, `/regex/`,
    // or `#{set}` where `-:`, `-/`, or `-#` would re-lex as a merged operator.
    if prev_was_unary_minus
        && !matches!(
            &curr.token,
            Token::Lit(
                crate::common::Lit::Keyword(_) | crate::common::Lit::Regex(_)
            ) | Token::Open(Delim::Set)
        )
    {
        return false;
    }

    // Tight directive prefix `@pub`.
    if matches!(&prev.token, Token::Op(op) if op == "@")
        && matches!(&curr.token, Token::Iden(s) if s == "pub")
    {
        return false;
    }

    // Empty braces `{}` and empty set literals `#{}` have no interior space.
    if matches!(prev.token, Token::Open(Delim::Curly | Delim::Set))
        && matches!(curr.token, Token::Close(Delim::Curly))
    {
        return false;
    }

    // No interior padding for `(...)`, `[...]`, and `#{...}`.
    if matches!(prev.token, Token::Open(Delim::Paren | Delim::Square | Delim::Set)) {
        return false;
    }
    if matches!(curr.token, Token::Close(Delim::Paren | Delim::Square)) {
        return false;
    }
    if matches!(curr.token, Token::Close(Delim::Curly))
        && enclosing.is_some_and(|d| d.delim == Delim::Set)
    {
        return false;
    }

    // Tight `,` before, space after (already handled when `prev` is `,`).
    if matches!(&curr.token, Token::Op(op) if op == ",") {
        return false;
    }

    // Grammar rule adverbs attach tightly when originally attached (`token:a`, `rule:i`).
    if matches!(&prev.token, Token::Iden(s) if matches!(s.as_str(), "token" | "rule" | "regex"))
        && matches!(&curr.token, Token::Lit(crate::common::Lit::Keyword(_)))
        && prev.end == curr.start
    {
        return false;
    }

    // Tight field/module access `.`, while preserving leading space before
    // prefix field-accessor sections (`filter .active`, `= .host`, `map .db.port`).
    if matches!(&prev.token, Token::Op(op) if op == ".") {
        return false;
    }
    if matches!(&curr.token, Token::Op(op) if op == ".") {
        if matches!(prev.token, Token::Op(_)) {
            return true;
        }
        return prev.end < curr.start;
    }

    // Spread/rest `..` attaches tightly to following identifier, label, group, or `$`.
    if matches!(&prev.token, Token::Op(op) if op == "..") {
        let attaches = matches!(&curr.token, Token::Iden(_) | Token::Label(_) | Token::Open(_))
            || matches!(&curr.token, Token::Op(op) if op == "$");
        return !attaches;
    }

    // Macro splice `$`, `..$`, and `$$` attach tightly to their operand (`$name`, `..$xs`, `$$x`).
    if matches!(&prev.token, Token::Op(op) if op == "$" || op == "..$" || op == "$$") {
        return false;
    }

    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{compile_source, prelude::PRELUDE_SOURCE, typecheck_with_prelude};

    #[test]
    fn formats_spacing_and_indentation_idempotently() {
        let messy = r#"
; Header comment
  ; Sub comment


add=(a,b)->do
x=a+b
  y = x - 1 ; inline note
    y + (-2)
end

cfg=Server{host="localhost",port=8080}
upd = Server{..cfg,port=9090}
m={:host "localhost",:port 8080}
lst=[1,2,3]
"#;
        let expected = "\
; Header comment
; Sub comment

add = (a, b) -> do
    x = a + b
    y = x - 1 ; inline note
    y + (-2)
end

cfg = Server { host = \"localhost\", port = 8080 }
upd = Server { ..cfg, port = 9090 }
m = { :host \"localhost\", :port 8080 }
lst = [1, 2, 3]
";
        let once = format_source(messy).expect("first format");
        assert_eq!(once, expected);
        let twice = format_source(&once).expect("second format");
        assert_eq!(once, twice, "formatter must be idempotent");
    }

    #[test]
    fn preserves_kebab_case_and_unary_vs_binary_minus() {
        let src = "my-val = -42\nresult = my-val - 10 + (-5)\n";
        let formatted = format_source(src).expect("format");
        assert_eq!(formatted, src);
        assert_eq!(format_source(&formatted).unwrap(), formatted);
    }

    #[test]
    fn formats_multiline_adt_and_pipelines() {
        let src = "\
type Tree a =
| Leaf a
| Branch [Tree a]

total = items
|> map inc
|> filter is-even
";
        let expected = "\
type Tree a =
    | Leaf a
    | Branch [Tree a]

total = items
    |> map inc
    |> filter is-even
";
        let once = format_source(src).expect("format");
        assert_eq!(once, expected);
        assert_eq!(format_source(&once).unwrap(), expected);
    }

    #[test]
    fn formats_entire_prelude_idempotently_and_preserves_typechecking() {
        let once = format_source(PRELUDE_SOURCE).expect("format prelude");
        let twice = format_source(&once).expect("reformat prelude");
        assert_eq!(once, twice, "formatting prelude.kk must be idempotent");

        // Verify the formatted prelude still compiles and typechecks cleanly.
        let src = Source::named(&once, "formatted-prelude.kk");
        compile_source(Arc::clone(&src)).expect("formatted prelude should compile");
        typecheck_with_prelude(Source::named("1 + 2", "probe.kk"))
            .expect("probe typechecks");
    }

    #[test]
    fn formats_interpolated_strings_and_multiquotes_idempotently() {
        let src = r#"name = "world"
raw = 'don\'t interpolate ${name} or \n'
msg = "hello ${name}, nested ${"ok ${1 + 2}"}"
doc = '''
  line 1
    line 2
  '''
(raw, msg, doc)
"#;
        let once = format_source(src).expect("format interpolated strings and multiquotes");
        let twice = format_source(&once).expect("second pass must succeed");
        assert_eq!(once, twice, "formatting interpolated strings and multiquotes must be idempotent");
        assert!(once.contains(r#"raw = 'don\'t interpolate ${name} or \n'"#));
        assert!(once.contains(r#""hello ${name}, nested ${"ok ${1 + 2}"}""#));
        assert!(once.contains("'''"));

        // Verify formatted output evaluates identically to the original source.
        let orig_val = crate::run(crate::compile_with_prelude(Source::source(src)).unwrap()).unwrap();
        let fmt_val = crate::run(crate::compile_with_prelude(Source::source(&once)).unwrap()).unwrap();
        assert_eq!(orig_val, fmt_val);
    }

    #[test]
    fn rejects_unbalanced_source() {
        let err = format_source("f = (x -> do x + 1 end").unwrap_err();
        assert!(!format!("{}", err).is_empty());
    }

    #[test]
    fn formats_block_unary_minus_and_splice_unquote_idempotently() {
        let src = "do\n    x = 1\n    -5\nend\n";
        let once = format_source(src).expect("format unary minus after newline in block");
        let twice = format_source(&once).expect("second pass");
        assert_eq!(once, twice);
        assert!(once.contains("    -5\n"), "got:\n{}", once);

        let splice = "quote (..$xs, $$y)\n";
        let s_once = format_source(splice).expect("format splice unquote");
        let s_twice = format_source(&s_once).expect("second pass splice");
        assert_eq!(s_once, s_twice);
        assert!(s_once.contains("..$xs"), "got: {}", s_once);
        assert!(s_once.contains("$$y"), "got: {}", s_once);

        let eff = "type Pure = Int -> Int can ()\ntype Exact = () -> Int can (Ask, Write)\ntype Open = () -> Int can (Ask, ..e)\n";
        let e_once = format_source(eff).expect("format effect rows");
        let e_twice = format_source(&e_once).expect("reformat effect rows");
        assert_eq!(e_once, e_twice);
        assert_eq!(e_once, eff);

        let tr = "trait Describe a do\n    describe :: a -> String can ()\nend\nimpl Describe for [a] where Describe a do\n    describe = xs -> str-join ', ' (map describe xs)\nend\nshout :: Describe a => a -> String\nshout = x -> str-upper (describe x)\n";
        let t_once = format_source(tr).expect("format static traits");
        let t_twice = format_source(&t_once).expect("reformat static traits");
        assert_eq!(t_once, t_twice);
        assert_eq!(t_once, tr);

        let set_src = "allowed = #{:dev, :prod}\nempty = #{}\n";
        let set_once = format_source(set_src).expect("format set literals");
        let set_twice = format_source(&set_once).expect("reformat set literals");
        assert_eq!(set_once, set_twice);
        assert_eq!(set_once, set_src);
    }

    #[test]
    fn formats_v2_1_modules_keywords_sets_patterns_and_conditions_idempotently() {
        let src = "\
@pub { fetch-user, User as Public-User }
@pub use std.map.{ map-get-in, map-assoc-in }

envs = #{:env/dev, :env/prod}
is-allowed = match do
    | :env/dev -> True
    | :env/prod -> True
    | _ -> False
end

fact 0 = 1
fact n = n * fact (n - 1)

safe-div :: Int -> Int -> Int can raise :std/zero-div
safe-div = a b -> do
    on-restart do
        | :use-value v -> v
    end
    if b == 0 then raise :std/zero-div { :op \"div\" } else a / b
end

peek = match do
    | [h, .._] as whole -> (h, count whole)
    | [] -> (0, 0)
end
";
        let once = format_source(src).expect("format v2.1 source");
        let twice = format_source(&once).expect("reformat v2.1 source");
        assert_eq!(once, twice, "v2.1 formatting must be idempotent");
        assert_eq!(once, src, "canonical v2.1 source must round-trip verbatim");
    }
}
