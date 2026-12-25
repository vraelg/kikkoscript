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
    construct::token::{Delim, DoEndElseTracker, Token},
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TypeMode {
    /// Normal value or pattern mode: `Label [` is spaced (`Some [1, 2]`).
    Value,
    /// Inside `[opaque] type Name[a, ...] =` header (before `=`).
    TypeDeclHeader,
    /// Inside `[opaque] type Name[a, ...] = ...` body (ADT variants, alias, or contract base).
    TypeDeclBody,
    /// Inside `[opaque] record Name[a, ...] =` header (before `{`).
    RecordDeclHeader,
    /// Inside `trait Name[a, ...] [can e] [=]` header (before `do`).
    TraitHeader,
    /// Inside `impl [C =>] Trait for Target [can e] [where C] [=]` header (before `do`).
    ImplHeader,
    /// Full type signature (`name :: T`, `x :: T = ...`, `trait` method sig).
    FullTypeSig,
    /// Inline value or pattern type ascription (`x :: T` without `=` ahead).
    InlineTypeAnn,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BlockKind {
    Normal,
    Trait,
    TypeAdt,
    Match,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FmtDoOwner {
    /// `with`, `handler`, `on-restart`, `on-raise`, `on-warn`, `on-effect`:
    /// the next `do` in this delimiter scope opens a `BlockKind::Match` block.
    ImmediateMatch,
    /// `match` waiting for its arms `do ... end` block (after any scrutinee
    /// expression, including a `do ... end` scrutinee block).
    Match {
        has_expr: bool,
        prev_is_op: bool,
        match_idx: usize,
    },
    /// `handle` or `restart` waiting for its matching `with`.
    HandleBeforeWith,
    /// `if-let` or `when-match` waiting for its top-level `=`.
    BindBeforeEq,
    /// Construct expecting a `BlockKind::Normal` `do ... end` block.
    ExpectNormalDo {
        needs_expr: bool,
        has_expr: bool,
        prev_is_op: bool,
    },
}

#[derive(Default)]
struct ScanCaches {
    /// Per-delimiter-depth same-line `=` lookahead cache `(stop_idx, last_eq_idx)`,
    /// cleared at the active delimiter depth on every newline and truncated on
    /// delimiter close so outer scopes stay cached across multiline inner groups.
    assign_scopes: Vec<Option<(usize, Option<usize>)>>,
    /// Per-delimiter-depth cached contiguous `|`-block `(start_idx, end_idx, is_arm)`
    /// verdict for `is_match_arm_bar_line`, truncated on delimiter close so nested
    /// `match` arms never read an enclosing scope's verdict and multi-line union
    /// continuations stay O(N).
    bar_block: Vec<Option<(usize, usize, bool)>>,
    /// Lazy O(N) map from every `Token::Open` or non-chain `do` opener index to
    /// its matching `Token::Close` or `end` closer index, built on demand so
    /// forward scanners skip balanced nested groups in O(1).
    open_to_close: Option<HashMap<usize, usize>>,
    /// Memoized verdicts of `do_block_has_following_match_do` keyed by the
    /// candidate scrutinee `do` token index so repeated barless `match do ... end`
    /// chains stay O(N) overall.
    match_do_follow: HashMap<usize, bool>,
}

#[derive(Debug, Clone, Default)]
struct FmtDoOwnerStack {
    owners: Vec<FmtDoOwner>,
    handle_before_with_count: usize,
}

#[derive(Debug, Clone)]
struct OpenDelim {
    delim: Delim,
    close_indent: usize,
    inner_indent: usize,
    /// `true` when this delimiter was opened inside a type context so its
    /// contents format `Label[` tightly.
    is_type_delim: bool,
    /// `TypeMode` restored when this delimiter closes.
    outer_type_mode: TypeMode,
    /// Kind of `do ... end` block (`Normal`, `Trait`, `TypeAdt`, or `Match`).
    block_kind: BlockKind,
    /// Tracks same-line `else if ... do` / `else if-let ... do` / `else when-match ... do`
    /// chains inside `Delim::DoEnd` so chained `do` openers share the enclosing `end`.
    else_tracker: DoEndElseTracker,
    /// Pending keyword owners (`match`, `with`, `handle`, `if`, etc.) inside this
    /// delimiter frame so nested scrutinee `do ... end` blocks never steal `BlockKind::Match`.
    pending_do_owners: FmtDoOwnerStack,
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
    // Strip at most ONE leading `#!` shebang line non-recursively so hostile
    // inputs with thousands of `#!` lines cannot overflow the native stack, and
    // verify the complete final output (including the shebang) after formatting.
    // Do NOT blindly replace bare `\r` with `\n` across raw source: the lexer
    // treats bare `\r` as horizontal whitespace in code and preserves it
    // verbatim inside string literals. Only `\r\n` line endings are normalized.
    let (shebang_opt, body_str): (Option<&str>, &str) = if input.starts_with("#!") {
        if let Some(nl) = input.find('\n') {
            let shebang = input[..nl].strip_suffix('\r').unwrap_or(&input[..nl]);
            (Some(shebang), &input[nl + 1..])
        } else {
            let shebang = input.strip_suffix('\r').unwrap_or(input);
            return Ok(format!("{}\n", shebang));
        }
    } else {
        (None, input)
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
        // Interpolated strings (`"hi ${name}"`, `"""..."""`) lex into a synthetic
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

    // Track line state for spacing, unary `-`/`+`, continuation indent, and
    // type-vs-value context for `Label[` vs `Label [`.
    let mut at_line_start = true;
    let mut current_line_indent: usize = 0;
    let mut prev_on_line: Option<&RawToken<'_>> = None;
    let mut prev_was_unary_sign = false;
    let mut prev_was_grammar_adverb = false;
    let mut prev_line_last_tok: Option<&RawToken<'_>> = None;
    let mut prev_tok_was_do_open = false;
    let mut line_tok_count: usize = 0;
    let mut type_mode = TypeMode::Value;
    let mut root_do_owners = FmtDoOwnerStack::default();
    let mut caches = ScanCaches::default();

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
                let delim_just_opened_on_prev_line =
                    matches!(tokens[idx - 1].token, Token::Open(_)) || prev_tok_was_do_open;
                if let Some(d) = delim_stack.last_mut() {
                    if d.delim == Delim::DoEnd {
                        d.else_tracker.on_sep();
                    }
                }
                if let Some(slot) = caches.assign_scopes.get_mut(delim_stack.len()) {
                    *slot = None;
                }
                out.push('\n');
                at_line_start = true;
                prev_on_line = None;
                prev_was_unary_sign = false;
                prev_was_grammar_adverb = false;
                line_tok_count = 0;

                let had_blank_line = gap
                    .events
                    .iter()
                    .any(|ev| matches!(ev, GapEvent::BlankLine));
                if !delim_stack.last().is_some_and(|d| d.is_type_delim) {
                    type_mode = transition_type_mode_on_newline(
                        type_mode,
                        prev_line_last_tok,
                        src,
                        tokens,
                        idx,
                        had_blank_line,
                        &delim_stack,
                        &mut caches,
                    );
                }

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
                            out.push_str(c);
                            out.push('\n');
                        }
                    }
                }
            }
        }

        let in_type_context =
            type_mode != TypeMode::Value || delim_stack.last().is_some_and(|d| d.is_type_delim);

        if at_line_start {
            // Compute the indentation for this new line.
            let leading_closes = count_leading_closes(src, tokens, idx, &delim_stack);
            let is_do_end_else_line = leading_closes == 0
                && delim_stack.last().is_some_and(|d| d.delim == Delim::DoEnd)
                && matches!(&tok.token, Token::Iden(kw) if kw == "else")
                && !tokens
                    .get(idx + 1)
                    .is_some_and(|n| matches!(&n.token, Token::Op(op, _) if op == "=" || op == "::"));
            let base_indent = if leading_closes > 0 {
                let target_idx = delim_stack.len().saturating_sub(leading_closes);
                delim_stack.get(target_idx).map_or(0, |d| d.close_indent)
            } else if is_do_end_else_line {
                delim_stack.last().map_or(0, |d| d.close_indent)
            } else {
                let mut indent = delim_stack.last().map_or(0, |d| d.inner_indent);
                if should_continuation_indent(
                    prev_line_last_tok,
                    prev_tok_was_do_open,
                    tok,
                    tokens.get(idx + 1),
                    type_mode,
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
            if needs_space_between(
                src,
                prev,
                tok,
                tokens.get(idx + 1),
                prev_was_unary_sign,
                prev_was_grammar_adverb,
                delim_stack.last(),
                in_type_context,
            ) {
                out.push(' ');
            }
        }

        // Preserve exact unary `-` / `+` spacing from the lexer so expressions
        // like `add -5 +3` stay semantically intact and idempotent.
        let is_unary_sign = matches!(
            &tok.token,
            Token::Op(op, spacing) if (op == "-" || op == "+") && spacing.is_prefix()
        );
        let is_grammar_adverb = prev_on_line.is_some_and(|prev| {
            (matches!(
                &prev.token,
                Token::Iden(s) if matches!(s.as_str(), "grammar" | "token" | "rule" | "regex")
            ) || prev_was_grammar_adverb)
                && matches!(&tok.token, Token::Lit(crate::common::Lit::Keyword(_)))
                && prev.end == tok.start
        });

        // Update delimiter stack and type-context state machine.
        let prev_is_dot = prev_on_line
            .is_some_and(|p| matches!(&p.token, Token::Op(op, _) if op == "."));
        let prev_tok_is_dot =
            idx > 0 && matches!(&tokens[idx - 1].token, Token::Op(op, _) if op == ".");
        let next_tok = tokens.get(idx + 1);
        let mut cur_tok_was_do_open = false;
        match tok.token {
            Token::Open(ref delim) => {
                let is_record_body = type_mode == TypeMode::RecordDeclHeader
                    && matches!(delim, Delim::Curly);
                let is_type_delim = in_type_context || is_record_body;
                let outer_type_mode = if is_record_body {
                    TypeMode::Value
                } else {
                    type_mode
                };
                delim_stack.push(OpenDelim {
                    delim: delim.clone(),
                    close_indent: current_line_indent,
                    inner_indent: current_line_indent + 1,
                    is_type_delim,
                    outer_type_mode,
                    block_kind: BlockKind::Normal,
                    else_tracker: DoEndElseTracker::default(),
                    pending_do_owners: FmtDoOwnerStack::default(),
                });
                if is_record_body {
                    type_mode = TypeMode::Value;
                }
            }
            Token::Close(_) => {
                if let Some(popped) = delim_stack.pop() {
                    type_mode = popped.outer_type_mode;
                }
                caches.assign_scopes.truncate(delim_stack.len() + 1);
                caches.bar_block.truncate(delim_stack.len() + 1);
                if let Some(d) = delim_stack.last_mut() {
                    if d.delim == Delim::DoEnd {
                        d.else_tracker.on_nested_group_complete();
                    }
                }
                do_owners_on_nested_group_complete(active_do_owners(
                    &mut root_do_owners,
                    &mut delim_stack,
                ));
            }
            _ if is_do_open_token(tokens, idx, &delim_stack) => {
                cur_tok_was_do_open = true;
                let is_chain_do = delim_stack
                    .last_mut()
                    .is_some_and(|d| d.delim == Delim::DoEnd && d.else_tracker.on_do());
                if is_chain_do {
                    type_mode = TypeMode::Value;
                } else {
                    let (is_type_delim, block_kind) = match type_mode {
                        TypeMode::TypeDeclBody => (true, BlockKind::TypeAdt),
                        TypeMode::TraitHeader => (false, BlockKind::Trait),
                        TypeMode::ImplHeader => (false, BlockKind::Normal),
                        _ => {
                            let enclosing_in_curly = delim_stack.last().is_some_and(|d| {
                                matches!(d.delim, Delim::Curly | Delim::NsCurly(_))
                            });
                            let owners =
                                active_do_owners(&mut root_do_owners, &mut delim_stack);
                            let bk = consume_do_owner(
                                src,
                                tokens,
                                idx,
                                enclosing_in_curly,
                                owners,
                                &mut caches,
                            );
                            (false, bk)
                        }
                    };
                    delim_stack.push(OpenDelim {
                        delim: Delim::DoEnd,
                        close_indent: current_line_indent,
                        inner_indent: current_line_indent + 1,
                        is_type_delim,
                        outer_type_mode: TypeMode::Value,
                        block_kind,
                        else_tracker: DoEndElseTracker::default(),
                        pending_do_owners: FmtDoOwnerStack::default(),
                    });
                    type_mode = TypeMode::Value;
                }
            }
            _ if is_end_close_token(tokens, idx, &delim_stack) => {
                let closed_started_with_bar = if let Some(popped) = delim_stack.pop() {
                    type_mode = popped.outer_type_mode;
                    popped.delim == Delim::DoEnd && popped.else_tracker.started_with_bar()
                } else {
                    false
                };
                caches.assign_scopes.truncate(delim_stack.len() + 1);
                caches.bar_block.truncate(delim_stack.len() + 1);
                if let Some(d) = delim_stack.last_mut() {
                    if d.delim == Delim::DoEnd {
                        d.else_tracker
                            .on_nested_do_end_complete(closed_started_with_bar);
                    }
                }
                do_owners_on_nested_group_complete(active_do_owners(
                    &mut root_do_owners,
                    &mut delim_stack,
                ));
            }
            _ => {
                let next_is_field_op = next_tok.is_some_and(|n| {
                    matches!(&n.token, Token::Op(op, _) if op == "=" || op == "::")
                });
                let is_else_chain_head = delim_stack
                    .last()
                    .is_some_and(|d| d.delim == Delim::DoEnd && d.else_tracker.is_after_else());
                if !delim_stack.last().is_some_and(|d| d.is_type_delim) {
                    update_type_mode_for_token(
                        src,
                        tokens,
                        idx,
                        prev_on_line,
                        prev_is_dot,
                        next_tok,
                        line_tok_count,
                        &delim_stack,
                        &mut type_mode,
                        &mut caches,
                    );
                    if type_mode == TypeMode::Value {
                        let owners = active_do_owners(&mut root_do_owners, &mut delim_stack);
                        update_do_owners_for_token(
                            owners,
                            &tok.token,
                            idx,
                            prev_tok_is_dot,
                            next_is_field_op,
                            is_else_chain_head,
                        );
                    }
                }
                if let Some(d) = delim_stack.last_mut() {
                    if d.delim == Delim::DoEnd {
                        d.else_tracker
                            .on_token(&tok.token, prev_tok_is_dot, next_is_field_op);
                    }
                }
            }
        }
        prev_tok_was_do_open = cur_tok_was_do_open;

        if (tok.text.starts_with("\"\"\"") || tok.text.starts_with("'''"))
            && tok.text.contains('\n')
        {
            emit_multiquote(&mut out, tok.text, current_line_indent);
        } else if matches!(
            &tok.token,
            Token::Iden(s) if matches!(s.as_str(), "token" | "rule" | "regex")
        ) && (tok.text.starts_with("proto") || tok.text.starts_with("multi"))
            && tok.text.len() > 5
            && matches!(tok.text.as_bytes()[5], b' ' | b'\t')
        {
            out.push_str(&tok.text[..5]);
            out.push(' ');
            out.push_str(tok.text[5..].trim_start_matches([' ', '\t']));
        } else {
            out.push_str(tok.text);
        }
        prev_on_line = Some(tok);
        prev_was_unary_sign = is_unary_sign;
        prev_was_grammar_adverb = is_grammar_adverb;
        line_tok_count += 1;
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

fn is_do_open_with_curly(tokens: &[RawToken<'_>], idx: usize, in_curly: bool) -> bool {
    if !matches!(&tokens[idx].token, Token::Iden(s) if s == "do") {
        return false;
    }
    if idx > 0 {
        match &tokens[idx - 1].token {
            Token::Op(op, _) if op == "." => return false,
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
    let next_is_eq = tokens
        .get(idx + 1)
        .is_some_and(|n| matches!(&n.token, Token::Op(op, _) if op == "="));
    let next_is_colon = tokens
        .get(idx + 1)
        .is_some_and(|n| matches!(&n.token, Token::Op(op, _) if op == "::"));
    let next_is_pun_end = tokens.get(idx + 1).is_some_and(|n| {
        matches!(&n.token, Token::Op(op, _) if op == ",")
            || matches!(n.token, Token::Close(Delim::Curly))
    });
    if next_is_eq || (in_curly && (next_is_colon || next_is_pun_end)) {
        return false;
    }
    true
}

fn is_do_open_token(tokens: &[RawToken<'_>], idx: usize, delim_stack: &[OpenDelim]) -> bool {
    let in_curly = delim_stack
        .last()
        .is_some_and(|d| matches!(d.delim, Delim::Curly | Delim::NsCurly(_)));
    is_do_open_with_curly(tokens, idx, in_curly)
}

fn is_end_close_with_curly(tokens: &[RawToken<'_>], idx: usize, in_curly: bool) -> bool {
    if !matches!(&tokens[idx].token, Token::Iden(s) if s == "end") {
        return false;
    }
    if idx > 0 {
        match &tokens[idx - 1].token {
            Token::Op(op, _) if op == "." => return false,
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
    let next_is_eq = tokens
        .get(idx + 1)
        .is_some_and(|n| matches!(&n.token, Token::Op(op, _) if op == "="));
    if next_is_eq || in_curly {
        return false;
    }
    true
}

fn is_end_close_token(tokens: &[RawToken<'_>], idx: usize, delim_stack: &[OpenDelim]) -> bool {
    let in_curly = delim_stack
        .last()
        .is_some_and(|d| matches!(d.delim, Delim::Curly | Delim::NsCurly(_)));
    is_end_close_with_curly(tokens, idx, in_curly)
}

fn active_do_owners<'a>(
    root: &'a mut FmtDoOwnerStack,
    delim_stack: &'a mut [OpenDelim],
) -> &'a mut FmtDoOwnerStack {
    if let Some(top) = delim_stack.last_mut() {
        &mut top.pending_do_owners
    } else {
        root
    }
}

fn do_owners_on_nested_group_complete(stack: &mut FmtDoOwnerStack) {
    if let Some(
        FmtDoOwner::Match {
            ref mut has_expr,
            ref mut prev_is_op,
            ..
        }
        | FmtDoOwner::ExpectNormalDo {
            ref mut has_expr,
            ref mut prev_is_op,
            ..
        },
    ) = stack.owners.last_mut()
    {
        *has_expr = true;
        *prev_is_op = false;
    }
}

fn update_do_owners_for_token(
    stack: &mut FmtDoOwnerStack,
    tok: &Token,
    idx: usize,
    prev_is_dot: bool,
    next_is_field_op: bool,
    is_else_chain_head: bool,
) {
    match tok {
        Token::Label(_) | Token::Lit(_) => do_owners_on_nested_group_complete(stack),
        Token::Op(op, _) => {
            if op == "=" && matches!(stack.owners.last(), Some(FmtDoOwner::BindBeforeEq)) {
                *stack.owners.last_mut().unwrap() = FmtDoOwner::ExpectNormalDo {
                    needs_expr: true,
                    has_expr: false,
                    prev_is_op: true,
                };
            } else if let Some(
                FmtDoOwner::Match {
                    ref mut prev_is_op, ..
                }
                | FmtDoOwner::ExpectNormalDo {
                    ref mut prev_is_op, ..
                },
            ) = stack.owners.last_mut()
            {
                *prev_is_op = true;
            }
        }
        Token::Iden(word) => {
            if prev_is_dot || next_is_field_op {
                do_owners_on_nested_group_complete(stack);
                return;
            }
            match word.as_str() {
                "with" => {
                    if stack.handle_before_with_count > 0 {
                        if let Some(pos) = stack
                            .owners
                            .iter()
                            .rposition(|o| matches!(o, FmtDoOwner::HandleBeforeWith))
                        {
                            stack.owners.truncate(pos + 1);
                            *stack.owners.last_mut().unwrap() = FmtDoOwner::ImmediateMatch;
                            stack.handle_before_with_count -= 1;
                        }
                    }
                }
                "handler" | "on-restart" | "on-raise" | "on-warn" | "on-effect" => {
                    stack.owners.push(FmtDoOwner::ImmediateMatch);
                }
                "match" => {
                    stack.owners.push(FmtDoOwner::Match {
                        has_expr: false,
                        prev_is_op: true,
                        match_idx: idx,
                    });
                }
                "handle" | "restart" => {
                    stack.owners.push(FmtDoOwner::HandleBeforeWith);
                    stack.handle_before_with_count += 1;
                }
                "if-let" | "when-match" => {
                    if !is_else_chain_head {
                        stack.owners.push(FmtDoOwner::BindBeforeEq);
                    }
                }
                "if" => {
                    if !is_else_chain_head
                        && !matches!(stack.owners.last(), Some(FmtDoOwner::BindBeforeEq))
                    {
                        stack.owners.push(FmtDoOwner::ExpectNormalDo {
                            needs_expr: true,
                            has_expr: false,
                            prev_is_op: true,
                        });
                    }
                }
                "when-pipe" | "some-pipe" => {
                    stack.owners.push(FmtDoOwner::ExpectNormalDo {
                        needs_expr: true,
                        has_expr: false,
                        prev_is_op: true,
                    });
                }
                "mod" => {
                    stack.owners.push(FmtDoOwner::ExpectNormalDo {
                        needs_expr: false,
                        has_expr: false,
                        prev_is_op: false,
                    });
                }
                "and" | "or" | "quote" | "comment" | "defer" | "raise" | "warn" | "where" => {
                    if let Some(
                        FmtDoOwner::Match {
                            ref mut prev_is_op, ..
                        }
                        | FmtDoOwner::ExpectNormalDo {
                            ref mut prev_is_op, ..
                        },
                    ) = stack.owners.last_mut()
                    {
                        *prev_is_op = true;
                    }
                }
                _ => do_owners_on_nested_group_complete(stack),
            }
        }
        Token::Open(_) | Token::Close(_) | Token::Sep | Token::Discard => {}
    }
}

fn build_open_to_close_map(src: &str, tokens: &[RawToken<'_>]) -> HashMap<usize, usize> {
    let mut map = HashMap::new();
    let mut stack: Vec<(Delim, usize, DoEndElseTracker)> = Vec::new();
    for (i, tok) in tokens.iter().enumerate() {
        if i > 0
            && tokens[i - 1].end <= tok.start
            && src[tokens[i - 1].end..tok.start].contains('\n')
        {
            if let Some((Delim::DoEnd, _, tr)) = stack.last_mut() {
                tr.on_sep();
            }
        }
        let in_curly = stack
            .last()
            .is_some_and(|(d, _, _)| matches!(d, Delim::Curly | Delim::NsCurly(_)));
        let prev_tok_is_dot =
            i > 0 && matches!(&tokens[i - 1].token, Token::Op(op, _) if op == ".");
        let next_is_field_op = tokens
            .get(i + 1)
            .is_some_and(|n| matches!(&n.token, Token::Op(op, _) if op == "=" || op == "::"));
        match &tok.token {
            Token::Open(d) => stack.push((d.clone(), i, DoEndElseTracker::default())),
            Token::Close(_) => {
                if let Some((_, open_idx, _)) = stack.pop() {
                    map.insert(open_idx, i);
                }
                if let Some((Delim::DoEnd, _, tr)) = stack.last_mut() {
                    tr.on_nested_group_complete();
                }
            }
            _ if is_do_open_with_curly(tokens, i, in_curly) => {
                let is_chain = stack
                    .last_mut()
                    .is_some_and(|(d, _, tr)| *d == Delim::DoEnd && tr.on_do());
                if !is_chain {
                    stack.push((Delim::DoEnd, i, DoEndElseTracker::default()));
                }
            }
            _ if is_end_close_with_curly(tokens, i, in_curly) => {
                let started_with_bar = if let Some((Delim::DoEnd, open_idx, closed_tr)) = stack.pop()
                {
                    map.insert(open_idx, i);
                    closed_tr.started_with_bar()
                } else {
                    false
                };
                if let Some((Delim::DoEnd, _, tr)) = stack.last_mut() {
                    tr.on_nested_do_end_complete(started_with_bar);
                }
            }
            _ => {
                if let Some((Delim::DoEnd, _, tr)) = stack.last_mut() {
                    tr.on_token(&tok.token, prev_tok_is_dot, next_is_field_op);
                }
            }
        }
    }
    map
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ScanMatchInnerOwner {
    ImmediateMatch,
    Match {
        match_idx: usize,
        first_barless_do: Option<usize>,
        has_expr: bool,
        prev_is_op: bool,
    },
    HandleBeforeWith,
    BindBeforeEq,
    ExpectNormalDo {
        needs_expr: bool,
        has_expr: bool,
        prev_is_op: bool,
    },
}

fn scan_match_complete_expr(inner: &mut [ScanMatchInnerOwner], outer_prev_is_prefix: &mut bool) {
    match inner.last_mut() {
        Some(
            ScanMatchInnerOwner::Match {
                ref mut has_expr,
                ref mut prev_is_op,
                ..
            }
            | ScanMatchInnerOwner::ExpectNormalDo {
                ref mut has_expr,
                ref mut prev_is_op,
                ..
            },
        ) => {
            *has_expr = true;
            *prev_is_op = false;
        }
        Some(_) => {}
        None => {
            *outer_prev_is_prefix = false;
        }
    }
}

fn scan_match_mark_prefix(inner: &mut [ScanMatchInnerOwner], outer_prev_is_prefix: &mut bool) {
    match inner.last_mut() {
        Some(
            ScanMatchInnerOwner::Match {
                ref mut prev_is_op, ..
            }
            | ScanMatchInnerOwner::ExpectNormalDo {
                ref mut prev_is_op, ..
            },
        ) => {
            *prev_is_op = true;
        }
        Some(_) => {}
        None => {
            *outer_prev_is_prefix = true;
        }
    }
}

fn scan_match_finish_false(
    do_idx: usize,
    inner: &[ScanMatchInnerOwner],
    follow_cache: &mut HashMap<usize, bool>,
) -> bool {
    follow_cache.insert(do_idx, false);
    for owner in inner {
        if let ScanMatchInnerOwner::Match {
            first_barless_do: Some(d),
            ..
        } = *owner
        {
            follow_cache.insert(d, false);
        }
    }
    false
}

fn do_block_has_following_match_do(
    src: &str,
    tokens: &[RawToken<'_>],
    do_idx: usize,
    enclosing_in_curly: bool,
    caches: &mut ScanCaches,
) -> bool {
    if let Some(&cached) = caches.match_do_follow.get(&do_idx) {
        return cached;
    }
    let map = caches
        .open_to_close
        .get_or_insert_with(|| build_open_to_close_map(src, tokens));
    let follow_cache = &mut caches.match_do_follow;
    let Some(&end_idx) = map.get(&do_idx) else {
        follow_cache.insert(do_idx, false);
        return false;
    };
    let mut inner: Vec<ScanMatchInnerOwner> = Vec::new();
    let mut handle_before_with_count = 0usize;
    let mut outer_prev_is_prefix = false;
    let mut i = end_idx + 1;
    while i < tokens.len() {
        let prev = &tokens[i - 1];
        let curr = &tokens[i];
        if prev.end <= curr.start && src[prev.end..curr.start].contains('\n') {
            let continues = matches!(
                &curr.token,
                Token::Op(op, _) if matches!(op.as_str(), "|>" | "|?>")
            ) || matches!(
                &prev.token,
                Token::Op(op, _) if matches!(op.as_str(), "|>" | "|?>")
            );
            if !continues {
                return scan_match_finish_false(do_idx, &inner, follow_cache);
            }
        }
        let prev_is_dot = matches!(&prev.token, Token::Op(op, _) if op == ".");
        let next_is_field_op = tokens
            .get(i + 1)
            .is_some_and(|n| matches!(&n.token, Token::Op(op, _) if op == "=" || op == "::"));
        match &curr.token {
            Token::Open(_) => {
                if let Some(&close_idx) = map.get(&i) {
                    scan_match_complete_expr(&mut inner, &mut outer_prev_is_prefix);
                    i = close_idx + 1;
                    continue;
                }
                return scan_match_finish_false(do_idx, &inner, follow_cache);
            }
            Token::Close(_) => {
                return scan_match_finish_false(do_idx, &inner, follow_cache);
            }
            _ if is_do_open_with_curly(tokens, i, enclosing_in_curly) => {
                let Some(&close_idx) = map.get(&i) else {
                    return scan_match_finish_false(do_idx, &inner, follow_cache);
                };
                match inner.last_mut() {
                    Some(ScanMatchInnerOwner::ImmediateMatch) => {
                        inner.pop();
                        scan_match_complete_expr(&mut inner, &mut outer_prev_is_prefix);
                        i = close_idx + 1;
                        continue;
                    }
                    Some(ScanMatchInnerOwner::Match {
                        match_idx,
                        first_barless_do,
                        has_expr,
                        prev_is_op,
                    }) => {
                        let next_is_bar = tokens
                            .get(i + 1)
                            .is_some_and(|t| matches!(&t.token, Token::Op(op, _) if op == "|"));
                        let is_point_free_bar_arms =
                            !*has_expr && i == *match_idx + 1 && next_is_bar;
                        if is_point_free_bar_arms {
                            inner.pop();
                            scan_match_complete_expr(&mut inner, &mut outer_prev_is_prefix);
                        } else if *has_expr && !*prev_is_op {
                            if let Some(d) = *first_barless_do {
                                follow_cache.insert(d, true);
                            }
                            inner.pop();
                            scan_match_complete_expr(&mut inner, &mut outer_prev_is_prefix);
                        } else {
                            if !*has_expr && i == *match_idx + 1 && !next_is_bar {
                                *first_barless_do = Some(i);
                            }
                            *has_expr = true;
                            *prev_is_op = false;
                        }
                        i = close_idx + 1;
                        continue;
                    }
                    Some(ScanMatchInnerOwner::ExpectNormalDo {
                        needs_expr,
                        has_expr,
                        prev_is_op,
                    }) => {
                        if !*needs_expr || (*has_expr && !*prev_is_op) {
                            inner.pop();
                            scan_match_complete_expr(&mut inner, &mut outer_prev_is_prefix);
                        } else {
                            *has_expr = true;
                            *prev_is_op = false;
                        }
                        i = close_idx + 1;
                        continue;
                    }
                    Some(
                        ScanMatchInnerOwner::HandleBeforeWith | ScanMatchInnerOwner::BindBeforeEq,
                    ) => {
                        i = close_idx + 1;
                        continue;
                    }
                    None => {
                        if outer_prev_is_prefix {
                            outer_prev_is_prefix = false;
                            i = close_idx + 1;
                            continue;
                        }
                        follow_cache.insert(do_idx, true);
                        return true;
                    }
                }
            }
            _ if is_end_close_with_curly(tokens, i, enclosing_in_curly) => {
                return scan_match_finish_false(do_idx, &inner, follow_cache);
            }
            Token::Op(op, _) => match op.as_str() {
                "=" if matches!(inner.last(), Some(ScanMatchInnerOwner::BindBeforeEq)) => {
                    *inner.last_mut().unwrap() = ScanMatchInnerOwner::ExpectNormalDo {
                        needs_expr: true,
                        has_expr: false,
                        prev_is_op: true,
                    };
                }
                "," | "=" | "->" => {
                    return scan_match_finish_false(do_idx, &inner, follow_cache);
                }
                _ => {
                    scan_match_mark_prefix(&mut inner, &mut outer_prev_is_prefix);
                }
            },
            Token::Iden(word) => {
                if prev_is_dot || next_is_field_op {
                    scan_match_complete_expr(&mut inner, &mut outer_prev_is_prefix);
                } else {
                    match word.as_str() {
                        "else" => {
                            return scan_match_finish_false(do_idx, &inner, follow_cache);
                        }
                        "with" => {
                            if handle_before_with_count == 0 {
                                return scan_match_finish_false(do_idx, &inner, follow_cache);
                            }
                            if let Some(pos) = inner
                                .iter()
                                .rposition(|o| matches!(o, ScanMatchInnerOwner::HandleBeforeWith))
                            {
                                for popped in inner.drain(pos + 1..) {
                                    if let ScanMatchInnerOwner::Match {
                                        first_barless_do: Some(d),
                                        ..
                                    } = popped
                                    {
                                        follow_cache.insert(d, false);
                                    }
                                }
                                *inner.last_mut().unwrap() = ScanMatchInnerOwner::ImmediateMatch;
                                handle_before_with_count -= 1;
                            } else {
                                return scan_match_finish_false(do_idx, &inner, follow_cache);
                            }
                        }
                        "handler" | "on-restart" | "on-raise" | "on-warn" | "on-effect" => {
                            inner.push(ScanMatchInnerOwner::ImmediateMatch);
                        }
                        "match" => {
                            inner.push(ScanMatchInnerOwner::Match {
                                match_idx: i,
                                first_barless_do: None,
                                has_expr: false,
                                prev_is_op: true,
                            });
                        }
                        "handle" | "restart" => {
                            inner.push(ScanMatchInnerOwner::HandleBeforeWith);
                            handle_before_with_count += 1;
                        }
                        "if-let" | "when-match" => {
                            inner.push(ScanMatchInnerOwner::BindBeforeEq);
                        }
                        "if" => {
                            if !matches!(inner.last(), Some(ScanMatchInnerOwner::BindBeforeEq)) {
                                inner.push(ScanMatchInnerOwner::ExpectNormalDo {
                                    needs_expr: true,
                                    has_expr: false,
                                    prev_is_op: true,
                                });
                            }
                        }
                        "when-pipe" | "some-pipe" => {
                            inner.push(ScanMatchInnerOwner::ExpectNormalDo {
                                needs_expr: true,
                                has_expr: false,
                                prev_is_op: true,
                            });
                        }
                        "mod" => {
                            inner.push(ScanMatchInnerOwner::ExpectNormalDo {
                                needs_expr: false,
                                has_expr: false,
                                prev_is_op: false,
                            });
                        }
                        "and" | "or" | "quote" | "comment" | "defer" | "raise" | "warn"
                        | "where" => {
                            scan_match_mark_prefix(&mut inner, &mut outer_prev_is_prefix);
                        }
                        _ => {
                            scan_match_complete_expr(&mut inner, &mut outer_prev_is_prefix);
                        }
                    }
                }
            }
            Token::Label(_) | Token::Lit(_) => {
                scan_match_complete_expr(&mut inner, &mut outer_prev_is_prefix);
            }
            Token::Sep | Token::Discard => {}
        }
        i += 1;
    }
    scan_match_finish_false(do_idx, &inner, follow_cache)
}

fn consume_do_owner(
    src: &str,
    tokens: &[RawToken<'_>],
    do_idx: usize,
    enclosing_in_curly: bool,
    stack: &mut FmtDoOwnerStack,
    caches: &mut ScanCaches,
) -> BlockKind {
    match stack.owners.last().copied() {
        Some(FmtDoOwner::ImmediateMatch) => {
            stack.owners.pop();
            BlockKind::Match
        }
        Some(FmtDoOwner::Match {
            has_expr,
            prev_is_op,
            match_idx,
        }) => {
            let next_is_bar = tokens
                .get(do_idx + 1)
                .is_some_and(|t| matches!(&t.token, Token::Op(op, _) if op == "|"));
            let is_arms_block = (has_expr && !prev_is_op)
                || (!has_expr
                    && do_idx == match_idx + 1
                    && (next_is_bar
                        || !do_block_has_following_match_do(
                            src,
                            tokens,
                            do_idx,
                            enclosing_in_curly,
                            caches,
                        )));
            if is_arms_block {
                stack.owners.pop();
                BlockKind::Match
            } else {
                BlockKind::Normal
            }
        }
        Some(FmtDoOwner::ExpectNormalDo {
            needs_expr,
            has_expr,
            prev_is_op,
        }) => {
            if !needs_expr || (has_expr && !prev_is_op) {
                stack.owners.pop();
            }
            BlockKind::Normal
        }
        Some(FmtDoOwner::HandleBeforeWith | FmtDoOwner::BindBeforeEq) | None => BlockKind::Normal,
    }
}

/// Returns `true` when an interpolated multi-quote double-quoted string body
/// contains an unescaped `${...}` interpolation that spans a newline.
/// Delegates directly to `compiler::lex::find_interpolation_close` so quoted
/// strings (`"..."`, `'...'`, `"""..."""`, `'''...'''`), nested `${...}`,
/// custom `${=...=}` delimiters, and `;` comments inside `${...}` match the
/// compiler lexer identically.
fn multiquote_has_multiline_interp(text: &str) -> bool {
    let bytes = text.as_bytes();
    let qcount = bytes.iter().take_while(|&&b| b == b'"').count();
    let limit = bytes.len().saturating_sub(qcount);
    let mut i = qcount;
    while i < limit {
        if bytes[i] == b'\\' {
            i = (i + 2).min(limit);
            continue;
        }
        if bytes[i] == b'$' && i + 1 < limit && bytes[i + 1] == b'{' {
            match crate::compiler::lex::find_interpolation_close(text, i, limit) {
                Ok((expr_start, _expr_end, after_close)) => {
                    if text[expr_start..after_close].contains('\n') {
                        return true;
                    }
                    i = after_close;
                    continue;
                }
                Err(_) => return true,
            }
        }
        i += 1;
    }
    false
}

/// Emits a multi-line `"""..."""` or `'''...'''` (`N >= 3`) dedenting string
/// literal re-indented cleanly to `base_indent + 1` while preserving its exact
/// runtime dedented string value and remaining idempotent across repeated passes.
///
/// Falls back to verbatim emission whenever the literal does not match the
/// canonical dedenting heredoc layout (for instance, non-whitespace content
/// before the closing delimiter, content on the opening line, extra trailing
/// quotes, bare `\r`, or multi-line `${...}` interpolation) so re-indenting can
/// never alter the evaluated string value.
fn emit_multiquote(out: &mut String, text: &str, base_indent: usize) {
    let lines: Vec<&str> = text.split('\n').collect();
    if lines.len() < 2 {
        out.push_str(text);
        return;
    }
    let header_raw = lines[0];
    let header = header_raw.strip_suffix('\r').unwrap_or(header_raw);
    let Some(&quote_byte) = header.as_bytes().first() else {
        out.push_str(text);
        return;
    };
    if (quote_byte != b'"' && quote_byte != b'\'')
        || header.len() < 3
        || !header.bytes().all(|b| b == quote_byte)
    {
        out.push_str(text);
        return;
    }
    let qcount = header.len();

    let closing = lines[lines.len() - 1];
    let trimmed_closing = closing.trim_start_matches([' ', '\t']);
    // Only re-indent when the closing line has exclusively `[ ' ' | '\t' ]*`
    // followed by the exact `qcount` closing quotes (matching `compute_multiquote_dedent`
    // in `lex.rs`). Non-whitespace prefixes (e.g. `" '''`) or extra quotes
    // (`''''`) have dedent margin 0 and MUST be preserved verbatim.
    if trimmed_closing.len() != qcount || !trimmed_closing.bytes().all(|b| b == quote_byte) {
        out.push_str(text);
        return;
    }
    if lines[1..lines.len() - 1]
        .iter()
        .any(|l| l.strip_suffix('\r').unwrap_or(l).contains('\r'))
    {
        out.push_str(text);
        return;
    }
    if quote_byte == b'"' && multiquote_has_multiline_interp(text) {
        out.push_str(text);
        return;
    }

    let old_indent = &closing[..closing.len() - trimmed_closing.len()];
    let delim = trimmed_closing;

    out.push_str(header);
    for &raw_body_line in &lines[1..lines.len() - 1] {
        let body_line = raw_body_line.strip_suffix('\r').unwrap_or(raw_body_line);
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
        Token::Op(op, _)
            if matches!(
                op.as_str(),
                "=" | ":="
                    | "->"
                    | "|>"
                    | "|?>"
                    | "+"
                    | "-"
                    | "~"
                    | "++"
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
    ) || matches!(&tok.token, Token::Iden(kw) if matches!(kw.as_str(), "and" | "or" | "with"))
}

fn is_continuation_lead_op(tok: &RawToken<'_>) -> bool {
    match &tok.token {
        Token::Op(op, spacing) => match op.as_str() {
            "~" | "++" | "*" | "/" | "%" | "**" | "==" | "!=" | "<" | "<=" | ">" | ">=" | "~~" => {
                true
            }
            "+" | "-" => !spacing.is_prefix(),
            _ => false,
        },
        _ => false,
    }
}

fn should_continuation_indent(
    prev_line_last: Option<&RawToken<'_>>,
    prev_line_last_was_do_open: bool,
    curr: &RawToken<'_>,
    next: Option<&RawToken<'_>>,
    type_mode: TypeMode,
    delim_stack: &[OpenDelim],
) -> bool {
    if let Some(prev) = prev_line_last {
        if is_continuation_tail_op(prev) {
            return true;
        }
        // Multi-line leading infix binary operators (`~`, `++`, `+`, `-`, comparisons, etc.),
        // excluding prefix unary signs (`-5`, `+3`) and lines directly after an opening
        // delimiter, `do`, `,`, `else`, or blank line.
        let prev_allows_binary_cont = !prev_line_last_was_do_open
            && !matches!(prev.token, Token::Open(_))
            && !matches!(&prev.token, Token::Op(op, _) if op == ",")
            && !matches!(&prev.token, Token::Iden(kw) if kw == "else");
        if prev_allows_binary_cont && is_continuation_lead_op(curr) {
            return true;
        }
    }
    if matches!(&curr.token, Token::Op(op, _) if op == "|>" || op == "|?>") {
        return true;
    }
    // Multi-line leading `and` / `or` / `with` continuations (excluding record keys).
    if matches!(&curr.token, Token::Iden(kw) if matches!(kw.as_str(), "and" | "or" | "with"))
        && !next.is_some_and(|n| matches!(&n.token, Token::Op(op, _) if op == "=" || op == "::"))
    {
        return true;
    }
    // Multi-line ADT variants (`type Tree[a] =\n    | Leaf a\n    | Branch ...`),
    // both at top-level and inside `mod do ... end` or function `do ... end` blocks,
    // without affecting `match`/`handle`/`restart` arms or stacked `|` or-patterns.
    if type_mode == TypeMode::TypeDeclBody
        && !delim_stack
            .last()
            .is_some_and(|d| d.is_type_delim || d.block_kind == BlockKind::Match)
        && matches!(&curr.token, Token::Op(op, _) if op == "|")
    {
        return true;
    }
    false
}

fn is_decl_head_keyword(tok: &RawToken<'_>) -> bool {
    matches!(
        &tok.token,
        Token::Iden(kw)
            if matches!(
                kw.as_str(),
                "type" | "record" | "opaque" | "trait" | "impl" | "effect" | "macro" | "use"
            )
    ) || matches!(&tok.token, Token::Op(op, _) if op == "@")
}

/// Scans a contiguous `|`-prefixed block starting at `bar_idx` and returns
/// `(end_idx, is_match_arm)`, skipping balanced nested groups in O(1) via
/// `open_to_close` so depth-nested scans stay linear overall.
fn scan_match_arm_bar_line(
    src: &str,
    tokens: &[RawToken<'_>],
    bar_idx: usize,
    enclosing_in_curly: bool,
    open_to_close: &HashMap<usize, usize>,
) -> (usize, bool) {
    if !matches!(&tokens[bar_idx].token, Token::Op(op, _) if op == "|") {
        return (bar_idx, false);
    }
    let mut i = bar_idx + 1;
    while i < tokens.len() {
        let prev = &tokens[i - 1];
        let curr = &tokens[i];
        if prev.end <= curr.start && src[prev.end..curr.start].contains('\n') {
            if matches!(&curr.token, Token::Op(op, _) if op == "|") {
                i += 1;
                continue;
            }
            return (i, false);
        }
        match &curr.token {
            Token::Open(_) => {
                if let Some(&close_idx) = open_to_close.get(&i) {
                    i = close_idx + 1;
                    continue;
                }
                return (i, false);
            }
            Token::Close(_) => return (i, false),
            _ if is_do_open_with_curly(tokens, i, enclosing_in_curly) => {
                if let Some(&close_idx) = open_to_close.get(&i) {
                    i = close_idx + 1;
                    continue;
                }
                return (i, false);
            }
            _ if is_end_close_with_curly(tokens, i, enclosing_in_curly) => return (i, false),
            Token::Op(op, _) if op == "->" => return (i, true),
            Token::Op(op, _) if op == "=" => return (i, false),
            _ => {}
        }
        i += 1;
    }
    (tokens.len(), false)
}

/// Returns `true` when `tokens[bar_idx]` is a leading `|` introducing a new
/// `match`/`handle`/`restart` arm (including stacked cross-line arms) rather
/// than a multiline union-type continuation after an inline `::` annotation.
fn is_match_arm_bar_line(
    src: &str,
    tokens: &[RawToken<'_>],
    bar_idx: usize,
    delim_stack: &[OpenDelim],
    caches: &mut ScanCaches,
) -> bool {
    if !matches!(&tokens[bar_idx].token, Token::Op(op, _) if op == "|") {
        return false;
    }
    let scope_depth = delim_stack.len();
    if let Some(Some((s, e, verdict))) = caches.bar_block.get(scope_depth).copied() {
        if s <= bar_idx && bar_idx < e {
            return verdict;
        }
    }
    let enclosing_in_curly = delim_stack
        .last()
        .is_some_and(|d| matches!(d.delim, Delim::Curly | Delim::NsCurly(_)));
    let open_to_close = caches
        .open_to_close
        .get_or_insert_with(|| build_open_to_close_map(src, tokens));
    let (end_idx, verdict) =
        scan_match_arm_bar_line(src, tokens, bar_idx, enclosing_in_curly, open_to_close);
    if caches.bar_block.len() <= scope_depth {
        caches.bar_block.resize(scope_depth + 1, None);
    }
    caches.bar_block[scope_depth] = Some((bar_idx, end_idx, verdict));
    verdict
}

#[allow(clippy::too_many_arguments)]
fn transition_type_mode_on_newline(
    mode: TypeMode,
    prev_last: Option<&RawToken<'_>>,
    src: &str,
    tokens: &[RawToken<'_>],
    next_idx: usize,
    had_blank_line: bool,
    delim_stack: &[OpenDelim],
    caches: &mut ScanCaches,
) -> TypeMode {
    let next_first = &tokens[next_idx];
    if had_blank_line {
        return TypeMode::Value;
    }
    match mode {
        TypeMode::Value => TypeMode::Value,
        TypeMode::TypeDeclHeader => {
            if matches!(&next_first.token, Token::Op(op, _) if op == "=")
                || matches!(next_first.token, Token::Open(Delim::Square))
            {
                TypeMode::TypeDeclHeader
            } else {
                TypeMode::Value
            }
        }
        TypeMode::RecordDeclHeader => {
            if matches!(&next_first.token, Token::Op(op, _) if op == "=")
                || matches!(next_first.token, Token::Open(Delim::Curly | Delim::Square))
                || prev_last.is_some_and(|p| matches!(&p.token, Token::Op(op, _) if op == "="))
            {
                TypeMode::RecordDeclHeader
            } else {
                TypeMode::Value
            }
        }
        TypeMode::TraitHeader => {
            if is_decl_head_keyword(next_first) {
                TypeMode::Value
            } else {
                TypeMode::TraitHeader
            }
        }
        TypeMode::ImplHeader => {
            if is_decl_head_keyword(next_first) {
                TypeMode::Value
            } else {
                TypeMode::ImplHeader
            }
        }
        TypeMode::TypeDeclBody => {
            let prev_cont = prev_last.is_some_and(|p| {
                matches!(&p.token, Token::Op(op, _) if matches!(op.as_str(), "=" | "|" | "&" | "->" | "=>"))
                    || matches!(&p.token, Token::Iden(kw) if matches!(kw.as_str(), "can" | "not"))
            });
            let next_cont = matches!(&next_first.token, Token::Op(op, _) if matches!(op.as_str(), "|" | "&" | "->" | "=>"))
                || matches!(&next_first.token, Token::Iden(kw) if matches!(kw.as_str(), "can" | "do"));
            if prev_cont || next_cont {
                TypeMode::TypeDeclBody
            } else {
                TypeMode::Value
            }
        }
        TypeMode::FullTypeSig => {
            let prev_cont = prev_last.is_some_and(|p| {
                matches!(&p.token, Token::Op(op, _) if matches!(op.as_str(), "::" | "->" | "=>" | "|" | "&"))
                    || matches!(&p.token, Token::Iden(kw) if matches!(kw.as_str(), "can" | "has" | "not"))
            });
            let next_cont = matches!(&next_first.token, Token::Op(op, _) if matches!(op.as_str(), "->" | "=>" | "|" | "&"))
                || matches!(&next_first.token, Token::Iden(kw) if kw == "can");
            if prev_cont || next_cont {
                TypeMode::FullTypeSig
            } else {
                TypeMode::Value
            }
        }
        TypeMode::InlineTypeAnn => {
            if is_match_arm_bar_line(src, tokens, next_idx, delim_stack, caches) {
                return TypeMode::Value;
            }
            let prev_cont = prev_last.is_some_and(|p| {
                matches!(&p.token, Token::Op(op, _) if matches!(op.as_str(), "::" | "|" | "&"))
                    || matches!(&p.token, Token::Iden(kw) if matches!(kw.as_str(), "can" | "not"))
            });
            let next_cont = matches!(&next_first.token, Token::Op(op, _) if matches!(op.as_str(), "|" | "&"))
                || matches!(&next_first.token, Token::Iden(kw) if kw == "can");
            if prev_cont || next_cont {
                TypeMode::InlineTypeAnn
            } else {
                TypeMode::Value
            }
        }
    }
}

fn scan_assign_ahead_on_line(
    src: &str,
    tokens: &[RawToken<'_>],
    colon_idx: usize,
    enclosing_in_curly: bool,
    open_to_close: &HashMap<usize, usize>,
) -> (usize, Option<usize>) {
    let mut last_eq: Option<usize> = None;
    let mut i = colon_idx + 1;
    while i < tokens.len() {
        let prev = &tokens[i - 1];
        let curr = &tokens[i];
        if prev.end <= curr.start && src[prev.end..curr.start].contains('\n') {
            break;
        }
        match &curr.token {
            Token::Open(_) => {
                if let Some(&close_idx) = open_to_close.get(&i) {
                    i = close_idx + 1;
                    continue;
                }
                break;
            }
            Token::Close(_) => break,
            _ if is_do_open_with_curly(tokens, i, enclosing_in_curly) => {
                if let Some(&close_idx) = open_to_close.get(&i) {
                    i = close_idx + 1;
                    continue;
                }
                break;
            }
            _ if is_end_close_with_curly(tokens, i, enclosing_in_curly) => break,
            Token::Op(op, _) if op == "," => break,
            Token::Op(op, _) if op == "=" => last_eq = Some(i),
            _ => {}
        }
        i += 1;
    }
    (i, last_eq)
}

fn has_assign_ahead_on_line(
    src: &str,
    tokens: &[RawToken<'_>],
    colon_idx: usize,
    delim_stack: &[OpenDelim],
    caches: &mut ScanCaches,
) -> bool {
    let scope_depth = delim_stack.len();
    if let Some(Some((stop_idx, last_eq))) = caches.assign_scopes.get(scope_depth).copied() {
        if colon_idx < stop_idx {
            return last_eq.is_some_and(|p| p > colon_idx);
        }
    }
    let enclosing_in_curly = delim_stack
        .last()
        .is_some_and(|d| matches!(d.delim, Delim::Curly | Delim::NsCurly(_)));
    let open_to_close = caches
        .open_to_close
        .get_or_insert_with(|| build_open_to_close_map(src, tokens));
    let (stop_idx, last_eq) =
        scan_assign_ahead_on_line(src, tokens, colon_idx, enclosing_in_curly, open_to_close);
    if caches.assign_scopes.len() <= scope_depth {
        caches.assign_scopes.resize(scope_depth + 1, None);
    }
    caches.assign_scopes[scope_depth] = Some((stop_idx, last_eq));
    last_eq.is_some_and(|p| p > colon_idx)
}

#[allow(clippy::too_many_arguments)]
fn update_type_mode_for_token(
    src: &str,
    tokens: &[RawToken<'_>],
    idx: usize,
    prev_on_line: Option<&RawToken<'_>>,
    prev_is_dot: bool,
    next_tok: Option<&RawToken<'_>>,
    line_tok_count: usize,
    delim_stack: &[OpenDelim],
    type_mode: &mut TypeMode,
    caches: &mut ScanCaches,
) {
    let tok = &tokens[idx];
    let next_is_label = next_tok.is_some_and(|n| matches!(n.token, Token::Label(_)));
    let next_is_eq_or_colon = next_tok.is_some_and(|n| {
        matches!(&n.token, Token::Op(op, _) if op == "=" || op == "::")
    });

    match *type_mode {
        TypeMode::Value => match &tok.token {
            Token::Iden(kw) if !prev_is_dot && kw == "type" && next_is_label => {
                *type_mode = TypeMode::TypeDeclHeader;
            }
            Token::Iden(kw) if !prev_is_dot && kw == "record" && next_is_label => {
                *type_mode = TypeMode::RecordDeclHeader;
            }
            Token::Iden(kw) if !prev_is_dot && kw == "trait" && next_is_label => {
                *type_mode = TypeMode::TraitHeader;
            }
            Token::Iden(kw) if !prev_is_dot && kw == "impl" && !next_is_eq_or_colon => {
                *type_mode = TypeMode::ImplHeader;
            }
            Token::Op(op, _) if op == "::" => {
                let enclosing_block = delim_stack.last();
                let in_trait = enclosing_block
                    .is_some_and(|d| d.delim == Delim::DoEnd && d.block_kind == BlockKind::Trait);
                let in_match = enclosing_block
                    .is_some_and(|d| d.delim == Delim::DoEnd && d.block_kind == BlockKind::Match);
                let in_block_or_top = enclosing_block
                    .is_none_or(|d| d.delim == Delim::DoEnd);
                let standalone_sig_head = in_block_or_top
                    && !in_match
                    && line_tok_count == 1
                    && prev_on_line.is_some_and(|p| matches!(p.token, Token::Iden(_)));
                if in_trait {
                    *type_mode = TypeMode::FullTypeSig;
                } else if in_match {
                    *type_mode = TypeMode::InlineTypeAnn;
                } else if standalone_sig_head
                    || has_assign_ahead_on_line(src, tokens, idx, delim_stack, caches)
                {
                    *type_mode = TypeMode::FullTypeSig;
                } else {
                    *type_mode = TypeMode::InlineTypeAnn;
                }
            }
            _ => {}
        },
        TypeMode::TypeDeclHeader => {
            if matches!(&tok.token, Token::Op(op, _) if op == "=") {
                *type_mode = TypeMode::TypeDeclBody;
            }
        }
        TypeMode::TypeDeclBody => {
            // `where` on a `type` contract transitions into the value-mode predicate.
            if matches!(&tok.token, Token::Iden(kw) if kw == "where") && !prev_is_dot {
                *type_mode = TypeMode::Value;
            }
        }
        TypeMode::RecordDeclHeader => {
            // `{` transitions via `OpenDelim` above; guard malformed inputs cleanly.
            if matches!(&tok.token, Token::Iden(kw) if kw == "where") && !prev_is_dot {
                *type_mode = TypeMode::Value;
            }
        }
        TypeMode::TraitHeader => {
            // `do` transitions via `is_do_open_token` above.
        }
        TypeMode::ImplHeader => {
            // `where` inside `impl` stays in `ImplHeader` (type constraint mode);
            // `do` transitions via `is_do_open_token` above.
        }
        TypeMode::FullTypeSig => match &tok.token {
            Token::Op(op, _) if matches!(op.as_str(), "=" | ":=" | ",") => {
                *type_mode = TypeMode::Value;
            }
            Token::Iden(kw)
                if !prev_is_dot
                    && matches!(kw.as_str(), "else" | "with" | "where") =>
            {
                *type_mode = TypeMode::Value;
            }
            _ => {}
        },
        TypeMode::InlineTypeAnn => match &tok.token {
            Token::Op(op, spacing) => {
                let stays = matches!(op.as_str(), "|" | "&" | "." | "::")
                    || (matches!(op.as_str(), "-" | "+") && spacing.is_prefix());
                if !stays {
                    *type_mode = TypeMode::Value;
                }
            }
            Token::Iden(kw)
                if !prev_is_dot
                    && matches!(
                        kw.as_str(),
                        "if" | "else" | "and" | "or" | "with" | "as" | "where"
                    ) =>
            {
                *type_mode = TypeMode::Value;
            }
            _ => {}
        },
    }
}

#[allow(clippy::too_many_arguments)]
fn needs_space_between(
    src: &str,
    prev: &RawToken<'_>,
    curr: &RawToken<'_>,
    next: Option<&RawToken<'_>>,
    prev_was_unary_sign: bool,
    prev_was_grammar_adverb: bool,
    enclosing: Option<&OpenDelim>,
    in_type_context: bool,
) -> bool {
    // Tight generic type arguments `Box[a]`, `List[Int]`, `Result[a, e]` in type
    // contexts, while keeping `Some [1, 2]` / `| Some [None] -> 0` spaced in
    // value and pattern contexts.
    if in_type_context
        && matches!(prev.token, Token::Label(_))
        && matches!(curr.token, Token::Open(Delim::Square))
    {
        return false;
    }
    // Clojure-style `#_` structural discard attaches directly to its target form
    // (`#_foo`, `#_[1, 2]`, `#_#_a`).
    if matches!(prev.token, Token::Discard) {
        return false;
    }

    // Never glue two adjacent operator tokens together (except `,`), because
    // concatenating `: :`, `- >`, `. .`, or `$ $` would re-lex as a single
    // merged operator (`::`, `->`, `..`, `$$`) and break formatter idempotency.
    if matches!(&prev.token, Token::Op(_, _))
        && matches!(&curr.token, Token::Op(op, _) if op != ",")
    {
        return true;
    }

    // An operator starting with `/` (other than `//`, e.g. `/<` or single-char
    // `/` directly before `,`/`)`/`]`/`}` with no following space) only lexed
    // as `Token::Op` because it was tightly attached to the previous value
    // token; inserting whitespace before it would trigger ad-hoc `/regex/`
    // lexing on the second pass.
    if let Token::Op(op, _) = &curr.token {
        if op.starts_with('/')
            && !op.starts_with("//")
            && prev.end == curr.start
            && !matches!(prev.token, Token::Op(_, _) | Token::Open(_) | Token::Discard)
        {
            let next_attaches_same_line = next.is_some_and(|n| {
                !src[curr.end..n.start].contains('\n')
                    && (matches!(&n.token, Token::Op(nop, _) if nop == ",")
                        || matches!(&n.token, Token::Close(Delim::Paren | Delim::Square))
                        || (matches!(&n.token, Token::Close(Delim::Curly))
                            && enclosing.is_some_and(|d| d.delim == Delim::Set)))
            });
            if op.len() >= 2 || next_attaches_same_line {
                return false;
            }
        }
    }

    // Tight unary `-` / `+` (`-1`, `+3`, `-x`, `(-42)`, `-#{1}`), except before
    // `:keyword` or `/regex/` where `-:` or `-/` would re-lex as a merged
    // operator (`#` is not in `OP_CHARS`, so `-#{` / `-#:ns{` / `-#_` stay split).
    if prev_was_unary_sign
        && !matches!(
            &curr.token,
            Token::Lit(crate::common::Lit::Keyword(_) | crate::common::Lit::Regex(_))
        )
    {
        return false;
    }

    // Tight directive prefix `@pub`.
    if matches!(&prev.token, Token::Op(op, _) if op == "@")
        && matches!(&curr.token, Token::Iden(s) if s == "pub")
    {
        return false;
    }

    // Empty braces `{}`, empty namespaced maps `#:ns{}`, and empty set literals
    // `#{}` have no interior space.
    if matches!(
        prev.token,
        Token::Open(Delim::Curly | Delim::NsCurly(_) | Delim::Set)
    ) && matches!(curr.token, Token::Close(Delim::Curly))
    {
        return false;
    }

    // Preserve trailing space after single-char `/` before closing delimiters
    // or `,` when originally spaced so `( / )`, `[ / , / ]`, and `#{ / , / }`
    // never collapse into ad-hoc `/regex/` syntax on re-lexing.
    if matches!(&prev.token, Token::Op(op, _) if op == "/")
        && prev.end < curr.start
        && (matches!(&curr.token, Token::Op(op, _) if op == ",")
            || matches!(&curr.token, Token::Close(Delim::Paren | Delim::Square))
            || (matches!(&curr.token, Token::Close(Delim::Curly))
                && enclosing.is_some_and(|d| d.delim == Delim::Set)))
    {
        return true;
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
    if matches!(&curr.token, Token::Op(op, _) if op == ",") {
        return false;
    }

    // Grammar and rule adverbs attach tightly when originally attached
    // (`grammar:a`, `grammar:a:i`, `token:a`, `rule:i`).
    if (matches!(
        &prev.token,
        Token::Iden(s) if matches!(s.as_str(), "grammar" | "token" | "rule" | "regex")
    ) || prev_was_grammar_adverb)
        && matches!(&curr.token, Token::Lit(crate::common::Lit::Keyword(_)))
        && prev.end == curr.start
    {
        return false;
    }

    // Tight field/module/tuple-index access `.`, while preserving leading space
    // before prefix field-accessor sections (`filter .active`, `= .host`,
    // `map .db.port`, `map .0`). Keep a space after `.` before `:keyword` or
    // `/regex/` (where `.` would merge into `.:` or `./`), and before numeric
    // literals that are not pure ASCII digit tuple indices (`Float`, `Decimal`,
    // radix `0xFF`/`0b10`/`0o77`, or `_`-separated `1_000`), because attaching
    // `.` directly triggers tuple-index lexing (`is_after_field_dot`) and
    // splits `.10.0e0` / `.1_000` / `.0xFF` across tokens on re-lexing.
    if matches!(&prev.token, Token::Op(op, _) if op == ".") {
        return match &curr.token {
            Token::Lit(
                crate::common::Lit::Keyword(_)
                | crate::common::Lit::Regex(_)
                | crate::common::Lit::Float(_)
                | crate::common::Lit::Decimal(_),
            ) => true,
            Token::Lit(crate::common::Lit::Integer(_)) => {
                !curr.text.bytes().all(|b| b.is_ascii_digit())
            }
            _ => false,
        };
    }
    if let Token::Op(op, spacing) = &curr.token {
        if op == "." {
            if matches!(prev.token, Token::Op(_, _)) {
                return true;
            }
            return matches!(
                spacing,
                crate::construct::token::OpSpacing::Prefix
                    | crate::construct::token::OpSpacing::Spaced
            );
        }
    }

    // Spread/rest `..` attaches tightly to following identifier, label, standard
    // group (`(`, `[`, `{`), or `$`, never to `#{`, `#:ns{`, `/regex/`, or `:kw`.
    if matches!(&prev.token, Token::Op(op, _) if op == "..") {
        let attaches = matches!(
            &curr.token,
            Token::Iden(_)
                | Token::Label(_)
                | Token::Open(Delim::Paren | Delim::Square | Delim::Curly)
        ) || matches!(&curr.token, Token::Op(op, _) if op == "$");
        return !attaches;
    }

    // Macro splice `$`, `..$`, and `$$` attach tightly only to identifier,
    // label, or standard delimiter targets so `$/regex/` or `$:kw` never merge.
    if matches!(&prev.token, Token::Op(op, _) if op == "$" || op == "..$" || op == "$$") {
        let attaches = matches!(
            &curr.token,
            Token::Iden(_)
                | Token::Label(_)
                | Token::Open(Delim::Paren | Delim::Square | Delim::Curly)
        );
        return !attaches;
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
type Tree[a] =
| Leaf a
| Branch List[Tree[a]]

total = items
|> map inc
|> filter is-even
";
        let expected = "\
type Tree[a] =
    | Leaf a
    | Branch List[Tree[a]]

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
        let src = Source::builtin_std(&once, "<formatted-prelude>");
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

        let tr = "trait Describe[a] do\n    describe :: a -> String can ()\nend\nimpl Describe for List[a] where Describe[a] do\n    describe = xs -> str-join ', ' (map describe xs)\nend\nshout :: Describe[a] => a -> String\nshout = x -> str-upper (describe x)\n";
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
    | :env/dev -> true
    | :env/prod -> true
    | _ -> false
end

cfg = #:db{ :host \"localhost\", :_/debug true }
empty-ns = #:db{}
sum = add -5 +3
joined = \"a\" ~ \"b\"
merged = [1, 2] ++ #_[99] [3]

fact 0 = 1
fact n = n * fact (n - 1)

safe-div :: Int -> Int -> Int can raise :std/zero-div
safe-div = a b -> do
    on-restart do
        | :use-value v -> v
    end
    if b == 0 do raise :std/zero-div { :op \"div\" } else a / b end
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

    #[test]
    fn formats_c2_brackets_type_vs_value_and_where_contexts() {
        let messy = "\
type Token-Tree =
    | Block List [List [Token-Tree]]
    | List List [Token-Tree]

opaque type Box [a] = | Box a

record Port [t] = { items :: List [t] } where p -> p.items != Some[1, 2]

type Non-Empty [a] = List [a] where xs -> xs != Some[None]

trait Into [target, source] = do
    into :: source -> target
end

impl Into for [List [a], Set [a]] where (To-String [a], Eq [a]) do
    into = s -> Some[s]
end

check :: Option [Int | String] -> List [Int]
check = x -> match x do
    | Some[None] -> [0]
    | y :: Int | Option [Int] -> Some[1]
end
";
        let expected = "\
type Token-Tree =
    | Block List[List[Token-Tree]]
    | List List[Token-Tree]

opaque type Box[a] = | Box a

record Port[t] = { items :: List[t] } where p -> p.items != Some [1, 2]

type Non-Empty[a] = List[a] where xs -> xs != Some [None]

trait Into[target, source] = do
    into :: source -> target
end

impl Into for [List[a], Set[a]] where (To-String[a], Eq[a]) do
    into = s -> Some [s]
end

check :: Option[Int | String] -> List[Int]
check = x -> match x do
    | Some [None] -> [0]
    | y :: Int | Option[Int] -> Some [1]
end
";
        let once = format_source(messy).expect("format c2");
        assert_eq!(once, expected);
        let twice = format_source(&once).expect("reformat c2");
        assert_eq!(once, twice, "c2 formatting must be idempotent");
    }

    #[test]
    fn formats_option_i_if_chains_if_let_and_when_match_idempotently() {
        let messy = "\
single = if a do 1 else 2 end
chain1 = if c1 do 1 else if c2 do 2 else 3 end

classify = x -> if x < 0 do
  neg = -x
  neg
  else if x == 0 do
    0
  else if x < 10 do
    x * 2
  else
    x + 1
  end

nested = if a do
  1
else
  if b do
    2
  else
    3
  end
end

opt = if-let v = m do
  v + 1
else if-let w = m2 do
  w + 2
else
  0
end

res = when-match Ok x if x > 0 = r do
  x
else
  -1
end
";
        let expected = "\
single = if a do 1 else 2 end
chain1 = if c1 do 1 else if c2 do 2 else 3 end

classify = x -> if x < 0 do
    neg = -x
    neg
else if x == 0 do
    0
else if x < 10 do
    x * 2
else
    x + 1
end

nested = if a do
    1
else
    if b do
        2
    else
        3
    end
end

opt = if-let v = m do
    v + 1
else if-let w = m2 do
    w + 2
else
    0
end

res = when-match Ok x if x > 0 = r do
    x
else
    -1
end
";
        let once = format_source(messy).expect("format option I conditionals");
        assert_eq!(once, expected);
        let twice = format_source(&once).expect("reformat option I conditionals");
        assert_eq!(once, twice, "option I formatting must be idempotent");
    }

    #[test]
    fn formats_tuple_projections_and_or_patterns_idempotently() {
        let messy = "\
a = pairs |> map .0
b = nested |> map .0.1
c = users |> map .coords.1
d = items |> map .0.name

m1 = x -> match x do
  | 1 | 2 | 3 -> :small
  | _ -> :other
end

m2 = x -> match x do
  | 0 -> y :: Int | String
  | Foo [1, 2] -> z
  | Tok-Plus
  | Tok-Minus -> :add
  | Ok v
  | Err v if v > 0 -> v
end
";
        let expected = "\
a = pairs |> map .0
b = nested |> map .0.1
c = users |> map .coords.1
d = items |> map .0.name

m1 = x -> match x do
    | 1 | 2 | 3 -> :small
    | _ -> :other
end

m2 = x -> match x do
    | 0 -> y :: Int | String
    | Foo [1, 2] -> z
    | Tok-Plus
    | Tok-Minus -> :add
    | Ok v
    | Err v if v > 0 -> v
end
";
        let once = format_source(messy).expect("format tuple projections and or-patterns");
        assert_eq!(once, expected);
        let twice = format_source(&once).expect("reformat tuple projections and or-patterns");
        assert_eq!(
            once, twice,
            "tuple projection and or-pattern formatting must be idempotent"
        );
    }

    #[test]
    fn r1_b_m2_formats_match_scrutinee_do_block_and_do_record_fields_idempotently() {
        let scrut_do = "\
match do
    f :: List[Int] -> Option[Int]
    f = xs -> Some [1]
    f []
end do
    | Some _ -> 1
    | None -> 0
end
";
        let s1 = format_source(scrut_do).expect("format match do scrutinee");
        assert_eq!(s1, scrut_do);
        let s2 = format_source(&s1).expect("reformat match do scrutinee");
        assert_eq!(s1, s2);

        let rec_do_sig = "mut r :: { do :: List[Int] } -> Option[Int] = f\n";
        let r1 = format_source(rec_do_sig).expect("format mut sig with do field");
        assert_eq!(r1, rec_do_sig);
        let r2 = format_source(&r1).expect("reformat mut sig with do field");
        assert_eq!(r1, r2);

        let bar_rec_do = "\
m = x -> match x do
    | 0 -> y :: Int | String
    | Span { do = 1 } | Some [1] -> 2
end
";
        let b1 = format_source(bar_rec_do).expect("format match arm with do field");
        assert_eq!(b1, bar_rec_do);
        let b2 = format_source(&b1).expect("reformat match arm with do field");
        assert_eq!(b1, b2);
    }

    #[test]
    fn r1_a_m1_linear_lookahead_for_stacked_bar_unions_and_inline_colons() {
        #[cfg(feature = "std")]
        let t0 = std::time::Instant::now();

        let mut stacked = String::from("x = y :: Int\n");
        for _ in 0..3_000 {
            stacked.push_str("| Int\n");
        }
        let s_out = format_source(&stacked).expect("format 3000 stacked bar lines");
        assert!(s_out.contains("x = y :: Int"));

        let mut inline_colons = String::from("z = ");
        for i in 0..1_500 {
            if i > 0 {
                inline_colons.push_str(" + ");
            }
            inline_colons.push_str("a :: Int");
        }
        inline_colons.push('\n');
        let c_out = format_source(&inline_colons).expect("format 1500 inline :: on one line");
        assert!(c_out.starts_with("z = a :: Int"));

        #[cfg(feature = "std")]
        assert!(
            t0.elapsed().as_secs() < 5,
            "R1-A-M1 formatter lookahead took too long: {:?}",
            t0.elapsed()
        );
    }

    #[test]
    fn r2_a_m1_depth_indexed_bar_block_cache_preserves_nested_match_arm_spacing() {
        let src = "\
f (a :: Int
    | x + (match z do
        | Some [0] -> y :: Int
        | Some [1] -> 0
    end))
";
        let once = format_source(src).expect("format nested match inside union annotation");
        assert!(
            once.contains("| Some [1] -> 0"),
            "nested match arm `Some [1]` must stay spaced, got:\n{}",
            once
        );
        assert!(
            !once.contains("Some[1]"),
            "nested match arm must not collapse to `Some[1]`, got:\n{}",
            once
        );
        let twice = format_source(&once).expect("reformat nested match inside union annotation");
        assert_eq!(once, twice, "nested match formatting must be idempotent");

        // Verify depth-nested `::` and `|` scanners stay linear via `open_to_close` O(1) jumps.
        #[cfg(feature = "std")]
        let t0 = std::time::Instant::now();
        let mut deep_colons = String::new();
        for _ in 0..80 {
            deep_colons.push_str("(a :: Int + ");
        }
        deep_colons.push('0');
        for _ in 0..80 {
            deep_colons.push(')');
        }
        deep_colons.push('\n');
        let d_out = format_source(&deep_colons).expect("format 80-deep inline colons");
        assert!(d_out.starts_with("(a :: Int + "));
        #[cfg(feature = "std")]
        assert!(
            t0.elapsed().as_secs() < 5,
            "R2-A-M1 depth-nested inline colon scan took too long: {:?}",
            t0.elapsed()
        );
    }

    #[test]
    fn r2_b_h1_and_r2_b_m1_point_free_match_in_if_cond_and_record_update_do_block() {
        // R2-B-H1 repro 4: point-free `match do | ... end` inside `if` condition
        let if_cond_match = "\
if x |> match do | 1 -> true | _ -> false end do
    f :: List[Int] -> Option[Int]
    f = xs -> Some [1]
    f []
end
";
        let f1 = format_source(if_cond_match).expect("format if cond with point-free match");
        assert!(
            f1.contains("f :: List[Int] -> Option[Int]"),
            "R2-B-H1: Option[Int] in if-body signature must stay tight, got:\n{}",
            f1
        );
        assert!(
            f1.contains("f = xs -> Some [1]"),
            "R2-B-H1: Some [1] in if-body value must stay spaced, got:\n{}",
            f1
        );
        let f2 = format_source(&f1).expect("reformat if cond with point-free match");
        assert_eq!(f1, f2, "R2-B-H1 formatting must be idempotent");

        // R2-B-H1 repro 1: else-if chain with point-free `match do | ... end`
        let else_if_match =
            "if a do 1 else if x |> match do | 1 -> true | _ -> false end do 2 else 3 end\n";
        let e1 = format_source(else_if_match).expect("format else-if point-free match");
        let e2 = format_source(&e1).expect("reformat else-if point-free match");
        assert_eq!(e1, e2, "R2-B-H1 else-if formatting must be idempotent");

        // R2-B-M1: record update `{ rec with x = do ... end }` must stay BlockKind::Normal
        let rec_update = "\
Rec { rec with x = do
    f :: List[Int] -> Option[Int]
    f = xs -> Some [1]
    f []
end }
";
        let r1 = format_source(rec_update).expect("format record update do block");
        assert!(
            r1.contains("f :: List[Int] -> Option[Int]"),
            "R2-B-M1: Option[Int] inside record update do block must stay tight, got:\n{}",
            r1
        );
        assert!(
            r1.contains("f = xs -> Some [1]"),
            "R2-B-M1: Some [1] inside record update do block must stay spaced, got:\n{}",
            r1
        );
        let r2 = format_source(&r1).expect("reformat record update do block");
        assert_eq!(r1, r2, "R2-B-M1 formatting must be idempotent");
    }

    #[test]
    fn r3_a_m1_assign_scopes_cache_stays_linear_across_multiline_inner_groups() {
        #[cfg(feature = "std")]
        let t0 = std::time::Instant::now();

        let mut src = String::from("z = ");
        for i in 0..2_000 {
            if i > 0 {
                src.push_str(" + ");
            }
            src.push_str("a :: Int + (\n)");
        }
        src.push('\n');

        let once = format_source(&src).expect("format 2000 repeated inline :: + (newline) groups");
        let twice = format_source(&once).expect("reformat R3-A-M1 sequence");
        assert_eq!(once, twice, "R3-A-M1 formatting must be idempotent");
        assert!(once.starts_with("z = a :: Int + (\n)"));

        // Verify inner newlines clear only the inner depth while preserving outer depth accuracy.
        let mixed = "a :: Option[Int] + (\n    b :: List[Int] = []\n    b\n) + c :: Option[Int]\n";
        let m1 = format_source(mixed).expect("format mixed depth colons");
        assert_eq!(m1, mixed);
        assert_eq!(format_source(&m1).unwrap(), m1);

        #[cfg(feature = "std")]
        assert!(
            t0.elapsed().as_secs() < 5,
            "R3-A-M1 cross-depth assign_scopes formatting took too long: {:?}",
            t0.elapsed()
        );
    }

    #[test]
    fn r3_b_m1_piped_block_scrutinee_match_and_piped_barless_point_free_match() {
        // Piped `|>` block-scrutinee with `|` arms
        let piped_barred = "\
match do
    f :: List[Int] -> Option[Int]
    f = xs -> Some [1]
    f []
end |> id do
    | Some [1] -> 1
    | _ -> 0
end
";
        let p1 = format_source(piped_barred).expect("format piped match scrutinee (barred)");
        assert_eq!(p1, piped_barred);
        assert_eq!(format_source(&p1).unwrap(), p1);

        // Piped `|>` block-scrutinee with barless trailing arm `x :: Option[Int] -> Some [1]`
        let piped_barless = "\
match do
    f :: List[Int] -> Option[Int]
    f = xs -> Some [1]
    f []
end |> id do
    x :: Option[Int] -> Some [1]
end
";
        let pb1 = format_source(piped_barless).expect("format piped match scrutinee (barless)");
        assert_eq!(pb1, piped_barless);
        assert_eq!(format_source(&pb1).unwrap(), pb1);

        // Piped `|?>` block-scrutinee with barless trailing arm
        let opt_piped = "\
match do
    f :: List[Int] -> Option[Int]
    f = xs -> Some [1]
    f []
end |?> id do
    x :: Option[Int] -> Some [1]
end
";
        let op1 = format_source(opt_piped).expect("format |?> piped match scrutinee");
        assert_eq!(op1, opt_piped);
        assert_eq!(format_source(&op1).unwrap(), op1);

        // Barless point-free `match` piped into another `match do | ... end`
        let pf_simple = "match do 1 -> :a end |> match do | :a -> 1 end\n";
        let pf1 = format_source(pf_simple).expect("format barless point-free piped into match");
        assert_eq!(pf1, pf_simple);
        assert_eq!(format_source(&pf1).unwrap(), pf1);

        // Barless point-free `match` with typed arm piped into `match do | ... end`
        // must keep the first block as `BlockKind::Match` (`Option[Int]` tight, `Some [1]` spaced).
        let pf_typed =
            "match do x :: Option[Int] -> Some [1] end |> match do | Some [1] -> 1 | _ -> 0 end\n";
        let pt1 = format_source(pf_typed).expect("format typed barless point-free piped into match");
        assert_eq!(pt1, pf_typed);
        assert_eq!(format_source(&pt1).unwrap(), pt1);

        // Linear-time stress check on long chained barless point-free matches
        #[cfg(feature = "std")]
        let t0 = std::time::Instant::now();
        let mut chain = String::new();
        for i in 0..1_200 {
            if i > 0 {
                chain.push_str(" |> ");
            }
            chain.push_str("match do 1 -> 1 end");
        }
        chain.push('\n');
        let ch1 = format_source(&chain).expect("format 1200 chained barless point-free matches");
        assert_eq!(ch1, chain);
        assert_eq!(format_source(&ch1).unwrap(), ch1);
        #[cfg(feature = "std")]
        assert!(
            t0.elapsed().as_secs() < 5,
            "R3-B-M1 chained barless match lookahead took too long: {:?}",
            t0.elapsed()
        );
    }

    #[test]
    fn wave11a1_formats_nested_adts_in_modules_and_functions_without_breaking_arms() {
        let messy = "\
type Top-Tree[a] =
| Top-Leaf a
| Top-Node List[Top-Tree[a]]

outer = mod do
    @pub { inner, run }
    inner = mod do
        opaque type Coop-Sig =
            | Coop-Continue
        | Coop-Abort
        | Coop-Foreign

        type Task-State[a, e] =
            | Task-Pending
        | Task-Done a
        | Task-Failed e

        type Shape =
            | Circle {
                radius :: Float,
            }
        | Rect {
            w :: Float,
            h :: Float,
        }

        type Wrapped =
            | Wrapped (
                Int
                | String
            )
        | Empty
    end

    run = x -> do
        type Local-Step[t] =
            | Step-Done
        | Step-Yield (t -> Local-Step[t])
        | Step-Fail String

        handle (match x do
            | 1
            | 2 -> Step-Done
            | _ -> Step-Fail \"other\"
        end) with do
            | raise :std/cancel -> Step-Done
            | raise _ -> Step-Fail \"err\"
        end
    end
end
";
        let expected = "\
type Top-Tree[a] =
    | Top-Leaf a
    | Top-Node List[Top-Tree[a]]

outer = mod do
    @pub { inner, run }
    inner = mod do
        opaque type Coop-Sig =
            | Coop-Continue
            | Coop-Abort
            | Coop-Foreign

        type Task-State[a, e] =
            | Task-Pending
            | Task-Done a
            | Task-Failed e

        type Shape =
            | Circle {
                radius :: Float,
            }
            | Rect {
                w :: Float,
                h :: Float,
            }

        type Wrapped =
            | Wrapped (
                Int
                | String
            )
            | Empty
    end

    run = x -> do
        type Local-Step[t] =
            | Step-Done
            | Step-Yield (t -> Local-Step[t])
            | Step-Fail String

        handle (match x do
            | 1
            | 2 -> Step-Done
            | _ -> Step-Fail \"other\"
        end) with do
            | raise :std/cancel -> Step-Done
            | raise _ -> Step-Fail \"err\"
        end
    end
end
";
        let once = format_source(messy).expect("format nested ADTs and match/handle arms");
        assert_eq!(once, expected);
        let twice = format_source(&once).expect("reformat nested ADTs and match/handle arms");
        assert_eq!(once, twice, "nested ADT formatting must be idempotent");
    }

    #[test]
    fn wave11a1_formats_binary_continuation_ops_and_preserves_unary_signs() {
        let messy = "\
explain-str :: Option[String] -> String
explain-str = res -> match res do
    | None -> \"Success\"
    | Some report ->
        \"Spec failed for \" ~ report ~ \":\\n\"
    ~ \"details\"
end

combine = a b c -> do
    head = if a do
        \"yes\"
    else
        \"no\"
    end
    ~ \": \" ~ b
    items = [head]
    ++ [c]
    total = 10
    + 20
    - 5
    -5
end

ops = [
    +,
    -,
    *,
    ~,
]
";
        let expected = "\
explain-str :: Option[String] -> String
explain-str = res -> match res do
    | None -> \"Success\"
    | Some report ->
        \"Spec failed for \" ~ report ~ \":\\n\"
        ~ \"details\"
end

combine = a b c -> do
    head = if a do
        \"yes\"
    else
        \"no\"
    end
        ~ \": \" ~ b
    items = [head]
        ++ [c]
    total = 10
        + 20
        - 5
    -5
end

ops = [
    +,
    -,
    *,
    ~,
]
";
        let once = format_source(messy).expect("format binary continuations");
        assert_eq!(once, expected);
        let twice = format_source(&once).expect("reformat binary continuations");
        assert_eq!(once, twice, "binary continuation formatting must be idempotent");
    }

    #[test]
    fn wave11a1_std_concurrency_supervisor_and_spec_format_cleanly_and_idempotently() {
        use crate::prelude::{STD_CONCURRENCY_SOURCE, STD_SPEC_SOURCE, STD_SUPERVISOR_SOURCE};

        let conc1 = format_source(STD_CONCURRENCY_SOURCE).expect("format std_concurrency.kk");
        let conc2 = format_source(&conc1).expect("reformat std_concurrency.kk");
        assert_eq!(conc1, conc2, "std_concurrency.kk formatting must be idempotent");
        assert!(
            conc1.contains(
                "        opaque type Coop-Sig =\n            | Coop-Continue\n            | Coop-Abort\n            | Coop-Foreign\n"
            ),
            "Coop-Sig variants must align cleanly under opaque type"
        );
        assert!(
            conc1.contains(
                "            type Coop-Step[t, e] =\n                | Coop-Step-Done\n                | Coop-Step-Aborted\n                | Coop-Step-Fail e\n"
            ),
            "Coop-Step variants inside scope-core must align cleanly"
        );

        let sup1 = format_source(STD_SUPERVISOR_SOURCE).expect("format std_supervisor.kk");
        let sup2 = format_source(&sup1).expect("reformat std_supervisor.kk");
        assert_eq!(sup1, sup2, "std_supervisor.kk formatting must be idempotent");
        assert!(
            sup1.contains(
                "        type Child-Slot[h, a] =\n            | Slot-Running (Int, h)\n            | Slot-Finished Child-Outcome[a]\n"
            ),
            "Child-Slot variants must align cleanly"
        );

        let spec1 = format_source(STD_SPEC_SOURCE).expect("format std_spec.kk");
        let spec2 = format_source(&spec1).expect("reformat std_spec.kk");
        assert_eq!(spec1, spec2, "std_spec.kk formatting must be idempotent");
        assert!(
            spec1.contains(
                "            | Some report ->\n                \"Spec \" ~ to-string report.spec ~ \" failed for \" ~ report.value ~ \":\\n\"\n                ~ str-join \"\\n\" (map fmt-problem report.problems)\n"
            ),
            "explain-str binary ~ continuation must align with arm body"
        );
    }

    #[test]
    fn wave12c_grammar_adverbs_and_dotted_actions_format_idempotently() {
        let src = "\
grammar:a Calc do
    token num { \\d+ }
    rule pair { <num> ',' <num> }
end

grammar:a:i Kw do
    token kw { 'hello' }
end

anon = grammar:a do
    token x { \\w+ }
end

actions Eval for calc.Calc do
    num = ctx -> ctx.text
end

actions Nested for pkg.inner.Calc do
    num = ctx -> ctx.text
end

f :a :b
";
        let once = format_source(src).expect("format grammar adverbs and dotted actions");
        assert_eq!(once, src, "canonical grammar:a and dotted actions must preserve layout");
        let twice = format_source(&once).expect("reformat grammar adverbs and dotted actions");
        assert_eq!(once, twice, "formatting must be idempotent");
    }
}
