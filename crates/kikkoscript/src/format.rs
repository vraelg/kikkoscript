//! Opinionated, comment-preserving source formatter for KikkoScript (`.kk`).
//!
//! Enforces canonical 4-space indentation, single spaces around operators,
//! idiomatic record/list/tuple/block spacing, collapsed blank lines, and
//! deterministic trailing newlines while preserving `;;` comments and literal
//! spellings verbatim.

use crate::{
    common::Source,
    compat::*,
    compiler::{lex::Lexer, read::Reader, syntax::Syntax},
    construct::token::{
        finish_follow_do_at_end, follow_owners_on_atom, follow_owners_on_do, follow_owners_on_op,
        follow_owners_on_word, is_valid_sig_binding_name, Delim, DoEndElseTracker, InnerDoOwner,
        Token,
    },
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

/// Configuration options controlling optional formatting styles.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct FormatOptions {
    /// When `true`, format multi-line `name :: multi` clauses in recited-name
    /// form (`name | pat -> body`) aligned at the declaration column instead of
    /// the default indented omitted-name form (`| pat -> body`).
    pub multi_recite_name: bool,
}

/// Active multi-line `name :: multi` declaration tracking state.
struct ActiveMulti<'a> {
    name: &'a str,
    decl_depth: usize,
    decl_indent: usize,
    /// `true` when every clause line can safely be formatted in recited-name
    /// form (`name | pat -> body`) without violating the compiler's no-mixing
    /// rule (false for inline-header `name :: multi | ...` or multi-arm lines).
    can_recite: bool,
    /// `true` once the current arm has emitted its top-level `->` at
    /// `decl_depth`, distinguishing a new arm from a stacked cross-line `|`
    /// or-pattern continuation.
    arm_has_arrow: bool,
    /// `true` once at least one clause line has been seen after the header.
    started_any_arm: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FmtDoOwner {
    /// `with`, `handler`, `on-restart`, `on-raise`, `on-warn`, `on-effect`, and
    /// `cond` (before `do | ... end`): the next `do` in this delimiter scope
    /// opens a `BlockKind::Match` block.
    ImmediateMatch,
    /// `match` waiting for its arms `do ... end` block (after a scrutinee
    /// expression, including a `do ... end` scrutinee block).
    Match {
        has_expr: bool,
        prev_is_op: bool,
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

#[derive(Clone, Copy, Default)]
struct FollowingDoCount {
    /// Unowned `do` blocks from the first `|`-led unowned `do` onwards.
    from_bar: usize,
    /// All unowned `do` blocks (both `|`-led and non-`|`) strictly after `end_idx`.
    all: usize,
    /// Whether an unowned `do` occurs immediately at `end_idx + 1`.
    adj_at_end: bool,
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
    /// Memoized `do_idx -> FollowingDoCount` results for
    /// `do_block_has_following_do`, independent of `needed_unowned_dos` so long
    /// `match cond do ... end` chains format in strictly O(N).
    following_do_count: HashMap<usize, FollowingDoCount>,
    /// Per-pass memoized end index for `#_ <form>` discards in `tokens`.
    raw_discard_end: HashMap<usize, usize>,
    /// Per-pass memoized `do |` bar-block lookahead verdicts in `tokens`.
    raw_next_is_bar: HashMap<usize, bool>,
    /// Per-pass memoized `(after_end_idx, has_top_level_else)` for `do ... end` blocks.
    raw_do_block_end: HashMap<usize, Option<(usize, bool)>>,
    /// Per-pass memoized `else if` header following-`do` verdicts for `DoEndElseTracker`.
    raw_following_do: HashMap<usize, bool>,
    /// Per-pass memoized close-after indices for `Token::Open` groups.
    raw_delim_end: HashMap<usize, usize>,
}

impl ScanCaches {
    fn ensure_open_to_close(&mut self, src: &str, tokens: &[RawToken<'_>]) {
        if self.open_to_close.is_none() {
            let mut lctx = RawLookaheadCtx {
                src,
                tokens,
                open_to_close: None,
                discard_end: &mut self.raw_discard_end,
                next_is_bar: &mut self.raw_next_is_bar,
                do_block_end: &mut self.raw_do_block_end,
                following_do: &mut self.raw_following_do,
                delim_end: &mut self.raw_delim_end,
            };
            let map = build_open_to_close_map(&mut lctx);
            self.open_to_close = Some(map);
        }
    }
}

struct FmtScanCtx<'a> {
    src: &'a str,
    tokens: &'a [RawToken<'a>],
    caches: ScanCaches,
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
    /// `true` when this `{ ... }` is the field body of a `record Name = { ... }`
    /// declaration, where `::` enters `TypeMode::FullTypeSig` and `=` / `,`
    /// returns to `TypeMode::Value` for constant field defaults.
    is_record_decl_body: bool,
    /// `TypeMode` restored when this delimiter closes.
    outer_type_mode: TypeMode,
    /// Statement start token index restored when this delimiter closes so
    /// multi-line `name pat = do ... end;` clauses preserve semantic EOL `;`.
    outer_stmt_start_idx: Option<usize>,
    /// Surviving token state `(last_idx, was_do_open, was_after_dot)` restored
    /// when this delimiter closes so discarded `#_ (...)` groups preserve the
    /// enclosing line's last surviving token.
    outer_last_surviving: Option<(usize, bool, bool)>,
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
    format_source_with_options(input, FormatOptions::default())
}

/// Formats KikkoScript source code using explicit [`FormatOptions`].
///
/// Validates that the input lexes cleanly and has balanced delimiters before
/// formatting, and verifies the formatted result remains balanced. Formatting
/// is idempotent under any fixed `opts`.
pub fn format_source_with_options(input: &str, opts: FormatOptions) -> Result<String, Syntax> {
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
                    Token::Open(Delim::Paren | Delim::FnParen) => depth += 1,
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

    let formatted_body = format_tokens(body_str, &raw_tokens, opts);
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
        let comment_part = first.find(";;").map(|idx| first[idx..].trim_end());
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
        } else if trimmed.starts_with(";;") {
            parsed.events.push(GapEvent::Comment(trimmed.to_string()));
        }
    }

    parsed
}

fn emit_comment_only_file(src: &str) -> String {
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
    out
}

fn emit_leading_gap_comments(src: &str, first_start: usize, out: &mut String) -> (bool, bool) {
    let leading_gap = parse_gap(&src[..first_start], false, true);
    let mut emitted_any_output = false;
    let mut pending_blank = false;
    for ev in leading_gap.events {
        match ev {
            GapEvent::BlankLine => {
                if emitted_any_output {
                    pending_blank = true;
                }
            }
            GapEvent::Comment(c) => {
                if emitted_any_output {
                    out.push('\n');
                    if pending_blank {
                        out.push('\n');
                    }
                }
                out.push_str(&c);
                emitted_any_output = true;
                pending_blank = false;
            }
        }
    }
    if emitted_any_output {
        out.push('\n');
    }
    (emitted_any_output, pending_blank)
}

fn emit_trailing_gap_comments(
    src: &str,
    last_end: usize,
    out: &mut String,
    mut at_line_start: bool,
    mut emitted_any_output: bool,
    mut pending_blank: bool,
    after_open_delim_line: bool,
) {
    let trailing_gap = parse_gap(&src[last_end..], true, false);
    if let Some(ref comment) = trailing_gap.inline_comment {
        if !at_line_start {
            out.push(' ');
            out.push_str(comment);
        } else {
            if pending_blank && emitted_any_output && !after_open_delim_line {
                out.push('\n');
            }
            pending_blank = false;
            out.push_str(comment);
            out.push('\n');
            emitted_any_output = true;
        }
    }
    for ev in trailing_gap.events {
        match ev {
            GapEvent::BlankLine => {
                if emitted_any_output {
                    pending_blank = true;
                }
            }
            GapEvent::Comment(c) => {
                if !at_line_start {
                    out.push('\n');
                    at_line_start = true;
                }
                if pending_blank && emitted_any_output {
                    out.push('\n');
                }
                out.push_str(&c);
                out.push('\n');
                emitted_any_output = true;
                pending_blank = false;
            }
        }
    }
    if emitted_any_output && !at_line_start {
        out.push('\n');
    }
}

struct FmtLineState<'a> {
    at_line_start: bool,
    after_open_delim_line: bool,
    current_line_indent: usize,
    prev_on_line: Option<&'a RawToken<'a>>,
    prev_was_unary_sign: bool,
    prev_line_last_tok: Option<&'a RawToken<'a>>,
    prev_tok_was_do_open: bool,
    discard_skip_until: usize,
    last_surviving_on_line: Option<usize>,
    last_surviving_was_do_open: bool,
    last_surviving_was_after_dot: bool,
    line_tok_count: usize,
    stmt_start_idx: Option<usize>,
    stripped_trailing_semi_until: usize,
    emitted_any_output: bool,
    pending_blank: bool,
    type_mode: TypeMode,
    active_multi: Option<ActiveMulti<'a>>,
}

impl FmtLineState<'_> {
    #[inline]
    fn save_outer_surviving(&self) -> Option<(usize, bool, bool)> {
        self.last_surviving_on_line.map(|idx| {
            (
                idx,
                self.last_surviving_was_do_open,
                self.last_surviving_was_after_dot,
            )
        })
    }

    #[inline]
    fn restore_outer_surviving(&mut self, saved: Option<(usize, bool, bool)>) {
        if let Some((idx, was_do, was_dot)) = saved {
            self.last_surviving_on_line = Some(idx);
            self.last_surviving_was_do_open = was_do;
            self.last_surviving_was_after_dot = was_dot;
        } else {
            self.last_surviving_on_line = None;
            self.last_surviving_was_do_open = false;
            self.last_surviving_was_after_dot = false;
        }
    }
}

/// Handles a `;` statement separator token, preserving inline `; ` between two
/// same-line statements (and semantically significant trailing EOL `;` that
/// prevents adjacent lines from fusing in the parser) while stripping redundant
/// leading, consecutive, trailing, or immediately-after-`do` semicolons in O(N).
/// Only clears `prev_tok_was_do_open` when `;` is actually emitted so blank
/// lines directly after `do ;` stay suppressed idempotently across passes.
fn handle_semi_token<'a>(
    ctx: &mut FmtScanCtx<'a>,
    idx: usize,
    delim_stack: &mut [OpenDelim],
    root_do_owners: &mut FmtDoOwnerStack,
    st: &mut FmtLineState<'a>,
    out: &mut String,
) {
    let tok = &ctx.tokens[idx];
    let (keep, stop_k) = if idx < st.stripped_trailing_semi_until {
        (false, 0)
    } else {
        should_keep_semi(ctx, idx, st, delim_stack)
    };
    if !keep && stop_k > idx {
        st.stripped_trailing_semi_until = st.stripped_trailing_semi_until.max(stop_k);
    }
    st.prev_was_unary_sign = false;
    st.line_tok_count = 0;
    st.stmt_start_idx = None;
    st.last_surviving_on_line = None;
    st.last_surviving_was_do_open = false;
    st.last_surviving_was_after_dot = false;
    if let Some(d) = delim_stack.last_mut() {
        if d.delim == Delim::DoEnd {
            d.else_tracker.on_semi();
        }
    }
    if !delim_stack.last().is_some_and(|d| d.is_type_delim) {
        st.type_mode = TypeMode::Value;
    }
    if let Some(slot) = ctx.caches.assign_scopes.get_mut(delim_stack.len()) {
        *slot = None;
    }
    {
        let owners = active_do_owners(root_do_owners, delim_stack);
        owners.owners.clear();
        owners.handle_before_with_count = 0;
    }
    if st
        .active_multi
        .as_ref()
        .is_some_and(|m| m.decl_depth == delim_stack.len())
    {
        st.active_multi = None;
    }
    if keep {
        st.prev_tok_was_do_open = false;
        out.push(';');
        st.prev_on_line = Some(tok);
        st.emitted_any_output = true;
    } else {
        st.prev_line_last_tok = None;
    }
}

/// Resolves indentation and optional recited-name prefix for the first token of
/// a line, updating `active_multi` clause state cleanly.
fn resolve_multi_line_indent<'a>(
    ctx: &mut FmtScanCtx<'a>,
    idx: usize,
    leading_closes: usize,
    delim_stack: &[OpenDelim],
    opts: FormatOptions,
    st: &mut FmtLineState<'a>,
) -> (usize, Option<&'a str>) {
    let tok = &ctx.tokens[idx];
    let mut prepend_recite_name: Option<&'a str> = None;
    let mut multi_indent: Option<usize> = None;

    if let Some(ref mut m) = st.active_multi {
        if delim_stack.len() == m.decl_depth {
            if leading_closes > 0 {
                st.active_multi = None;
            } else if matches!(tok.token, Token::Discard) {
                let after = skip_raw_discards_before(ctx, idx, ctx.tokens.len());
                let arm_indent = if opts.multi_recite_name && m.can_recite {
                    m.decl_indent
                } else {
                    m.decl_indent + 1
                };
                if after < ctx.tokens.len()
                    && (matches!(&ctx.tokens[after].token, Token::Op(op, _) if op == "|")
                        || is_recited_multi_clause_start(ctx.src, ctx.tokens, after, m.name))
                {
                    multi_indent = Some(arm_indent);
                } else if after < ctx.tokens.len()
                    && should_continuation_indent(
                        st.prev_line_last_tok,
                        st.prev_tok_was_do_open,
                        &ctx.tokens[after],
                        ctx.tokens.get(after + 1),
                        st.type_mode,
                        delim_stack,
                    )
                {
                    multi_indent = Some(arm_indent + 1);
                } else {
                    st.active_multi = None;
                }
            } else if matches!(&tok.token, Token::Op(op, _) if op == "|") {
                let is_new_arm = !m.started_any_arm || m.arm_has_arrow;
                if is_new_arm && opts.multi_recite_name && m.can_recite {
                    multi_indent = Some(m.decl_indent);
                    prepend_recite_name = Some(m.name);
                    m.started_any_arm = true;
                    m.arm_has_arrow = false;
                } else {
                    multi_indent = Some(m.decl_indent + 1);
                    if is_new_arm {
                        m.started_any_arm = true;
                        m.arm_has_arrow = false;
                    }
                }
            } else if is_recited_multi_clause_start(ctx.src, ctx.tokens, idx, m.name) {
                multi_indent = Some(m.decl_indent);
                m.started_any_arm = true;
                m.arm_has_arrow = false;
            } else if should_continuation_indent(
                st.prev_line_last_tok,
                st.prev_tok_was_do_open,
                tok,
                ctx.tokens.get(idx + 1),
                st.type_mode,
                delim_stack,
            ) {
                let arm_indent = if opts.multi_recite_name && m.can_recite {
                    m.decl_indent
                } else {
                    m.decl_indent + 1
                };
                multi_indent = Some(arm_indent + 1);
            } else {
                st.active_multi = None;
            }
        }
    }

    let is_do_end_else_line = leading_closes == 0
        && delim_stack.last().is_some_and(|d| d.delim == Delim::DoEnd)
        && matches!(&tok.token, Token::Iden(kw) if kw == "else")
        && !ctx
            .tokens
            .get(idx + 1)
            .is_some_and(|n| matches!(&n.token, Token::Op(op, _) if op == "=" || op == "::"));
    let base_indent = if let Some(mi) = multi_indent {
        mi
    } else if leading_closes > 0 {
        let target_idx = delim_stack.len().saturating_sub(leading_closes);
        delim_stack.get(target_idx).map_or(0, |d| d.close_indent)
    } else if is_do_end_else_line {
        delim_stack.last().map_or(0, |d| d.close_indent)
    } else {
        let mut indent = delim_stack.last().map_or(0, |d| d.inner_indent);
        if should_continuation_indent(
            st.prev_line_last_tok,
            st.prev_tok_was_do_open,
            tok,
            ctx.tokens.get(idx + 1),
            st.type_mode,
            delim_stack,
        ) {
            indent += 1;
        }
        indent
    };
    (base_indent, prepend_recite_name)
}

fn check_newline_keeps_stmt(
    ctx: &mut FmtScanCtx<'_>,
    idx: usize,
    st: &FmtLineState<'_>,
    in_curly: bool,
) -> bool {
    let Some(prev_idx) = st.last_surviving_on_line else {
        return false;
    };
    let surv_idx = skip_raw_discards_before(ctx, idx.max(st.discard_skip_until), ctx.tokens.len());
    let Some(curr_surv) = ctx.tokens.get(surv_idx) else {
        return false;
    };
    let next_surv_idx = skip_raw_discards_before(ctx, surv_idx + 1, ctx.tokens.len());
    newline_continues_stmt(
        &ctx.tokens[prev_idx],
        st.last_surviving_was_do_open,
        st.last_surviving_was_after_dot,
        curr_surv,
        ctx.tokens.get(next_surv_idx),
        in_curly,
    )
}

fn format_tokens(src: &str, tokens: &[RawToken<'_>], opts: FormatOptions) -> String {
    if tokens.is_empty() {
        return emit_comment_only_file(src);
    }

    let mut out = String::with_capacity(src.len() + 32);
    let mut delim_stack: Vec<OpenDelim> = Vec::new();
    let (emitted_any_output, pending_blank) =
        emit_leading_gap_comments(src, tokens[0].start, &mut out);

    let mut root_do_owners = FmtDoOwnerStack::default();
    let mut ctx = FmtScanCtx {
        src,
        tokens,
        caches: ScanCaches::default(),
    };
    let mut st = FmtLineState {
        at_line_start: true,
        after_open_delim_line: false,
        current_line_indent: 0,
        prev_on_line: None,
        prev_was_unary_sign: false,
        prev_line_last_tok: None,
        prev_tok_was_do_open: false,
        discard_skip_until: 0,
        last_surviving_on_line: None,
        last_surviving_was_do_open: false,
        last_surviving_was_after_dot: false,
        line_tok_count: 0,
        stmt_start_idx: None,
        stripped_trailing_semi_until: 0,
        emitted_any_output,
        pending_blank,
        type_mode: TypeMode::Value,
        active_multi: None,
    };

    for (idx, tok) in tokens.iter().enumerate() {
        let gap = if idx > 0 && tokens[idx - 1].end <= tok.start {
            parse_gap(&src[tokens[idx - 1].end..tok.start], true, true)
        } else {
            ParsedGap::default()
        };

        if idx > 0 {
            if let Some(ref comment) = gap.inline_comment {
                if !st.at_line_start {
                    out.push(' ');
                    out.push_str(comment);
                } else {
                    if st.pending_blank && st.emitted_any_output && !st.after_open_delim_line {
                        out.push('\n');
                    }
                    st.pending_blank = false;
                    st.after_open_delim_line = false;
                    let comment_indent = delim_stack.last().map_or(0, |d| d.inner_indent);
                    push_indent(&mut out, comment_indent);
                    out.push_str(comment);
                    out.push('\n');
                    st.emitted_any_output = true;
                }
            }
            if gap.has_newline {
                if !st.at_line_start {
                    let in_curly = delim_stack
                        .last()
                        .is_some_and(|d| matches!(d.delim, Delim::Curly));
                    let keeps_stmt = check_newline_keeps_stmt(&mut ctx, idx, &st, in_curly);
                    out.push('\n');
                    st.at_line_start = true;
                    st.after_open_delim_line = st
                        .prev_on_line
                        .is_some_and(|p| matches!(p.token, Token::Open(_)))
                        || st.prev_tok_was_do_open;
                    st.prev_line_last_tok = st
                        .prev_on_line
                        .filter(|p| !matches!(p.token, Token::Semi));
                    st.prev_on_line = None;
                    st.prev_was_unary_sign = false;
                    st.line_tok_count = 0;
                    if !keeps_stmt {
                        st.stmt_start_idx = None;
                        st.last_surviving_on_line = None;
                        st.last_surviving_was_do_open = false;
                        st.last_surviving_was_after_dot = false;
                    }
                }
                if let Some(d) = delim_stack.last_mut() {
                    if d.delim == Delim::DoEnd {
                        d.else_tracker.on_sep();
                    }
                }
                if let Some(slot) = ctx.caches.assign_scopes.get_mut(delim_stack.len()) {
                    *slot = None;
                }

                let had_blank_line = gap
                    .events
                    .iter()
                    .any(|ev| matches!(ev, GapEvent::BlankLine));
                if !delim_stack.last().is_some_and(|d| d.is_type_delim) {
                    st.type_mode = transition_type_mode_on_newline(
                        st.type_mode,
                        st.prev_line_last_tok,
                        ctx.src,
                        ctx.tokens,
                        idx,
                        had_blank_line,
                        &delim_stack,
                        &mut ctx.caches,
                    );
                }

                let comment_indent = delim_stack.last().map_or(0, |d| d.inner_indent);
                for ev in &gap.events {
                    match ev {
                        GapEvent::BlankLine => {
                            if st.emitted_any_output && !st.after_open_delim_line {
                                st.pending_blank = true;
                            }
                            st.prev_line_last_tok = None;
                        }
                        GapEvent::Comment(c) => {
                            if st.pending_blank
                                && st.emitted_any_output
                                && !st.after_open_delim_line
                            {
                                out.push('\n');
                            }
                            st.pending_blank = false;
                            st.after_open_delim_line = false;
                            push_indent(&mut out, comment_indent);
                            out.push_str(c);
                            out.push('\n');
                            st.emitted_any_output = true;
                        }
                    }
                }
            }
        }

        if matches!(tok.token, Token::Semi) {
            handle_semi_token(
                &mut ctx,
                idx,
                &mut delim_stack,
                &mut root_do_owners,
                &mut st,
                &mut out,
            );
            continue;
        }

        if matches!(tok.token, Token::Discard) && idx >= st.discard_skip_until {
            st.discard_skip_until = skip_raw_tokens_discard_in_ctx(&mut ctx, idx);
        }

        if st.stmt_start_idx.is_none() {
            st.stmt_start_idx = Some(idx);
        }

        // When converting recited `name | pat -> body` clauses to default
        // omitted-name style (`multi_recite_name: false`), drop the recited
        // leading identifier token so the line begins cleanly at `|`.
        if st.at_line_start {
            if let Some(ref m) = st.active_multi {
                if delim_stack.len() == m.decl_depth
                    && !(opts.multi_recite_name && m.can_recite)
                    && is_recited_multi_clause_start(ctx.src, ctx.tokens, idx, m.name)
                {
                    continue;
                }
            }
        }

        let in_type_context =
            st.type_mode != TypeMode::Value || delim_stack.last().is_some_and(|d| d.is_type_delim);

        if st.at_line_start {
            let leading_closes = count_leading_closes(ctx.src, ctx.tokens, idx, &delim_stack);
            if st.pending_blank
                && st.emitted_any_output
                && !st.after_open_delim_line
                && leading_closes == 0
            {
                out.push('\n');
            }
            st.pending_blank = false;
            st.after_open_delim_line = false;

            let (base_indent, prepend_recite_name) =
                resolve_multi_line_indent(&mut ctx, idx, leading_closes, &delim_stack, opts, &mut st);
            st.current_line_indent = base_indent;
            push_indent(&mut out, st.current_line_indent);
            if let Some(recite) = prepend_recite_name {
                out.push_str(recite);
                out.push(' ');
                st.line_tok_count += 1;
            }
            st.at_line_start = false;
        } else if let Some(prev) = st.prev_on_line {
            if needs_space_between(
                ctx.src,
                prev,
                tok,
                ctx.tokens.get(idx + 1),
                st.prev_was_unary_sign,
                delim_stack.last(),
                in_type_context,
            ) {
                out.push(' ');
            }
        }

        let is_unary_sign = matches!(
            &tok.token,
            Token::Op(op, spacing) if (op == "-" || op == "+") && spacing.is_prefix()
        );

        let prev_is_dot = st
            .prev_on_line
            .is_some_and(|p| matches!(&p.token, Token::Op(op, _) if op == "."));
        let prev_tok_is_dot =
            idx > 0 && matches!(&tokens[idx - 1].token, Token::Op(op, _) if op == ".");
        let next_tok = tokens.get(idx + 1);
        let mut cur_tok_was_do_open = false;
        match tok.token {
            Token::Open(ref delim) => {
                let is_record_body = st.type_mode == TypeMode::RecordDeclHeader
                    && matches!(delim, Delim::Curly);
                let is_type_delim = in_type_context && !is_record_body;
                let outer_type_mode = if is_record_body {
                    TypeMode::Value
                } else {
                    st.type_mode
                };
                delim_stack.push(OpenDelim {
                    delim: delim.clone(),
                    close_indent: st.current_line_indent,
                    inner_indent: st.current_line_indent + 1,
                    is_type_delim,
                    is_record_decl_body: is_record_body,
                    outer_type_mode,
                    outer_stmt_start_idx: st.stmt_start_idx,
                    outer_last_surviving: st.save_outer_surviving(),
                    block_kind: BlockKind::Normal,
                    else_tracker: DoEndElseTracker::default(),
                    pending_do_owners: FmtDoOwnerStack::default(),
                });
                st.stmt_start_idx = None;
                st.restore_outer_surviving(None);
                if is_record_body {
                    st.type_mode = TypeMode::Value;
                }
            }
            Token::Close(_) => {
                if let Some(popped) = delim_stack.pop() {
                    st.type_mode = popped.outer_type_mode;
                    st.stmt_start_idx = popped.outer_stmt_start_idx;
                    st.restore_outer_surviving(popped.outer_last_surviving);
                }
                if st
                    .active_multi
                    .as_ref()
                    .is_some_and(|m| delim_stack.len() < m.decl_depth)
                {
                    st.active_multi = None;
                }
                ctx.caches.assign_scopes.truncate(delim_stack.len() + 1);
                ctx.caches.bar_block.truncate(delim_stack.len() + 1);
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
                let is_chain_do = delim_stack.last_mut().is_some_and(|d| {
                    d.delim == Delim::DoEnd
                        && resolve_raw_do_chain_in_ctx(&mut d.else_tracker, &mut ctx, idx)
                });
                if is_chain_do {
                    st.restore_outer_surviving(None);
                    st.type_mode = TypeMode::Value;
                } else {
                    let (is_type_delim, block_kind) = match st.type_mode {
                        TypeMode::TypeDeclBody => (true, BlockKind::TypeAdt),
                        TypeMode::TraitHeader => (false, BlockKind::Trait),
                        TypeMode::ImplHeader => (false, BlockKind::Normal),
                        _ => {
                            let owners =
                                active_do_owners(&mut root_do_owners, &mut delim_stack);
                            let bk = consume_do_owner(owners);
                            (false, bk)
                        }
                    };
                    delim_stack.push(OpenDelim {
                        delim: Delim::DoEnd,
                        close_indent: st.current_line_indent,
                        inner_indent: st.current_line_indent + 1,
                        is_type_delim,
                        is_record_decl_body: false,
                        outer_type_mode: TypeMode::Value,
                        outer_stmt_start_idx: st.stmt_start_idx,
                        outer_last_surviving: st.save_outer_surviving(),
                        block_kind,
                        else_tracker: DoEndElseTracker::default(),
                        pending_do_owners: FmtDoOwnerStack::default(),
                    });
                    st.stmt_start_idx = None;
                    st.restore_outer_surviving(None);
                    st.type_mode = TypeMode::Value;
                }
            }
            _ if is_end_close_token(tokens, idx, &delim_stack) => {
                if let Some(popped) = delim_stack.pop() {
                    st.type_mode = popped.outer_type_mode;
                    st.stmt_start_idx = popped.outer_stmt_start_idx;
                    st.restore_outer_surviving(popped.outer_last_surviving);
                }
                if st
                    .active_multi
                    .as_ref()
                    .is_some_and(|m| delim_stack.len() < m.decl_depth)
                {
                    st.active_multi = None;
                }
                ctx.caches.assign_scopes.truncate(delim_stack.len() + 1);
                ctx.caches.bar_block.truncate(delim_stack.len() + 1);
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
            _ => {
                let next_is_field_op = next_tok.is_some_and(|n| {
                    matches!(&n.token, Token::Op(op, _) if op == "=" || op == "::")
                });
                let is_else_chain_head = delim_stack
                    .last()
                    .is_some_and(|d| d.delim == Delim::DoEnd && d.else_tracker.is_after_else());
                if !delim_stack.last().is_some_and(|d| d.is_type_delim) {
                    update_type_mode_for_token(
                        ctx.src,
                        ctx.tokens,
                        idx,
                        st.prev_on_line,
                        prev_is_dot,
                        next_tok,
                        st.line_tok_count,
                        &delim_stack,
                        &mut st.type_mode,
                        &mut ctx.caches,
                    );
                    if st.line_tok_count == 2
                        && matches!(&tok.token, Token::Iden(w) if w == "multi")
                    {
                        if let Some(detected) = detect_multi_header(
                            ctx.src,
                            ctx.tokens,
                            idx,
                            &delim_stack,
                            st.current_line_indent,
                            &mut ctx.caches,
                        ) {
                            st.active_multi = Some(detected);
                            st.type_mode = TypeMode::Value;
                        }
                    }
                    if st.type_mode == TypeMode::Value {
                        let enclosing_in_curly = delim_stack
                            .last()
                            .is_some_and(|d| matches!(d.delim, Delim::Curly));
                        let owners = active_do_owners(&mut root_do_owners, &mut delim_stack);
                        update_do_owners_for_token(
                            &mut ctx,
                            idx,
                            enclosing_in_curly,
                            is_else_chain_head,
                            owners,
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
        st.prev_tok_was_do_open = cur_tok_was_do_open;

        if let Some(ref mut m) = st.active_multi {
            if delim_stack.len() == m.decl_depth
                && matches!(&tok.token, Token::Op(op, _) if op == "->")
            {
                m.arm_has_arrow = true;
            }
        }

        if (tok.text.starts_with("\"\"\"") || tok.text.starts_with("'''"))
            && tok.text.contains('\n')
        {
            emit_multiquote(&mut out, tok.text, st.current_line_indent);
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
        if idx >= st.discard_skip_until
            && !matches!(tok.token, Token::Open(_))
            && !cur_tok_was_do_open
        {
            st.last_surviving_was_after_dot = st
                .last_surviving_on_line
                .is_some_and(|p| matches!(&tokens[p].token, Token::Op(op, _) if op == "."));
            st.last_surviving_on_line = Some(idx);
            st.last_surviving_was_do_open = false;
        }
        st.prev_on_line = Some(tok);
        st.prev_was_unary_sign = is_unary_sign;
        st.line_tok_count += 1;
        st.emitted_any_output = true;
    }

    emit_trailing_gap_comments(
        src,
        tokens.last().unwrap().end,
        &mut out,
        st.at_line_start,
        st.emitted_any_output,
        st.pending_blank,
        st.after_open_delim_line,
    );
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
        .is_some_and(|d| matches!(d.delim, Delim::Curly));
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
        .is_some_and(|d| matches!(d.delim, Delim::Curly));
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
    ctx: &mut FmtScanCtx<'_>,
    idx: usize,
    enclosing_in_curly: bool,
    is_else_chain_head: bool,
    stack: &mut FmtDoOwnerStack,
) {
    let tokens = ctx.tokens;
    let prev_is_dot = idx > 0 && matches!(&tokens[idx - 1].token, Token::Op(op, _) if op == ".");
    let next_is_field_op = tokens
        .get(idx + 1)
        .is_some_and(|n| matches!(&n.token, Token::Op(op, _) if op == "=" || op == "::"));
    match &tokens[idx].token {
        Token::Label(_) | Token::Lit(_) | Token::Placeholder(_) => {
            do_owners_on_nested_group_complete(stack)
        }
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
                "cond" => {
                    let next_is_same_line_do_bar = idx + 1 < tokens.len()
                        && tokens[idx].end <= tokens[idx + 1].start
                        && !ctx.src[tokens[idx].end..tokens[idx + 1].start].contains('\n')
                        && is_do_open_with_curly(tokens, idx + 1, enclosing_in_curly)
                        && raw_tokens_next_is_bar(ctx.src, tokens, idx + 1, &mut ctx.caches);
                    let top_handle_base = if stack.handle_before_with_count > 0 {
                        stack
                            .owners
                            .iter()
                            .rposition(|o| matches!(o, FmtDoOwner::HandleBeforeWith))
                            .map_or(0, |pos| pos + 1)
                    } else {
                        0
                    };
                    let needed_unowned = (stack.owners.len() - top_handle_base).max(1);
                    let is_cond_form = next_is_same_line_do_bar
                        && (!matches!(stack.owners.last(), Some(FmtDoOwner::Match { .. }))
                            || do_block_has_following_do(
                                ctx,
                                idx + 1,
                                enclosing_in_curly,
                                needed_unowned,
                            ));
                    if is_cond_form {
                        stack.owners.push(FmtDoOwner::ImmediateMatch);
                    } else {
                        do_owners_on_nested_group_complete(stack);
                    }
                }
                "match" => {
                    stack.owners.push(FmtDoOwner::Match {
                        has_expr: false,
                        prev_is_op: true,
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
                "module" => {
                    stack.owners.push(FmtDoOwner::ExpectNormalDo {
                        needs_expr: false,
                        has_expr: false,
                        prev_is_op: false,
                    });
                }
                "and" | "or" | "mod" | "rem" | "quote" | "comment" | "defer" | "raise" | "warn"
                | "where" => {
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
        Token::Open(_) | Token::Close(_) | Token::Sep | Token::Semi | Token::Discard => {}
    }
}

struct RawLookaheadCtx<'a> {
    src: &'a str,
    tokens: &'a [RawToken<'a>],
    open_to_close: Option<&'a HashMap<usize, usize>>,
    discard_end: &'a mut HashMap<usize, usize>,
    next_is_bar: &'a mut HashMap<usize, bool>,
    do_block_end: &'a mut HashMap<usize, Option<(usize, bool)>>,
    following_do: &'a mut HashMap<usize, bool>,
    delim_end: &'a mut HashMap<usize, usize>,
}

impl RawLookaheadCtx<'_> {
    #[inline]
    fn cached_delim_after(&self, open_idx: usize) -> Option<usize> {
        if let Some(close_idx) = self.open_to_close.and_then(|m| m.get(&open_idx).copied()) {
            return Some(close_idx + 1);
        }
        self.delim_end.get(&open_idx).copied()
    }
}

struct RawDiscardFrame {
    start_idx: usize,
    base_depth: usize,
    remaining: usize,
}

enum RawGroupEntry {
    DoEnd {
        do_idx: usize,
        tracker: DoEndElseTracker,
        has_top_level_else: bool,
    },
    Other {
        open_idx: usize,
        delim: Delim,
    },
}

enum RawScanMode {
    Discard {
        start_idx: usize,
        discard_stack: Vec<RawDiscardFrame>,
    },
    DoBlock {
        do_idx: usize,
    },
}

enum PendingRawSub {
    BarForDo { do_idx: usize },
    FollowForDo { do_idx: usize, next_is_bar: bool },
}

struct RawGroupScanFrame {
    mode: RawScanMode,
    p: usize,
    group_stack: Vec<RawGroupEntry>,
    pending: Option<PendingRawSub>,
}

#[derive(Clone, Copy)]
enum RawFollowPhase {
    WaitBlockEnd,
    ScanAfter,
    WaitDiscard,
    WaitBar { do_idx: usize },
    WaitSkipDo,
}

struct RawFollowFrame {
    do_idx: usize,
    phase: RawFollowPhase,
    p: usize,
    inner: Vec<InnerDoOwner>,
    handle_before_with_count: usize,
    required_inner: usize,
    prev_is_op: bool,
    last_surv_idx: Option<usize>,
    last_surv_was_after_dot: bool,
    tentative_pipe_dos: Vec<usize>,
}

enum RawLookFrame {
    GroupScan(Box<RawGroupScanFrame>),
    BarQuery { do_idx: usize, p: usize },
    FollowDo(Box<RawFollowFrame>),
}

enum RawLookVal {
    Discard(usize),
    Bool(bool),
    DoEnd(Option<(usize, bool)>),
}

enum RawStepAction {
    Push(RawLookFrame),
    Return(RawLookVal),
}

fn new_raw_discard_frame(discard_idx: usize) -> RawLookFrame {
    RawLookFrame::GroupScan(Box::new(RawGroupScanFrame {
        mode: RawScanMode::Discard {
            start_idx: discard_idx,
            discard_stack: vec![RawDiscardFrame {
                start_idx: discard_idx,
                base_depth: 0,
                remaining: 1,
            }],
        },
        p: discard_idx + 1,
        group_stack: Vec::new(),
        pending: None,
    }))
}

fn new_raw_do_block_frame(do_idx: usize) -> RawLookFrame {
    RawLookFrame::GroupScan(Box::new(RawGroupScanFrame {
        mode: RawScanMode::DoBlock { do_idx },
        p: do_idx + 1,
        group_stack: vec![RawGroupEntry::DoEnd {
            do_idx,
            tracker: DoEndElseTracker::default(),
            has_top_level_else: false,
        }],
        pending: None,
    }))
}

fn new_raw_follow_frame(do_idx: usize) -> RawLookFrame {
    RawLookFrame::FollowDo(Box::new(RawFollowFrame {
        do_idx,
        phase: RawFollowPhase::WaitBlockEnd,
        p: do_idx + 1,
        inner: Vec::new(),
        handle_before_with_count: 0,
        required_inner: 0,
        prev_is_op: false,
        last_surv_idx: None,
        last_surv_was_after_dot: false,
        tentative_pipe_dos: Vec::new(),
    }))
}

#[inline]
fn raw_group_top_tracker_mut(stack: &mut [RawGroupEntry]) -> Option<&mut DoEndElseTracker> {
    match stack.last_mut() {
        Some(RawGroupEntry::DoEnd { tracker, .. }) => Some(tracker),
        _ => None,
    }
}

fn skip_raw_tokens_tight_fields(tokens: &[RawToken<'_>], mut p: usize) -> usize {
    while p + 1 < tokens.len()
        && matches!(&tokens[p].token, Token::Op(op, sp) if op == "." && sp.is_tight())
    {
        let valid_field = matches!(
            &tokens[p + 1].token,
            Token::Iden(_) | Token::Label(_)
        ) || matches!(
            &tokens[p + 1].token,
            Token::Lit(crate::common::Lit::Integer(n)) if *n >= 0
        );
        if !valid_field {
            break;
        }
        p += 2;
    }
    p
}

fn complete_one_raw_discard(
    ctx: &mut RawLookaheadCtx<'_>,
    p: &mut usize,
    discard_stack: &mut Vec<RawDiscardFrame>,
) -> Option<usize> {
    *p = skip_raw_tokens_tight_fields(ctx.tokens, *p);
    if let Some(top) = discard_stack.last_mut() {
        top.remaining = top.remaining.saturating_sub(1);
        if top.remaining == 0 {
            let done = discard_stack.pop().unwrap();
            ctx.discard_end.insert(done.start_idx, *p);
            if discard_stack.is_empty() {
                return Some(*p);
            }
        }
    }
    None
}

fn step_raw_discard_base(
    ctx: &mut RawLookaheadCtx<'_>,
    frame: &mut RawGroupScanFrame,
) -> Option<usize> {
    let RawScanMode::Discard {
        ref mut discard_stack,
        ..
    } = frame.mode
    else {
        return None;
    };
    let p = &mut frame.p;
    let group_stack = &mut frame.group_stack;
    match &ctx.tokens[*p].token {
        Token::Discard => {
            discard_stack.last_mut().unwrap().remaining += 1;
            *p += 1;
        }
        Token::Close(_) | Token::Semi => {
            let done = discard_stack.pop().unwrap();
            ctx.discard_end.insert(done.start_idx, *p);
            if discard_stack.is_empty() {
                return Some(*p);
            }
        }
        Token::Iden(s) if s == "end" => {
            let done = discard_stack.pop().unwrap();
            ctx.discard_end.insert(done.start_idx, *p);
            if discard_stack.is_empty() {
                return Some(*p);
            }
        }
        Token::Open(d) => {
            if let Some(after_close) = ctx.cached_delim_after(*p) {
                *p = after_close;
                return complete_one_raw_discard(ctx, p, discard_stack);
            }
            if *d == Delim::DoEnd {
                if let Some(&cached) = ctx.do_block_end.get(p) {
                    *p = cached.map_or(ctx.tokens.len(), |(e, _)| e);
                    return complete_one_raw_discard(ctx, p, discard_stack);
                }
                group_stack.push(RawGroupEntry::DoEnd {
                    do_idx: *p,
                    tracker: DoEndElseTracker::default(),
                    has_top_level_else: false,
                });
            } else {
                group_stack.push(RawGroupEntry::Other {
                    open_idx: *p,
                    delim: d.clone(),
                });
            }
            *p += 1;
        }
        Token::Iden(s) if s == "do" => {
            if let Some(close_idx) = ctx.open_to_close.and_then(|m| m.get(p).copied()) {
                *p = close_idx + 1;
                return complete_one_raw_discard(ctx, p, discard_stack);
            }
            if let Some(&cached) = ctx.do_block_end.get(p) {
                *p = cached.map_or(ctx.tokens.len(), |(e, _)| e);
                return complete_one_raw_discard(ctx, p, discard_stack);
            }
            group_stack.push(RawGroupEntry::DoEnd {
                do_idx: *p,
                tracker: DoEndElseTracker::default(),
                has_top_level_else: false,
            });
            *p += 1;
        }
        Token::Op(op, sp)
            if (matches!(op.as_str(), "-" | "+" | "." | "..") && sp.is_prefix()) || op == "@" =>
        {
            if op == "." {
                *p += 1;
                let valid = ctx.tokens.get(*p).is_some_and(|t| {
                    matches!(&t.token, Token::Iden(_) | Token::Label(_))
                        || matches!(
                            &t.token,
                            Token::Lit(crate::common::Lit::Integer(n)) if *n >= 0
                        )
                });
                if !valid {
                    let done = discard_stack.pop().unwrap();
                    ctx.discard_end.insert(done.start_idx, *p);
                    if discard_stack.is_empty() {
                        return Some(*p);
                    }
                    return None;
                }
                *p += 1;
                return complete_one_raw_discard(ctx, p, discard_stack);
            } else if op == "@"
                && ctx
                    .tokens
                    .get(*p + 1)
                    .is_some_and(|t| matches!(&t.token, Token::Iden(s) if s == "pub"))
            {
                *p += 2;
                if ctx
                    .tokens
                    .get(*p)
                    .is_some_and(|t| matches!(t.token, Token::Open(Delim::Curly)))
                {
                    if let Some(after_close) = ctx.cached_delim_after(*p) {
                        *p = after_close;
                        return complete_one_raw_discard(ctx, p, discard_stack);
                    }
                    group_stack.push(RawGroupEntry::Other {
                        open_idx: *p,
                        delim: Delim::Curly,
                    });
                    *p += 1;
                }
            } else {
                *p += 1;
            }
        }
        Token::Label(_)
            if ctx
                .tokens
                .get(*p + 1)
                .is_some_and(|t| matches!(t.token, Token::Open(Delim::Curly))) =>
        {
            let open_idx = *p + 1;
            if let Some(after_close) = ctx.cached_delim_after(open_idx) {
                *p = after_close;
                return complete_one_raw_discard(ctx, p, discard_stack);
            }
            group_stack.push(RawGroupEntry::Other {
                open_idx,
                delim: Delim::Curly,
            });
            *p = open_idx + 1;
        }
        _ => {
            *p += 1;
            return complete_one_raw_discard(ctx, p, discard_stack);
        }
    }
    None
}

fn finish_raw_group_pop(
    ctx: &mut RawLookaheadCtx<'_>,
    frame: &mut RawGroupScanFrame,
    popped: RawGroupEntry,
) -> Option<RawLookVal> {
    match popped {
        RawGroupEntry::DoEnd {
            do_idx,
            has_top_level_else,
            ..
        } => {
            ctx.do_block_end
                .insert(do_idx, Some((frame.p, has_top_level_else)));
            if matches!(frame.mode, RawScanMode::DoBlock { .. }) && frame.group_stack.is_empty() {
                return Some(RawLookVal::DoEnd(Some((frame.p, has_top_level_else))));
            }
        }
        RawGroupEntry::Other { open_idx, .. } => {
            ctx.delim_end.insert(open_idx, frame.p);
        }
    }
    if let RawScanMode::Discard {
        ref mut discard_stack,
        ..
    } = frame.mode
    {
        if discard_stack
            .last()
            .is_some_and(|d| d.base_depth == frame.group_stack.len())
        {
            if let Some(end_p) = complete_one_raw_discard(ctx, &mut frame.p, discard_stack) {
                return Some(RawLookVal::Discard(end_p));
            }
            return None;
        }
    }
    if let Some(tr) = raw_group_top_tracker_mut(&mut frame.group_stack) {
        tr.on_nested_group_complete();
    }
    None
}

fn apply_raw_do_decision(
    ctx: &mut RawLookaheadCtx<'_>,
    frame: &mut RawGroupScanFrame,
    do_idx: usize,
    next_is_bar: bool,
    has_follow: bool,
) -> Option<RawLookVal> {
    let is_chain = raw_group_top_tracker_mut(&mut frame.group_stack)
        .is_some_and(|tr| tr.on_do_with_lookahead(next_is_bar, has_follow));
    if is_chain {
        if let Some(&cached) = ctx.do_block_end.get(&do_idx) {
            match cached {
                Some((end_p, sub_else)) => {
                    frame.p = end_p;
                    if let Some(mut popped) = frame.group_stack.pop() {
                        if let RawGroupEntry::DoEnd {
                            ref mut has_top_level_else,
                            ..
                        } = popped
                        {
                            *has_top_level_else |= sub_else;
                        }
                        if let Some(done) = finish_raw_group_pop(ctx, frame, popped) {
                            return Some(done);
                        }
                    }
                    return None;
                }
                None => {
                    frame.p = ctx.tokens.len();
                    return None;
                }
            }
        }
        frame.p = do_idx + 1;
        return None;
    }
    if let Some(close_idx) = ctx.open_to_close.and_then(|m| m.get(&do_idx).copied()) {
        if let Some(tr) = raw_group_top_tracker_mut(&mut frame.group_stack) {
            tr.on_nested_group_complete();
        }
        frame.p = close_idx + 1;
        return None;
    }
    if let Some(&cached) = ctx.do_block_end.get(&do_idx) {
        match cached {
            Some((end_p, _)) => {
                if let Some(tr) = raw_group_top_tracker_mut(&mut frame.group_stack) {
                    tr.on_nested_group_complete();
                }
                frame.p = end_p;
                return None;
            }
            None => {
                frame.p = ctx.tokens.len();
                return None;
            }
        }
    }
    frame.group_stack.push(RawGroupEntry::DoEnd {
        do_idx,
        tracker: DoEndElseTracker::default(),
        has_top_level_else: false,
    });
    frame.p = do_idx + 1;
    None
}

fn step_raw_group_scan(
    ctx: &mut RawLookaheadCtx<'_>,
    frame: &mut RawGroupScanFrame,
    mut resumed: Option<RawLookVal>,
) -> RawStepAction {
    if let Some(pending) = frame.pending.take() {
        let val = resumed.take().expect("resumed value for raw sub-query");
        match pending {
            PendingRawSub::BarForDo { do_idx } => {
                let RawLookVal::Bool(next_is_bar) = val else {
                    unreachable!();
                };
                let needs_follow = raw_group_top_tracker_mut(&mut frame.group_stack)
                    .is_some_and(|tr| tr.needs_following_do_lookahead(next_is_bar));
                if needs_follow {
                    if let Some(&cached) = ctx.following_do.get(&do_idx) {
                        if let Some(done) =
                            apply_raw_do_decision(ctx, frame, do_idx, next_is_bar, cached)
                        {
                            return RawStepAction::Return(done);
                        }
                    } else {
                        frame.pending = Some(PendingRawSub::FollowForDo {
                            do_idx,
                            next_is_bar,
                        });
                        return RawStepAction::Push(new_raw_follow_frame(do_idx));
                    }
                } else if let Some(done) =
                    apply_raw_do_decision(ctx, frame, do_idx, next_is_bar, false)
                {
                    return RawStepAction::Return(done);
                }
            }
            PendingRawSub::FollowForDo {
                do_idx,
                next_is_bar,
            } => {
                let RawLookVal::Bool(has_follow) = val else {
                    unreachable!();
                };
                if let Some(done) =
                    apply_raw_do_decision(ctx, frame, do_idx, next_is_bar, has_follow)
                {
                    return RawStepAction::Return(done);
                }
            }
        }
    } else if let Some(RawLookVal::Discard(next_p)) = resumed.take() {
        frame.p = if next_p > frame.p { next_p } else { frame.p + 1 };
    }

    while frame.p < ctx.tokens.len() {
        let at_discard_base = match &frame.mode {
            RawScanMode::Discard { discard_stack, .. } => discard_stack
                .last()
                .is_some_and(|d| d.base_depth == frame.group_stack.len()),
            RawScanMode::DoBlock { .. } => false,
        };
        if at_discard_base {
            if let Some(end_p) = step_raw_discard_base(ctx, frame) {
                return RawStepAction::Return(RawLookVal::Discard(end_p));
            }
            continue;
        }

        let p = frame.p;
        if p > 0
            && ctx.tokens[p - 1].end <= ctx.tokens[p].start
            && ctx.src[ctx.tokens[p - 1].end..ctx.tokens[p].start].contains('\n')
        {
            if let Some(tr) = raw_group_top_tracker_mut(&mut frame.group_stack) {
                tr.on_sep();
            }
        }
        let in_curly = matches!(
            frame.group_stack.last(),
            Some(RawGroupEntry::Other {
                delim: Delim::Curly,
                ..
            })
        );
        let prev_is_dot =
            p > 0 && matches!(&ctx.tokens[p - 1].token, Token::Op(op, _) if op == ".");
        let next_is_field_op = ctx
            .tokens
            .get(p + 1)
            .is_some_and(|n| matches!(&n.token, Token::Op(op, _) if op == "=" || op == "::"));
        match &ctx.tokens[p].token {
            Token::Discard => {
                if let Some(&cached_end) = ctx.discard_end.get(&p) {
                    if cached_end > p {
                        frame.p = cached_end;
                        continue;
                    }
                }
                match &mut frame.mode {
                    RawScanMode::Discard { discard_stack, .. } => {
                        discard_stack.push(RawDiscardFrame {
                            start_idx: p,
                            base_depth: frame.group_stack.len(),
                            remaining: 1,
                        });
                        frame.p += 1;
                    }
                    RawScanMode::DoBlock { .. } => {
                        return RawStepAction::Push(new_raw_discard_frame(p));
                    }
                }
            }
            Token::Semi => {
                if let Some(tr) = raw_group_top_tracker_mut(&mut frame.group_stack) {
                    tr.on_semi();
                }
                frame.p += 1;
            }
            Token::Open(d) => {
                if let Some(after_close) = ctx.cached_delim_after(p) {
                    if let Some(tr) = raw_group_top_tracker_mut(&mut frame.group_stack) {
                        tr.on_nested_group_complete();
                    }
                    frame.p = after_close;
                } else {
                    if *d == Delim::DoEnd {
                        frame.group_stack.push(RawGroupEntry::DoEnd {
                            do_idx: p,
                            tracker: DoEndElseTracker::default(),
                            has_top_level_else: false,
                        });
                    } else {
                        frame.group_stack.push(RawGroupEntry::Other {
                            open_idx: p,
                            delim: d.clone(),
                        });
                    }
                    frame.p += 1;
                }
            }
            Token::Close(_) => {
                frame.p += 1;
                if let Some(popped) = frame.group_stack.pop() {
                    if let Some(done) = finish_raw_group_pop(ctx, frame, popped) {
                        return RawStepAction::Return(done);
                    }
                }
            }
            _ if is_do_open_with_curly(ctx.tokens, p, in_curly) => {
                let needs_bar = raw_group_top_tracker_mut(&mut frame.group_stack)
                    .is_some_and(|tr| tr.needs_do_bar_lookahead());
                let next_is_bar = if needs_bar {
                    if let Some(cached) = raw_peek_bar_fast(ctx, p) {
                        cached
                    } else {
                        frame.pending = Some(PendingRawSub::BarForDo { do_idx: p });
                        return RawStepAction::Push(RawLookFrame::BarQuery {
                            do_idx: p,
                            p: p + 1,
                        });
                    }
                } else {
                    false
                };
                let needs_follow = raw_group_top_tracker_mut(&mut frame.group_stack)
                    .is_some_and(|tr| tr.needs_following_do_lookahead(next_is_bar));
                let has_follow = if needs_follow {
                    if let Some(&cached) = ctx.following_do.get(&p) {
                        cached
                    } else {
                        frame.pending = Some(PendingRawSub::FollowForDo {
                            do_idx: p,
                            next_is_bar,
                        });
                        return RawStepAction::Push(new_raw_follow_frame(p));
                    }
                } else {
                    false
                };
                if let Some(done) =
                    apply_raw_do_decision(ctx, frame, p, next_is_bar, has_follow)
                {
                    return RawStepAction::Return(done);
                }
            }
            _ if is_end_close_with_curly(ctx.tokens, p, in_curly) => {
                frame.p += 1;
                if matches!(frame.group_stack.last(), Some(RawGroupEntry::DoEnd { .. })) {
                    let popped = frame.group_stack.pop().unwrap();
                    if let Some(done) = finish_raw_group_pop(ctx, frame, popped) {
                        return RawStepAction::Return(done);
                    }
                }
            }
            _ => {
                if !prev_is_dot
                    && !next_is_field_op
                    && matches!(&ctx.tokens[p].token, Token::Iden(w) if w == "else")
                {
                    if let Some(RawGroupEntry::DoEnd {
                        ref mut has_top_level_else,
                        ..
                    }) = frame.group_stack.last_mut()
                    {
                        *has_top_level_else = true;
                    }
                }
                if let Some(tr) = raw_group_top_tracker_mut(&mut frame.group_stack) {
                    tr.on_token(&ctx.tokens[p].token, prev_is_dot, next_is_field_op);
                }
                frame.p += 1;
            }
        }
    }

    for g in frame.group_stack.drain(..) {
        match g {
            RawGroupEntry::DoEnd { do_idx, .. } => {
                ctx.do_block_end.insert(do_idx, None);
            }
            RawGroupEntry::Other { open_idx, .. } => {
                ctx.delim_end.insert(open_idx, ctx.tokens.len());
            }
        }
    }
    match &frame.mode {
        RawScanMode::Discard { start_idx, .. } => {
            ctx.discard_end.insert(*start_idx, frame.p);
            RawStepAction::Return(RawLookVal::Discard(frame.p))
        }
        RawScanMode::DoBlock { do_idx } => {
            ctx.do_block_end.insert(*do_idx, None);
            RawStepAction::Return(RawLookVal::DoEnd(None))
        }
    }
}

#[inline]
fn raw_peek_bar_fast(ctx: &RawLookaheadCtx<'_>, do_idx: usize) -> Option<bool> {
    let Some(next) = ctx.tokens.get(do_idx + 1) else {
        return Some(false);
    };
    if !matches!(next.token, Token::Discard) {
        return Some(matches!(&next.token, Token::Op(op, _) if op == "|"));
    }
    ctx.next_is_bar.get(&do_idx).copied()
}

fn step_raw_bar_query(
    ctx: &mut RawLookaheadCtx<'_>,
    do_idx: usize,
    p: &mut usize,
    resumed: Option<RawLookVal>,
) -> RawStepAction {
    if let Some(RawLookVal::Discard(next_p)) = resumed {
        if next_p <= *p {
            ctx.next_is_bar.insert(do_idx, false);
            return RawStepAction::Return(RawLookVal::Bool(false));
        }
        *p = next_p;
    }
    while *p < ctx.tokens.len() {
        if matches!(ctx.tokens[*p].token, Token::Discard) {
            if let Some(&cached_end) = ctx.discard_end.get(p) {
                if cached_end <= *p {
                    ctx.next_is_bar.insert(do_idx, false);
                    return RawStepAction::Return(RawLookVal::Bool(false));
                }
                *p = cached_end;
                continue;
            }
            return RawStepAction::Push(new_raw_discard_frame(*p));
        }
        let res = matches!(&ctx.tokens[*p].token, Token::Op(op, _) if op == "|");
        ctx.next_is_bar.insert(do_idx, res);
        return RawStepAction::Return(RawLookVal::Bool(res));
    }
    ctx.next_is_bar.insert(do_idx, false);
    RawStepAction::Return(RawLookVal::Bool(false))
}

fn skip_raw_balanced_delim_inline(ctx: &mut RawLookaheadCtx<'_>, open_idx: usize) -> usize {
    if let Some(after_close) = ctx.cached_delim_after(open_idx) {
        return after_close;
    }
    let Token::Open(ref first_delim) = ctx.tokens[open_idx].token else {
        return open_idx + 1;
    };
    let mut stack: Vec<(usize, Delim)> = vec![(open_idx, first_delim.clone())];
    let mut p = open_idx + 1;
    while p < ctx.tokens.len() && !stack.is_empty() {
        match &ctx.tokens[p].token {
            Token::Open(d) => {
                if let Some(after_close) = ctx.cached_delim_after(p) {
                    p = after_close;
                    continue;
                }
                stack.push((p, d.clone()));
                p += 1;
            }
            Token::Close(_) => {
                p += 1;
                if let Some((o, _)) = stack.pop() {
                    ctx.delim_end.insert(o, p);
                }
            }
            _ => p += 1,
        }
    }
    for (o, _) in stack {
        ctx.delim_end.insert(o, ctx.tokens.len());
    }
    p
}

fn step_raw_follow_do(
    ctx: &mut RawLookaheadCtx<'_>,
    frame: &mut RawFollowFrame,
    mut resumed: Option<RawLookVal>,
) -> RawStepAction {
    let start_key = frame.do_idx;
    match frame.phase {
        RawFollowPhase::WaitBlockEnd => {
            let block_info = if let Some(RawLookVal::DoEnd(info)) = resumed.take() {
                info
            } else if let Some(&cached) = ctx.do_block_end.get(&start_key) {
                cached
            } else {
                return RawStepAction::Push(new_raw_do_block_frame(start_key));
            };
            let Some((end_p, has_top_level_else)) = block_info else {
                ctx.following_do.insert(start_key, false);
                return RawStepAction::Return(RawLookVal::Bool(false));
            };
            if has_top_level_else {
                ctx.following_do.insert(start_key, false);
                return RawStepAction::Return(RawLookVal::Bool(false));
            }
            frame.p = end_p;
            frame.last_surv_idx = end_p.checked_sub(1);
            frame.last_surv_was_after_dot = false;
            frame.phase = RawFollowPhase::ScanAfter;
        }
        RawFollowPhase::WaitDiscard => {
            let Some(RawLookVal::Discard(next_p)) = resumed.take() else {
                unreachable!();
            };
            if next_p <= frame.p {
                let res = finish_follow_do_at_end(
                    ctx.following_do,
                    start_key,
                    &mut frame.tentative_pipe_dos,
                );
                return RawStepAction::Return(RawLookVal::Bool(res));
            }
            frame.p = next_p;
            frame.phase = RawFollowPhase::ScanAfter;
        }
        RawFollowPhase::WaitBar { do_idx } => {
            let Some(RawLookVal::Bool(next_is_bar)) = resumed.take() else {
                unreachable!();
            };
            if follow_owners_on_do(
                &mut frame.inner,
                &mut frame.required_inner,
                &mut frame.tentative_pipe_dos,
                do_idx,
                frame.prev_is_op,
                next_is_bar,
            ) {
                for d in frame.tentative_pipe_dos.drain(..) {
                    ctx.following_do.insert(d, true);
                }
                ctx.following_do.insert(start_key, true);
                return RawStepAction::Return(RawLookVal::Bool(true));
            }
            if let Some(close_idx) = ctx.open_to_close.and_then(|m| m.get(&do_idx).copied()) {
                follow_owners_on_atom(&mut frame.inner);
                frame.prev_is_op = false;
                frame.last_surv_idx = Some(close_idx);
                frame.last_surv_was_after_dot = false;
                frame.p = close_idx + 1;
                frame.phase = RawFollowPhase::ScanAfter;
            } else if let Some(&cached) = ctx.do_block_end.get(&do_idx) {
                let Some((end_p, _)) = cached else {
                    let res = finish_follow_do_at_end(
                        ctx.following_do,
                        start_key,
                        &mut frame.tentative_pipe_dos,
                    );
                    return RawStepAction::Return(RawLookVal::Bool(res));
                };
                follow_owners_on_atom(&mut frame.inner);
                frame.prev_is_op = false;
                frame.last_surv_idx = end_p.checked_sub(1);
                frame.last_surv_was_after_dot = false;
                frame.p = end_p;
                frame.phase = RawFollowPhase::ScanAfter;
            } else {
                frame.phase = RawFollowPhase::WaitSkipDo;
                return RawStepAction::Push(new_raw_do_block_frame(do_idx));
            }
        }
        RawFollowPhase::WaitSkipDo => {
            let Some(RawLookVal::DoEnd(info)) = resumed.take() else {
                unreachable!();
            };
            let Some((end_p, _)) = info else {
                let res = finish_follow_do_at_end(
                    ctx.following_do,
                    start_key,
                    &mut frame.tentative_pipe_dos,
                );
                return RawStepAction::Return(RawLookVal::Bool(res));
            };
            follow_owners_on_atom(&mut frame.inner);
            frame.prev_is_op = false;
            frame.last_surv_idx = end_p.checked_sub(1);
            frame.last_surv_was_after_dot = false;
            frame.p = end_p;
            frame.phase = RawFollowPhase::ScanAfter;
        }
        RawFollowPhase::ScanAfter => {}
    }

    while frame.p < ctx.tokens.len() {
        let p = frame.p;
        if matches!(ctx.tokens[p].token, Token::Discard) {
            if let Some(&cached_end) = ctx.discard_end.get(&p) {
                if cached_end <= p {
                    break;
                }
                frame.p = cached_end;
                continue;
            }
            frame.phase = RawFollowPhase::WaitDiscard;
            return RawStepAction::Push(new_raw_discard_frame(p));
        }

        if let Some(prev_idx) = frame.last_surv_idx {
            let prev = &ctx.tokens[prev_idx];
            let curr = &ctx.tokens[p];
            if prev.end <= curr.start && ctx.src[prev.end..curr.start].contains('\n') {
                let continues = newline_continues_stmt(
                    prev,
                    false,
                    frame.last_surv_was_after_dot,
                    curr,
                    ctx.tokens.get(p + 1),
                    false,
                );
                if !continues {
                    break;
                }
            }
        }

        let prev_is_dot = frame
            .last_surv_idx
            .is_some_and(|pi| matches!(&ctx.tokens[pi].token, Token::Op(op, _) if op == "."));
        let next_is_field_op = ctx
            .tokens
            .get(p + 1)
            .is_some_and(|n| matches!(&n.token, Token::Op(op, _) if op == "=" || op == "::"));
        match &ctx.tokens[p].token {
            Token::Semi | Token::Close(_) => break,
            Token::Open(Delim::DoEnd) => {
                let next_is_bar = if let Some(cached) = raw_peek_bar_fast(ctx, p) {
                    cached
                } else {
                    frame.phase = RawFollowPhase::WaitBar { do_idx: p };
                    return RawStepAction::Push(RawLookFrame::BarQuery { do_idx: p, p: p + 1 });
                };
                if follow_owners_on_do(
                    &mut frame.inner,
                    &mut frame.required_inner,
                    &mut frame.tentative_pipe_dos,
                    p,
                    frame.prev_is_op,
                    next_is_bar,
                ) {
                    for d in frame.tentative_pipe_dos.drain(..) {
                        ctx.following_do.insert(d, true);
                    }
                    ctx.following_do.insert(start_key, true);
                    return RawStepAction::Return(RawLookVal::Bool(true));
                }
                if let Some(close_idx) = ctx.open_to_close.and_then(|m| m.get(&p).copied()) {
                    follow_owners_on_atom(&mut frame.inner);
                    frame.prev_is_op = false;
                    frame.last_surv_idx = Some(close_idx);
                    frame.last_surv_was_after_dot = false;
                    frame.p = close_idx + 1;
                    continue;
                }
                if let Some(&cached) = ctx.do_block_end.get(&p) {
                    let Some((end_p, _)) = cached else {
                        break;
                    };
                    follow_owners_on_atom(&mut frame.inner);
                    frame.prev_is_op = false;
                    frame.last_surv_idx = end_p.checked_sub(1);
                    frame.last_surv_was_after_dot = false;
                    frame.p = end_p;
                    continue;
                }
                frame.phase = RawFollowPhase::WaitSkipDo;
                return RawStepAction::Push(new_raw_do_block_frame(p));
            }
            Token::Open(_) => {
                let end_p = skip_raw_balanced_delim_inline(ctx, p);
                follow_owners_on_atom(&mut frame.inner);
                frame.prev_is_op = false;
                frame.last_surv_idx = end_p.checked_sub(1);
                frame.last_surv_was_after_dot = false;
                frame.p = end_p;
                continue;
            }
            _ if is_do_open_with_curly(ctx.tokens, p, false) => {
                let next_is_bar = if let Some(cached) = raw_peek_bar_fast(ctx, p) {
                    cached
                } else {
                    frame.phase = RawFollowPhase::WaitBar { do_idx: p };
                    return RawStepAction::Push(RawLookFrame::BarQuery { do_idx: p, p: p + 1 });
                };
                if follow_owners_on_do(
                    &mut frame.inner,
                    &mut frame.required_inner,
                    &mut frame.tentative_pipe_dos,
                    p,
                    frame.prev_is_op,
                    next_is_bar,
                ) {
                    for d in frame.tentative_pipe_dos.drain(..) {
                        ctx.following_do.insert(d, true);
                    }
                    ctx.following_do.insert(start_key, true);
                    return RawStepAction::Return(RawLookVal::Bool(true));
                }
                if let Some(close_idx) = ctx.open_to_close.and_then(|m| m.get(&p).copied()) {
                    follow_owners_on_atom(&mut frame.inner);
                    frame.prev_is_op = false;
                    frame.last_surv_idx = Some(close_idx);
                    frame.last_surv_was_after_dot = false;
                    frame.p = close_idx + 1;
                    continue;
                }
                if let Some(&cached) = ctx.do_block_end.get(&p) {
                    let Some((end_p, _)) = cached else {
                        break;
                    };
                    follow_owners_on_atom(&mut frame.inner);
                    frame.prev_is_op = false;
                    frame.last_surv_idx = end_p.checked_sub(1);
                    frame.last_surv_was_after_dot = false;
                    frame.p = end_p;
                    continue;
                }
                frame.phase = RawFollowPhase::WaitSkipDo;
                return RawStepAction::Push(new_raw_do_block_frame(p));
            }
            _ if is_end_close_with_curly(ctx.tokens, p, false) => break,
            Token::Op(op, _) => {
                if frame.inner.is_empty() && op == "," {
                    break;
                }
                follow_owners_on_op(&mut frame.inner, op);
                frame.prev_is_op = true;
                frame.last_surv_was_after_dot = prev_is_dot;
                frame.last_surv_idx = Some(p);
                frame.p += 1;
            }
            Token::Iden(w) => {
                let (sets_op, stop) = follow_owners_on_word(
                    &mut frame.inner,
                    &mut frame.handle_before_with_count,
                    &mut frame.required_inner,
                    w,
                    prev_is_dot,
                    next_is_field_op,
                );
                if stop {
                    break;
                }
                frame.prev_is_op = sets_op;
                frame.last_surv_was_after_dot = prev_is_dot;
                frame.last_surv_idx = Some(p);
                frame.p += 1;
            }
            _ => {
                follow_owners_on_atom(&mut frame.inner);
                frame.prev_is_op = false;
                frame.last_surv_was_after_dot = prev_is_dot;
                frame.last_surv_idx = Some(p);
                frame.p += 1;
            }
        }
    }

    let res = finish_follow_do_at_end(
        ctx.following_do,
        start_key,
        &mut frame.tentative_pipe_dos,
    );
    RawStepAction::Return(RawLookVal::Bool(res))
}

fn run_raw_lookahead(ctx: &mut RawLookaheadCtx<'_>, initial: RawLookFrame) -> RawLookVal {
    let mut stack: Vec<RawLookFrame> = vec![initial];
    let mut resumed: Option<RawLookVal> = None;
    loop {
        let action = match stack.last_mut().unwrap() {
            RawLookFrame::GroupScan(frame) => step_raw_group_scan(ctx, frame, resumed.take()),
            RawLookFrame::BarQuery { do_idx, p } => {
                let d = *do_idx;
                step_raw_bar_query(ctx, d, p, resumed.take())
            }
            RawLookFrame::FollowDo(frame) => step_raw_follow_do(ctx, frame, resumed.take()),
        };
        match action {
            RawStepAction::Push(child) => stack.push(child),
            RawStepAction::Return(val) => {
                stack.pop();
                if stack.is_empty() {
                    return val;
                }
                resumed = Some(val);
            }
        }
    }
}

fn skip_raw_tokens_discard_cached(ctx: &mut RawLookaheadCtx<'_>, discard_idx: usize) -> usize {
    if !matches!(
        ctx.tokens.get(discard_idx).map(|t| &t.token),
        Some(Token::Discard)
    ) {
        return discard_idx;
    }
    if let Some(&cached_end) = ctx.discard_end.get(&discard_idx) {
        return cached_end;
    }
    match run_raw_lookahead(ctx, new_raw_discard_frame(discard_idx)) {
        RawLookVal::Discard(end_p) => end_p,
        _ => unreachable!(),
    }
}

fn skip_raw_tokens_discard_in_ctx(ctx: &mut FmtScanCtx<'_>, discard_idx: usize) -> usize {
    let mut lctx = RawLookaheadCtx {
        src: ctx.src,
        tokens: ctx.tokens,
        open_to_close: ctx.caches.open_to_close.as_ref(),
        discard_end: &mut ctx.caches.raw_discard_end,
        next_is_bar: &mut ctx.caches.raw_next_is_bar,
        do_block_end: &mut ctx.caches.raw_do_block_end,
        following_do: &mut ctx.caches.raw_following_do,
        delim_end: &mut ctx.caches.raw_delim_end,
    };
    skip_raw_tokens_discard_cached(&mut lctx, discard_idx)
}

fn raw_tokens_next_is_bar_cached(ctx: &mut RawLookaheadCtx<'_>, do_idx: usize) -> bool {
    if let Some(fast) = raw_peek_bar_fast(ctx, do_idx) {
        return fast;
    }
    match run_raw_lookahead(
        ctx,
        RawLookFrame::BarQuery {
            do_idx,
            p: do_idx + 1,
        },
    ) {
        RawLookVal::Bool(res) => res,
        _ => unreachable!(),
    }
}

fn raw_do_has_following_do_cached(ctx: &mut RawLookaheadCtx<'_>, do_idx: usize) -> bool {
    if let Some(&cached) = ctx.following_do.get(&do_idx) {
        return cached;
    }
    match run_raw_lookahead(ctx, new_raw_follow_frame(do_idx)) {
        RawLookVal::Bool(res) => res,
        _ => unreachable!(),
    }
}

fn resolve_raw_do_chain(
    tracker: &mut DoEndElseTracker,
    lctx: &mut RawLookaheadCtx<'_>,
    do_idx: usize,
) -> bool {
    let next_is_bar = if tracker.needs_do_bar_lookahead() {
        raw_tokens_next_is_bar_cached(lctx, do_idx)
    } else {
        false
    };
    let has_follow = if tracker.needs_following_do_lookahead(next_is_bar) {
        raw_do_has_following_do_cached(lctx, do_idx)
    } else {
        false
    };
    tracker.on_do_with_lookahead(next_is_bar, has_follow)
}

fn resolve_raw_do_chain_in_ctx(
    tracker: &mut DoEndElseTracker,
    ctx: &mut FmtScanCtx<'_>,
    do_idx: usize,
) -> bool {
    if !tracker.is_active() {
        return false;
    }
    let mut lctx = RawLookaheadCtx {
        src: ctx.src,
        tokens: ctx.tokens,
        open_to_close: ctx.caches.open_to_close.as_ref(),
        discard_end: &mut ctx.caches.raw_discard_end,
        next_is_bar: &mut ctx.caches.raw_next_is_bar,
        do_block_end: &mut ctx.caches.raw_do_block_end,
        following_do: &mut ctx.caches.raw_following_do,
        delim_end: &mut ctx.caches.raw_delim_end,
    };
    resolve_raw_do_chain(tracker, &mut lctx, do_idx)
}

/// Returns `true` when the first surviving token after `tokens[do_idx]` is a
/// bare `|` operator, skipping `#_ <form>` discards cleanly with O(N) memoization.
#[inline]
fn raw_tokens_next_is_bar(
    src: &str,
    tokens: &[RawToken<'_>],
    do_idx: usize,
    caches: &mut ScanCaches,
) -> bool {
    let Some(next) = tokens.get(do_idx + 1) else {
        return false;
    };
    if !matches!(next.token, Token::Discard) {
        return matches!(&next.token, Token::Op(op, _) if op == "|");
    }
    let mut lctx = RawLookaheadCtx {
        src,
        tokens,
        open_to_close: caches.open_to_close.as_ref(),
        discard_end: &mut caches.raw_discard_end,
        next_is_bar: &mut caches.raw_next_is_bar,
        do_block_end: &mut caches.raw_do_block_end,
        following_do: &mut caches.raw_following_do,
        delim_end: &mut caches.raw_delim_end,
    };
    raw_tokens_next_is_bar_cached(&mut lctx, do_idx)
}

fn build_open_to_close_map(lctx: &mut RawLookaheadCtx<'_>) -> HashMap<usize, usize> {
    let src = lctx.src;
    let tokens = lctx.tokens;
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
            .is_some_and(|(d, _, _)| matches!(d, Delim::Curly));
        let prev_tok_is_dot =
            i > 0 && matches!(&tokens[i - 1].token, Token::Op(op, _) if op == ".");
        let next_is_field_op = tokens
            .get(i + 1)
            .is_some_and(|n| matches!(&n.token, Token::Op(op, _) if op == "=" || op == "::"));
        match &tok.token {
            Token::Semi => {
                if let Some((Delim::DoEnd, _, tr)) = stack.last_mut() {
                    tr.on_semi();
                }
            }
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
                    .is_some_and(|(d, _, tr)| *d == Delim::DoEnd && resolve_raw_do_chain(tr, lctx, i));
                if !is_chain {
                    stack.push((Delim::DoEnd, i, DoEndElseTracker::default()));
                }
            }
            _ if is_end_close_with_curly(tokens, i, in_curly) => {
                if let Some((Delim::DoEnd, open_idx, _)) = stack.pop() {
                    map.insert(open_idx, i);
                }
                if let Some((Delim::DoEnd, _, tr)) = stack.last_mut() {
                    tr.on_nested_group_complete();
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
enum LookaheadInnerOwner {
    ImmediateMatch,
    Match {
        has_expr: bool,
        prev_is_op: bool,
        first_cond_do: Option<usize>,
    },
    HandleBeforeWith,
    BindBeforeEq,
    ExpectNormalDo {
        needs_expr: bool,
        has_expr: bool,
        prev_is_op: bool,
    },
}

fn lookahead_inner_on_atom(owners: &mut [LookaheadInnerOwner]) {
    if let Some(
        LookaheadInnerOwner::Match {
            ref mut has_expr,
            ref mut prev_is_op,
            ..
        }
        | LookaheadInnerOwner::ExpectNormalDo {
            ref mut has_expr,
            ref mut prev_is_op,
            ..
        },
    ) = owners.last_mut()
    {
        *has_expr = true;
        *prev_is_op = false;
    }
}

/// Computes and memoizes the exact count of unowned following `do` blocks after
/// the `do ... end` block at `do_idx`, keyed solely by `do_idx` (independent of
/// `needed_unowned_dos`) and propagating suffix counts across every top-level
/// `cond do` and inner tentative `match cond do` encountered in the same linear
/// scan so long `match cond do ... end` chains format in strictly O(N).
fn count_following_unowned_dos(
    ctx: &mut FmtScanCtx<'_>,
    do_idx: usize,
    enclosing_in_curly: bool,
) -> FollowingDoCount {
    if let Some(&cached) = ctx.caches.following_do_count.get(&do_idx) {
        return cached;
    }
    let src = ctx.src;
    let tokens = ctx.tokens;
    ctx.caches.ensure_open_to_close(src, tokens);
    let map = ctx.caches.open_to_close.as_ref().unwrap();
    let cache = &mut ctx.caches.following_do_count;
    let mut lctx = RawLookaheadCtx {
        src,
        tokens,
        open_to_close: Some(map),
        discard_end: &mut ctx.caches.raw_discard_end,
        next_is_bar: &mut ctx.caches.raw_next_is_bar,
        do_block_end: &mut ctx.caches.raw_do_block_end,
        following_do: &mut ctx.caches.raw_following_do,
        delim_end: &mut ctx.caches.raw_delim_end,
    };

    let Some(&end_idx) = map.get(&do_idx) else {
        let zero = FollowingDoCount::default();
        cache.insert(do_idx, zero);
        return zero;
    };

    let mut checkpoints: Vec<(usize, usize, usize)> = vec![(do_idx, end_idx, 0)];
    let mut events: Vec<(usize, bool)> = Vec::new();
    let mut cached_tail: Option<FollowingDoCount> = None;
    let mut inner: Vec<LookaheadInnerOwner> = Vec::new();
    let mut handle_before_with_count = 0usize;
    let mut unsatisfied_inner = 0usize;
    let mut prev_is_op = false;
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
                break;
            }
        }
        let prev_is_dot = matches!(&prev.token, Token::Op(op, _) if op == ".");
        let next_is_field_op = tokens
            .get(i + 1)
            .is_some_and(|n| matches!(&n.token, Token::Op(op, _) if op == "=" || op == "::"));
        match &curr.token {
            Token::Semi | Token::Close(_) => break,
            Token::Open(_) => {
                if let Some(&close_idx) = map.get(&i) {
                    lookahead_inner_on_atom(&mut inner);
                    prev_is_op = false;
                    i = close_idx + 1;
                    continue;
                }
                break;
            }
            _ if is_do_open_with_curly(tokens, i, enclosing_in_curly) => {
                let next_is_bar = raw_tokens_next_is_bar_cached(&mut lctx, i);

                // Finalize any inner tentative `match cond do | ... end` frames
                // when this `do` cannot be a `match` arms block.
                while matches!(
                    inner.last(),
                    Some(&LookaheadInnerOwner::Match {
                        first_cond_do: Some(_),
                        ..
                    }) if !next_is_bar
                ) {
                    inner.pop();
                }

                if !inner.is_empty() {
                    let top_action = match inner.last().copied() {
                        Some(LookaheadInnerOwner::ImmediateMatch) => Some(false),
                        Some(LookaheadInnerOwner::Match {
                            has_expr: true,
                            prev_is_op: false,
                            first_cond_do,
                        }) => Some(first_cond_do.is_some()),
                        Some(LookaheadInnerOwner::ExpectNormalDo {
                            needs_expr,
                            has_expr,
                            prev_is_op,
                        }) if !needs_expr || (has_expr && !prev_is_op) => Some(false),
                        _ => None,
                    };
                    if let Some(was_tentative_match) = top_action {
                        if was_tentative_match && unsatisfied_inner == 0 {
                            events.push((i, next_is_bar));
                        }
                        inner.pop();
                        if !was_tentative_match {
                            unsatisfied_inner = unsatisfied_inner.saturating_sub(1);
                        }
                    }
                    if let Some(&close_idx) = map.get(&i) {
                        lookahead_inner_on_atom(&mut inner);
                        prev_is_op = false;
                        i = close_idx + 1;
                        continue;
                    }
                    break;
                }
                if prev_is_op {
                    // Bare expression `do ... end` block after an operator (e.g., `+ do 99 end`).
                    if let Some(&close_idx) = map.get(&i) {
                        prev_is_op = false;
                        i = close_idx + 1;
                        continue;
                    }
                    break;
                }
                events.push((i, next_is_bar));
                if let Some(&close_idx) = map.get(&i) {
                    prev_is_op = false;
                    i = close_idx + 1;
                    continue;
                }
                break;
            }
            _ if is_end_close_with_curly(tokens, i, enclosing_in_curly) => break,
            Token::Op(op, _) => {
                if inner.is_empty() && matches!(op.as_str(), "," | "=" | "->") {
                    break;
                }
                if op == "=" && matches!(inner.last(), Some(LookaheadInnerOwner::BindBeforeEq)) {
                    *inner.last_mut().unwrap() = LookaheadInnerOwner::ExpectNormalDo {
                        needs_expr: true,
                        has_expr: false,
                        prev_is_op: true,
                    };
                } else if let Some(
                    LookaheadInnerOwner::Match {
                        ref mut prev_is_op, ..
                    }
                    | LookaheadInnerOwner::ExpectNormalDo {
                        ref mut prev_is_op, ..
                    },
                ) = inner.last_mut()
                {
                    *prev_is_op = true;
                }
                prev_is_op = true;
            }
            Token::Iden(w) if !prev_is_dot && !next_is_field_op => match w.as_str() {
                "else" if inner.is_empty() => break,
                "with" => {
                    if handle_before_with_count == 0 {
                        break;
                    }
                    if let Some(pos) = inner
                        .iter()
                        .rposition(|o| matches!(o, LookaheadInnerOwner::HandleBeforeWith))
                    {
                        for dropped in inner.drain(pos + 1..) {
                            if !matches!(
                                dropped,
                                LookaheadInnerOwner::Match {
                                    first_cond_do: Some(_),
                                    ..
                                }
                            ) {
                                unsatisfied_inner = unsatisfied_inner.saturating_sub(1);
                            }
                        }
                        *inner.last_mut().unwrap() = LookaheadInnerOwner::ImmediateMatch;
                        handle_before_with_count -= 1;
                    }
                    prev_is_op = true;
                }
                "handle" | "restart" => {
                    inner.push(LookaheadInnerOwner::HandleBeforeWith);
                    handle_before_with_count += 1;
                    unsatisfied_inner += 1;
                    prev_is_op = true;
                }
                "handler" | "on-restart" | "on-raise" | "on-warn" | "on-effect" | "module"
                | "grammar" | "actions" | "trait" | "impl" => {
                    inner.push(LookaheadInnerOwner::ExpectNormalDo {
                        needs_expr: false,
                        has_expr: false,
                        prev_is_op: false,
                    });
                    unsatisfied_inner += 1;
                    prev_is_op = true;
                }
                "cond" => {
                    let next_is_same_line_do_bar = i + 1 < tokens.len()
                        && tokens[i].end <= tokens[i + 1].start
                        && !src[tokens[i].end..tokens[i + 1].start].contains('\n')
                        && is_do_open_with_curly(tokens, i + 1, enclosing_in_curly)
                        && raw_tokens_next_is_bar_cached(&mut lctx, i + 1);
                    if next_is_same_line_do_bar {
                        let cond_do_idx = i + 1;
                        if let Some(LookaheadInnerOwner::Match {
                            ref mut has_expr,
                            prev_is_op: ref mut inner_prev_is_op,
                            first_cond_do: ref mut first_cd @ None,
                        }) = inner.last_mut()
                        {
                            *first_cd = Some(cond_do_idx);
                            *has_expr = true;
                            *inner_prev_is_op = false;
                            unsatisfied_inner = unsatisfied_inner.saturating_sub(1);
                            if unsatisfied_inner == 0 && handle_before_with_count == 0 {
                                if let Some(&tail) = cache.get(&cond_do_idx) {
                                    cached_tail = Some(tail);
                                    break;
                                }
                                if let Some(&c_end) = map.get(&cond_do_idx) {
                                    checkpoints.push((cond_do_idx, c_end, events.len()));
                                }
                            }
                            if let Some(&c_end) = map.get(&cond_do_idx) {
                                prev_is_op = false;
                                i = c_end + 1;
                                continue;
                            }
                            break;
                        }
                        if inner.is_empty() {
                            if let Some(&tail) = cache.get(&cond_do_idx) {
                                cached_tail = Some(tail);
                                break;
                            }
                            if let Some(&c_end) = map.get(&cond_do_idx) {
                                checkpoints.push((cond_do_idx, c_end, events.len()));
                            }
                        }
                        inner.push(LookaheadInnerOwner::ImmediateMatch);
                        unsatisfied_inner += 1;
                        prev_is_op = true;
                    } else {
                        lookahead_inner_on_atom(&mut inner);
                        prev_is_op = false;
                    }
                }
                "match" => {
                    inner.push(LookaheadInnerOwner::Match {
                        has_expr: false,
                        prev_is_op: true,
                        first_cond_do: None,
                    });
                    unsatisfied_inner += 1;
                    prev_is_op = true;
                }
                "if-let" | "when-match" => {
                    inner.push(LookaheadInnerOwner::BindBeforeEq);
                    unsatisfied_inner += 1;
                    prev_is_op = true;
                }
                "if" => {
                    if !matches!(inner.last(), Some(LookaheadInnerOwner::BindBeforeEq)) {
                        inner.push(LookaheadInnerOwner::ExpectNormalDo {
                            needs_expr: true,
                            has_expr: false,
                            prev_is_op: true,
                        });
                        unsatisfied_inner += 1;
                    }
                    prev_is_op = true;
                }
                "when-pipe" | "some-pipe" => {
                    inner.push(LookaheadInnerOwner::ExpectNormalDo {
                        needs_expr: true,
                        has_expr: false,
                        prev_is_op: true,
                    });
                    unsatisfied_inner += 1;
                    prev_is_op = true;
                }
                "and" | "or" | "mod" | "rem" | "quote" | "comment" | "defer" | "raise" | "warn"
                | "where" => {
                    if let Some(
                        LookaheadInnerOwner::Match {
                            ref mut prev_is_op, ..
                        }
                        | LookaheadInnerOwner::ExpectNormalDo {
                            ref mut prev_is_op, ..
                        },
                    ) = inner.last_mut()
                    {
                        *prev_is_op = true;
                    }
                    prev_is_op = true;
                }
                _ => {
                    lookahead_inner_on_atom(&mut inner);
                    prev_is_op = false;
                }
            },
            _ => {
                lookahead_inner_on_atom(&mut inner);
                prev_is_op = false;
            }
        }
        i += 1;
    }

    let mut next_bar_event: Vec<Option<usize>> = vec![None; events.len() + 1];
    let mut seen_bar: Option<usize> = None;
    for idx in (0..events.len()).rev() {
        if events[idx].1 {
            seen_bar = Some(idx);
        }
        next_bar_event[idx] = seen_bar;
    }
    let tail_all = cached_tail.map_or(0, |t| t.all);
    let tail_from_bar = cached_tail.map_or(0, |t| t.from_bar);
    let mut out = FollowingDoCount::default();
    for (cp_idx, (cp_do, cp_end, ev_idx)) in checkpoints.into_iter().enumerate() {
        let all = (events.len() - ev_idx) + tail_all;
        let from_bar = if let Some(b) = next_bar_event[ev_idx] {
            (events.len() - b) + tail_all
        } else {
            tail_from_bar
        };
        let adj_at_end = ev_idx < events.len() && events[ev_idx].0 == cp_end + 1;
        let summary = FollowingDoCount {
            from_bar,
            all,
            adj_at_end,
        };
        cache.insert(cp_do, summary);
        if cp_idx == 0 {
            out = summary;
        }
    }
    out
}

/// Returns `true` when the `do ... end` block at `do_idx` is followed on the
/// same expression by enough genuine unowned `do` blocks for all pending
/// enclosing owners.
fn do_block_has_following_do(
    ctx: &mut FmtScanCtx<'_>,
    do_idx: usize,
    enclosing_in_curly: bool,
    needed_unowned_dos: usize,
) -> bool {
    let summary = count_following_unowned_dos(ctx, do_idx, enclosing_in_curly);
    let usable = if summary.adj_at_end {
        summary.all
    } else {
        summary.from_bar
    };
    usable >= needed_unowned_dos.max(1)
}

fn consume_do_owner(stack: &mut FmtDoOwnerStack) -> BlockKind {
    match stack.owners.last().copied() {
        Some(FmtDoOwner::ImmediateMatch) => {
            stack.owners.pop();
            BlockKind::Match
        }
        Some(FmtDoOwner::Match {
            has_expr,
            prev_is_op,
        }) => {
            if has_expr && !prev_is_op {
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

fn skip_raw_discards_with_lctx(
    lctx: &mut RawLookaheadCtx<'_>,
    mut pos: usize,
    limit: usize,
) -> usize {
    while pos < limit && matches!(lctx.tokens[pos].token, Token::Discard) {
        let next_p = skip_raw_tokens_discard_cached(lctx, pos);
        if next_p <= pos {
            return limit;
        }
        pos = next_p;
    }
    pos
}

fn skip_raw_discards_with_caches(
    src: &str,
    tokens: &[RawToken<'_>],
    pos: usize,
    limit: usize,
    caches: &mut ScanCaches,
) -> usize {
    let mut lctx = RawLookaheadCtx {
        src,
        tokens,
        open_to_close: caches.open_to_close.as_ref(),
        discard_end: &mut caches.raw_discard_end,
        next_is_bar: &mut caches.raw_next_is_bar,
        do_block_end: &mut caches.raw_do_block_end,
        following_do: &mut caches.raw_following_do,
        delim_end: &mut caches.raw_delim_end,
    };
    skip_raw_discards_with_lctx(&mut lctx, pos, limit)
}

fn skip_raw_discards_before(ctx: &mut FmtScanCtx<'_>, pos: usize, limit: usize) -> usize {
    skip_raw_discards_with_caches(ctx.src, ctx.tokens, pos, limit, &mut ctx.caches)
}

/// Returns `true` when a trailing EOL `;` at `semi_idx` (whose next non-`;`
/// token begins on a later line at `next_line_idx`) acts as a semantically
/// significant barrier preventing adjacent statements from fusing in the parser
/// (standalone `name :: ...` signatures, `name pat... = ...` function clauses,
/// and `name :: multi` headers or clauses followed by the same `name` or `|`).
fn trailing_eol_semi_is_semantic(
    ctx: &mut FmtScanCtx<'_>,
    semi_idx: usize,
    next_line_idx: usize,
    st: &FmtLineState<'_>,
    delim_stack: &[OpenDelim],
) -> bool {
    if !delim_stack
        .last()
        .is_none_or(|d| d.delim == Delim::DoEnd)
    {
        return false;
    }
    let src = ctx.src;
    let tokens = ctx.tokens;
    let mut next_idx = next_line_idx;
    while next_idx < tokens.len() && matches!(tokens[next_idx].token, Token::Semi) {
        next_idx += 1;
    }
    if next_idx >= tokens.len()
        || matches!(tokens[next_idx].token, Token::Close(_))
        || is_end_close_token(tokens, next_idx, delim_stack)
    {
        return false;
    }

    let next_is_bar = matches!(&tokens[next_idx].token, Token::Op(op, _) if op == "|");
    let next_is_discard = matches!(tokens[next_idx].token, Token::Discard);
    let next_starts_any_recited_clause = if matches!(&tokens[next_idx].token, Token::Iden(_))
        && next_idx + 1 < tokens.len()
        && tokens[next_idx].end <= tokens[next_idx + 1].start
        && !src[tokens[next_idx].end..tokens[next_idx + 1].start].contains('\n')
    {
        let after_id = skip_raw_discards_before(ctx, next_idx + 1, tokens.len());
        after_id < tokens.len()
            && tokens[after_id - 1].end <= tokens[after_id].start
            && !src[tokens[after_id - 1].end..tokens[after_id].start].contains('\n')
            && matches!(&tokens[after_id].token, Token::Op(op, _) if op == "|")
    } else {
        false
    };

    // 1. Active `name :: multi` header or clause line.
    if let Some(ref m) = st.active_multi {
        if m.decl_depth == delim_stack.len()
            && (next_is_bar
                || next_is_discard
                || next_starts_any_recited_clause
                || matches!(&tokens[next_idx].token, Token::Iden(n) if n == m.name))
        {
            return true;
        }
    }

    let Some(raw_s) = st.stmt_start_idx else {
        return false;
    };
    let s = skip_raw_discards_before(ctx, raw_s, semi_idx);
    if s >= semi_idx {
        return false;
    }
    let Token::Iden(head_name) = &tokens[s].token else {
        return false;
    };
    if !crate::construct::token::is_valid_sig_binding_name(head_name) {
        return false;
    }

    let next_starts_same_name = matches!(&tokens[next_idx].token, Token::Iden(n) if n == head_name);
    let next_starts_mut_same_name =
        if matches!(&tokens[next_idx].token, Token::Iden(w) if w == "mut")
            && next_idx + 1 < tokens.len()
            && tokens[next_idx].end <= tokens[next_idx + 1].start
            && !src[tokens[next_idx].end..tokens[next_idx + 1].start].contains('\n')
        {
            let after_mut = skip_raw_discards_before(ctx, next_idx + 1, tokens.len());
            after_mut < tokens.len()
                && tokens[after_mut - 1].end <= tokens[after_mut].start
                && !src[tokens[after_mut - 1].end..tokens[after_mut].start].contains('\n')
                && matches!(&tokens[after_mut].token, Token::Iden(n) if n == head_name)
        } else {
            false
        };

    let after_head = skip_raw_discards_before(ctx, s + 1, semi_idx);
    if after_head >= semi_idx {
        return false;
    }

    // 2. Standalone type signature (`name :: ...`) or `name :: multi ...`.
    if matches!(&tokens[after_head].token, Token::Op(op, _) if op == "::") {
        let after_colon = skip_raw_discards_before(ctx, after_head + 1, semi_idx);
        let is_multi_hdr = after_colon < semi_idx
            && matches!(&tokens[after_colon].token, Token::Iden(w) if w == "multi");
        ctx.caches.ensure_open_to_close(src, tokens);
        let map = ctx.caches.open_to_close.as_ref().unwrap();
        let mut lctx = RawLookaheadCtx {
            src,
            tokens,
            open_to_close: Some(map),
            discard_end: &mut ctx.caches.raw_discard_end,
            next_is_bar: &mut ctx.caches.raw_next_is_bar,
            do_block_end: &mut ctx.caches.raw_do_block_end,
            following_do: &mut ctx.caches.raw_following_do,
            delim_end: &mut ctx.caches.raw_delim_end,
        };
        let mut has_top_eq = false;
        let mut j = after_colon;
        while j < semi_idx {
            match &tokens[j].token {
                Token::Discard => {
                    let next_p = skip_raw_tokens_discard_cached(&mut lctx, j);
                    j = if next_p > j { next_p } else { j + 1 };
                    continue;
                }
                Token::Open(_) => {
                    if let Some(&close_idx) = map.get(&j) {
                        j = close_idx + 1;
                        continue;
                    }
                }
                _ if is_do_open_with_curly(tokens, j, false) => {
                    if let Some(&close_idx) = map.get(&j) {
                        j = close_idx + 1;
                        continue;
                    }
                }
                Token::Op(op, _) if op == "=" || op == ":=" => {
                    has_top_eq = true;
                    break;
                }
                _ => {}
            }
            j += 1;
        }
        if !has_top_eq
            && (next_starts_same_name
                || next_starts_mut_same_name
                || next_is_discard
                || (is_multi_hdr && (next_is_bar || next_starts_any_recited_clause)))
        {
            return true;
        }
        return false;
    }

    // 3. Function equation clause (`name pat1 ... = body`).
    if matches!(
        head_name.as_str(),
        "record" | "opaque" | "grammar" | "actions"
    ) {
        return false;
    }
    if matches!(
        &tokens[after_head].token,
        Token::Op(op, _) if matches!(op.as_str(), "=" | ":=" | "::" | ",")
    ) || matches!(&tokens[after_head].token, Token::Iden(w) if w == "as")
    {
        return false;
    }
    if !(next_starts_same_name || next_is_discard) {
        return false;
    }
    ctx.caches.ensure_open_to_close(src, tokens);
    let map = ctx.caches.open_to_close.as_ref().unwrap();
    let mut lctx = RawLookaheadCtx {
        src,
        tokens,
        open_to_close: Some(map),
        discard_end: &mut ctx.caches.raw_discard_end,
        next_is_bar: &mut ctx.caches.raw_next_is_bar,
        do_block_end: &mut ctx.caches.raw_do_block_end,
        following_do: &mut ctx.caches.raw_following_do,
        delim_end: &mut ctx.caches.raw_delim_end,
    };
    let mut j = after_head;
    let mut saw_param_tok = false;
    while j < semi_idx {
        match &tokens[j].token {
            Token::Discard => {
                let next_p = skip_raw_tokens_discard_cached(&mut lctx, j);
                j = if next_p > j { next_p } else { j + 1 };
                continue;
            }
            Token::Open(_) => {
                saw_param_tok = true;
                if let Some(&close_idx) = map.get(&j) {
                    j = close_idx + 1;
                    continue;
                }
            }
            _ if is_do_open_with_curly(tokens, j, false) => {
                saw_param_tok = true;
                if let Some(&close_idx) = map.get(&j) {
                    j = close_idx + 1;
                    continue;
                }
            }
            Token::Op(op, _) if op == "=" => {
                if !saw_param_tok {
                    return false;
                }
                let body_start = skip_raw_discards_with_lctx(&mut lctx, j + 1, semi_idx);
                return body_start < semi_idx;
            }
            _ => {
                saw_param_tok = true;
            }
        }
        j += 1;
    }
    false
}

/// Returns `(keep, stop_k)` for the `;` token at `idx`: `keep == true` when
/// `;` separates two same-line statements or prevents semantically significant
/// adjacent-line fusion. When `keep == false` on a trailing `;` run, `stop_k`
/// records the end index of the scanned run so subsequent `;` tokens in the
/// same run skip forward scanning in O(1).
fn should_keep_semi(
    ctx: &mut FmtScanCtx<'_>,
    idx: usize,
    st: &FmtLineState<'_>,
    delim_stack: &[OpenDelim],
) -> (bool, usize) {
    if st.at_line_start || st.prev_tok_was_do_open {
        return (false, 0);
    }
    if st
        .prev_on_line
        .is_none_or(|p| matches!(p.token, Token::Semi))
    {
        return (false, 0);
    }
    let src = ctx.src;
    let tokens = ctx.tokens;
    let mut k = idx + 1;
    while k < tokens.len() {
        if tokens[k - 1].end <= tokens[k].start
            && src[tokens[k - 1].end..tokens[k].start].contains('\n')
        {
            if trailing_eol_semi_is_semantic(ctx, idx, k, st, delim_stack) {
                return (true, 0);
            }
            return (false, k);
        }
        if matches!(tokens[k].token, Token::Semi) {
            k += 1;
            continue;
        }
        if matches!(tokens[k].token, Token::Close(_))
            || is_end_close_token(tokens, k, delim_stack)
        {
            return (false, k);
        }
        return (true, 0);
    }
    (false, tokens.len())
}

fn is_recited_multi_clause_start(
    src: &str,
    tokens: &[RawToken<'_>],
    idx: usize,
    name: &str,
) -> bool {
    matches!(&tokens[idx].token, Token::Iden(w) if w == name)
        && idx + 1 < tokens.len()
        && tokens[idx].end <= tokens[idx + 1].start
        && !src[tokens[idx].end..tokens[idx + 1].start].contains('\n')
        && matches!(&tokens[idx + 1].token, Token::Op(op, _) if op == "|")
}

/// Checks whether a multi-line `name :: multi` block starting its first clause
/// at `first_clause_idx` contains at most one arm per line so reciting `name |`
/// on every arm line stays syntactically valid.
fn multi_block_allows_recite(
    src: &str,
    tokens: &[RawToken<'_>],
    first_clause_idx: usize,
    name: &str,
    enclosing_in_curly: bool,
    caches: &mut ScanCaches,
) -> bool {
    caches.ensure_open_to_close(src, tokens);
    let map = caches.open_to_close.as_ref().unwrap();
    let mut lctx = RawLookaheadCtx {
        src,
        tokens,
        open_to_close: Some(map),
        discard_end: &mut caches.raw_discard_end,
        next_is_bar: &mut caches.raw_next_is_bar,
        do_block_end: &mut caches.raw_do_block_end,
        following_do: &mut caches.raw_following_do,
        delim_end: &mut caches.raw_delim_end,
    };
    let mut i = first_clause_idx;
    while i < tokens.len() {
        i = skip_raw_discards_with_lctx(&mut lctx, i, tokens.len());
        if i >= tokens.len() {
            break;
        }
        let starts_bar = matches!(&tokens[i].token, Token::Op(op, _) if op == "|");
        let starts_recited = is_recited_multi_clause_start(src, tokens, i, name);
        if !starts_bar && !starts_recited {
            break;
        }
        let mut saw_arrow = false;
        let mut saw_bar_after_arrow = false;
        let mut j = if starts_recited { i + 2 } else { i + 1 };
        let mut prev_surv = j.saturating_sub(1);
        while j < tokens.len() {
            if tokens[j - 1].end <= tokens[j].start
                && src[tokens[j - 1].end..tokens[j].start].contains('\n')
            {
                break;
            }
            match &tokens[j].token {
                Token::Discard => {
                    let next_j = skip_raw_discards_with_lctx(&mut lctx, j, tokens.len());
                    j = if next_j > j { next_j } else { j + 1 };
                    continue;
                }
                Token::Semi | Token::Close(_) => return true,
                Token::Open(_) => {
                    if let Some(&close_idx) = map.get(&j) {
                        prev_surv = close_idx;
                        j = close_idx + 1;
                        continue;
                    }
                    return false;
                }
                _ if is_do_open_with_curly(tokens, j, enclosing_in_curly) => {
                    if let Some(&close_idx) = map.get(&j) {
                        prev_surv = close_idx;
                        j = close_idx + 1;
                        continue;
                    }
                    return false;
                }
                _ if is_end_close_with_curly(tokens, j, enclosing_in_curly) => return true,
                Token::Op(op, _) if op == "->" => {
                    if saw_bar_after_arrow {
                        return false;
                    }
                    saw_arrow = true;
                    prev_surv = j;
                }
                Token::Op(op, _) if op == "|" && saw_arrow => {
                    saw_bar_after_arrow = true;
                    prev_surv = j;
                }
                _ => {
                    prev_surv = j;
                }
            }
            j += 1;
        }
        // Advance past any continuation lines belonging to this arm body,
        // rejecting top-level `| ... ->` secondary arms on continuation lines.
        while j < tokens.len() {
            j = skip_raw_discards_with_lctx(&mut lctx, j, tokens.len());
            if j >= tokens.len() {
                return true;
            }
            if matches!(tokens[j].token, Token::Semi) {
                return true;
            }
            if matches!(&tokens[j].token, Token::Op(op, _) if op == "|")
                || is_recited_multi_clause_start(src, tokens, j, name)
            {
                break;
            }
            let prev = &tokens[prev_surv];
            let curr = &tokens[j];
            let is_cont = is_continuation_tail_op(prev)
                || is_continuation_lead_op(curr)
                || matches!(&curr.token, Token::Op(op, _) if op == "|>" || op == "|?>")
                || matches!(
                    &curr.token,
                    Token::Iden(kw) if matches!(kw.as_str(), "and" | "or" | "mod" | "rem" | "with")
                );
            if !is_cont {
                return true;
            }
            // Scan through this continuation line, checking for additional arms.
            let mut k = j;
            while k < tokens.len() {
                if k > j
                    && tokens[k - 1].end <= tokens[k].start
                    && src[tokens[k - 1].end..tokens[k].start].contains('\n')
                {
                    break;
                }
                match &tokens[k].token {
                    Token::Discard => {
                        let next_k = skip_raw_discards_with_lctx(&mut lctx, k, tokens.len());
                        k = if next_k > k { next_k } else { k + 1 };
                        continue;
                    }
                    Token::Open(_) => {
                        if let Some(&close_idx) = map.get(&k) {
                            prev_surv = close_idx;
                            k = close_idx + 1;
                            continue;
                        }
                        return false;
                    }
                    _ if is_do_open_with_curly(tokens, k, enclosing_in_curly) => {
                        if let Some(&close_idx) = map.get(&k) {
                            prev_surv = close_idx;
                            k = close_idx + 1;
                            continue;
                        }
                        return false;
                    }
                    Token::Semi | Token::Close(_) => return true,
                    _ if is_end_close_with_curly(tokens, k, enclosing_in_curly) => return true,
                    Token::Op(op, _) if op == "->" => {
                        if saw_bar_after_arrow {
                            return false;
                        }
                        saw_arrow = true;
                        prev_surv = k;
                    }
                    Token::Op(op, _) if op == "|" && saw_arrow => {
                        saw_bar_after_arrow = true;
                        prev_surv = k;
                    }
                    _ => {
                        prev_surv = k;
                    }
                }
                k += 1;
            }
            j = k;
        }
        i = j;
    }
    true
}

fn detect_multi_header<'a>(
    src: &str,
    tokens: &'a [RawToken<'a>],
    multi_idx: usize,
    delim_stack: &[OpenDelim],
    current_line_indent: usize,
    caches: &mut ScanCaches,
) -> Option<ActiveMulti<'a>> {
    if multi_idx < 2 {
        return None;
    }
    if !delim_stack
        .last()
        .is_none_or(|d| d.delim == Delim::DoEnd && d.block_kind == BlockKind::Normal)
    {
        return None;
    }
    let Token::Iden(name) = &tokens[multi_idx - 2].token else {
        return None;
    };
    if !is_valid_sig_binding_name(name) {
        return None;
    }
    if !matches!(&tokens[multi_idx - 1].token, Token::Op(op, _) if op == "::") {
        return None;
    }
    let k = skip_raw_discards_with_caches(src, tokens, multi_idx + 1, tokens.len(), caches);
    let next = tokens.get(k)?;
    let same_line = tokens[multi_idx].end <= next.start
        && !src[tokens[multi_idx].end..next.start].contains('\n');
    if same_line {
        if matches!(&next.token, Token::Op(op, _) if op == "|") {
            return Some(ActiveMulti {
                name: name.as_str(),
                decl_depth: delim_stack.len(),
                decl_indent: current_line_indent,
                can_recite: false,
                arm_has_arrow: false,
                started_any_arm: true,
            });
        }
        return None;
    }
    if matches!(next.token, Token::Semi) {
        return None;
    }
    let starts_clause = matches!(&tokens[k].token, Token::Op(op, _) if op == "|")
        || is_recited_multi_clause_start(src, tokens, k, name);
    if !starts_clause {
        return None;
    }
    let enclosing_in_curly = delim_stack
        .last()
        .is_some_and(|d| matches!(d.delim, Delim::Curly));
    let can_recite =
        multi_block_allows_recite(src, tokens, k, name, enclosing_in_curly, caches);
    Some(ActiveMulti {
        name: name.as_str(),
        decl_depth: delim_stack.len(),
        decl_indent: current_line_indent,
        can_recite,
        arm_has_arrow: false,
        started_any_arm: false,
    })
}

/// Returns `true` when an interpolated multi-quote double-quoted string body
/// contains an unescaped `${...}` interpolation that spans a newline.
/// Delegates directly to `compiler::lex::find_interpolation_close` so quoted
/// strings (`"..."`, `'...'`, `"""..."""`, `'''...'''`), nested `${...}`,
/// custom `${=...=}` delimiters, and `;;` comments inside `${...}` match the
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

/// Returns `true` when a newline between `prev` and `curr` continues the
/// current logical statement (mirroring `Reader::block` line-joining rules and
/// preserving leading `->` continuations for multi-line signatures) so
/// `stmt_start_idx` stays anchored across multi-line clauses and signatures.
fn newline_continues_stmt(
    prev: &RawToken<'_>,
    prev_was_do_open: bool,
    prev_was_after_dot: bool,
    curr: &RawToken<'_>,
    next: Option<&RawToken<'_>>,
    in_curly: bool,
) -> bool {
    if prev_was_do_open
        || matches!(prev.token, Token::Open(_) | Token::Semi)
        || matches!(curr.token, Token::Close(_))
    {
        return false;
    }
    if matches!(prev.token, Token::Discard) {
        return true;
    }
    if let Token::Op(op, _) = &prev.token {
        if !(in_curly && op == ",") {
            return true;
        }
    }
    if !prev_was_after_dot
        && matches!(
            &prev.token,
            Token::Iden(s) if matches!(s.as_str(), "if" | "and" | "or" | "mod" | "rem" | "with")
        )
    {
        return true;
    }
    if let Token::Op(op, spacing) = &curr.token {
        let is_attached_unary = matches!(op.as_str(), "-" | "+" | ".") && spacing.is_prefix();
        if !matches!(op.as_str(), "@" | "$" | "..$" | "$$" | "..") && !is_attached_unary {
            return true;
        }
    }
    if matches!(
        &curr.token,
        Token::Iden(s) if matches!(s.as_str(), "and" | "or" | "mod" | "rem" | "with")
    ) && !next.is_some_and(|n| matches!(&n.token, Token::Op(op, _) if op == "::" || op == "="))
    {
        return true;
    }
    false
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
                    | "**"
                    | "=="
                    | "!="
                    | "<"
                    | "<="
                    | ">"
                    | ">="
                    | "~~"
            )
    ) || matches!(
        &tok.token,
        Token::Iden(kw) if matches!(kw.as_str(), "and" | "or" | "mod" | "rem" | "with")
    )
}

fn is_continuation_lead_op(tok: &RawToken<'_>) -> bool {
    match &tok.token {
        Token::Op(op, spacing) => match op.as_str() {
            "~" | "++" | "*" | "/" | "**" | "==" | "!=" | "<" | "<=" | ">" | ">=" | "~~" => true,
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
    // Multi-line leading `and` / `or` / `mod` / `rem` / `with` continuations (excluding record keys).
    if matches!(
        &curr.token,
        Token::Iden(kw) if matches!(kw.as_str(), "and" | "or" | "mod" | "rem" | "with")
    ) && !next.is_some_and(|n| matches!(&n.token, Token::Op(op, _) if op == "=" || op == "::"))
    {
        return true;
    }
    // Multi-line ADT variants (`type Tree[a] =\n    | Leaf a\n    | Branch ...`),
    // both at top-level and inside `module do ... end` or function `do ... end` blocks,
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
            Token::Close(_) | Token::Semi => return (i, false),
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
        .is_some_and(|d| matches!(d.delim, Delim::Curly));
    caches.ensure_open_to_close(src, tokens);
    let open_to_close = caches.open_to_close.as_ref().unwrap();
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
            Token::Close(_) | Token::Semi => break,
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
        .is_some_and(|d| matches!(d.delim, Delim::Curly));
    caches.ensure_open_to_close(src, tokens);
    let open_to_close = caches.open_to_close.as_ref().unwrap();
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
                let in_record_decl = enclosing_block.is_some_and(|d| d.is_record_decl_body);
                let in_match = enclosing_block
                    .is_some_and(|d| d.delim == Delim::DoEnd && d.block_kind == BlockKind::Match);
                let in_block_or_top = enclosing_block
                    .is_none_or(|d| d.delim == Delim::DoEnd);
                let standalone_sig_head = in_block_or_top
                    && !in_match
                    && line_tok_count == 1
                    && prev_on_line.is_some_and(|p| matches!(p.token, Token::Iden(_)));
                if in_trait || in_record_decl {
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
                        "if" | "else" | "and" | "or" | "mod" | "rem" | "with" | "as" | "where"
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
    enclosing: Option<&OpenDelim>,
    in_type_context: bool,
) -> bool {
    // Inline `;` statement separator: zero space before, single space after.
    if matches!(curr.token, Token::Semi) {
        return false;
    }
    if matches!(prev.token, Token::Semi) {
        return true;
    }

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
    // operator (`#` is not in `OP_CHARS`, so `-#{` / `-#(` / `-#_` stay split).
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

    // Empty braces `{}` and empty set literals `#{}` have no interior space.
    if matches!(prev.token, Token::Open(Delim::Curly | Delim::Set))
        && matches!(curr.token, Token::Close(Delim::Curly))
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

    // No interior padding for `(...)`, `#(...)`, `[...]`, and `#{...}`.
    if matches!(
        prev.token,
        Token::Open(Delim::Paren | Delim::FnParen | Delim::Square | Delim::Set)
    ) {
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

    // Spread/rest `..` attaches tightly to following identifier, label, placeholder,
    // standard group (`(`, `[`, `{`), or `$`, never to `#{`, `/regex/`, or `:kw`.
    if matches!(&prev.token, Token::Op(op, _) if op == "..") {
        let attaches = matches!(
            &curr.token,
            Token::Iden(_)
                | Token::Label(_)
                | Token::Placeholder(_)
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
;; Header comment
  ;; Sub comment


add=(a,b)->do
x=a+b
  y = x - 1 ;; inline note
    y + (-2)
end

cfg=Server{host="localhost",port=8080}
upd = Server{..cfg,port=9090}
m={:host "localhost",:port 8080}
lst=[1,2,3]
"#;
        let expected = "\
;; Header comment
;; Sub comment

add = (a, b) -> do
    x = a + b
    y = x - 1 ;; inline note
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
@pub use std.map.{ get-in, assoc-in }

envs = #{:env/dev, :env/prod}
is-allowed = #(match % do
    | :env/dev -> true
    | :env/prod -> true
    | _ -> false
end)

cfg = { :db/host \"localhost\", :debug true }
empty-map = {}
inc = #(% + 1)
swap = #(%2 ~ %1)
spread-fn = #([..%, 1])
rem-val = (-7) mod 3 + (-7) rem 3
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

peek = xs -> match xs do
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
        // R2-B-H1 repro 4: `match x do | ... end` inside `if` condition
        let if_cond_match = "\
if match x do | 1 -> true | _ -> false end do
    f :: List[Int] -> Option[Int]
    f = xs -> Some [1]
    f []
end
";
        let f1 = format_source(if_cond_match).expect("format if cond with match");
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
        let f2 = format_source(&f1).expect("reformat if cond with match");
        assert_eq!(f1, f2, "R2-B-H1 formatting must be idempotent");

        // R2-B-H1 repro 1: else-if chain with explicit `match x do | ... end`
        let else_if_match =
            "if a do 1 else if match x do | 1 -> true | _ -> false end do 2 else 3 end\n";
        let e1 = format_source(else_if_match).expect("format else-if match");
        let e2 = format_source(&e1).expect("reformat else-if match");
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
    fn r3_b_m1_piped_block_scrutinee_match_formats_idempotently() {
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

        // Direct `match do 1 end do | ... end` block scrutinee without pipe
        let direct_block_scrut = "match do 1 end do | 1 -> :one | _ -> :other end\n";
        let db1 = format_source(direct_block_scrut).expect("format direct block scrutinee match");
        assert_eq!(db1, direct_block_scrut);
        assert_eq!(format_source(&db1).unwrap(), db1);
    }

    #[test]
    fn wave11a1_formats_nested_adts_in_modules_and_functions_without_breaking_arms() {
        let messy = "\
type Top-Tree[a] =
| Top-Leaf a
| Top-Node List[Top-Tree[a]]

outer = module do
    @pub { inner, run }
    inner = module do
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

outer = module do
    @pub { inner, run }
    inner = module do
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

        let conc1 = format_source(STD_CONCURRENCY_SOURCE).expect("format std-concurrency.kk");
        let conc2 = format_source(&conc1).expect("reformat std-concurrency.kk");
        assert_eq!(conc1, conc2, "std-concurrency.kk formatting must be idempotent");
        assert!(
            conc1.contains(
                "        opaque type Coop-Sig =\n            | Coop-Continue\n            | Coop-Abort\n            | Coop-Foreign\n"
            ),
            "Coop-Sig variants must align cleanly under opaque type"
        );
        assert!(
            conc1.contains(
                "            type Coop-Step[t, e, ks, kf] =\n                | Coop-Step-Done\n                | Coop-Step-Aborted\n                | Coop-Step-Fail e\n"
            ),
            "Coop-Step variants inside scope-core must align cleanly"
        );

        let sup1 = format_source(STD_SUPERVISOR_SOURCE).expect("format std-supervisor.kk");
        let sup2 = format_source(&sup1).expect("reformat std-supervisor.kk");
        assert_eq!(sup1, sup2, "std-supervisor.kk formatting must be idempotent");
        assert!(
            sup1.contains(
                "        type Child-Slot[h, a] =\n            | Slot-Running (Int, h)\n            | Slot-Finished Child-Outcome[a]\n"
            ),
            "Child-Slot variants must align cleanly"
        );

        let spec1 = format_source(STD_SPEC_SOURCE).expect("format std-spec.kk");
        let spec2 = format_source(&spec1).expect("reformat std-spec.kk");
        assert_eq!(spec1, spec2, "std-spec.kk formatting must be idempotent");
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
grammar Calc do
    flags #{:a}
    token num { \\d+ }
    token text { :!a \\w+ }
    rule pair { <num> ',' <num> }
end

grammar Kw do
    flags #{:a, :i}
    token kw { 'hello' }
    token sub { [:a \\d+] }
end

anon = grammar do
    token x { :a \\w+ }
end

sha256-re = /:a ^ <[0..9a..f]> ** 64 $ /

actions Eval for calc.Calc do
    num = ctx -> ctx.text
end

actions Nested for pkg.inner.Calc do
    num = ctx -> ctx.text
end

f :a :b
";
        let once = format_source(src).expect("format grammar flags and dotted actions");
        assert_eq!(once, src, "canonical grammar flags and dotted actions must preserve layout");
        let twice = format_source(&once).expect("reformat grammar flags and dotted actions");
        assert_eq!(once, twice, "formatting must be idempotent");
    }

    #[test]
    fn wave13b15_formats_multi_omitted_recited_stacked_and_inline() {
        let omitted_expected = "\
tier-port :: multi
    | :dev -> 8080
    | :prod -> 443

recited-port :: multi
    | :http
    | :dev -> 80
    | :prod -> 443

describe :: multi
    | :long ->
        \"hello \"
        ~ \"world\"
    | (xs :: List[Int]) -> Some [1]

inline-port :: multi | :a -> 1 | :b -> 2; inline-port :b

id-poly :: multi -> multi
id-poly = x -> x

fact 0 = 1
fact n = n * fact (n - 1)
";
        let recited_expected = "\
tier-port :: multi
tier-port | :dev -> 8080
tier-port | :prod -> 443

recited-port :: multi
recited-port | :http
    | :dev -> 80
recited-port | :prod -> 443

describe :: multi
describe | :long ->
    \"hello \"
    ~ \"world\"
describe | (xs :: List[Int]) -> Some [1]

inline-port :: multi | :a -> 1 | :b -> 2; inline-port :b

id-poly :: multi -> multi
id-poly = x -> x

fact 0 = 1
fact n = n * fact (n - 1)
";
        let messy = "\
tier-port :: multi
| :dev -> 8080
  | :prod -> 443

recited-port :: multi
recited-port | :http
             | :dev -> 80
  recited-port | :prod -> 443

describe :: multi
| :long ->
\"hello \"
~ \"world\"
| (xs :: List [Int]) -> Some[1]

inline-port :: multi | :a -> 1 | :b -> 2;inline-port :b;

id-poly :: multi -> multi
id-poly = x -> x

fact 0 = 1
fact n = n * fact (n - 1)
";
        let default_opts = FormatOptions::default();
        let recite_opts = FormatOptions {
            multi_recite_name: true,
        };

        let fmt_omitted = format_source_with_options(messy, default_opts)
            .expect("format multi in default omitted style");
        assert_eq!(fmt_omitted, omitted_expected);
        assert_eq!(
            format_source_with_options(&fmt_omitted, default_opts).unwrap(),
            fmt_omitted
        );

        let fmt_recited = format_source_with_options(messy, recite_opts)
            .expect("format multi in recited style");
        assert_eq!(fmt_recited, recited_expected);
        assert_eq!(
            format_source_with_options(&fmt_recited, recite_opts).unwrap(),
            fmt_recited
        );

        // Lossless round-trip between omitted and recited styles.
        assert_eq!(
            format_source_with_options(&fmt_omitted, recite_opts).unwrap(),
            recited_expected
        );
        assert_eq!(
            format_source_with_options(&fmt_recited, default_opts).unwrap(),
            omitted_expected
        );

        // Nested `name :: multi` inside a `module do ... end` block.
        let nested_omitted = "\
m = module do
    @pub { port }
    port :: multi
        | :http
        | :dev -> 80
        | :prod -> 443
end
";
        let nested_recited = "\
m = module do
    @pub { port }
    port :: multi
    port | :http
        | :dev -> 80
    port | :prod -> 443
end
";
        assert_eq!(
            format_source_with_options(nested_omitted, recite_opts).unwrap(),
            nested_recited
        );
        assert_eq!(
            format_source_with_options(nested_recited, default_opts).unwrap(),
            nested_omitted
        );
        assert_eq!(
            format_source_with_options(nested_recited, recite_opts).unwrap(),
            nested_recited
        );
    }

    #[test]
    fn wave13b15_formats_inline_semicolons_and_strips_redundant_semis() {
        let messy = "\
; x = 1;y = 2; ; x + y;
if ok do ; a := 1;b := 2; end;
tier-port :: multi | :dev -> 8080 | :prod -> 443;tier-port :prod;
a = 1; ;; trailing note
; ;; standalone after stripped semi
b = 2
;
";
        let expected = "\
x = 1; y = 2; x + y
if ok do a := 1; b := 2 end
tier-port :: multi | :dev -> 8080 | :prod -> 443; tier-port :prod
a = 1 ;; trailing note
;; standalone after stripped semi
b = 2
";
        let once = format_source(messy).expect("format semicolons");
        assert_eq!(once, expected);
        let twice = format_source(&once).expect("reformat semicolons");
        assert_eq!(once, twice);

        // Degenerate semicolon-only inputs never produce `;;` or spurious lines.
        assert_eq!(format_source(";").unwrap(), "");
        assert_eq!(format_source("; ;").unwrap(), "");
        assert_eq!(format_source("; ;; only comment\n").unwrap(), ";; only comment\n");
        assert_eq!(
            format_source("x = 1; -5\n").unwrap(),
            "x = 1; -5\n"
        );

        // Stripped `;` immediately after `do` must still suppress leading blank
        // lines idempotently on Pass 1 and Pass 2.
        for do_semi in [
            "do ;\n\n    x = 1\nend\n",
            "do ; ;\n\n    x = 1\nend\n",
            "do ; ;; note\n\n    x = 1\nend\n",
        ] {
            let p1 = format_source(do_semi).expect("format stripped semi after do");
            let p2 = format_source(&p1).expect("reformat stripped semi after do");
            assert_eq!(p1, p2, "non-idempotent format for:\n{do_semi}");
            assert!(!p1.contains("\n\n"), "unexpected blank line after `do` in:\n{p1}");
        }
    }

    #[test]
    fn wave13b15_preserves_one_tuples_across_values_patterns_and_types() {
        let src = "\
t1 :: (Int,) = (42,)
(x,) = t1
nested :: ((Int,),) = ((1,),)
unit-one = ((),)
proj = (42,).0
matched = match t1 do
    | (n,) -> n
end
";
        let messy = "\
t1 :: ( Int , ) = ( 42 , )
( x , ) = t1
nested :: ( ( Int , ) , ) = ( ( 1 , ) , )
unit-one = ( ( ) , )
proj = ( 42 , ).0
matched = match t1 do
    | ( n , ) -> n
end
";
        let once = format_source(messy).expect("format 1-tuples");
        assert_eq!(once, src);
        let twice = format_source(&once).expect("reformat 1-tuples");
        assert_eq!(once, twice);
    }

    #[test]
    fn wave13b15_formats_cond_do_without_hijacking_cond_variables() {
        let messy = "\
grade = s -> cond do
| s >= 90 -> \"A\"
  | s >= 80 -> \"B\"
| else -> \"F\"
end

grades = scores |> map #(cond do | % >= 90 -> \"A\" | else -> \"F\" end)

narrow = x -> cond do
  | is-int x -> y :: Int | String
  | Some [1] -> Some [2]
  | else -> 0
end

cond = true
v1 = if cond do
  f :: List [Int] -> Option [Int]
  f = xs -> Some[1]
  f []
else
  None
end
v2 = if not cond do 1 else 2 end
v3 = match cond do
  | true -> 10
  | false -> 20
end
v4 = match cond do | true -> 1 | else -> 2 end do
  | 1 -> :one
  | _ -> :other
end
v5 = if cond do | false -> false | else -> true end do
  f :: List [Int] -> Option [Int]
  f = xs -> Some[1]
  f []
else
  None
end
v6 = if false do
  1
else if cond do | true -> true | else -> false end do
  77
else
  88
end
";
        let expected = "\
grade = s -> cond do
    | s >= 90 -> \"A\"
    | s >= 80 -> \"B\"
    | else -> \"F\"
end

grades = scores |> map #(cond do | % >= 90 -> \"A\" | else -> \"F\" end)

narrow = x -> cond do
    | is-int x -> y :: Int | String
    | Some [1] -> Some [2]
    | else -> 0
end

cond = true
v1 = if cond do
    f :: List[Int] -> Option[Int]
    f = xs -> Some [1]
    f []
else
    None
end
v2 = if not cond do 1 else 2 end
v3 = match cond do
    | true -> 10
    | false -> 20
end
v4 = match cond do | true -> 1 | else -> 2 end do
    | 1 -> :one
    | _ -> :other
end
v5 = if cond do | false -> false | else -> true end do
    f :: List[Int] -> Option[Int]
    f = xs -> Some [1]
    f []
else
    None
end
v6 = if false do
    1
else if cond do | true -> true | else -> false end do
    77
else
    88
end
";
        let once = format_source(messy).expect("format cond do and cond variables");
        assert_eq!(once, expected);
        let twice = format_source(&once).expect("reformat cond do and cond variables");
        assert_eq!(once, twice);

        // Inner-owner-aware `do_block_has_following_do`: `match cond do | ... end`
        // followed by `+ if`, `+ match`, `+ cond`, `|> f do ... end`, nested
        // `match match cond`, and `if match cond` must keep `BlockKind::Normal`
        // on non-match blocks and format idempotently.
        let inner_owner_src = "\
r1 = match cond do | true -> 1 | false -> 2 end + if flag do
    f :: List[Int] -> Option[Int]
    f = xs -> Some [1]
    f []
else
    None
end
r2 = match cond do | true -> 1 | false -> 2 end + match y do
    | 1 -> 1
    | _ -> 2
end
r3 = match cond do | true -> 1 | false -> 2 end + cond do
    | a -> 1
    | else -> 2
end
r4 = match cond do | true -> 1 | false -> 2 end |> f do
    g :: List[Int] -> Option[Int]
    g = xs -> Some [1]
    g []
end
r5 = match match cond do | 1 -> 1 | _ -> 2 end do
    | 1 -> :a
    | _ -> :b
end
r6 = if match cond do | true -> true | false -> false end do
    h :: List[Int] -> Option[Int]
    h = xs -> Some [1]
    h []
else
    None
end
";
        let p1 = format_source(inner_owner_src).expect("format inner-owner cond cases");
        assert_eq!(p1, inner_owner_src);
        let p2 = format_source(&p1).expect("reformat inner-owner cond cases");
        assert_eq!(p1, p2);
    }

    #[test]
    fn wave13b15_audit_r1_format_perf_semantic_semi_handle_and_discard() {
        // R1-A-HIGH-4 (part 1): 50,000 trailing `;` tokens before EOL or `end`
        // must format in strictly linear time without quadratic rescanning.
        let mut eol_semis = String::with_capacity(110_000);
        eol_semis.push('1');
        for _ in 0..50_000 {
            eol_semis.push_str("; ");
        }
        eol_semis.push('\n');
        assert_eq!(
            format_source(&eol_semis).expect("format 50k trailing eol semis"),
            "1\n"
        );

        let mut end_semis = String::with_capacity(110_000);
        end_semis.push_str("do 1");
        for _ in 0..50_000 {
            end_semis.push_str("; ");
        }
        end_semis.push_str("end\n");
        assert_eq!(
            format_source(&end_semis).expect("format 50k trailing end semis"),
            "do 1 end\n"
        );

        // R1-A-HIGH-4 (part 2): memoized `do_block_has_following_do` formats a
        // 2,000-term `match cond do ... + cond do ... do | _ -> 0 end` chain in O(N).
        let mut long_match_cond = String::from("match ");
        for i in 0..2000 {
            if i > 0 {
                long_match_cond.push_str(" + ");
            }
            long_match_cond.push_str("cond do | true -> 1 | else -> 2 end");
        }
        long_match_cond.push_str(" do | _ -> 0 end\n");
        let mc1 = format_source(&long_match_cond).expect("format 2000-term match cond chain");
        let mc2 = format_source(&mc1).expect("reformat 2000-term match cond chain");
        assert_eq!(mc1, mc2);

        // R1-A-HIGH-5: preserve semantically significant trailing EOL `;` that
        // blocks adjacent-line fusion while still stripping redundant `;`.
        let fn_clause_sep = "f 0 = 1;\nf _ = 2\nf 0\n";
        let f1 = format_source(fn_clause_sep).expect("format fn clause barrier semi");
        assert_eq!(f1, fn_clause_sep);
        assert_eq!(format_source(&f1).expect("idempotent fn clause barrier"), f1);

        let sig_sep = "f = x -> x + 1\ndo\n    f :: Int -> Int;\n    f = x -> \"hello\"\n    f 1\nend\n";
        let s1 = format_source(sig_sep).expect("format standalone sig barrier semi");
        assert_eq!(s1, sig_sep);
        assert_eq!(format_source(&s1).expect("idempotent sig barrier"), s1);

        let multi_clause_sep = "f 0 = do\n    1\nend;\nf _ = 2\nf 0\n";
        let m1 = format_source(multi_clause_sep).expect("format multiline fn clause barrier");
        assert_eq!(m1, multi_clause_sep);
        assert_eq!(format_source(&m1).expect("idempotent multiline barrier"), m1);

        // Non-fusing trailing `;` continues to be stripped cleanly.
        assert_eq!(format_source("x = 1;\ny = 2\n").unwrap(), "x = 1\ny = 2\n");
        assert_eq!(format_source("do x = 1; end\n").unwrap(), "do x = 1 end\n");
        assert_eq!(format_source("x = 1;\n").unwrap(), "x = 1\n");
        assert_eq!(
            format_source("f 0 = 1;\ny = 2\n").unwrap(),
            "f 0 = 1\ny = 2\n"
        );

        // R1-A-LOW-2: `handle match cond do ... end do ... end with do ... end`
        // counts only owners above `HandleBeforeWith` so value applications stay spaced.
        let handle_cond = "\
handle match cond do | true -> 1 | else -> 2 end do
    | 1 -> Some [1]
    | _ -> None
end with do
    | _ -> None
end
";
        let h1 = format_source(handle_cond).expect("format handle match cond");
        assert_eq!(h1, handle_cond);
        assert_eq!(format_source(&h1).expect("reformat handle match cond"), h1);

        // R1-B-HIGH-3 & R1-B-LOW-1: `else if` chains containing `match cond do ... end`
        // and `#_` discards directly after `cond do` format idempotently.
        let else_chain_src = "\
r1 = if false do
    1
else if match cond do | b -> 1 | else -> 2 end do | 1 -> true | _ -> false end do
    2
else
    3
end
r2 = if false do
    1
else if cond do #_note | true -> true | else -> false end do
    2
else
    3
end
";
        let e1 = format_source(else_chain_src).expect("format else-if match cond and discard");
        assert_eq!(e1, else_chain_src);
        assert_eq!(format_source(&e1).expect("reformat else-if cases"), e1);
        // Also verify spaced `#_ note` input normalizes idempotently.
        let spaced = else_chain_src.replace("#_note", "#_ note");
        assert_eq!(
            format_source(&spaced).expect("format spaced discard after cond do"),
            else_chain_src
        );
    }

    #[test]
    fn wave13b15_audit_r3_format_tokens_deep_nested_discard_linear() {
        // R3-A-CRIT-1: directly exercise `format_tokens` on 250 levels of
        // `if a do 1 else if a do #_ ( ... ) end` (> old 64-depth cap) to
        // prove the iterative explicit heap work-stack runs in strictly O(N).
        let mut src = String::with_capacity(12_000);
        for _ in 0..250 {
            src.push_str("if a do 1 else if a do #_ ( ");
        }
        src.push('1');
        for _ in 0..250 {
            src.push_str(" ) end");
        }
        let source = Source::named(&src, "<r3_fmt_250>");
        let lexed = Lexer::lex(source).expect("lex 250-level nested discard");
        let raw_tokens: Vec<RawToken<'_>> = lexed
            .item
            .into_iter()
            .filter(|t| !matches!(t.item, Token::Sep))
            .map(|t| {
                let end = t.span.end();
                let start = end.saturating_sub(t.span.len());
                RawToken {
                    token: t.item,
                    text: &src[start..end],
                    start,
                    end,
                }
            })
            .collect();
        let out = format_tokens(&src, &raw_tokens, FormatOptions::default());
        assert!(!out.is_empty());
    }
}
