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
        apply_grammar_action_with_clean, check_and_record_clean, check_and_record_hard_false,
        commit_clean_follow, commit_hard_false, finish_clean_bar_do, follow_owners_on_atom,
        follow_owners_on_bind_skip, follow_owners_on_do, follow_owners_on_group_complete,
        follow_owners_on_handle_skip, follow_owners_on_op, follow_owners_on_word,
        is_valid_sig_binding_name, prepare_clean_bar_do, CleanCheckpoint, CleanFollowVerdict,
        CleanProbeAction, Delim, DoBlockInfo, DoEndElseTracker, FollowDoAction, FollowOwnerState,
        GrammarBodyTrack, SuffixCheckpoint, Token, WaitGrammarAction,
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
    /// `if-let` or `when-match` waiting for its pre-verified top-level `=`.
    BindBeforeEq {
        eq_idx: usize,
        guard_kw_idx: Option<usize>,
        absorbed: bool,
    },
    /// Construct expecting a `BlockKind::Normal` `do ... end` block (or
    /// optional `|` arms block when `is_optional_pipe` is `true`).
    ExpectNormalDo {
        needs_expr: bool,
        has_expr: bool,
        prev_is_op: bool,
        is_optional_pipe: bool,
    },
}

#[derive(Clone, Copy)]
enum MultiChainTail {
    End,
    Fail,
    NextChain(usize, usize),
}

struct MultiChainInfo {
    /// Base step index of the first omitted clause currently stored in this
    /// chain (starts at `usize::MAX / 2` so reverse-order queries prepend in
    /// O(1) without forming an O(N) `NextChain` linked list).
    start_step: usize,
    /// For each distinct recited head name seen as `name |` on a continuation
    /// line of this omitted-head chain, the ordered map of
    /// `step_idx -> first_recited_clause_tok_idx` intercepts.
    intercepts: HashMap<String, BTreeMap<usize, usize>>,
    tail: Option<MultiChainTail>,
}

#[derive(Clone, Copy)]
enum ContRunTail {
    End,
    Fail,
    NextOmitted(usize),
    NextRun(usize, usize),
}

struct ContRunInfo {
    /// Base step index of the first line currently stored in this run
    /// (starts at `usize::MAX / 2` so reverse-order runs prepend in O(1)).
    start_step: usize,
    /// For each distinct recited head name seen as `name |` at the start of
    /// a continuation boundary in this run, maps `step_idx -> tok_idx`.
    intercepts: HashMap<String, BTreeMap<usize, usize>>,
    tail: Option<ContRunTail>,
}

#[derive(Default)]
struct ContRunCache {
    runs: Vec<ContRunInfo>,
    /// Maps `(cont_line_start_idx, enclosing_in_curly, arrow_state, entry_prev_is_dot)`
    /// to `(run_id, step_idx)`.
    line_to_run: HashMap<(usize, bool, u8, bool), (usize, usize)>,
}

type BindEqMatch = Option<(usize, Option<usize>)>;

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
    /// Token indices of `else if` / `else if-let` / `else when-match` heads
    /// whose `do` was actually absorbed into an enclosing `do ... end` chain
    /// by `DoEndElseTracker` during `build_open_to_close_map`.
    absorbed_else_heads: HashSet<usize>,
    /// Lazy single-pass O(N) table indicating whether `tokens[do_idx]` (immediately
    /// after `cond` or `grammar [Name]`) opens a standalone `cond do | ... end` or
    /// `grammar [Name] do ... end` expression rather than serving as the body of an
    /// enclosing `match`, `if`, `if-let`, `when-match`, `when-pipe`, or `some-pipe`.
    cond_is_form: Option<Vec<bool>>,
    /// Per-pass memoized `(end_idx, saw_sep)` for `#_ <form>` discards in `tokens`.
    raw_discard_end: HashMap<usize, (usize, bool)>,
    /// Per-pass memoized `do |` bar-block lookahead verdicts in `tokens`.
    raw_next_is_bar: HashMap<usize, bool>,
    /// Per-pass memoized `DoBlockInfo` for `do ... end` blocks.
    raw_do_block_end: HashMap<usize, Option<DoBlockInfo>>,
    /// Per-pass memoized `else if` header following-`do` verdicts for `DoEndElseTracker`.
    raw_following_do: HashMap<usize, bool>,
    /// Per-pass memoized following-`do` verdicts from clean checkpoints in `RawFollowFrame`.
    raw_follow_from_clean: HashMap<usize, CleanFollowVerdict>,
    /// Per-pass memoized hard-false suffix checkpoints in `RawFollowFrame`.
    raw_follow_hard_false: HashMap<usize, u8>,
    /// Per-pass memoized close-after indices for `Token::Open` groups.
    raw_delim_end: HashMap<usize, usize>,
    /// Per-pass memoized `handle`/`restart` to after-`with` indices for `RawFollowFrame`.
    raw_handle_with_end: HashMap<usize, usize>,
    /// Per-pass memoized `if-let`/`when-match` to `(after_eq, had_unmatched_with)`
    /// entries for `RawFollowFrame`.
    raw_bind_eq_end: HashMap<usize, (usize, bool)>,
    /// Per-pass memoized exact `(eq_idx, guard_kw_idx)` matches for `if-let`/`when-match`
    /// keywords in `update_do_owners_for_token`.
    raw_bind_eq_match: HashMap<usize, BindEqMatch>,
    /// Per-pass O(N)-memory chain summaries for omitted-head `multi` clauses.
    multi_chains: Vec<MultiChainInfo>,
    /// Maps `(omitted_clause_idx, enclosing_in_curly)` to `(chain_id, step_idx)`.
    clause_to_chain: HashMap<(usize, bool), (usize, usize)>,
    /// Per-pass memoized verdicts for recited `name |` clauses keyed by
    /// `(clause_start_idx, enclosing_in_curly)`.
    multi_recited_res: HashMap<(usize, bool), bool>,
    /// Per-pass continuation-run cache shared across distinct recited heads in
    /// `multi_block_allows_recite`.
    cont_runs: ContRunCache,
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
                follow_from_clean: &mut self.raw_follow_from_clean,
                follow_hard_false: &mut self.raw_follow_hard_false,
                delim_end: &mut self.raw_delim_end,
                handle_with_end: &mut self.raw_handle_with_end,
                bind_eq_end: &mut self.raw_bind_eq_end,
            };
            let (map, absorbed_else_heads) = build_open_to_close_map(&mut lctx);
            self.open_to_close = Some(map);
            self.absorbed_else_heads = absorbed_else_heads;
        }
    }
}

struct FmtScanCtx<'a> {
    src: &'a str,
    tokens: &'a [RawToken<'a>],
    caches: ScanCaches,
}

impl FmtScanCtx<'_> {
    #[inline]
    fn cond_do_is_form(&mut self, do_idx: usize) -> bool {
        if self.caches.cond_is_form.is_none() {
            let table = precompute_cond_is_form(self);
            self.caches.cond_is_form = Some(table);
        }
        self.caches
            .cond_is_form
            .as_ref()
            .and_then(|v| v.get(do_idx).copied())
            .unwrap_or(false)
    }

    #[inline]
    fn grammar_do_is_form(&mut self, do_idx: usize) -> bool {
        self.cond_do_is_form(do_idx)
    }
}

#[derive(Debug, Clone, Default)]
struct FmtDoOwnerStack {
    owners: Vec<FmtDoOwner>,
    handle_before_with_indices: Vec<usize>,
}

#[derive(Debug, Clone, Copy)]
struct PrevStmtInfo {
    start_idx: usize,
    end_idx: usize,
    out_end: usize,
    was_active_multi: bool,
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
    /// `true` when this delimiter was opened inside a `#_` discard at its
    /// parent's level so closing it never mutates the parent's `else_tracker`
    /// or `pending_do_owners`.
    was_discarded: bool,
    /// Parent frame's `discard_skip_until` restored when this delimiter closes.
    outer_discard_skip_until: usize,
    /// `TypeMode` restored when this delimiter closes.
    outer_type_mode: TypeMode,
    /// Statement start token index restored when this delimiter closes so
    /// multi-line `name pat = do ... end;` clauses preserve semantic EOL `;`.
    outer_stmt_start_idx: Option<usize>,
    /// Previous completed statement info restored when this delimiter closes.
    outer_prev_stmt: Option<PrevStmtInfo>,
    /// Surviving token state `(last_idx, was_do_open, was_after_dot, was_curly_entry_lit)`
    /// restored when this delimiter closes so discarded `#_ (...)` groups preserve the
    /// enclosing line's last surviving token.
    outer_last_surviving: Option<(usize, bool, bool, bool)>,
    /// Parent scope's `discard_prev_is_dot` state restored when a discarded
    /// delimiter closes so `#_ do x. #_ ignored end end` keeps `.` across `#_`.
    outer_discard_prev_is_dot: bool,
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
    prev_line_last_was_after_dot: bool,
    prev_tok_was_do_open: bool,
    prev_tok_was_open: bool,
    discard_skip_until: usize,
    discard_depth: usize,
    discard_prev_is_dot: bool,
    last_surviving_on_line: Option<usize>,
    last_surviving_was_do_open: bool,
    last_surviving_was_after_dot: bool,
    last_surviving_was_curly_entry_lit: bool,
    line_tok_count: usize,
    line_surv_count: usize,
    line_surv_0: Option<usize>,
    line_surv_1: Option<usize>,
    stmt_start_idx: Option<usize>,
    last_tok_out_end: usize,
    prev_stmt: Option<PrevStmtInfo>,
    semi_inserts: Vec<usize>,
    stripped_trailing_semi_until: usize,
    emitted_any_output: bool,
    pending_blank: bool,
    type_mode: TypeMode,
    active_multi: Option<ActiveMulti<'a>>,
}

impl FmtLineState<'_> {
    #[inline]
    fn reset_line_counters(&mut self) {
        self.line_tok_count = 0;
        self.line_surv_count = 0;
        self.line_surv_0 = None;
        self.line_surv_1 = None;
    }

    #[inline]
    fn save_outer_surviving(&self) -> Option<(usize, bool, bool, bool)> {
        self.last_surviving_on_line.map(|idx| {
            (
                idx,
                self.last_surviving_was_do_open,
                self.last_surviving_was_after_dot,
                self.last_surviving_was_curly_entry_lit,
            )
        })
    }

    #[inline]
    fn restore_outer_surviving(&mut self, saved: Option<(usize, bool, bool, bool)>) {
        if let Some((idx, was_do, was_dot, was_curly_lit)) = saved {
            self.last_surviving_on_line = Some(idx);
            self.last_surviving_was_do_open = was_do;
            self.last_surviving_was_after_dot = was_dot;
            self.last_surviving_was_curly_entry_lit = was_curly_lit;
        } else {
            self.last_surviving_on_line = None;
            self.last_surviving_was_do_open = false;
            self.last_surviving_was_after_dot = false;
            self.last_surviving_was_curly_entry_lit = false;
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
    let mut attach_prev_out_end: Option<usize> = None;
    let (keep, stop_k) = if idx < st.stripped_trailing_semi_until {
        (false, 0)
    } else if st.at_line_start {
        if let Some(prev) = st.prev_stmt {
            if trailing_eol_semi_is_semantic_for(
                ctx,
                prev.end_idx,
                idx + 1,
                Some(prev.start_idx),
                prev.was_active_multi,
                st,
                delim_stack,
            ) {
                attach_prev_out_end = Some(prev.out_end);
            }
        }
        (false, 0)
    } else {
        should_keep_semi(ctx, idx, st, delim_stack)
    };
    if !keep && attach_prev_out_end.is_none() && stop_k > idx {
        st.stripped_trailing_semi_until = st.stripped_trailing_semi_until.max(stop_k);
    }
    st.prev_was_unary_sign = false;
    st.reset_line_counters();
    st.stmt_start_idx = None;
    st.prev_stmt = None;
    st.last_surviving_on_line = None;
    st.last_surviving_was_do_open = false;
    st.last_surviving_was_after_dot = false;
    st.last_surviving_was_curly_entry_lit = false;
    st.discard_prev_is_dot = false;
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
        owners.handle_before_with_indices.clear();
    }
    if st
        .active_multi
        .as_ref()
        .is_some_and(|m| m.decl_depth == delim_stack.len())
    {
        st.active_multi = None;
    }
    if let Some(pos) = attach_prev_out_end {
        st.semi_inserts.push(pos);
        st.prev_tok_was_do_open = false;
        st.prev_tok_was_open = false;
        st.prev_line_last_tok = None;
        st.prev_line_last_was_after_dot = false;
    } else if keep {
        st.prev_tok_was_do_open = false;
        st.prev_tok_was_open = false;
        out.push(';');
        st.last_tok_out_end = out.len();
        st.prev_on_line = Some(tok);
        st.emitted_any_output = true;
    } else {
        st.prev_line_last_tok = None;
        st.prev_line_last_was_after_dot = false;
    }
}

fn multi_line_continues_clause(
    ctx: &mut FmtScanCtx<'_>,
    st: &FmtLineState<'_>,
    surv_idx: usize,
    delim_stack: &[OpenDelim],
) -> bool {
    let Some(curr) = ctx.tokens.get(surv_idx) else {
        return false;
    };
    let in_curly = delim_stack
        .last()
        .is_some_and(|d| matches!(d.delim, Delim::Curly));
    let next_surv = skip_raw_discards_before(ctx, surv_idx + 1, ctx.tokens.len());
    let next_tok = ctx.tokens.get(next_surv);
    if let Some(prev_idx) = st.last_surviving_on_line {
        if newline_continues_stmt(
            &ctx.tokens[prev_idx],
            st.last_surviving_was_do_open,
            st.last_surviving_was_after_dot,
            curr,
            next_tok,
            in_curly,
            false,
        ) {
            return true;
        }
    }
    if let Some(prev) = st.prev_line_last_tok {
        if newline_continues_stmt(
            prev,
            st.prev_tok_was_do_open,
            st.prev_line_last_was_after_dot,
            curr,
            next_tok,
            in_curly,
            false,
        ) {
            return true;
        }
    }
    false
}

enum MultiHeadAction<'a> {
    Keep,
    SkipToken,
    PrependName(&'a str),
}

/// Handles dropping or prepending the recited name at the first surviving token
/// of a `multi` clause line (including clause lines with leading `#_` discards),
/// keeping `format_tokens` concise and ensuring uniform clause style across
/// `multi_recite_name: false` and `true`.
fn handle_multi_clause_head<'a>(
    ctx: &mut FmtScanCtx<'a>,
    idx: usize,
    delim_stack: &[OpenDelim],
    opts: FormatOptions,
    st: &mut FmtLineState<'a>,
) -> MultiHeadAction<'a> {
    if idx < st.discard_skip_until || st.line_surv_count != 0 {
        return MultiHeadAction::Keep;
    }
    let Some(m) = st.active_multi.as_ref() else {
        return MultiHeadAction::Keep;
    };
    if delim_stack.len() != m.decl_depth {
        return MultiHeadAction::Keep;
    }
    let m_name = m.name;
    let m_can_recite = m.can_recite;
    let is_recited = is_recited_multi_clause_start(ctx, idx, m_name);
    if is_recited && !(opts.multi_recite_name && m_can_recite) {
        return MultiHeadAction::SkipToken;
    }
    if !st.at_line_start {
        if let Some(ref mut m) = st.active_multi {
            if matches!(&ctx.tokens[idx].token, Token::Op(op, _) if op == "|") {
                let is_new_arm = !m.started_any_arm || m.arm_has_arrow;
                if is_new_arm {
                    m.started_any_arm = true;
                    m.arm_has_arrow = false;
                }
                if is_new_arm && opts.multi_recite_name && m.can_recite {
                    return MultiHeadAction::PrependName(m.name);
                }
            } else if is_recited {
                m.started_any_arm = true;
                m.arm_has_arrow = false;
            }
        }
    }
    MultiHeadAction::Keep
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

    if let Some((m_name, m_decl_depth, m_decl_indent, m_can_recite, m_started, m_has_arrow)) =
        st.active_multi.as_ref().map(|m| {
            (
                m.name,
                m.decl_depth,
                m.decl_indent,
                m.can_recite,
                m.started_any_arm,
                m.arm_has_arrow,
            )
        })
    {
        if delim_stack.len() == m_decl_depth {
            if leading_closes > 0 {
                st.active_multi = None;
            } else if idx < st.discard_skip_until || matches!(tok.token, Token::Discard) {
                let after = skip_raw_discards_before(
                    ctx,
                    idx.max(st.discard_skip_until),
                    ctx.tokens.len(),
                );
                let is_new_arm = !m_started || m_has_arrow;
                let recite_arm = is_new_arm && opts.multi_recite_name && m_can_recite;
                let arm_indent = if recite_arm {
                    m_decl_indent
                } else {
                    m_decl_indent + 1
                };
                let after_is_bar = after < ctx.tokens.len()
                    && matches!(&ctx.tokens[after].token, Token::Op(op, _) if op == "|");
                let after_is_recited = after < ctx.tokens.len()
                    && is_recited_multi_clause_start(ctx, after, m_name);
                if after_is_bar || after_is_recited {
                    multi_indent = Some(arm_indent);
                } else if after < ctx.tokens.len()
                    && multi_line_continues_clause(ctx, st, after, delim_stack)
                {
                    let cont_base = if opts.multi_recite_name && m_can_recite {
                        m_decl_indent
                    } else {
                        m_decl_indent + 1
                    };
                    multi_indent = Some(cont_base + 1);
                } else {
                    st.active_multi = None;
                }
            } else if matches!(&tok.token, Token::Op(op, _) if op == "|") {
                let is_new_arm = !m_started || m_has_arrow;
                if is_new_arm && opts.multi_recite_name && m_can_recite {
                    multi_indent = Some(m_decl_indent);
                    prepend_recite_name = Some(m_name);
                    if let Some(ref mut m) = st.active_multi {
                        m.started_any_arm = true;
                        m.arm_has_arrow = false;
                    }
                } else {
                    multi_indent = Some(m_decl_indent + 1);
                    if is_new_arm {
                        if let Some(ref mut m) = st.active_multi {
                            m.started_any_arm = true;
                            m.arm_has_arrow = false;
                        }
                    }
                }
            } else if is_recited_multi_clause_start(ctx, idx, m_name) {
                multi_indent = Some(m_decl_indent);
                if let Some(ref mut m) = st.active_multi {
                    m.started_any_arm = true;
                    m.arm_has_arrow = false;
                }
            } else if multi_line_continues_clause(ctx, st, idx, delim_stack) {
                let arm_indent = if opts.multi_recite_name && m_can_recite {
                    m_decl_indent
                } else {
                    m_decl_indent + 1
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
        st.type_mode != TypeMode::Value,
    )
}

fn format_gap_before_token<'a>(
    ctx: &mut FmtScanCtx<'a>,
    idx: usize,
    delim_stack: &mut [OpenDelim],
    st: &mut FmtLineState<'a>,
    out: &mut String,
) {
    let tok = &ctx.tokens[idx];
    let gap = if ctx.tokens[idx - 1].end <= tok.start {
        parse_gap(&ctx.src[ctx.tokens[idx - 1].end..tok.start], true, true)
    } else {
        ParsedGap::default()
    };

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
            push_indent(out, comment_indent);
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
            let keeps_stmt = check_newline_keeps_stmt(ctx, idx, st, in_curly);
            out.push('\n');
            st.at_line_start = true;
            st.after_open_delim_line = st.prev_tok_was_open || st.prev_tok_was_do_open;
            st.prev_line_last_tok = st
                .last_surviving_on_line
                .map(|i| &ctx.tokens[i])
                .filter(|p| !matches!(p.token, Token::Semi));
            st.prev_line_last_was_after_dot = st.last_surviving_was_after_dot;
            st.prev_on_line = None;
            st.prev_was_unary_sign = false;
            let finished_had_surv =
                st.line_surv_count > 0 || st.last_surviving_on_line.is_some();
            st.reset_line_counters();
            if !keeps_stmt {
                if finished_had_surv {
                    st.prev_stmt = st.stmt_start_idx.map(|start_idx| PrevStmtInfo {
                        start_idx,
                        end_idx: idx,
                        out_end: st.last_tok_out_end,
                        was_active_multi: st
                            .active_multi
                            .as_ref()
                            .is_some_and(|m| m.decl_depth == delim_stack.len()),
                    });
                }
                st.stmt_start_idx = None;
                st.last_surviving_on_line = None;
                st.last_surviving_was_do_open = false;
                st.last_surviving_was_after_dot = false;
                st.last_surviving_was_curly_entry_lit = false;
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
                delim_stack,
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
                    st.prev_line_last_was_after_dot = false;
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
                    push_indent(out, comment_indent);
                    out.push_str(c);
                    out.push('\n');
                    st.emitted_any_output = true;
                }
            }
        }
    }
}

fn format_close_delim<'a>(
    ctx: &mut FmtScanCtx<'a>,
    delim_stack: &mut Vec<OpenDelim>,
    root_do_owners: &mut FmtDoOwnerStack,
    st: &mut FmtLineState<'a>,
) {
    let popped_was_discarded = if let Some(popped) = delim_stack.pop() {
        st.type_mode = popped.outer_type_mode;
        st.stmt_start_idx = popped.outer_stmt_start_idx;
        st.prev_stmt = popped.outer_prev_stmt;
        st.restore_outer_surviving(popped.outer_last_surviving);
        if popped.was_discarded {
            st.discard_skip_until = popped.outer_discard_skip_until;
            st.discard_depth = st.discard_depth.saturating_sub(1);
            st.discard_prev_is_dot = popped.outer_discard_prev_is_dot;
        } else {
            st.discard_prev_is_dot = false;
        }
        popped.was_discarded
    } else {
        st.discard_prev_is_dot = false;
        false
    };
    if st
        .active_multi
        .as_ref()
        .is_some_and(|m| delim_stack.len() < m.decl_depth)
    {
        st.active_multi = None;
    }
    ctx.caches.assign_scopes.truncate(delim_stack.len() + 1);
    ctx.caches.bar_block.truncate(delim_stack.len() + 1);
    if !popped_was_discarded {
        if let Some(d) = delim_stack.last_mut() {
            if d.delim == Delim::DoEnd {
                d.else_tracker.on_nested_group_complete();
            }
        }
        do_owners_on_nested_group_complete(active_do_owners(root_do_owners, delim_stack));
    }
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
        prev_line_last_was_after_dot: false,
        prev_tok_was_do_open: false,
        prev_tok_was_open: false,
        discard_skip_until: 0,
        discard_depth: 0,
        discard_prev_is_dot: false,
        last_surviving_on_line: None,
        last_surviving_was_do_open: false,
        last_surviving_was_after_dot: false,
        last_surviving_was_curly_entry_lit: false,
        line_tok_count: 0,
        line_surv_count: 0,
        line_surv_0: None,
        line_surv_1: None,
        stmt_start_idx: None,
        last_tok_out_end: out.len(),
        prev_stmt: None,
        semi_inserts: Vec::new(),
        stripped_trailing_semi_until: 0,
        emitted_any_output,
        pending_blank,
        type_mode: TypeMode::Value,
        active_multi: None,
    };

    for (idx, tok) in tokens.iter().enumerate() {
        if idx > 0 {
            format_gap_before_token(&mut ctx, idx, &mut delim_stack, &mut st, &mut out);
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
        let is_discarded = idx < st.discard_skip_until;

        if st.stmt_start_idx.is_none() {
            st.stmt_start_idx = Some(idx);
        }

        let inline_prepend_recite =
            match handle_multi_clause_head(&mut ctx, idx, &delim_stack, opts, &mut st) {
                MultiHeadAction::SkipToken => continue,
                MultiHeadAction::PrependName(n) => Some(n),
                MultiHeadAction::Keep => None,
            };

        let in_type_context =
            st.type_mode != TypeMode::Value || delim_stack.last().is_some_and(|d| d.is_type_delim);

        let prev_tok_is_dot =
            idx > 0 && matches!(&tokens[idx - 1].token, Token::Op(op, _) if op == ".");
        let prev_surv_is_dot = if is_discarded {
            prev_tok_is_dot
        } else if st.discard_depth == 0 {
            st.last_surviving_on_line
                .is_some_and(|p| matches!(&tokens[p].token, Token::Op(op, _) if op == "."))
        } else {
            st.discard_prev_is_dot
        };

        if st.at_line_start {
            let leading_closes = count_leading_closes(
                ctx.src,
                ctx.tokens,
                idx,
                &delim_stack,
                prev_surv_is_dot,
            );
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
            if let Some(recite) = inline_prepend_recite {
                out.push_str(recite);
                out.push(' ');
                st.line_tok_count += 1;
            }
        }

        let is_unary_sign = matches!(
            &tok.token,
            Token::Op(op, spacing) if (op == "-" || op == "+") && spacing.is_prefix()
        );

        let prev_is_dot = st
            .prev_on_line
            .is_some_and(|p| matches!(&p.token, Token::Op(op, _) if op == "."));
        let next_tok = tokens.get(idx + 1);
        let mut cur_tok_was_do_open = false;
        let mut cur_tok_was_end_close = false;
        match tok.token {
            Token::Open(ref delim) => {
                let is_record_body = !is_discarded
                    && st.type_mode == TypeMode::RecordDeclHeader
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
                    was_discarded: is_discarded,
                    outer_discard_skip_until: st.discard_skip_until,
                    outer_type_mode,
                    outer_stmt_start_idx: st.stmt_start_idx,
                    outer_prev_stmt: st.prev_stmt,
                    outer_last_surviving: st.save_outer_surviving(),
                    outer_discard_prev_is_dot: st.discard_prev_is_dot,
                    block_kind: BlockKind::Normal,
                    else_tracker: DoEndElseTracker::default(),
                    pending_do_owners: FmtDoOwnerStack::default(),
                });
                if is_discarded {
                    st.discard_skip_until = 0;
                    st.discard_depth += 1;
                }
                st.discard_prev_is_dot = false;
                st.stmt_start_idx = None;
                st.prev_stmt = None;
                st.restore_outer_surviving(None);
                if is_record_body {
                    st.type_mode = TypeMode::Value;
                }
            }
            Token::Close(_) => {
                format_close_delim(&mut ctx, &mut delim_stack, &mut root_do_owners, &mut st);
            }
            _ if !prev_surv_is_dot && is_do_open_token(tokens, idx, &delim_stack) => {
                cur_tok_was_do_open = true;
                if is_discarded {
                    delim_stack.push(OpenDelim {
                        delim: Delim::DoEnd,
                        close_indent: st.current_line_indent,
                        inner_indent: st.current_line_indent + 1,
                        is_type_delim: false,
                        is_record_decl_body: false,
                        was_discarded: true,
                        outer_discard_skip_until: st.discard_skip_until,
                        outer_type_mode: st.type_mode,
                        outer_stmt_start_idx: st.stmt_start_idx,
                        outer_prev_stmt: st.prev_stmt,
                        outer_last_surviving: st.save_outer_surviving(),
                        outer_discard_prev_is_dot: st.discard_prev_is_dot,
                        block_kind: BlockKind::Normal,
                        else_tracker: DoEndElseTracker::default(),
                        pending_do_owners: FmtDoOwnerStack::default(),
                    });
                    st.discard_skip_until = 0;
                    st.discard_depth += 1;
                    st.discard_prev_is_dot = false;
                    st.stmt_start_idx = None;
                    st.prev_stmt = None;
                    st.restore_outer_surviving(None);
                    st.type_mode = TypeMode::Value;
                } else {
                    let is_chain_do = delim_stack.last_mut().is_some_and(|d| {
                        d.delim == Delim::DoEnd
                            && resolve_raw_do_chain_in_ctx(&mut d.else_tracker, &mut ctx, idx)
                    });
                    if is_chain_do {
                        st.restore_outer_surviving(None);
                        st.discard_prev_is_dot = false;
                        st.type_mode = TypeMode::Value;
                    } else {
                        let (is_type_delim, block_kind) = match st.type_mode {
                            TypeMode::TypeDeclBody => (true, BlockKind::TypeAdt),
                            TypeMode::TraitHeader => (false, BlockKind::Trait),
                            TypeMode::ImplHeader => (false, BlockKind::Normal),
                            _ => {
                                let owners =
                                    active_do_owners(&mut root_do_owners, &mut delim_stack);
                                let bk = consume_do_owner(&mut ctx, idx, owners);
                                (false, bk)
                            }
                        };
                        delim_stack.push(OpenDelim {
                            delim: Delim::DoEnd,
                            close_indent: st.current_line_indent,
                            inner_indent: st.current_line_indent + 1,
                            is_type_delim,
                            is_record_decl_body: false,
                            was_discarded: false,
                            outer_discard_skip_until: st.discard_skip_until,
                            outer_type_mode: TypeMode::Value,
                            outer_stmt_start_idx: st.stmt_start_idx,
                            outer_prev_stmt: st.prev_stmt,
                            outer_last_surviving: st.save_outer_surviving(),
                            outer_discard_prev_is_dot: st.discard_prev_is_dot,
                            block_kind,
                            else_tracker: DoEndElseTracker::default(),
                            pending_do_owners: FmtDoOwnerStack::default(),
                        });
                        st.discard_prev_is_dot = false;
                        st.stmt_start_idx = None;
                        st.prev_stmt = None;
                        st.restore_outer_surviving(None);
                        st.type_mode = TypeMode::Value;
                    }
                }
            }
            _ if !prev_surv_is_dot && is_end_close_token(tokens, idx, &delim_stack) => {
                cur_tok_was_end_close = true;
                format_close_delim(&mut ctx, &mut delim_stack, &mut root_do_owners, &mut st);
            }
            _ => {
                if !is_discarded {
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
                        if st.discard_depth == 0
                            && st.line_surv_count == 2
                            && matches!(&tok.token, Token::Iden(w) if w == "multi")
                        {
                            if let (Some(name_idx), Some(colon_idx)) =
                                (st.line_surv_0, st.line_surv_1)
                            {
                                if let Some(detected) = detect_multi_header(
                                    &mut ctx,
                                    name_idx,
                                    colon_idx,
                                    idx,
                                    &delim_stack,
                                    st.current_line_indent,
                                ) {
                                    st.active_multi = Some(detected);
                                    st.type_mode = TypeMode::Value;
                                }
                            }
                        }
                        if st.type_mode == TypeMode::Value {
                            let enclosing_delim = delim_stack.last().map(|d| d.delim.clone());
                            let prev_allows_cb = fmt_prev_allows_cond_bind(tokens, &st);
                            let owners = active_do_owners(&mut root_do_owners, &mut delim_stack);
                            update_do_owners_for_token(
                                &mut ctx,
                                idx,
                                enclosing_delim.as_ref(),
                                is_else_chain_head,
                                prev_surv_is_dot,
                                prev_allows_cb,
                                owners,
                            );
                        }
                    }
                    if let Some(d) = delim_stack.last_mut() {
                        if d.delim == Delim::DoEnd {
                            d.else_tracker
                                .on_token(&tok.token, prev_surv_is_dot, next_is_field_op);
                        }
                    }
                }
            }
        }
        if idx >= st.discard_skip_until {
            st.prev_tok_was_do_open = cur_tok_was_do_open;
            st.prev_tok_was_open = matches!(tok.token, Token::Open(_));
        }
        let is_surviving = st.discard_depth == 0 && !is_discarded && idx >= st.discard_skip_until;
        if is_surviving {
            if st.line_surv_count == 0 {
                st.line_surv_0 = Some(idx);
            } else if st.line_surv_count == 1 {
                st.line_surv_1 = Some(idx);
            }
            st.line_surv_count += 1;
        }

        if let Some(ref mut m) = st.active_multi {
            if is_surviving
                && delim_stack.len() == m.decl_depth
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
        st.last_tok_out_end = out.len();
        if !is_discarded
            && idx >= st.discard_skip_until
            && !matches!(tok.token, Token::Open(_) | Token::Close(_))
            && !cur_tok_was_do_open
            && !cur_tok_was_end_close
        {
            st.discard_prev_is_dot = matches!(&tok.token, Token::Op(op, _) if op == ".");
        }
        if is_surviving && !matches!(tok.token, Token::Open(_)) && !cur_tok_was_do_open {
            let is_entry_start = st.last_surviving_on_line.is_none_or(|p| {
                matches!(&tokens[p].token, Token::Op(op, _) if op == ",")
            });
            st.last_surviving_was_curly_entry_lit = delim_stack
                .last()
                .is_some_and(|d| matches!(d.delim, Delim::Curly))
                && is_entry_start
                && matches!(tok.token, Token::Lit(_));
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
    if !st.semi_inserts.is_empty() {
        st.semi_inserts.sort_unstable();
        st.semi_inserts.dedup();
        out = splice_semicolons(out, &st.semi_inserts);
    }
    out
}

fn splice_semicolons(out: String, positions: &[usize]) -> String {
    let mut spliced = String::with_capacity(out.len() + positions.len());
    let mut prev = 0usize;
    for &pos in positions {
        let clamped = pos.min(out.len());
        if clamped >= prev {
            spliced.push_str(&out[prev..clamped]);
            spliced.push(';');
            prev = clamped;
        }
    }
    spliced.push_str(&out[prev..]);
    spliced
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

fn raw_cond_bind_next_disqualifies(lctx: &mut RawLookaheadCtx<'_>, kw_idx: usize) -> bool {
    let p1 = skip_raw_discards(lctx, kw_idx + 1);
    let Some(t1) = lctx.tokens.get(p1) else {
        return true;
    };
    match &t1.token {
        Token::Op(op, _) if op == "," || op == "->" => true,
        Token::Iden(w) if w == "where" || w == "if" => {
            let p2 = skip_raw_discards(lctx, p1 + 1);
            !lctx
                .tokens
                .get(p2)
                .is_some_and(|t2| matches!(&t2.token, Token::Op(op, _) if op == "=" || op == "::"))
        }
        _ => false,
    }
}

/// Finds the exact matching top-level `=` (and optional `if`/`where` guard
/// keyword index) for an `if-let`/`when-match` keyword at `kw_idx` within its
/// enclosing delimiter scope, handling `:: T -> U` type annotations,
/// multi-token/curried/thunk pipe lambdas inside guards, and O(N) memoization
/// across nested `if-let`/`when-match` forms.
fn raw_find_bind_eq_idx(
    ctx: &mut FmtScanCtx<'_>,
    kw_idx: usize,
    enclosing_in_curly: bool,
    in_hard_comma: bool,
) -> Option<(usize, Option<usize>)> {
    if let Some(&cached) = ctx.caches.raw_bind_eq_match.get(&kw_idx) {
        return cached;
    }
    ctx.caches.ensure_open_to_close(ctx.src, ctx.tokens);
    let map = ctx.caches.open_to_close.as_ref().unwrap();
    let mut lctx = RawLookaheadCtx {
        src: ctx.src,
        tokens: ctx.tokens,
        open_to_close: Some(map),
        discard_end: &mut ctx.caches.raw_discard_end,
        next_is_bar: &mut ctx.caches.raw_next_is_bar,
        do_block_end: &mut ctx.caches.raw_do_block_end,
        following_do: &mut ctx.caches.raw_following_do,
        follow_from_clean: &mut ctx.caches.raw_follow_from_clean,
        follow_hard_false: &mut ctx.caches.raw_follow_hard_false,
        delim_end: &mut ctx.caches.raw_delim_end,
        handle_with_end: &mut ctx.caches.raw_handle_with_end,
        bind_eq_end: &mut ctx.caches.raw_bind_eq_end,
    };
    if raw_cond_bind_next_disqualifies(&mut lctx, kw_idx) {
        ctx.caches.raw_bind_eq_match.insert(kw_idx, None);
        return None;
    }
    struct RawBindFrame {
        open_kw: usize,
        guard_kw: Option<usize>,
        in_type_ann: bool,
        in_pipe_guard: bool,
    }
    let mut stack = vec![RawBindFrame {
        open_kw: kw_idx,
        guard_kw: None,
        in_type_ann: false,
        in_pipe_guard: false,
    }];
    let tokens = lctx.tokens;
    let src = lctx.src;
    let mut p = kw_idx + 1;
    let mut last_surv: Option<usize> = Some(kw_idx);
    let mut last_surv_was_after_dot = false;
    let mut last_surv_was_curly_entry_lit = false;
    let mut saw_nl = false;
    let mut finished_matches: Vec<(usize, BindEqMatch)> = Vec::new();
    let mut result = None;

    while p < tokens.len() {
        if p > 0
            && tokens[p - 1].end <= tokens[p].start
            && src[tokens[p - 1].end..tokens[p].start].contains('\n')
        {
            saw_nl = true;
        }
        if matches!(tokens[p].token, Token::Discard) {
            let (next_p, _) = skip_raw_tokens_discard_with_sep_cached(&mut lctx, p);
            if next_p <= p {
                break;
            }
            p = next_p;
            continue;
        }
        if saw_nl {
            saw_nl = false;
            if let Some(prev_idx) = last_surv {
                if !newline_continues_stmt(
                    &tokens[prev_idx],
                    false,
                    last_surv_was_after_dot,
                    &tokens[p],
                    tokens.get(p + 1),
                    enclosing_in_curly,
                    false,
                ) {
                    break;
                }
            }
        }
        let prev_is_dot = last_surv
            .is_some_and(|pi| matches!(&tokens[pi].token, Token::Op(op, _) if op == "."));
        let next_is_field_op = tokens
            .get(p + 1)
            .is_some_and(|n| matches!(&n.token, Token::Op(op, _) if op == "=" || op == "::"));

        match &tokens[p].token {
            Token::Semi | Token::Close(_) => break,
            Token::Open(_) => {
                if let Some(top) = stack.last_mut() {
                    if matches!(&tokens[p].token, Token::Open(Delim::DoEnd)) {
                        top.in_type_ann = false;
                    }
                }
                if let Some(&close_idx) = map.get(&p) {
                    last_surv = Some(close_idx);
                    last_surv_was_after_dot = false;
                    last_surv_was_curly_entry_lit = false;
                    p = close_idx + 1;
                } else {
                    break;
                }
                continue;
            }
            _ if !prev_is_dot && is_do_open_with_curly(tokens, p, enclosing_in_curly) => {
                if let Some(top) = stack.last_mut() {
                    top.in_type_ann = false;
                }
                if let Some(&close_idx) = map.get(&p) {
                    last_surv = Some(close_idx);
                    last_surv_was_after_dot = false;
                    last_surv_was_curly_entry_lit = false;
                    p = close_idx + 1;
                } else {
                    break;
                }
                continue;
            }
            _ if !prev_is_dot && is_end_close_with_curly(tokens, p, enclosing_in_curly) => break,
            Token::Op(op, _) => {
                match op.as_str() {
                    "=" => {
                        if let Some(frame) = stack.pop() {
                            finished_matches.push((frame.open_kw, Some((p, frame.guard_kw))));
                            if stack.is_empty() {
                                result = Some((p, frame.guard_kw));
                                break;
                            }
                        }
                    }
                    "::" => {
                        if let Some(top) = stack.last_mut() {
                            top.in_type_ann = true;
                        }
                    }
                    "," => {
                        if in_hard_comma
                            && stack.last().is_some_and(|top| top.guard_kw.is_some())
                        {
                            break;
                        }
                        if let Some(top) = stack.last_mut() {
                            top.in_type_ann = false;
                        }
                    }
                    "|>" | "|?>" => {
                        if let Some(top) = stack.last_mut() {
                            top.in_type_ann = false;
                            if top.guard_kw.is_some() {
                                top.in_pipe_guard = true;
                            }
                        }
                    }
                    "->" => {
                        let keep = stack
                            .last()
                            .is_some_and(|top| top.in_type_ann || top.in_pipe_guard);
                        if !keep {
                            if let Some(frame) = stack.pop() {
                                finished_matches.push((frame.open_kw, None));
                                if stack.is_empty() {
                                    break;
                                }
                            }
                        }
                    }
                    _ => {}
                }
                last_surv = Some(p);
                last_surv_was_after_dot = prev_is_dot;
                last_surv_was_curly_entry_lit = false;
                p += 1;
            }
            Token::Iden(w) => {
                if !prev_is_dot && !next_is_field_op {
                    match w.as_str() {
                        "if-let" | "when-match" => {
                            let prev_allows_cb = !in_hard_comma
                                || last_surv.is_none_or(|pi| {
                                    !last_surv_was_after_dot
                                        && match &tokens[pi].token {
                                            Token::Op(op, _) => matches!(
                                                op.as_str(),
                                                "=" | ":="
                                                    | "->"
                                                    | "=>"
                                                    | "::"
                                                    | ","
                                                    | ".."
                                                    | "|>"
                                                    | "|?>"
                                            ),
                                            Token::Iden(kw) => matches!(
                                                kw.as_str(),
                                                "do" | "else" | "defer" | "if" | "match" | "where"
                                            ),
                                            Token::Lit(_) => last_surv_was_curly_entry_lit,
                                            _ => false,
                                        }
                                });
                            if prev_allows_cb && !raw_cond_bind_next_disqualifies(&mut lctx, p) {
                                if let Some(top) = stack.last_mut() {
                                    top.in_type_ann = false;
                                }
                                stack.push(RawBindFrame {
                                    open_kw: p,
                                    guard_kw: None,
                                    in_type_ann: false,
                                    in_pipe_guard: false,
                                });
                            }
                        }
                        "if" | "where" => {
                            if let Some(top) = stack.last_mut() {
                                top.in_type_ann = false;
                                if top.guard_kw.is_none() && p > top.open_kw + 1 {
                                    top.guard_kw = Some(p);
                                }
                            }
                        }
                        "else" => {
                            if let Some(top) = stack.last_mut() {
                                top.in_type_ann = false;
                            }
                        }
                        _ => {}
                    }
                }
                last_surv = Some(p);
                last_surv_was_after_dot = prev_is_dot;
                last_surv_was_curly_entry_lit = false;
                p += 1;
            }
            _ => {
                last_surv_was_curly_entry_lit = enclosing_in_curly
                    && matches!(tokens[p].token, Token::Lit(_))
                    && last_surv
                        .is_none_or(|pi| matches!(&tokens[pi].token, Token::Op(op, _) if op == ","));
                last_surv = Some(p);
                last_surv_was_after_dot = prev_is_dot;
                p += 1;
            }
        }
    }
    for (k, v) in finished_matches {
        ctx.caches.raw_bind_eq_match.insert(k, v);
    }
    for frame in stack {
        ctx.caches.raw_bind_eq_match.insert(frame.open_kw, None);
    }
    result
}

fn fmt_prev_allows_cond_bind(tokens: &[RawToken<'_>], st: &FmtLineState<'_>) -> bool {
    let Some(p) = st.last_surviving_on_line else {
        return true;
    };
    if st.last_surviving_was_do_open {
        return true;
    }
    if st.last_surviving_was_after_dot {
        return false;
    }
    match &tokens[p].token {
        Token::Op(op, _) => matches!(
            op.as_str(),
            "=" | ":=" | "->" | "=>" | "::" | "," | ".." | "|>" | "|?>"
        ),
        Token::Iden(kw) => matches!(
            kw.as_str(),
            "do" | "else" | "defer" | "if" | "match" | "where"
        ),
        Token::Lit(_) => st.last_surviving_was_curly_entry_lit,
        _ => false,
    }
}

fn update_do_owners_for_token(
    ctx: &mut FmtScanCtx<'_>,
    idx: usize,
    enclosing_delim: Option<&Delim>,
    is_else_chain_head: bool,
    prev_is_dot: bool,
    prev_allows_cond_bind: bool,
    stack: &mut FmtDoOwnerStack,
) {
    let tokens = ctx.tokens;
    let enclosing_in_curly = matches!(enclosing_delim, Some(Delim::Curly));
    let in_hard_comma = matches!(
        enclosing_delim,
        Some(Delim::Square | Delim::Set | Delim::Curly)
    );
    let next_is_field_op = tokens
        .get(idx + 1)
        .is_some_and(|n| matches!(&n.token, Token::Op(op, _) if op == "=" || op == "::"));
    match &tokens[idx].token {
        Token::Label(_) | Token::Lit(_) | Token::Placeholder(_) => {
            do_owners_on_nested_group_complete(stack)
        }
        Token::Op(op, _) => {
            if op == ","
                && in_hard_comma
                && !matches!(
                    stack.owners.last(),
                    Some(FmtDoOwner::BindBeforeEq { eq_idx, .. }) if idx < *eq_idx
                )
            {
                stack.owners.clear();
                stack.handle_before_with_indices.clear();
            } else if op == "=" {
                if let Some(pos) = stack
                    .owners
                    .iter()
                    .rposition(|o| matches!(o, FmtDoOwner::BindBeforeEq { eq_idx, .. } if *eq_idx == idx))
                {
                    let FmtDoOwner::BindBeforeEq { absorbed, .. } = stack.owners[pos] else {
                        unreachable!();
                    };
                    stack.owners.truncate(pos);
                    while stack
                        .handle_before_with_indices
                        .last()
                        .is_some_and(|&h| h >= pos)
                    {
                        stack.handle_before_with_indices.pop();
                    }
                    if !absorbed {
                        stack.owners.push(FmtDoOwner::ExpectNormalDo {
                            needs_expr: true,
                            has_expr: false,
                            prev_is_op: true,
                            is_optional_pipe: false,
                        });
                    }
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
                    if let Some(pos) = stack.handle_before_with_indices.pop() {
                        stack.owners.truncate(pos + 1);
                        *stack.owners.last_mut().unwrap() = FmtDoOwner::ImmediateMatch;
                    }
                }
                "handler" | "on-restart" | "on-raise" | "on-warn" | "on-effect" => {
                    stack.owners.push(FmtDoOwner::ImmediateMatch);
                }
                "cond" => {
                    let (do_idx, had_sep) = next_surv_and_sep_in_ctx(ctx, idx + 1);
                    let next_is_same_line_do_bar = !had_sep
                        && do_idx < tokens.len()
                        && is_do_open_with_curly(tokens, do_idx, enclosing_in_curly)
                        && raw_tokens_next_is_bar(ctx.src, tokens, do_idx, &mut ctx.caches);
                    let is_cond_form = next_is_same_line_do_bar
                        && match stack.owners.last() {
                            Some(FmtDoOwner::ImmediateMatch) => false,
                            Some(
                                FmtDoOwner::Match { .. }
                                | FmtDoOwner::ExpectNormalDo {
                                    is_optional_pipe: true,
                                    ..
                                },
                            ) => ctx.cond_do_is_form(do_idx),
                            _ => true,
                        };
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
                    let pos = stack.owners.len();
                    stack.owners.push(FmtDoOwner::HandleBeforeWith);
                    stack.handle_before_with_indices.push(pos);
                }
                "if-let" | "when-match" => {
                    if !in_hard_comma || prev_allows_cond_bind {
                        if let Some((eq_idx, guard_kw_idx)) =
                            raw_find_bind_eq_idx(ctx, idx, enclosing_in_curly, in_hard_comma)
                        {
                            stack.owners.push(FmtDoOwner::BindBeforeEq {
                                eq_idx,
                                guard_kw_idx,
                                absorbed: is_else_chain_head,
                            });
                        } else {
                            do_owners_on_nested_group_complete(stack);
                        }
                    }
                }
                "if" => {
                    if !is_else_chain_head {
                        let is_bind_guard = matches!(
                            stack.owners.last(),
                            Some(FmtDoOwner::BindBeforeEq {
                                guard_kw_idx: Some(g),
                                ..
                            }) if *g == idx
                        );
                        if !is_bind_guard {
                            stack.owners.push(FmtDoOwner::ExpectNormalDo {
                                needs_expr: true,
                                has_expr: false,
                                prev_is_op: true,
                                is_optional_pipe: false,
                            });
                        }
                    }
                }
                "when-pipe" | "some-pipe" => {
                    stack.owners.push(FmtDoOwner::ExpectNormalDo {
                        needs_expr: true,
                        has_expr: false,
                        prev_is_op: true,
                        is_optional_pipe: true,
                    });
                }
                "module" => {
                    stack.owners.push(FmtDoOwner::ExpectNormalDo {
                        needs_expr: false,
                        has_expr: false,
                        prev_is_op: false,
                        is_optional_pipe: false,
                    });
                }
                "grammar" => {
                    let gb = raw_grammar_header_do_idx(tokens, idx, enclosing_in_curly);
                    let pushes_grammar = gb.is_some_and(|g| {
                        ctx.caches.ensure_open_to_close(ctx.src, tokens);
                        let eligible = {
                            let map = ctx.caches.open_to_close.as_ref().unwrap();
                            let mut lctx = RawLookaheadCtx {
                                src: ctx.src,
                                tokens,
                                open_to_close: Some(map),
                                discard_end: &mut ctx.caches.raw_discard_end,
                                next_is_bar: &mut ctx.caches.raw_next_is_bar,
                                do_block_end: &mut ctx.caches.raw_do_block_end,
                                following_do: &mut ctx.caches.raw_following_do,
                                follow_from_clean: &mut ctx.caches.raw_follow_from_clean,
                                follow_hard_false: &mut ctx.caches.raw_follow_hard_false,
                                delim_end: &mut ctx.caches.raw_delim_end,
                                handle_with_end: &mut ctx.caches.raw_handle_with_end,
                                bind_eq_end: &mut ctx.caches.raw_bind_eq_end,
                            };
                            raw_do_block_eligible_grammar_cached(&mut lctx, g)
                        };
                        if !eligible {
                            return false;
                        }
                        let completes_enclosing = matches!(
                            stack.owners.last(),
                            Some(FmtDoOwner::ExpectNormalDo {
                                needs_expr: true,
                                ..
                            })
                        ) && !ctx.grammar_do_is_form(g);
                        !completes_enclosing
                    });
                    if pushes_grammar {
                        stack.owners.push(FmtDoOwner::ExpectNormalDo {
                            needs_expr: false,
                            has_expr: false,
                            prev_is_op: false,
                            is_optional_pipe: false,
                        });
                    } else {
                        do_owners_on_nested_group_complete(stack);
                    }
                }
                "actions" => {
                    if raw_actions_header_has_for_in_ctx(ctx, idx, enclosing_in_curly) {
                        stack.owners.push(FmtDoOwner::ExpectNormalDo {
                            needs_expr: false,
                            has_expr: false,
                            prev_is_op: false,
                            is_optional_pipe: false,
                        });
                    } else {
                        do_owners_on_nested_group_complete(stack);
                    }
                }
                "where" | "and" | "or" | "mod" | "rem" | "quote" | "comment" | "defer"
                | "raise" | "warn" => {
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
    discard_end: &'a mut HashMap<usize, (usize, bool)>,
    next_is_bar: &'a mut HashMap<usize, bool>,
    do_block_end: &'a mut HashMap<usize, Option<DoBlockInfo>>,
    following_do: &'a mut HashMap<usize, bool>,
    follow_from_clean: &'a mut HashMap<usize, CleanFollowVerdict>,
    follow_hard_false: &'a mut HashMap<usize, u8>,
    delim_end: &'a mut HashMap<usize, usize>,
    handle_with_end: &'a mut HashMap<usize, usize>,
    bind_eq_end: &'a mut HashMap<usize, (usize, bool)>,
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
    saw_sep: bool,
}

enum RawGroupEntry {
    DoEnd {
        do_idx: usize,
        tracker: DoEndElseTracker,
        grammar_track: GrammarBodyTrack,
        last_surv_idx: Option<usize>,
        last_surv_was_after_dot: bool,
        last_raw_idx: Option<usize>,
        saw_non_discard_nl: bool,
    },
    Other {
        open_idx: usize,
        delim: Delim,
        prev_is_dot: bool,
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
    Bar { do_idx: usize },
    GrammarCheck { do_idx: usize, next_is_bar: bool },
    Follow { do_idx: usize, next_is_bar: bool },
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
    WaitSkipDo {
        do_idx: usize,
        grammar_action: WaitGrammarAction,
    },
}

struct RawFollowFrame {
    do_idx: usize,
    phase: RawFollowPhase,
    p: usize,
    owners: FollowOwnerState,
    prev_is_op: bool,
    last_surv_idx: Option<usize>,
    last_surv_was_after_dot: bool,
    last_raw_idx: Option<usize>,
    saw_non_discard_nl: bool,
    visited_clean: Vec<CleanCheckpoint>,
    visited_suffix: Vec<SuffixCheckpoint>,
    saw_soft_stop: bool,
}

enum RawLookFrame {
    GroupScan(Box<RawGroupScanFrame>),
    BarQuery { do_idx: usize, p: usize },
    FollowDo(Box<RawFollowFrame>),
}

enum RawLookVal {
    Discard(usize, bool),
    Bool(bool),
    DoEnd(Option<DoBlockInfo>),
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
                saw_sep: false,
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
            grammar_track: GrammarBodyTrack::default(),
            last_surv_idx: None,
            last_surv_was_after_dot: false,
            last_raw_idx: Some(do_idx),
            saw_non_discard_nl: false,
        }],
        pending: None,
    }))
}

fn new_raw_follow_frame(do_idx: usize) -> RawLookFrame {
    RawLookFrame::FollowDo(Box::new(RawFollowFrame {
        do_idx,
        phase: RawFollowPhase::WaitBlockEnd,
        p: do_idx + 1,
        owners: FollowOwnerState::default(),
        prev_is_op: false,
        last_surv_idx: None,
        last_surv_was_after_dot: false,
        last_raw_idx: None,
        saw_non_discard_nl: false,
        visited_clean: Vec::new(),
        visited_suffix: Vec::new(),
        saw_soft_stop: false,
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

fn pop_raw_discard_frame(
    ctx: &mut RawLookaheadCtx<'_>,
    frame: &mut RawGroupScanFrame,
) -> Option<(usize, bool)> {
    let RawScanMode::Discard {
        ref mut discard_stack,
        ..
    } = frame.mode
    else {
        return None;
    };
    let done = discard_stack.pop()?;
    ctx.discard_end
        .insert(done.start_idx, (frame.p, done.saw_sep));
    if let Some(parent) = discard_stack.last_mut() {
        if parent.base_depth == done.base_depth {
            parent.saw_sep |= done.saw_sep;
        } else if done.saw_sep {
            if let Some(RawGroupEntry::DoEnd { tracker, .. }) = frame.group_stack.last_mut() {
                tracker.on_sep();
            }
        }
    }
    if discard_stack.is_empty() {
        Some((frame.p, done.saw_sep))
    } else {
        None
    }
}

fn complete_one_raw_discard(
    ctx: &mut RawLookaheadCtx<'_>,
    frame: &mut RawGroupScanFrame,
) -> Option<(usize, bool)> {
    frame.p = skip_raw_tokens_tight_fields(ctx.tokens, frame.p);
    pop_raw_discard_frame(ctx, frame)
}

fn step_raw_discard_base(
    ctx: &mut RawLookaheadCtx<'_>,
    frame: &mut RawGroupScanFrame,
) -> Option<(usize, bool)> {
    if !matches!(frame.mode, RawScanMode::Discard { .. }) {
        return None;
    }
    let cur_p = frame.p;
    if cur_p > 0
        && ctx.tokens[cur_p - 1].end <= ctx.tokens[cur_p].start
        && ctx.src[ctx.tokens[cur_p - 1].end..ctx.tokens[cur_p].start].contains('\n')
    {
        if let RawScanMode::Discard { discard_stack, .. } = &mut frame.mode {
            if let Some(top) = discard_stack.last_mut() {
                top.saw_sep = true;
            }
        }
    }
    match &ctx.tokens[cur_p].token {
        Token::Discard => {
            if let Some(&(cached_end, saw_sep)) = ctx.discard_end.get(&cur_p) {
                if cached_end > cur_p {
                    if saw_sep {
                        if let RawScanMode::Discard { discard_stack, .. } = &mut frame.mode {
                            if let Some(top) = discard_stack.last_mut() {
                                top.saw_sep = true;
                            }
                        }
                    }
                    frame.p = cached_end;
                    return None;
                }
            }
            let base_depth = frame.group_stack.len();
            if let RawScanMode::Discard { discard_stack, .. } = &mut frame.mode {
                discard_stack.push(RawDiscardFrame {
                    start_idx: cur_p,
                    base_depth,
                    saw_sep: false,
                });
            }
            frame.p += 1;
        }
        Token::Close(_) | Token::Semi => {
            return pop_raw_discard_frame(ctx, frame);
        }
        Token::Iden(s) if s == "end" => {
            return pop_raw_discard_frame(ctx, frame);
        }
        Token::Open(d) => {
            if let Some(after_close) = ctx.cached_delim_after(cur_p) {
                frame.p = after_close;
                return complete_one_raw_discard(ctx, frame);
            }
            if *d == Delim::DoEnd {
                if let Some(&cached) = ctx.do_block_end.get(&cur_p) {
                    frame.p = cached.map_or(ctx.tokens.len(), |info| info.end);
                    return complete_one_raw_discard(ctx, frame);
                }
                frame.group_stack.push(RawGroupEntry::DoEnd {
                    do_idx: cur_p,
                    tracker: DoEndElseTracker::default(),
                    grammar_track: GrammarBodyTrack::default(),
                    last_surv_idx: None,
                    last_surv_was_after_dot: false,
                    last_raw_idx: Some(cur_p),
                    saw_non_discard_nl: false,
                });
            } else {
                frame.group_stack.push(RawGroupEntry::Other {
                    open_idx: cur_p,
                    delim: d.clone(),
                    prev_is_dot: false,
                });
            }
            frame.p += 1;
        }
        Token::Iden(s) if s == "do" => {
            if let Some(close_idx) = ctx.open_to_close.and_then(|m| m.get(&cur_p).copied()) {
                frame.p = close_idx + 1;
                return complete_one_raw_discard(ctx, frame);
            }
            if let Some(&cached) = ctx.do_block_end.get(&cur_p) {
                frame.p = cached.map_or(ctx.tokens.len(), |info| info.end);
                return complete_one_raw_discard(ctx, frame);
            }
            frame.group_stack.push(RawGroupEntry::DoEnd {
                do_idx: cur_p,
                tracker: DoEndElseTracker::default(),
                grammar_track: GrammarBodyTrack::default(),
                last_surv_idx: None,
                last_surv_was_after_dot: false,
                last_raw_idx: Some(cur_p),
                saw_non_discard_nl: false,
            });
            frame.p += 1;
        }
        Token::Op(op, sp)
            if (matches!(op.as_str(), "-" | "+" | "." | "..") && sp.is_prefix()) || op == "@" =>
        {
            if op == "." {
                frame.p += 1;
                if frame.p < ctx.tokens.len()
                    && ctx.tokens[cur_p].end <= ctx.tokens[frame.p].start
                    && ctx.src[ctx.tokens[cur_p].end..ctx.tokens[frame.p].start].contains('\n')
                {
                    if let RawScanMode::Discard { discard_stack, .. } = &mut frame.mode {
                        if let Some(top) = discard_stack.last_mut() {
                            top.saw_sep = true;
                        }
                    }
                }
                let valid = ctx.tokens.get(frame.p).is_some_and(|t| {
                    matches!(&t.token, Token::Iden(_) | Token::Label(_))
                        || matches!(
                            &t.token,
                            Token::Lit(crate::common::Lit::Integer(n)) if *n >= 0
                        )
                });
                if !valid {
                    return pop_raw_discard_frame(ctx, frame);
                }
                frame.p += 1;
                return complete_one_raw_discard(ctx, frame);
            } else if op == "@"
                && ctx
                    .tokens
                    .get(cur_p + 1)
                    .is_some_and(|t| matches!(&t.token, Token::Iden(s) if s == "pub"))
                && ctx.tokens[cur_p].end <= ctx.tokens[cur_p + 1].start
                && !ctx.src[ctx.tokens[cur_p].end..ctx.tokens[cur_p + 1].start].contains('\n')
            {
                frame.p += 2;
                if ctx
                    .tokens
                    .get(frame.p)
                    .is_some_and(|t| matches!(t.token, Token::Open(Delim::Curly)))
                    && ctx.tokens[cur_p + 1].end <= ctx.tokens[frame.p].start
                    && !ctx.src[ctx.tokens[cur_p + 1].end..ctx.tokens[frame.p].start]
                        .contains('\n')
                {
                    if let Some(after_close) = ctx.cached_delim_after(frame.p) {
                        frame.p = after_close;
                        return complete_one_raw_discard(ctx, frame);
                    }
                    let open_idx = frame.p;
                    frame.group_stack.push(RawGroupEntry::Other {
                        open_idx,
                        delim: Delim::Curly,
                        prev_is_dot: false,
                    });
                    frame.p += 1;
                }
            } else {
                frame.p += 1;
            }
        }
        Token::Label(_)
            if ctx
                .tokens
                .get(cur_p + 1)
                .is_some_and(|t| matches!(t.token, Token::Open(Delim::Curly)))
                && ctx.tokens[cur_p].end <= ctx.tokens[cur_p + 1].start
                && !ctx.src[ctx.tokens[cur_p].end..ctx.tokens[cur_p + 1].start].contains('\n') =>
        {
            let open_idx = cur_p + 1;
            if let Some(after_close) = ctx.cached_delim_after(open_idx) {
                frame.p = after_close;
                return complete_one_raw_discard(ctx, frame);
            }
            frame.group_stack.push(RawGroupEntry::Other {
                open_idx,
                delim: Delim::Curly,
                prev_is_dot: false,
            });
            frame.p = open_idx + 1;
        }
        _ => {
            frame.p += 1;
            return complete_one_raw_discard(ctx, frame);
        }
    }
    None
}

#[inline]
fn raw_do_track_nl_sep(
    tokens: &[RawToken<'_>],
    entry: &mut RawGroupEntry,
    p: usize,
) {
    if let RawGroupEntry::DoEnd {
        grammar_track,
        last_surv_idx: Some(prev_idx),
        last_surv_was_after_dot,
        saw_non_discard_nl,
        ..
    } = entry
    {
        if *saw_non_discard_nl {
            let prev = &tokens[*prev_idx];
            let curr = &tokens[p];
            if !newline_continues_stmt(
                prev,
                false,
                *last_surv_was_after_dot,
                curr,
                tokens.get(p + 1),
                false,
                false,
            ) {
                grammar_track.on_stmt_sep();
            }
            *saw_non_discard_nl = false;
        }
    }
}

fn finish_raw_group_pop(
    ctx: &mut RawLookaheadCtx<'_>,
    frame: &mut RawGroupScanFrame,
    popped: RawGroupEntry,
) -> Option<RawLookVal> {
    match popped {
        RawGroupEntry::DoEnd {
            do_idx,
            grammar_track,
            ..
        } => {
            let info = grammar_track.into_info(frame.p);
            ctx.do_block_end.insert(do_idx, Some(info));
            if matches!(frame.mode, RawScanMode::DoBlock { .. }) && frame.group_stack.is_empty() {
                return Some(RawLookVal::DoEnd(Some(info)));
            }
        }
        RawGroupEntry::Other { open_idx, .. } => {
            ctx.delim_end.insert(open_idx, frame.p);
        }
    }
    let at_discard_base = match &frame.mode {
        RawScanMode::Discard { discard_stack, .. } => discard_stack
            .last()
            .is_some_and(|d| d.base_depth == frame.group_stack.len()),
        RawScanMode::DoBlock { .. } => false,
    };
    if at_discard_base {
        if let Some((end_p, saw_sep)) = complete_one_raw_discard(ctx, frame) {
            return Some(RawLookVal::Discard(end_p, saw_sep));
        }
        return None;
    }
    match frame.group_stack.last_mut() {
        Some(RawGroupEntry::DoEnd {
            tracker,
            grammar_track,
            last_surv_idx,
            last_surv_was_after_dot,
            last_raw_idx,
            saw_non_discard_nl,
            ..
        }) => {
            tracker.on_nested_group_complete();
            grammar_track.on_other_token();
            *last_surv_idx = frame.p.checked_sub(1);
            *last_surv_was_after_dot = false;
            *last_raw_idx = frame.p.checked_sub(1);
            *saw_non_discard_nl = false;
        }
        Some(RawGroupEntry::Other { prev_is_dot, .. }) => {
            *prev_is_dot = false;
        }
        None => {}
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
                Some(info) => {
                    frame.p = info.end;
                    if let Some(mut popped) = frame.group_stack.pop() {
                        if let RawGroupEntry::DoEnd {
                            ref mut grammar_track,
                            ..
                        } = popped
                        {
                            grammar_track.has_top_level_else |= info.has_else;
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
        if let Some(RawGroupEntry::DoEnd {
            last_surv_idx,
            last_surv_was_after_dot,
            last_raw_idx,
            saw_non_discard_nl,
            ..
        }) = frame.group_stack.last_mut()
        {
            *last_surv_idx = None;
            *last_surv_was_after_dot = false;
            *last_raw_idx = Some(do_idx);
            *saw_non_discard_nl = false;
        }
        frame.p = do_idx + 1;
        return None;
    }
    if let Some(top) = frame.group_stack.last_mut() {
        raw_do_track_nl_sep(ctx.tokens, top, do_idx);
    }
    if let Some(close_idx) = ctx.open_to_close.and_then(|m| m.get(&do_idx).copied()) {
        if let Some(RawGroupEntry::DoEnd {
            tracker,
            grammar_track,
            last_surv_idx,
            last_surv_was_after_dot,
            last_raw_idx,
            saw_non_discard_nl,
            ..
        }) = frame.group_stack.last_mut()
        {
            tracker.on_nested_group_complete();
            grammar_track.on_other_token();
            *last_surv_idx = Some(close_idx);
            *last_surv_was_after_dot = false;
            *last_raw_idx = Some(close_idx);
            *saw_non_discard_nl = false;
        }
        frame.p = close_idx + 1;
        return None;
    }
    if let Some(&cached) = ctx.do_block_end.get(&do_idx) {
        match cached {
            Some(info) => {
                if let Some(RawGroupEntry::DoEnd {
                    tracker,
                    grammar_track,
                    last_surv_idx,
                    last_surv_was_after_dot,
                    last_raw_idx,
                    saw_non_discard_nl,
                    ..
                }) = frame.group_stack.last_mut()
                {
                    tracker.on_nested_group_complete();
                    grammar_track.on_other_token();
                    *last_surv_idx = info.end.checked_sub(1);
                    *last_surv_was_after_dot = false;
                    *last_raw_idx = info.end.checked_sub(1);
                    *saw_non_discard_nl = false;
                }
                frame.p = info.end;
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
        grammar_track: GrammarBodyTrack::default(),
        last_surv_idx: None,
        last_surv_was_after_dot: false,
        last_raw_idx: Some(do_idx),
        saw_non_discard_nl: false,
    });
    frame.p = do_idx + 1;
    None
}

fn step_raw_do_after_grammar(
    ctx: &mut RawLookaheadCtx<'_>,
    frame: &mut RawGroupScanFrame,
    do_idx: usize,
    next_is_bar: bool,
) -> Option<RawStepAction> {
    let needs_follow = raw_group_top_tracker_mut(&mut frame.group_stack)
        .is_some_and(|tr| tr.needs_following_do_lookahead(next_is_bar));
    let has_follow = if needs_follow {
        if let Some(&cached) = ctx.following_do.get(&do_idx) {
            cached
        } else {
            frame.pending = Some(PendingRawSub::Follow {
                do_idx,
                next_is_bar,
            });
            return Some(RawStepAction::Push(new_raw_follow_frame(do_idx)));
        }
    } else {
        false
    };
    apply_raw_do_decision(ctx, frame, do_idx, next_is_bar, has_follow).map(RawStepAction::Return)
}

fn step_raw_do_after_bar(
    ctx: &mut RawLookaheadCtx<'_>,
    frame: &mut RawGroupScanFrame,
    do_idx: usize,
    next_is_bar: bool,
) -> Option<RawStepAction> {
    let needs_info = raw_group_top_tracker_mut(&mut frame.group_stack)
        .is_some_and(|tr| tr.needs_block_info_check(next_is_bar));
    if needs_info {
        if let Some(&cached) = ctx.do_block_end.get(&do_idx) {
            let (has_else, elig, can_be_arms) = cached.map_or((false, true, false), |info| {
                (info.has_else, info.eligible_grammar, info.can_be_arms)
            });
            if let Some(tr) = raw_group_top_tracker_mut(&mut frame.group_stack) {
                tr.apply_block_info_check(has_else, elig, can_be_arms);
            }
        } else {
            frame.pending = Some(PendingRawSub::GrammarCheck {
                do_idx,
                next_is_bar,
            });
            return Some(RawStepAction::Push(new_raw_do_block_frame(do_idx)));
        }
    }
    step_raw_do_after_grammar(ctx, frame, do_idx, next_is_bar)
}

fn step_raw_group_scan(
    ctx: &mut RawLookaheadCtx<'_>,
    frame: &mut RawGroupScanFrame,
    mut resumed: Option<RawLookVal>,
) -> RawStepAction {
    if let Some(pending) = frame.pending.take() {
        let val = resumed.take().expect("resumed value for raw sub-query");
        let pending_act = match pending {
            PendingRawSub::Bar { do_idx } => {
                let RawLookVal::Bool(next_is_bar) = val else {
                    unreachable!();
                };
                step_raw_do_after_bar(ctx, frame, do_idx, next_is_bar)
            }
            PendingRawSub::GrammarCheck {
                do_idx,
                next_is_bar,
            } => {
                let RawLookVal::DoEnd(info) = val else {
                    unreachable!();
                };
                let (has_else, elig, can_be_arms) = info.map_or((false, true, false), |bi| {
                    (bi.has_else, bi.eligible_grammar, bi.can_be_arms)
                });
                if let Some(tr) = raw_group_top_tracker_mut(&mut frame.group_stack) {
                    tr.apply_block_info_check(has_else, elig, can_be_arms);
                }
                step_raw_do_after_grammar(ctx, frame, do_idx, next_is_bar)
            }
            PendingRawSub::Follow {
                do_idx,
                next_is_bar,
            } => {
                let RawLookVal::Bool(has_follow) = val else {
                    unreachable!();
                };
                apply_raw_do_decision(ctx, frame, do_idx, next_is_bar, has_follow)
                    .map(RawStepAction::Return)
            }
        };
        if let Some(act) = pending_act {
            return act;
        }
    } else if let Some(RawLookVal::Discard(next_p, saw_sep)) = resumed.take() {
        if saw_sep {
            if let Some(RawGroupEntry::DoEnd { tracker, .. }) = frame.group_stack.last_mut() {
                tracker.on_sep();
            }
        }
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
            if let Some((end_p, saw_sep)) = step_raw_discard_base(ctx, frame) {
                return RawStepAction::Return(RawLookVal::Discard(end_p, saw_sep));
            }
            continue;
        }

        let p = frame.p;
        if let Some(RawGroupEntry::DoEnd {
            tracker,
            last_surv_idx,
            last_raw_idx,
            saw_non_discard_nl,
            ..
        }) = frame.group_stack.last_mut()
        {
            if *last_raw_idx != Some(p) {
                if p > 0
                    && ctx.tokens[p - 1].end <= ctx.tokens[p].start
                    && ctx.src[ctx.tokens[p - 1].end..ctx.tokens[p].start].contains('\n')
                {
                    tracker.on_sep();
                    if last_surv_idx.is_some() {
                        *saw_non_discard_nl = true;
                    }
                }
                *last_raw_idx = Some(p);
            }
        }
        let in_curly = matches!(
            frame.group_stack.last(),
            Some(RawGroupEntry::Other {
                delim: Delim::Curly,
                ..
            })
        );
        let prev_is_dot = match frame.group_stack.last() {
            Some(RawGroupEntry::DoEnd { last_surv_idx, .. }) => last_surv_idx
                .is_some_and(|pi| matches!(&ctx.tokens[pi].token, Token::Op(op, _) if op == ".")),
            Some(RawGroupEntry::Other { prev_is_dot, .. }) => *prev_is_dot,
            None => false,
        };
        let next_is_field_op = ctx
            .tokens
            .get(p + 1)
            .is_some_and(|n| matches!(&n.token, Token::Op(op, _) if op == "=" || op == "::"));
        match &ctx.tokens[p].token {
            Token::Discard => {
                if let Some(&(cached_end, saw_sep)) = ctx.discard_end.get(&p) {
                    if cached_end > p {
                        if saw_sep {
                            if let Some(RawGroupEntry::DoEnd { tracker, .. }) =
                                frame.group_stack.last_mut()
                            {
                                tracker.on_sep();
                            }
                        }
                        frame.p = cached_end;
                        continue;
                    }
                }
                match &mut frame.mode {
                    RawScanMode::Discard { discard_stack, .. } => {
                        discard_stack.push(RawDiscardFrame {
                            start_idx: p,
                            base_depth: frame.group_stack.len(),
                            saw_sep: false,
                        });
                        frame.p += 1;
                    }
                    RawScanMode::DoBlock { .. } => {
                        return RawStepAction::Push(new_raw_discard_frame(p));
                    }
                }
            }
            Token::Semi => {
                match frame.group_stack.last_mut() {
                    Some(RawGroupEntry::DoEnd {
                        tracker,
                        grammar_track,
                        last_surv_idx,
                        last_surv_was_after_dot,
                        saw_non_discard_nl,
                        ..
                    }) => {
                        tracker.on_semi();
                        grammar_track.on_stmt_sep();
                        *last_surv_idx = None;
                        *last_surv_was_after_dot = false;
                        *saw_non_discard_nl = false;
                    }
                    Some(RawGroupEntry::Other { prev_is_dot, .. }) => {
                        *prev_is_dot = false;
                    }
                    None => {}
                }
                frame.p += 1;
            }
            Token::Open(d) => {
                if let Some(top) = frame.group_stack.last_mut() {
                    raw_do_track_nl_sep(ctx.tokens, top, p);
                }
                if let Some(after_close) = ctx.cached_delim_after(p) {
                    match frame.group_stack.last_mut() {
                        Some(RawGroupEntry::DoEnd {
                            tracker,
                            grammar_track,
                            last_surv_idx,
                            last_surv_was_after_dot,
                            last_raw_idx,
                            saw_non_discard_nl,
                            ..
                        }) => {
                            tracker.on_nested_group_complete();
                            grammar_track.on_other_token();
                            *last_surv_idx = after_close.checked_sub(1);
                            *last_surv_was_after_dot = false;
                            *last_raw_idx = after_close.checked_sub(1);
                            *saw_non_discard_nl = false;
                        }
                        Some(RawGroupEntry::Other { prev_is_dot, .. }) => {
                            *prev_is_dot = false;
                        }
                        None => {}
                    }
                    frame.p = after_close;
                } else {
                    if *d == Delim::DoEnd {
                        frame.group_stack.push(RawGroupEntry::DoEnd {
                            do_idx: p,
                            tracker: DoEndElseTracker::default(),
                            grammar_track: GrammarBodyTrack::default(),
                            last_surv_idx: None,
                            last_surv_was_after_dot: false,
                            last_raw_idx: Some(p),
                            saw_non_discard_nl: false,
                        });
                    } else {
                        frame.group_stack.push(RawGroupEntry::Other {
                            open_idx: p,
                            delim: d.clone(),
                            prev_is_dot: false,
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
            _ if !prev_is_dot && is_do_open_with_curly(ctx.tokens, p, in_curly) => {
                let needs_bar = raw_group_top_tracker_mut(&mut frame.group_stack)
                    .is_some_and(|tr| tr.needs_do_bar_lookahead());
                let next_is_bar = if needs_bar {
                    if let Some(cached) = raw_peek_bar_fast(ctx, p) {
                        cached
                    } else {
                        frame.pending = Some(PendingRawSub::Bar { do_idx: p });
                        return RawStepAction::Push(RawLookFrame::BarQuery {
                            do_idx: p,
                            p: p + 1,
                        });
                    }
                } else {
                    false
                };
                if let Some(act) = step_raw_do_after_bar(ctx, frame, p, next_is_bar) {
                    return act;
                }
            }
            _ if !prev_is_dot && is_end_close_with_curly(ctx.tokens, p, in_curly) => {
                frame.p += 1;
                if matches!(frame.group_stack.last(), Some(RawGroupEntry::DoEnd { .. })) {
                    let popped = frame.group_stack.pop().unwrap();
                    if let Some(done) = finish_raw_group_pop(ctx, frame, popped) {
                        return RawStepAction::Return(done);
                    }
                }
            }
            _ => {
                if let Some(top) = frame.group_stack.last_mut() {
                    raw_do_track_nl_sep(ctx.tokens, top, p);
                    match top {
                        RawGroupEntry::DoEnd {
                            tracker,
                            grammar_track,
                            last_surv_idx,
                            last_surv_was_after_dot,
                            saw_non_discard_nl,
                            ..
                        } => {
                            match &ctx.tokens[p].token {
                                Token::Op(op, _) => grammar_track.on_op(op),
                                Token::Iden(w)
                                    if w == "else" && !prev_is_dot && !next_is_field_op =>
                                {
                                    grammar_track.on_else();
                                }
                                _ => grammar_track.on_other_token(),
                            }
                            *last_surv_idx = Some(p);
                            *last_surv_was_after_dot = prev_is_dot;
                            *saw_non_discard_nl = false;
                            tracker.on_token(&ctx.tokens[p].token, prev_is_dot, next_is_field_op);
                        }
                        RawGroupEntry::Other {
                            prev_is_dot: ref mut slot,
                            ..
                        } => {
                            *slot = matches!(&ctx.tokens[p].token, Token::Op(op, _) if op == ".");
                        }
                    }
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
    match &mut frame.mode {
        RawScanMode::Discard {
            start_idx,
            discard_stack,
        } => {
            let mut final_saw_sep = false;
            while let Some(done) = discard_stack.pop() {
                ctx.discard_end
                    .insert(done.start_idx, (frame.p, done.saw_sep));
                if let Some(parent) = discard_stack.last_mut() {
                    if parent.base_depth == done.base_depth {
                        parent.saw_sep |= done.saw_sep;
                    }
                } else {
                    final_saw_sep = done.saw_sep;
                }
            }
            ctx.discard_end
                .entry(*start_idx)
                .or_insert((frame.p, final_saw_sep));
            RawStepAction::Return(RawLookVal::Discard(frame.p, final_saw_sep))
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
    if let Some(RawLookVal::Discard(next_p, _)) = resumed {
        if next_p <= *p {
            ctx.next_is_bar.insert(do_idx, false);
            return RawStepAction::Return(RawLookVal::Bool(false));
        }
        *p = next_p;
    }
    while *p < ctx.tokens.len() {
        if matches!(ctx.tokens[*p].token, Token::Discard) {
            if let Some(&(cached_end, _)) = ctx.discard_end.get(p) {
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

#[inline]
fn finish_raw_follow_do(
    ctx: &mut RawLookaheadCtx<'_>,
    start_key: usize,
    frame: &mut RawFollowFrame,
    res: bool,
    hit_do_pos: Option<usize>,
) -> RawStepAction {
    ctx.following_do.insert(start_key, res);
    commit_clean_follow(
        ctx.follow_from_clean,
        &mut frame.owners,
        &mut frame.visited_clean,
        res,
        hit_do_pos,
    );
    commit_hard_false(
        ctx.follow_hard_false,
        &mut frame.owners,
        &mut frame.visited_suffix,
        res,
        frame.saw_soft_stop,
    );
    RawStepAction::Return(RawLookVal::Bool(res))
}

fn finish_raw_follow_do_block(
    ctx: &mut RawLookaheadCtx<'_>,
    frame: &mut RawFollowFrame,
    start_key: usize,
    do_idx: usize,
    next_is_bar: bool,
) -> Option<RawStepAction> {
    let bar_pre_len =
        prepare_clean_bar_do(&mut frame.owners, &mut frame.visited_clean, next_is_bar);
    let action = follow_owners_on_do(&mut frame.owners, frame.prev_is_op, next_is_bar);
    finish_clean_bar_do(
        ctx.follow_from_clean,
        &mut frame.owners,
        &mut frame.visited_clean,
        bar_pre_len,
        do_idx,
    );
    if action == FollowDoAction::ReturnTrue {
        return Some(finish_raw_follow_do(
            ctx,
            start_key,
            frame,
            true,
            Some(do_idx),
        ));
    }
    let grammar_action = WaitGrammarAction::from_follow_action(action);
    if let Some(&cached) = ctx.do_block_end.get(&do_idx) {
        let Some(info) = cached else {
            return Some(finish_raw_follow_do(ctx, start_key, frame, false, None));
        };
        if apply_grammar_action_with_clean(
            ctx.follow_from_clean,
            &mut frame.owners,
            &mut frame.visited_clean,
            grammar_action,
            info,
            do_idx,
        ) {
            return Some(finish_raw_follow_do(
                ctx,
                start_key,
                frame,
                true,
                Some(do_idx),
            ));
        }
        follow_owners_on_group_complete(&mut frame.owners);
        frame.prev_is_op = false;
        frame.last_surv_idx = info.end.checked_sub(1);
        frame.last_surv_was_after_dot = false;
        frame.last_raw_idx = info.end.checked_sub(1);
        frame.saw_non_discard_nl = false;
        frame.p = info.end;
        frame.phase = RawFollowPhase::ScanAfter;
        return None;
    }
    if grammar_action == WaitGrammarAction::None {
        if let Some(close_idx) = ctx.open_to_close.and_then(|m| m.get(&do_idx).copied()) {
            follow_owners_on_group_complete(&mut frame.owners);
            frame.prev_is_op = false;
            frame.last_surv_idx = Some(close_idx);
            frame.last_surv_was_after_dot = false;
            frame.last_raw_idx = Some(close_idx);
            frame.saw_non_discard_nl = false;
            frame.p = close_idx + 1;
            frame.phase = RawFollowPhase::ScanAfter;
            return None;
        }
    }
    frame.phase = RawFollowPhase::WaitSkipDo {
        do_idx,
        grammar_action,
    };
    Some(RawStepAction::Push(new_raw_do_block_frame(do_idx)))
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
            let Some(info) = block_info else {
                return finish_raw_follow_do(ctx, start_key, frame, false, None);
            };
            frame.p = info.end;
            frame.last_surv_idx = info.end.checked_sub(1);
            frame.last_surv_was_after_dot = false;
            frame.last_raw_idx = info.end.checked_sub(1);
            frame.saw_non_discard_nl = false;
            frame.phase = RawFollowPhase::ScanAfter;
        }
        RawFollowPhase::WaitDiscard => {
            let Some(RawLookVal::Discard(next_p, _)) = resumed.take() else {
                unreachable!();
            };
            if next_p <= frame.p {
                return finish_raw_follow_do(ctx, start_key, frame, false, None);
            }
            frame.p = next_p;
            frame.phase = RawFollowPhase::ScanAfter;
        }
        RawFollowPhase::WaitBar { do_idx } => {
            let Some(RawLookVal::Bool(next_is_bar)) = resumed.take() else {
                unreachable!();
            };
            if let Some(act) =
                finish_raw_follow_do_block(ctx, frame, start_key, do_idx, next_is_bar)
            {
                return act;
            }
        }
        RawFollowPhase::WaitSkipDo {
            do_idx,
            grammar_action,
        } => {
            let Some(RawLookVal::DoEnd(info)) = resumed.take() else {
                unreachable!();
            };
            let Some(info) = info else {
                return finish_raw_follow_do(ctx, start_key, frame, false, None);
            };
            if apply_grammar_action_with_clean(
                ctx.follow_from_clean,
                &mut frame.owners,
                &mut frame.visited_clean,
                grammar_action,
                info,
                do_idx,
            ) {
                return finish_raw_follow_do(ctx, start_key, frame, true, Some(do_idx));
            }
            follow_owners_on_group_complete(&mut frame.owners);
            frame.prev_is_op = false;
            frame.last_surv_idx = info.end.checked_sub(1);
            frame.last_surv_was_after_dot = false;
            frame.last_raw_idx = info.end.checked_sub(1);
            frame.saw_non_discard_nl = false;
            frame.p = info.end;
            frame.phase = RawFollowPhase::ScanAfter;
        }
        RawFollowPhase::ScanAfter => {}
    }

    while frame.p < ctx.tokens.len() {
        let p = frame.p;
        if frame.last_raw_idx != Some(p) {
            if p > 0
                && ctx.tokens[p - 1].end <= ctx.tokens[p].start
                && ctx.src[ctx.tokens[p - 1].end..ctx.tokens[p].start].contains('\n')
            {
                frame.saw_non_discard_nl = true;
            }
            frame.last_raw_idx = Some(p);
        }
        if matches!(ctx.tokens[p].token, Token::Discard) {
            if let Some(&(cached_end, _)) = ctx.discard_end.get(&p) {
                if cached_end <= p {
                    break;
                }
                frame.p = cached_end;
                continue;
            }
            frame.phase = RawFollowPhase::WaitDiscard;
            return RawStepAction::Push(new_raw_discard_frame(p));
        }

        if frame.saw_non_discard_nl {
            if let Some(prev_idx) = frame.last_surv_idx {
                let prev = &ctx.tokens[prev_idx];
                let curr = &ctx.tokens[p];
                if !newline_continues_stmt(
                    prev,
                    false,
                    frame.last_surv_was_after_dot,
                    curr,
                    ctx.tokens.get(p + 1),
                    false,
                    false,
                ) {
                    break;
                }
            }
        }

        let prev_is_dot = frame
            .last_surv_idx
            .is_some_and(|pi| matches!(&ctx.tokens[pi].token, Token::Op(op, _) if op == "."));
        if !prev_is_dot && !frame.prev_is_op {
            if check_and_record_hard_false(
                ctx.follow_hard_false,
                &mut frame.owners,
                &mut frame.visited_suffix,
                p,
            ) {
                return finish_raw_follow_do(ctx, start_key, frame, false, None);
            }
            match check_and_record_clean(
                ctx.follow_from_clean,
                &mut frame.owners,
                &mut frame.visited_clean,
                p,
            ) {
                CleanProbeAction::Continue => {}
                CleanProbeAction::Return(cached, hit_do) => {
                    frame.saw_soft_stop = true;
                    return finish_raw_follow_do(ctx, start_key, frame, cached, hit_do);
                }
                CleanProbeAction::JumpToDo(do_idx) => {
                    frame.p = do_idx;
                    frame.prev_is_op = false;
                    frame.last_surv_idx = None;
                    frame.last_surv_was_after_dot = false;
                    frame.last_raw_idx = Some(do_idx);
                    frame.saw_non_discard_nl = false;
                    continue;
                }
            }
        }
        let next_is_field_op = ctx
            .tokens
            .get(p + 1)
            .is_some_and(|n| matches!(&n.token, Token::Op(op, _) if op == "=" || op == "::"));
        match &ctx.tokens[p].token {
            Token::Semi | Token::Close(_) => break,
            Token::Open(Delim::DoEnd) => {
                let Some(next_is_bar) = raw_peek_bar_fast(ctx, p) else {
                    frame.phase = RawFollowPhase::WaitBar { do_idx: p };
                    return RawStepAction::Push(RawLookFrame::BarQuery { do_idx: p, p: p + 1 });
                };
                if let Some(act) = finish_raw_follow_do_block(ctx, frame, start_key, p, next_is_bar)
                {
                    return act;
                }
                continue;
            }
            Token::Open(_) => {
                let end_p = skip_raw_balanced_delim_inline(ctx, p);
                follow_owners_on_group_complete(&mut frame.owners);
                frame.prev_is_op = false;
                frame.last_surv_idx = end_p.checked_sub(1);
                frame.last_surv_was_after_dot = false;
                frame.last_raw_idx = end_p.checked_sub(1);
                frame.saw_non_discard_nl = false;
                frame.p = end_p;
                continue;
            }
            _ if !prev_is_dot && is_do_open_with_curly(ctx.tokens, p, false) => {
                let Some(next_is_bar) = raw_peek_bar_fast(ctx, p) else {
                    frame.phase = RawFollowPhase::WaitBar { do_idx: p };
                    return RawStepAction::Push(RawLookFrame::BarQuery { do_idx: p, p: p + 1 });
                };
                if let Some(act) = finish_raw_follow_do_block(ctx, frame, start_key, p, next_is_bar)
                {
                    return act;
                }
                continue;
            }
            _ if !prev_is_dot && is_end_close_with_curly(ctx.tokens, p, false) => break,
            Token::Op(op, spacing) => {
                if !frame.owners.has_non_tentative() && op == "," {
                    frame.saw_soft_stop = true;
                    break;
                }
                if op != "."
                    && !prev_is_dot
                    && frame.prev_is_op
                    && check_and_record_hard_false(
                        ctx.follow_hard_false,
                        &mut frame.owners,
                        &mut frame.visited_suffix,
                        p,
                    )
                {
                    return finish_raw_follow_do(ctx, start_key, frame, false, None);
                }
                if let Some((b_pos, had_unmatched_with)) =
                    follow_owners_on_op(&mut frame.owners, op, *spacing)
                {
                    ctx.bind_eq_end.insert(b_pos, (p + 1, had_unmatched_with));
                }
                frame.prev_is_op = true;
                frame.last_surv_was_after_dot = prev_is_dot;
                frame.last_surv_idx = Some(p);
                frame.saw_non_discard_nl = false;
                frame.p += 1;
            }
            Token::Iden(w) => {
                if !prev_is_dot && !next_is_field_op {
                    if w == "with"
                        && frame.prev_is_op
                        && check_and_record_hard_false(
                            ctx.follow_hard_false,
                            &mut frame.owners,
                            &mut frame.visited_suffix,
                            p,
                        )
                    {
                        return finish_raw_follow_do(ctx, start_key, frame, false, None);
                    }
                    if matches!(w.as_str(), "handle" | "restart") {
                        if let Some(&after_with) = ctx.handle_with_end.get(&p) {
                            if after_with > p {
                                follow_owners_on_handle_skip(&mut frame.owners);
                                frame.prev_is_op = true;
                                frame.last_surv_was_after_dot = false;
                                frame.last_surv_idx = after_with.checked_sub(1);
                                frame.last_raw_idx = after_with.checked_sub(1);
                                frame.saw_non_discard_nl = false;
                                frame.p = after_with;
                                continue;
                            }
                        }
                    } else if matches!(w.as_str(), "if-let" | "when-match") {
                        if let Some(&(after_eq, had_unmatched_with)) = ctx.bind_eq_end.get(&p) {
                            if after_eq > p
                                && (!had_unmatched_with
                                    || !frame.owners.has_handle_before_with())
                            {
                                if had_unmatched_with {
                                    frame.owners.record_unmatched_with_skip();
                                }
                                follow_owners_on_bind_skip(&mut frame.owners);
                                frame.prev_is_op = true;
                                frame.last_surv_was_after_dot = false;
                                frame.last_surv_idx = after_eq.checked_sub(1);
                                frame.last_raw_idx = after_eq.checked_sub(1);
                                frame.saw_non_discard_nl = false;
                                frame.p = after_eq;
                                continue;
                            }
                        }
                    }
                }
                let (sets_op, stop, matched_handle) =
                    follow_owners_on_word(&mut frame.owners, w, prev_is_dot, next_is_field_op, p);
                if let Some(h_pos) = matched_handle {
                    ctx.handle_with_end.insert(h_pos, p + 1);
                }
                if stop {
                    frame.saw_soft_stop = true;
                    break;
                }
                frame.prev_is_op = sets_op;
                frame.last_surv_was_after_dot = prev_is_dot;
                frame.last_surv_idx = Some(p);
                frame.saw_non_discard_nl = false;
                frame.p += 1;
            }
            Token::Label(_) => {
                follow_owners_on_atom(&mut frame.owners);
                frame.prev_is_op = false;
                frame.last_surv_was_after_dot = prev_is_dot;
                frame.last_surv_idx = Some(p);
                frame.saw_non_discard_nl = false;
                frame.p += 1;
            }
            _ => {
                follow_owners_on_group_complete(&mut frame.owners);
                frame.prev_is_op = false;
                frame.last_surv_was_after_dot = prev_is_dot;
                frame.last_surv_idx = Some(p);
                frame.saw_non_discard_nl = false;
                frame.p += 1;
            }
        }
    }

    finish_raw_follow_do(ctx, start_key, frame, false, None)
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

fn skip_raw_tokens_discard_with_sep_cached(
    ctx: &mut RawLookaheadCtx<'_>,
    discard_idx: usize,
) -> (usize, bool) {
    if !matches!(
        ctx.tokens.get(discard_idx).map(|t| &t.token),
        Some(Token::Discard)
    ) {
        return (discard_idx, false);
    }
    if let Some(&cached) = ctx.discard_end.get(&discard_idx) {
        return cached;
    }
    match run_raw_lookahead(ctx, new_raw_discard_frame(discard_idx)) {
        RawLookVal::Discard(end_p, saw_sep) => (end_p, saw_sep),
        _ => unreachable!(),
    }
}

fn skip_raw_tokens_discard_cached(ctx: &mut RawLookaheadCtx<'_>, discard_idx: usize) -> usize {
    skip_raw_tokens_discard_with_sep_cached(ctx, discard_idx).0
}

fn next_surv_and_sep(lctx: &mut RawLookaheadCtx<'_>, mut pos: usize) -> (usize, bool) {
    let mut had_sep = false;
    while pos < lctx.tokens.len() {
        if pos > 0
            && lctx.tokens[pos - 1].end <= lctx.tokens[pos].start
            && lctx.src[lctx.tokens[pos - 1].end..lctx.tokens[pos].start].contains('\n')
        {
            had_sep = true;
        }
        if matches!(lctx.tokens[pos].token, Token::Discard) {
            let (next_p, _saw_sep) = skip_raw_tokens_discard_with_sep_cached(lctx, pos);
            if next_p <= pos {
                return (lctx.tokens.len(), had_sep);
            }
            pos = next_p;
            continue;
        }
        return (pos, had_sep);
    }
    (pos, had_sep)
}

fn next_surv_and_sep_in_ctx(ctx: &mut FmtScanCtx<'_>, pos: usize) -> (usize, bool) {
    let mut lctx = RawLookaheadCtx {
        src: ctx.src,
        tokens: ctx.tokens,
        open_to_close: ctx.caches.open_to_close.as_ref(),
        discard_end: &mut ctx.caches.raw_discard_end,
        next_is_bar: &mut ctx.caches.raw_next_is_bar,
        do_block_end: &mut ctx.caches.raw_do_block_end,
        following_do: &mut ctx.caches.raw_following_do,
        follow_from_clean: &mut ctx.caches.raw_follow_from_clean,
        follow_hard_false: &mut ctx.caches.raw_follow_hard_false,
        delim_end: &mut ctx.caches.raw_delim_end,
        handle_with_end: &mut ctx.caches.raw_handle_with_end,
        bind_eq_end: &mut ctx.caches.raw_bind_eq_end,
    };
    next_surv_and_sep(&mut lctx, pos)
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
        follow_from_clean: &mut ctx.caches.raw_follow_from_clean,
        follow_hard_false: &mut ctx.caches.raw_follow_hard_false,
        delim_end: &mut ctx.caches.raw_delim_end,
        handle_with_end: &mut ctx.caches.raw_handle_with_end,
        bind_eq_end: &mut ctx.caches.raw_bind_eq_end,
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

fn raw_do_block_info_cached(ctx: &mut RawLookaheadCtx<'_>, do_idx: usize) -> (bool, bool, bool) {
    if let Some(&cached) = ctx.do_block_end.get(&do_idx) {
        return cached.map_or((false, true, false), |info| {
            (info.has_else, info.eligible_grammar, info.can_be_arms)
        });
    }
    match run_raw_lookahead(ctx, new_raw_do_block_frame(do_idx)) {
        RawLookVal::DoEnd(info) => info.map_or((false, true, false), |bi| {
            (bi.has_else, bi.eligible_grammar, bi.can_be_arms)
        }),
        _ => unreachable!(),
    }
}

fn raw_do_block_eligible_grammar_cached(
    ctx: &mut RawLookaheadCtx<'_>,
    do_idx: usize,
) -> bool {
    raw_do_block_info_cached(ctx, do_idx).1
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
    if tracker.needs_block_info_check(next_is_bar) {
        let (has_else, elig, can_be_arms) = raw_do_block_info_cached(lctx, do_idx);
        tracker.apply_block_info_check(has_else, elig, can_be_arms);
    }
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
        follow_from_clean: &mut ctx.caches.raw_follow_from_clean,
        follow_hard_false: &mut ctx.caches.raw_follow_hard_false,
        delim_end: &mut ctx.caches.raw_delim_end,
        handle_with_end: &mut ctx.caches.raw_handle_with_end,
        bind_eq_end: &mut ctx.caches.raw_bind_eq_end,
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
        follow_from_clean: &mut caches.raw_follow_from_clean,
        follow_hard_false: &mut caches.raw_follow_hard_false,
        delim_end: &mut caches.raw_delim_end,
        handle_with_end: &mut caches.raw_handle_with_end,
        bind_eq_end: &mut caches.raw_bind_eq_end,
    };
    raw_tokens_next_is_bar_cached(&mut lctx, do_idx)
}

fn build_open_to_close_map(
    lctx: &mut RawLookaheadCtx<'_>,
) -> (HashMap<usize, usize>, HashSet<usize>) {
    struct MapFrame {
        delim: Delim,
        open_idx: usize,
        tracker: DoEndElseTracker,
        pending_else_head_idx: Option<usize>,
        was_discarded: bool,
        outer_discard_skip_until: usize,
        last_surv_is_dot: bool,
    }
    let src = lctx.src;
    let tokens = lctx.tokens;
    let mut map = HashMap::new();
    let mut absorbed_else_heads = HashSet::new();
    let mut stack: Vec<MapFrame> = Vec::new();
    let mut discard_skip_until = 0usize;
    let mut root_last_surv_is_dot = false;
    for (i, tok) in tokens.iter().enumerate() {
        if i > 0
            && tokens[i - 1].end <= tok.start
            && src[tokens[i - 1].end..tok.start].contains('\n')
        {
            if let Some(top) = stack.last_mut() {
                if top.delim == Delim::DoEnd {
                    top.tracker.on_sep();
                    if !top.tracker.is_active() {
                        top.pending_else_head_idx = None;
                    }
                }
            }
        }
        if matches!(tok.token, Token::Discard) && i >= discard_skip_until {
            discard_skip_until = skip_raw_tokens_discard_cached(lctx, i);
        }
        let is_discarded = i < discard_skip_until;
        let in_curly = stack
            .last()
            .is_some_and(|f| matches!(f.delim, Delim::Curly));
        let prev_tok_is_dot =
            i > 0 && matches!(&tokens[i - 1].token, Token::Op(op, _) if op == ".");
        let prev_is_dot = if is_discarded {
            prev_tok_is_dot
        } else {
            stack
                .last()
                .map_or(root_last_surv_is_dot, |f| f.last_surv_is_dot)
        };
        let next_is_field_op = tokens
            .get(i + 1)
            .is_some_and(|n| matches!(&n.token, Token::Op(op, _) if op == "=" || op == "::"));
        match &tok.token {
            Token::Semi => {
                if !is_discarded {
                    if let Some(top) = stack.last_mut() {
                        top.last_surv_is_dot = false;
                        if top.delim == Delim::DoEnd {
                            top.tracker.on_semi();
                            top.pending_else_head_idx = None;
                        }
                    } else {
                        root_last_surv_is_dot = false;
                    }
                }
            }
            Token::Discard => {}
            Token::Open(d) => {
                stack.push(MapFrame {
                    delim: d.clone(),
                    open_idx: i,
                    tracker: DoEndElseTracker::default(),
                    pending_else_head_idx: None,
                    was_discarded: is_discarded,
                    outer_discard_skip_until: discard_skip_until,
                    last_surv_is_dot: false,
                });
                if is_discarded {
                    discard_skip_until = 0;
                }
            }
            Token::Close(_) => {
                let popped_was_discarded = if let Some(frame) = stack.pop() {
                    map.insert(frame.open_idx, i);
                    if frame.was_discarded {
                        discard_skip_until = frame.outer_discard_skip_until;
                    }
                    frame.was_discarded
                } else {
                    false
                };
                if !popped_was_discarded {
                    if let Some(top) = stack.last_mut() {
                        top.last_surv_is_dot = false;
                        if top.delim == Delim::DoEnd {
                            top.tracker.on_nested_group_complete();
                        }
                    } else {
                        root_last_surv_is_dot = false;
                    }
                }
            }
            _ if !prev_is_dot && is_do_open_with_curly(tokens, i, in_curly) => {
                if is_discarded {
                    stack.push(MapFrame {
                        delim: Delim::DoEnd,
                        open_idx: i,
                        tracker: DoEndElseTracker::default(),
                        pending_else_head_idx: None,
                        was_discarded: true,
                        outer_discard_skip_until: discard_skip_until,
                        last_surv_is_dot: false,
                    });
                    discard_skip_until = 0;
                } else {
                    let is_chain = stack.last_mut().is_some_and(|top| {
                        top.delim == Delim::DoEnd && resolve_raw_do_chain(&mut top.tracker, lctx, i)
                    });
                    if is_chain {
                        if let Some(top) = stack.last_mut() {
                            top.last_surv_is_dot = false;
                            if let Some(head_idx) = top.pending_else_head_idx.take() {
                                absorbed_else_heads.insert(head_idx);
                            }
                        }
                    } else {
                        if let Some(top) = stack.last_mut() {
                            if top.delim == Delim::DoEnd && !top.tracker.is_active() {
                                top.pending_else_head_idx = None;
                            }
                        }
                        stack.push(MapFrame {
                            delim: Delim::DoEnd,
                            open_idx: i,
                            tracker: DoEndElseTracker::default(),
                            pending_else_head_idx: None,
                            was_discarded: false,
                            outer_discard_skip_until: discard_skip_until,
                            last_surv_is_dot: false,
                        });
                    }
                }
            }
            _ if !prev_is_dot && is_end_close_with_curly(tokens, i, in_curly) => {
                let popped_was_discarded = if let Some(frame) = stack.pop() {
                    if frame.delim == Delim::DoEnd {
                        map.insert(frame.open_idx, i);
                    }
                    if frame.was_discarded {
                        discard_skip_until = frame.outer_discard_skip_until;
                    }
                    frame.was_discarded
                } else {
                    false
                };
                if !popped_was_discarded {
                    if let Some(top) = stack.last_mut() {
                        top.last_surv_is_dot = false;
                        if top.delim == Delim::DoEnd {
                            top.tracker.on_nested_group_complete();
                        }
                    } else {
                        root_last_surv_is_dot = false;
                    }
                }
            }
            _ => {
                if !is_discarded {
                    let cur_is_dot = matches!(&tok.token, Token::Op(op, _) if op == ".");
                    if let Some(top) = stack.last_mut() {
                        top.last_surv_is_dot = cur_is_dot;
                        if top.delim == Delim::DoEnd {
                            let was_after_else = top.tracker.is_after_else();
                            top.tracker
                                .on_token(&tok.token, prev_is_dot, next_is_field_op);
                            if was_after_else
                                && top.tracker.is_active()
                                && !top.tracker.is_after_else()
                            {
                                top.pending_else_head_idx = Some(i);
                            } else if !top.tracker.is_active() {
                                top.pending_else_head_idx = None;
                            }
                        }
                    } else {
                        root_last_surv_is_dot = cur_is_dot;
                    }
                }
            }
        }
    }
    (map, absorbed_else_heads)
}

#[inline]
fn raw_grammar_header_do_idx(
    tokens: &[RawToken<'_>],
    idx: usize,
    in_curly: bool,
) -> Option<usize> {
    if idx + 1 < tokens.len() && is_do_open_with_curly(tokens, idx + 1, in_curly) {
        Some(idx + 1)
    } else if idx + 2 < tokens.len()
        && matches!(&tokens[idx + 1].token, Token::Label(_) | Token::Iden(_))
        && is_do_open_with_curly(tokens, idx + 2, in_curly)
    {
        Some(idx + 2)
    } else {
        None
    }
}

#[inline]
fn skip_raw_discards(lctx: &mut RawLookaheadCtx<'_>, mut pos: usize) -> usize {
    while pos < lctx.tokens.len() && matches!(lctx.tokens[pos].token, Token::Discard) {
        let next_p = skip_raw_tokens_discard_cached(lctx, pos);
        if next_p <= pos {
            return lctx.tokens.len();
        }
        pos = next_p;
    }
    pos
}

fn raw_actions_header_has_for(
    lctx: &mut RawLookaheadCtx<'_>,
    idx: usize,
    in_curly: bool,
) -> bool {
    let p_name = skip_raw_discards(lctx, idx + 1);
    if p_name >= lctx.tokens.len()
        || !matches!(&lctx.tokens[p_name].token, Token::Label(_) | Token::Iden(_))
    {
        return false;
    }
    let p_for = skip_raw_discards(lctx, p_name + 1);
    if p_for >= lctx.tokens.len()
        || !matches!(&lctx.tokens[p_for].token, Token::Iden(w) if w == "for")
    {
        return false;
    }
    let p_target = skip_raw_discards(lctx, p_for + 1);
    if p_target >= lctx.tokens.len()
        || !matches!(
            &lctx.tokens[p_target].token,
            Token::Label(_) | Token::Iden(_)
        )
    {
        return false;
    }
    let mut cur = skip_raw_discards(lctx, p_target + 1);
    while cur < lctx.tokens.len()
        && matches!(
            &lctx.tokens[cur].token,
            Token::Op(op, sp) if op == "." && (sp.is_tight() || sp.is_synthetic())
        )
    {
        let p_seg = skip_raw_discards(lctx, cur + 1);
        if p_seg >= lctx.tokens.len()
            || !matches!(&lctx.tokens[p_seg].token, Token::Label(_) | Token::Iden(_))
        {
            return false;
        }
        cur = skip_raw_discards(lctx, p_seg + 1);
    }
    cur < lctx.tokens.len()
        && (matches!(lctx.tokens[cur].token, Token::Open(Delim::DoEnd))
            || is_do_open_with_curly(lctx.tokens, cur, in_curly))
        && !raw_tokens_next_is_bar_cached(lctx, cur)
}

fn raw_actions_header_has_for_in_ctx(
    ctx: &mut FmtScanCtx<'_>,
    idx: usize,
    in_curly: bool,
) -> bool {
    ctx.caches.ensure_open_to_close(ctx.src, ctx.tokens);
    let map = ctx.caches.open_to_close.as_ref().unwrap();
    let mut lctx = RawLookaheadCtx {
        src: ctx.src,
        tokens: ctx.tokens,
        open_to_close: Some(map),
        discard_end: &mut ctx.caches.raw_discard_end,
        next_is_bar: &mut ctx.caches.raw_next_is_bar,
        do_block_end: &mut ctx.caches.raw_do_block_end,
        following_do: &mut ctx.caches.raw_following_do,
        follow_from_clean: &mut ctx.caches.raw_follow_from_clean,
        follow_hard_false: &mut ctx.caches.raw_follow_hard_false,
        delim_end: &mut ctx.caches.raw_delim_end,
        handle_with_end: &mut ctx.caches.raw_handle_with_end,
        bind_eq_end: &mut ctx.caches.raw_bind_eq_end,
    };
    raw_actions_header_has_for(&mut lctx, idx, in_curly)
}

#[derive(Clone, Copy)]
enum FmtItem {
    Block {
        do_idx: usize,
        preceded_by_sep: bool,
    },
    Iden {
        tok_idx: usize,
        is_else_if_head: bool,
        is_else_cond_bind_head: bool,
        allows_cond_bind: bool,
    },
    Label,
    Op {
        tok_idx: usize,
    },
    Semi,
    StmtBreak,
    Other,
}

struct FmtScope {
    items: Vec<FmtItem>,
    open_do_idx: Option<usize>,
    in_curly: bool,
    hard_comma: bool,
    has_cg: bool,
    has_arm_owner: bool,
    has_descendant_cg: bool,
    last_surv_idx: Option<usize>,
    last_surv_was_do_open: bool,
    last_surv_was_after_dot: bool,
    last_surv_was_curly_entry_lit: bool,
    saw_sep_since_surv: bool,
    saw_nl_for_cond: bool,
}

impl FmtScope {
    fn new(open_do_idx: Option<usize>, in_curly: bool, hard_comma: bool) -> Self {
        Self {
            items: Vec::new(),
            open_do_idx,
            in_curly,
            hard_comma,
            has_cg: false,
            has_arm_owner: false,
            has_descendant_cg: false,
            last_surv_idx: None,
            last_surv_was_do_open: false,
            last_surv_was_after_dot: false,
            last_surv_was_curly_entry_lit: false,
            saw_sep_since_surv: false,
            saw_nl_for_cond: false,
        }
    }

    #[inline]
    fn record_surv(
        &mut self,
        tokens: &[RawToken<'_>],
        idx: usize,
        was_do_open: bool,
        was_after_dot: bool,
    ) {
        let curly_lit = self.in_curly
            && matches!(tokens[idx].token, Token::Lit(_))
            && self
                .last_surv_idx
                .is_none_or(|p| matches!(&tokens[p].token, Token::Op(op, _) if op == ","));
        self.last_surv_idx = Some(idx);
        self.last_surv_was_do_open = was_do_open;
        self.last_surv_was_after_dot = was_after_dot;
        self.last_surv_was_curly_entry_lit = curly_lit;
        self.saw_nl_for_cond = false;
    }

    #[inline]
    fn prev_allows_cond_bind(&self, tokens: &[RawToken<'_>]) -> bool {
        self.last_surv_idx.is_none()
            || self.last_surv_was_do_open
            || self.last_surv_idx.is_some_and(|p| {
                !self.last_surv_was_after_dot
                    && match &tokens[p].token {
                        Token::Op(op, _) => matches!(
                            op.as_str(),
                            "=" | ":=" | "->" | "=>" | "::" | "," | ".." | "|>" | "|?>"
                        ),
                        Token::Iden(kw) => {
                            matches!(kw.as_str(), "do" | "else" | "defer" | "if" | "match" | "where")
                        }
                        Token::Lit(_) => self.last_surv_was_curly_entry_lit,
                        _ => false,
                    }
            })
    }
}

struct FmtScopeView<'a, 'b> {
    items: &'a [FmtItem],
    lctx: &'a mut RawLookaheadCtx<'b>,
}

impl crate::compiler::parse::OwnerTokenView for FmtScopeView<'_, '_> {
    #[inline]
    fn len(&self) -> usize {
        self.items.len()
    }

    #[inline]
    fn is_block(&self, idx: usize) -> bool {
        matches!(self.items.get(idx), Some(FmtItem::Block { .. }))
    }

    #[inline]
    fn block_starts_with_bar(&mut self, idx: usize) -> bool {
        match self.items.get(idx) {
            Some(&FmtItem::Block { do_idx, .. }) => raw_tokens_next_is_bar_cached(self.lctx, do_idx),
            _ => false,
        }
    }

    #[inline]
    fn is_cond_adjacent_bar_block(&mut self, idx: usize) -> bool {
        match self.items.get(idx) {
            Some(&FmtItem::Block {
                do_idx,
                preceded_by_sep,
                ..
            }) => !preceded_by_sep && raw_tokens_next_is_bar_cached(self.lctx, do_idx),
            _ => false,
        }
    }

    #[inline]
    fn block_can_be_match_arms(&mut self, idx: usize) -> bool {
        match self.items.get(idx) {
            Some(&FmtItem::Block { do_idx, .. }) => raw_do_block_info_cached(self.lctx, do_idx).2,
            _ => false,
        }
    }

    #[inline]
    fn block_is_eligible_grammar(&mut self, idx: usize) -> bool {
        match self.items.get(idx) {
            Some(&FmtItem::Block { do_idx, .. }) => {
                raw_do_block_eligible_grammar_cached(self.lctx, do_idx)
            }
            _ => false,
        }
    }

    #[inline]
    fn iden_str(&self, idx: usize) -> Option<&str> {
        match self.items.get(idx) {
            Some(&FmtItem::Iden {
                tok_idx,
                is_else_if_head: false,
                ..
            }) => match &self.lctx.tokens[tok_idx].token {
                Token::Iden(s) => Some(s.as_str()),
                _ => None,
            },
            _ => None,
        }
    }

    #[inline]
    fn op_str(&self, idx: usize) -> Option<&str> {
        match self.items.get(idx) {
            Some(&FmtItem::Op { tok_idx }) => match &self.lctx.tokens[tok_idx].token {
                Token::Op(op, _) => Some(op.as_str()),
                _ => None,
            },
            _ => None,
        }
    }

    #[inline]
    fn is_block_prefix(&self, idx: usize) -> bool {
        match self.items.get(idx) {
            Some(FmtItem::Op { .. }) => true,
            Some(&FmtItem::Iden { tok_idx, .. }) => {
                let prev_is_dot = idx > 0 && self.op_str(idx - 1) == Some(".");
                !prev_is_dot
                    && matches!(
                        &self.lctx.tokens[tok_idx].token,
                        Token::Iden(s)
                            if matches!(
                                s.as_str(),
                                "and"
                                    | "or"
                                    | "mod"
                                    | "rem"
                                    | "quote"
                                    | "comment"
                                    | "defer"
                                    | "raise"
                                    | "warn"
                                    | "where"
                            )
                    )
            }
            _ => false,
        }
    }

    #[inline]
    fn is_label_or_iden(&self, idx: usize) -> bool {
        matches!(
            self.items.get(idx),
            Some(FmtItem::Label | FmtItem::Iden { .. })
        )
    }

    #[inline]
    fn is_actions_dot(&self, idx: usize) -> bool {
        matches!(
            self.items.get(idx),
            Some(&FmtItem::Op { tok_idx })
                if matches!(
                    &self.lctx.tokens[tok_idx].token,
                    Token::Op(op, sp) if op == "." && (sp.is_tight() || sp.is_synthetic())
                )
        )
    }

    #[inline]
    fn is_stmt_break(&self, idx: usize) -> bool {
        matches!(self.items.get(idx), Some(FmtItem::StmtBreak))
    }

    #[inline]
    fn is_semi(&self, idx: usize) -> bool {
        matches!(self.items.get(idx), Some(FmtItem::Semi))
    }

    #[inline]
    fn prev_allows_cond_bind(&self, idx: usize) -> bool {
        matches!(
            self.items.get(idx),
            Some(FmtItem::Iden {
                allows_cond_bind: true,
                ..
            })
        )
    }

    #[inline]
    fn has_trait_impl_owners(&self) -> bool {
        true
    }

    #[inline]
    fn is_absorbed_else_cond_bind(&self, idx: usize) -> bool {
        matches!(
            self.items.get(idx),
            Some(FmtItem::Iden {
                is_else_cond_bind_head: true,
                ..
            })
        )
    }
}

/// Builds flat per-scope token lists in one O(N) pass over `lctx.tokens`,
/// returning scopes in post-order (children before parents) that contain
/// `cond` / `grammar` or arm-block owners enclosing a descendant with
/// `cond` / `grammar`.
fn build_fmt_cond_scopes(
    lctx: &mut RawLookaheadCtx<'_>,
    map: &HashMap<usize, usize>,
    absorbed_else_heads: &HashSet<usize>,
) -> Vec<FmtScope> {
    let (src, tokens) = (lctx.src, lctx.tokens);
    let mut active: Vec<FmtScope> = vec![FmtScope::new(None, false, false)];
    let mut finished: Vec<FmtScope> = Vec::new();

    let mut i = 0usize;
    while i < tokens.len() {
        let scope = active.last_mut().unwrap();
        if i > 0
            && tokens[i - 1].end <= tokens[i].start
            && src[tokens[i - 1].end..tokens[i].start].contains('\n')
        {
            scope.saw_sep_since_surv = true;
            scope.saw_nl_for_cond = true;
        }
        if matches!(tokens[i].token, Token::Discard) {
            let (next_i, saw_sep) = skip_raw_tokens_discard_with_sep_cached(lctx, i);
            if next_i > i {
                if saw_sep {
                    scope.saw_nl_for_cond = true;
                }
                i = next_i;
                continue;
            }
        }
        let preceded_by_sep = scope.saw_nl_for_cond;
        if scope.saw_sep_since_surv {
            scope.saw_sep_since_surv = false;
            if let Some(prev_idx) = scope.last_surv_idx {
                if !newline_continues_stmt(
                    &tokens[prev_idx],
                    scope.last_surv_was_do_open,
                    scope.last_surv_was_after_dot,
                    &tokens[i],
                    tokens.get(i + 1),
                    scope.in_curly,
                    false,
                ) {
                    scope.items.push(FmtItem::StmtBreak);
                    scope.last_surv_idx = None;
                    scope.last_surv_was_do_open = false;
                    scope.last_surv_was_after_dot = false;
                    scope.last_surv_was_curly_entry_lit = false;
                }
            }
        }

        let in_curly = scope.in_curly;
        let prev_is_dot = scope
            .last_surv_idx
            .is_some_and(|pi| matches!(&tokens[pi].token, Token::Op(op, _) if op == "."));
        let next_is_field_op = tokens
            .get(i + 1)
            .is_some_and(|n| matches!(&n.token, Token::Op(op, _) if op == "=" || op == "::"));

        match &tokens[i].token {
            Token::Semi => {
                scope.items.push(FmtItem::Semi);
                scope.last_surv_idx = None;
                scope.last_surv_was_curly_entry_lit = false;
                scope.saw_nl_for_cond = false;
            }
            Token::Discard => {}
            Token::Open(d) => {
                let open_do_idx = if matches!(d, Delim::DoEnd) && map.contains_key(&i) {
                    scope.items.push(FmtItem::Block {
                        do_idx: i,
                        preceded_by_sep,
                    });
                    scope.record_surv(tokens, i, true, false);
                    Some(i)
                } else {
                    None
                };
                active.push(FmtScope::new(
                    open_do_idx,
                    matches!(d, Delim::Curly),
                    matches!(d, Delim::Square | Delim::Set | Delim::Curly),
                ));
            }
            Token::Close(d) => {
                if active.len() > 1 {
                    let done = active.pop().unwrap();
                    let child_cg = done.has_cg || done.has_descendant_cg;
                    if child_cg {
                        active.last_mut().unwrap().has_descendant_cg = true;
                    }
                    if done.has_cg || (done.has_descendant_cg && done.has_arm_owner) {
                        finished.push(done);
                    }
                }
                let p = active.last_mut().unwrap();
                if !matches!(d, Delim::DoEnd) {
                    p.items.push(FmtItem::Other);
                }
                p.record_surv(tokens, i, false, false);
            }
            _ if !prev_is_dot && is_do_open_with_curly(tokens, i, in_curly) => {
                if map.contains_key(&i) {
                    scope.items.push(FmtItem::Block {
                        do_idx: i,
                        preceded_by_sep,
                    });
                    scope.record_surv(tokens, i, true, false);
                    active.push(FmtScope::new(Some(i), false, false));
                } else {
                    scope.items.push(FmtItem::Semi);
                    scope.record_surv(tokens, i, true, false);
                }
            }
            _ if !prev_is_dot && is_end_close_with_curly(tokens, i, in_curly) => {
                if active.len() > 1 {
                    let done = active.pop().unwrap();
                    let child_cg = done.has_cg || done.has_descendant_cg;
                    if child_cg {
                        active.last_mut().unwrap().has_descendant_cg = true;
                    }
                    if done.has_cg || (done.has_descendant_cg && done.has_arm_owner) {
                        finished.push(done);
                    }
                }
                let p = active.last_mut().unwrap();
                p.record_surv(tokens, i, false, false);
            }
            Token::Op(_, _) => {
                scope.items.push(FmtItem::Op { tok_idx: i });
                scope.record_surv(tokens, i, false, prev_is_dot);
            }
            Token::Label(_) => {
                scope.items.push(FmtItem::Label);
                scope.record_surv(tokens, i, false, prev_is_dot);
            }
            Token::Iden(w) => {
                let is_absorbed = absorbed_else_heads.contains(&i);
                let is_else_if_head = is_absorbed && w == "if";
                let is_else_cond_bind_head =
                    is_absorbed && matches!(w.as_str(), "if-let" | "when-match");
                let allows_cond_bind = scope.prev_allows_cond_bind(tokens);
                if !prev_is_dot && !next_is_field_op {
                    if w == "cond" || w == "grammar" {
                        scope.has_cg = true;
                    } else if matches!(
                        w.as_str(),
                        "match"
                            | "handle"
                            | "restart"
                            | "handler"
                            | "on-effect"
                            | "on-raise"
                            | "on-warn"
                            | "on-restart"
                    ) {
                        scope.has_arm_owner = true;
                    }
                }
                scope.items.push(FmtItem::Iden {
                    tok_idx: i,
                    is_else_if_head,
                    is_else_cond_bind_head,
                    allows_cond_bind,
                });
                scope.record_surv(tokens, i, false, prev_is_dot);
            }
            _ => {
                scope.items.push(FmtItem::Other);
                scope.record_surv(tokens, i, false, prev_is_dot);
            }
        }
        i += 1;
    }

    while let Some(scope) = active.pop() {
        let child_cg = scope.has_cg || scope.has_descendant_cg;
        if child_cg {
            if let Some(parent) = active.last_mut() {
                parent.has_descendant_cg = true;
            }
        }
        if scope.has_cg || (scope.has_descendant_cg && scope.has_arm_owner) {
            finished.push(scope);
        }
    }
    finished
}

/// Exact top-down precomputation over `ctx.tokens` marking every `do` index
/// immediately after `cond` or `grammar [Name]` that opens a standalone
/// `cond do | ... end` or `grammar [Name] do ... end` expression via the shared
/// `parse::resolve_cond_and_grammar_exact` resolver.
fn precompute_cond_is_form(ctx: &mut FmtScanCtx<'_>) -> Vec<bool> {
    let (src, tokens) = (ctx.src, ctx.tokens);
    let mut flags = vec![false; tokens.len()];
    if !tokens
        .iter()
        .any(|t| matches!(&t.token, Token::Iden(w) if w == "cond" || w == "grammar"))
    {
        return flags;
    }
    ctx.caches.ensure_open_to_close(src, tokens);
    let map = ctx.caches.open_to_close.as_ref().unwrap();
    let absorbed_else_heads = &ctx.caches.absorbed_else_heads;
    let mut lctx = RawLookaheadCtx {
        src,
        tokens,
        open_to_close: Some(map),
        discard_end: &mut ctx.caches.raw_discard_end,
        next_is_bar: &mut ctx.caches.raw_next_is_bar,
        do_block_end: &mut ctx.caches.raw_do_block_end,
        following_do: &mut ctx.caches.raw_following_do,
        follow_from_clean: &mut ctx.caches.raw_follow_from_clean,
        follow_hard_false: &mut ctx.caches.raw_follow_hard_false,
        delim_end: &mut ctx.caches.raw_delim_end,
        handle_with_end: &mut ctx.caches.raw_handle_with_end,
        bind_eq_end: &mut ctx.caches.raw_bind_eq_end,
    };

    let scopes = build_fmt_cond_scopes(&mut lctx, map, absorbed_else_heads);
    let mut owner_cache = crate::compiler::parse::OwnerBlockCache::default();
    let mut grammar_cache: HashMap<(u64, usize), bool> = HashMap::new();
    let mut arm_do_indices: HashSet<usize> = HashSet::new();
    for (scope_idx, scope) in scopes.iter().rev().enumerate() {
        let in_arm_block = scope
            .open_do_idx
            .is_some_and(|do_idx| arm_do_indices.contains(&do_idx));
        let mut view = FmtScopeView {
            items: &scope.items,
            lctx: &mut lctx,
        };
        let out = crate::compiler::parse::resolve_cond_and_grammar_exact(
            &mut view,
            crate::compiler::parse::ResolveCondOpts {
                slice_id: scope_idx as u64,
                hard_comma: scope.hard_comma,
                check_cond_bind_prev: scope.hard_comma,
                in_arm_block,
            },
            &mut owner_cache,
            &mut grammar_cache,
        );
        for blk_idx in out.arm_blocks {
            if let Some(&FmtItem::Block { do_idx, .. }) = scope.items.get(blk_idx) {
                arm_do_indices.insert(do_idx);
            }
        }
        for (_, blk_idx) in out.cond_forms.into_iter().chain(out.grammar_forms) {
            if let Some(&FmtItem::Block { do_idx, .. }) = scope.items.get(blk_idx) {
                flags[do_idx] = true;
            }
        }
    }
    flags
}

fn consume_do_owner(
    ctx: &mut FmtScanCtx<'_>,
    do_idx: usize,
    stack: &mut FmtDoOwnerStack,
) -> BlockKind {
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
                let is_bar = raw_tokens_next_is_bar(ctx.src, ctx.tokens, do_idx, &mut ctx.caches);
                let can_be_arms = if is_bar {
                    true
                } else {
                    ctx.caches.ensure_open_to_close(ctx.src, ctx.tokens);
                    let map = ctx.caches.open_to_close.as_ref().unwrap();
                    if map.contains_key(&do_idx) {
                        let mut lctx = RawLookaheadCtx {
                            src: ctx.src,
                            tokens: ctx.tokens,
                            open_to_close: Some(map),
                            discard_end: &mut ctx.caches.raw_discard_end,
                            next_is_bar: &mut ctx.caches.raw_next_is_bar,
                            do_block_end: &mut ctx.caches.raw_do_block_end,
                            following_do: &mut ctx.caches.raw_following_do,
                            follow_from_clean: &mut ctx.caches.raw_follow_from_clean,
                            follow_hard_false: &mut ctx.caches.raw_follow_hard_false,
                            delim_end: &mut ctx.caches.raw_delim_end,
                            handle_with_end: &mut ctx.caches.raw_handle_with_end,
                            bind_eq_end: &mut ctx.caches.raw_bind_eq_end,
                        };
                        raw_do_block_info_cached(&mut lctx, do_idx).2
                    } else {
                        true
                    }
                };
                if can_be_arms {
                    stack.owners.pop();
                    BlockKind::Match
                } else {
                    BlockKind::Normal
                }
            } else {
                BlockKind::Normal
            }
        }
        Some(FmtDoOwner::ExpectNormalDo {
            needs_expr,
            has_expr,
            prev_is_op,
            is_optional_pipe,
        }) => {
            if !needs_expr || (has_expr && !prev_is_op) {
                stack.owners.pop();
                if is_optional_pipe
                    && raw_tokens_next_is_bar(ctx.src, ctx.tokens, do_idx, &mut ctx.caches)
                {
                    return BlockKind::Match;
                }
            }
            BlockKind::Normal
        }
        Some(FmtDoOwner::HandleBeforeWith | FmtDoOwner::BindBeforeEq { .. }) | None => {
            BlockKind::Normal
        }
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
        follow_from_clean: &mut caches.raw_follow_from_clean,
        follow_hard_false: &mut caches.raw_follow_hard_false,
        delim_end: &mut caches.raw_delim_end,
        handle_with_end: &mut caches.raw_handle_with_end,
        bind_eq_end: &mut caches.raw_bind_eq_end,
    };
    skip_raw_discards_with_lctx(&mut lctx, pos, limit)
}

fn skip_raw_discards_before(ctx: &mut FmtScanCtx<'_>, pos: usize, limit: usize) -> usize {
    skip_raw_discards_with_caches(ctx.src, ctx.tokens, pos, limit, &mut ctx.caches)
}

/// Returns `true` when a `;` separating a statement spanning
/// `stmt_start_idx..stmt_end_idx` from the next surviving token starting at
/// `next_line_idx` acts as a semantically significant barrier preventing
/// adjacent statements from fusing in the parser (standalone `name :: ...`
/// signatures, `name pat... = ...` function clauses, and `name :: multi`
/// headers or clauses followed by the same `name` or `|`).
fn trailing_eol_semi_is_semantic_for(
    ctx: &mut FmtScanCtx<'_>,
    stmt_end_idx: usize,
    next_line_idx: usize,
    stmt_start_idx: Option<usize>,
    use_active_multi: bool,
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
    if use_active_multi {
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
    }

    let Some(raw_s) = stmt_start_idx else {
        return false;
    };
    let s = skip_raw_discards_before(ctx, raw_s, stmt_end_idx);
    if s >= stmt_end_idx {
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

    let after_head = skip_raw_discards_before(ctx, s + 1, stmt_end_idx);
    if after_head >= stmt_end_idx {
        return false;
    }

    // 2. Standalone type signature (`name :: ...`) or `name :: multi ...`.
    if matches!(&tokens[after_head].token, Token::Op(op, _) if op == "::") {
        let after_colon = skip_raw_discards_before(ctx, after_head + 1, stmt_end_idx);
        let is_multi_hdr = after_colon < stmt_end_idx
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
            follow_from_clean: &mut ctx.caches.raw_follow_from_clean,
            follow_hard_false: &mut ctx.caches.raw_follow_hard_false,
            delim_end: &mut ctx.caches.raw_delim_end,
            handle_with_end: &mut ctx.caches.raw_handle_with_end,
            bind_eq_end: &mut ctx.caches.raw_bind_eq_end,
        };
        let mut has_top_eq = false;
        let mut j = after_colon;
        while j < stmt_end_idx {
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
        follow_from_clean: &mut ctx.caches.raw_follow_from_clean,
        follow_hard_false: &mut ctx.caches.raw_follow_hard_false,
        delim_end: &mut ctx.caches.raw_delim_end,
        handle_with_end: &mut ctx.caches.raw_handle_with_end,
        bind_eq_end: &mut ctx.caches.raw_bind_eq_end,
    };
    let mut j = after_head;
    let mut saw_param_tok = false;
    while j < stmt_end_idx {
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
                let body_start = skip_raw_discards_with_lctx(&mut lctx, j + 1, stmt_end_idx);
                return body_start < stmt_end_idx;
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
            if trailing_eol_semi_is_semantic_for(
                ctx,
                idx,
                k,
                st.stmt_start_idx,
                true,
                st,
                delim_stack,
            ) {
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

fn any_recited_clause_bar_with_lctx(
    lctx: &mut RawLookaheadCtx<'_>,
    idx: usize,
) -> Option<((usize, usize), usize)> {
    if !matches!(lctx.tokens.get(idx)?.token, Token::Iden(_)) {
        return None;
    }
    let name_span = (lctx.tokens[idx].start, lctx.tokens[idx].end);
    let mut prev_end = lctx.tokens[idx].end;
    let mut p = idx + 1;
    while p < lctx.tokens.len() && matches!(lctx.tokens[p].token, Token::Discard) {
        if prev_end <= lctx.tokens[p].start
            && lctx.src[prev_end..lctx.tokens[p].start].contains('\n')
        {
            return None;
        }
        let next_p = skip_raw_tokens_discard_cached(lctx, p);
        if next_p <= p {
            return None;
        }
        prev_end = lctx.tokens[next_p - 1].end;
        p = next_p;
    }
    if p < lctx.tokens.len()
        && prev_end <= lctx.tokens[p].start
        && !lctx.src[prev_end..lctx.tokens[p].start].contains('\n')
        && matches!(&lctx.tokens[p].token, Token::Op(op, _) if op == "|")
    {
        Some((name_span, p))
    } else {
        None
    }
}

fn recited_multi_clause_bar_with_lctx(
    lctx: &mut RawLookaheadCtx<'_>,
    idx: usize,
    name: &str,
) -> Option<usize> {
    let (sp, bar_idx) = any_recited_clause_bar_with_lctx(lctx, idx)?;
    (&lctx.src[sp.0..sp.1] == name).then_some(bar_idx)
}

fn is_recited_multi_clause_start(ctx: &mut FmtScanCtx<'_>, idx: usize, name: &str) -> bool {
    let mut lctx = RawLookaheadCtx {
        src: ctx.src,
        tokens: ctx.tokens,
        open_to_close: ctx.caches.open_to_close.as_ref(),
        discard_end: &mut ctx.caches.raw_discard_end,
        next_is_bar: &mut ctx.caches.raw_next_is_bar,
        do_block_end: &mut ctx.caches.raw_do_block_end,
        following_do: &mut ctx.caches.raw_following_do,
        follow_from_clean: &mut ctx.caches.raw_follow_from_clean,
        follow_hard_false: &mut ctx.caches.raw_follow_hard_false,
        delim_end: &mut ctx.caches.raw_delim_end,
        handle_with_end: &mut ctx.caches.raw_handle_with_end,
        bind_eq_end: &mut ctx.caches.raw_bind_eq_end,
    };
    recited_multi_clause_bar_with_lctx(&mut lctx, idx, name).is_some()
}

#[derive(Clone, Copy)]
enum MultiClauseStep {
    End,
    Fail,
    NextOmitted(usize),
    NextRecited(usize),
}

enum ContLineOut {
    End,
    Fail,
    NextLine {
        next_j: usize,
        last_prev_surv: usize,
        last_was_after_dot: bool,
        saw_arrow: bool,
        saw_bar_after_arrow: bool,
    },
}

fn scan_cont_line_tokens(
    lctx: &mut RawLookaheadCtx<'_>,
    line_start: usize,
    enclosing_in_curly: bool,
    entry_prev_is_dot: bool,
    mut saw_arrow: bool,
    mut saw_bar_after_arrow: bool,
) -> ContLineOut {
    let (src, tokens) = (lctx.src, lctx.tokens);
    let map = lctx.open_to_close.unwrap();
    let mut k = line_start;
    let mut prev_surv = line_start;
    let mut prev_surv_was_after_dot = false;
    let mut has_prev = false;
    while k < tokens.len() {
        if k > line_start
            && tokens[k - 1].end <= tokens[k].start
            && src[tokens[k - 1].end..tokens[k].start].contains('\n')
        {
            break;
        }
        if matches!(tokens[k].token, Token::Discard) {
            let next_k = skip_raw_discards_with_lctx(lctx, k, tokens.len());
            k = if next_k > k { next_k } else { k + 1 };
            continue;
        }
        let prev_surv_is_dot = if has_prev {
            matches!(&tokens[prev_surv].token, Token::Op(op, _) if op == ".")
        } else {
            entry_prev_is_dot
        };
        match &tokens[k].token {
            Token::Open(_) => {
                if let Some(&close_idx) = map.get(&k) {
                    prev_surv = close_idx;
                    prev_surv_was_after_dot = false;
                    has_prev = true;
                    k = close_idx + 1;
                    continue;
                }
                return ContLineOut::Fail;
            }
            _ if !prev_surv_is_dot && is_do_open_with_curly(tokens, k, enclosing_in_curly) => {
                if let Some(&close_idx) = map.get(&k) {
                    prev_surv = close_idx;
                    prev_surv_was_after_dot = false;
                    has_prev = true;
                    k = close_idx + 1;
                    continue;
                }
                return ContLineOut::Fail;
            }
            Token::Semi | Token::Close(_) => return ContLineOut::End,
            _ if !prev_surv_is_dot && is_end_close_with_curly(tokens, k, enclosing_in_curly) => {
                return ContLineOut::End;
            }
            Token::Op(op, _) if op == "->" => {
                if saw_bar_after_arrow {
                    return ContLineOut::Fail;
                }
                saw_arrow = true;
                prev_surv_was_after_dot = false;
                prev_surv = k;
                has_prev = true;
            }
            Token::Op(op, _) if op == "|" && saw_arrow => {
                saw_bar_after_arrow = true;
                prev_surv_was_after_dot = false;
                prev_surv = k;
                has_prev = true;
            }
            _ => {
                prev_surv_was_after_dot = prev_surv_is_dot;
                prev_surv = k;
                has_prev = true;
            }
        }
        k += 1;
    }
    ContLineOut::NextLine {
        next_j: k,
        last_prev_surv: prev_surv,
        last_was_after_dot: prev_surv_was_after_dot,
        saw_arrow,
        saw_bar_after_arrow,
    }
}

fn ensure_cont_run(
    lctx: &mut RawLookaheadCtx<'_>,
    start_key: (usize, bool, u8, bool),
    cont_cache: &mut ContRunCache,
) -> (usize, usize) {
    if let Some(&loc) = cont_cache.line_to_run.get(&start_key) {
        return loc;
    }
    let (mut cur_j, enclosing_in_curly, mut cur_arrow, mut cur_dot) = start_key;
    let mut keys: Vec<(usize, bool, u8, bool)> = Vec::new();
    let mut pending_intercepts: Vec<((usize, usize), usize, usize)> = Vec::new();
    let mut rel_step = 0usize;
    let tail = loop {
        keys.push((cur_j, enclosing_in_curly, cur_arrow, cur_dot));
        match scan_cont_line_tokens(
            lctx,
            cur_j,
            enclosing_in_curly,
            cur_dot,
            cur_arrow >= 1,
            cur_arrow == 2,
        ) {
            ContLineOut::End => break ContRunTail::End,
            ContLineOut::Fail => break ContRunTail::Fail,
            ContLineOut::NextLine {
                next_j,
                last_prev_surv,
                last_was_after_dot,
                saw_arrow,
                saw_bar_after_arrow,
            } => {
                let next_j = skip_raw_discards_with_lctx(lctx, next_j, lctx.tokens.len());
                if next_j >= lctx.tokens.len() || matches!(lctx.tokens[next_j].token, Token::Semi) {
                    break ContRunTail::End;
                }
                if matches!(&lctx.tokens[next_j].token, Token::Op(op, _) if op == "|") {
                    break ContRunTail::NextOmitted(next_j);
                }
                if let Some((sp, _)) = any_recited_clause_bar_with_lctx(lctx, next_j) {
                    pending_intercepts.push((sp, rel_step + 1, next_j));
                }
                let next_after = skip_raw_discards_with_lctx(lctx, next_j + 1, lctx.tokens.len());
                let is_cont = newline_continues_stmt(
                    &lctx.tokens[last_prev_surv],
                    false,
                    last_was_after_dot,
                    &lctx.tokens[next_j],
                    lctx.tokens.get(next_after),
                    enclosing_in_curly,
                    false,
                );
                if !is_cont {
                    break ContRunTail::End;
                }
                let next_arrow = if saw_bar_after_arrow {
                    2
                } else if saw_arrow {
                    1
                } else {
                    0
                };
                let next_dot =
                    matches!(&lctx.tokens[last_prev_surv].token, Token::Op(op, _) if op == ".");
                let next_key = (next_j, enclosing_in_curly, next_arrow, next_dot);
                if let Some(&(nrid, nstep)) = cont_cache.line_to_run.get(&next_key) {
                    break ContRunTail::NextRun(nrid, nstep);
                }
                cur_j = next_j;
                cur_arrow = next_arrow;
                cur_dot = next_dot;
                rel_step += 1;
            }
        }
    };
    let count = keys.len();
    if let ContRunTail::NextRun(nrid, nstep) = tail {
        if nstep == cont_cache.runs[nrid].start_step && nstep >= count {
            let new_start = nstep - count;
            let run = &mut cont_cache.runs[nrid];
            run.start_step = new_start;
            for (rel, key) in keys.into_iter().enumerate() {
                cont_cache.line_to_run.insert(key, (nrid, new_start + rel));
            }
            for (sp, rel_st, tok_idx) in pending_intercepts {
                run.intercepts
                    .entry(lctx.src[sp.0..sp.1].to_string())
                    .or_default()
                    .insert(new_start + rel_st, tok_idx);
            }
            return (nrid, new_start);
        }
    }
    let rid = cont_cache.runs.len();
    let base = usize::MAX / 2;
    let mut intercepts: HashMap<String, BTreeMap<usize, usize>> = HashMap::new();
    for (rel, key) in keys.into_iter().enumerate() {
        cont_cache.line_to_run.insert(key, (rid, base + rel));
    }
    for (sp, rel_st, tok_idx) in pending_intercepts {
        intercepts
            .entry(lctx.src[sp.0..sp.1].to_string())
            .or_default()
            .insert(base + rel_st, tok_idx);
    }
    cont_cache.runs.push(ContRunInfo {
        start_step: base,
        intercepts,
        tail: Some(tail),
    });
    (rid, base)
}

fn resolve_cont_run(
    lctx: &mut RawLookaheadCtx<'_>,
    start_key: (usize, bool, u8, bool),
    target: &str,
    cont_cache: &mut ContRunCache,
) -> MultiClauseStep {
    let (mut rid, mut step) = ensure_cont_run(lctx, start_key, cont_cache);
    loop {
        let run = &cont_cache.runs[rid];
        if let Some(map) = run.intercepts.get(target) {
            if let Some((_, &tok_idx)) = map
                .range((
                    core::ops::Bound::Excluded(step),
                    core::ops::Bound::Unbounded,
                ))
                .next()
            {
                return MultiClauseStep::NextRecited(tok_idx);
            }
        }
        match run.tail.unwrap() {
            ContRunTail::End => return MultiClauseStep::End,
            ContRunTail::Fail => return MultiClauseStep::Fail,
            ContRunTail::NextOmitted(ni) => return MultiClauseStep::NextOmitted(ni),
            ContRunTail::NextRun(nrid, nstep) => {
                rid = nrid;
                step = nstep;
            }
        }
    }
}

/// Scans a single `multi` clause body starting right after its leading `|`
/// (at `start_after_bar`) and any continuation lines. When `match_name` is
/// `None` (default omitted-head scan), every `ident |` encountered on
/// continuation lines is recorded into `intercepts` before scanning that line
/// as a continuation. When `match_name` is `Some(target)` and `cont_cache` is
/// provided, continuation runs are resolved via `ContRunCache` in O(log N).
fn scan_multi_clause_body(
    lctx: &mut RawLookaheadCtx<'_>,
    start_after_bar: usize,
    enclosing_in_curly: bool,
    match_name: Option<&str>,
    mut intercepts: Option<&mut Vec<((usize, usize), usize)>>,
    mut cont_cache: Option<&mut ContRunCache>,
) -> MultiClauseStep {
    let (src, tokens) = (lctx.src, lctx.tokens);
    let map = lctx.open_to_close.unwrap();
    let mut saw_arrow = false;
    let mut saw_bar_after_arrow = false;
    let mut j = start_after_bar;
    let mut prev_surv = j.saturating_sub(1);
    let mut prev_surv_was_after_dot = false;
    while j < tokens.len() {
        if tokens[j - 1].end <= tokens[j].start
            && src[tokens[j - 1].end..tokens[j].start].contains('\n')
        {
            break;
        }
        if matches!(tokens[j].token, Token::Discard) {
            let next_j = skip_raw_discards_with_lctx(lctx, j, tokens.len());
            j = if next_j > j { next_j } else { j + 1 };
            continue;
        }
        let prev_surv_is_dot = matches!(&tokens[prev_surv].token, Token::Op(op, _) if op == ".");
        match &tokens[j].token {
            Token::Semi | Token::Close(_) => return MultiClauseStep::End,
            Token::Open(_) => {
                if let Some(&close_idx) = map.get(&j) {
                    prev_surv = close_idx;
                    prev_surv_was_after_dot = false;
                    j = close_idx + 1;
                    continue;
                }
                return MultiClauseStep::Fail;
            }
            _ if !prev_surv_is_dot && is_do_open_with_curly(tokens, j, enclosing_in_curly) => {
                if let Some(&close_idx) = map.get(&j) {
                    prev_surv = close_idx;
                    prev_surv_was_after_dot = false;
                    j = close_idx + 1;
                    continue;
                }
                return MultiClauseStep::Fail;
            }
            _ if !prev_surv_is_dot && is_end_close_with_curly(tokens, j, enclosing_in_curly) => {
                return MultiClauseStep::End;
            }
            Token::Op(op, _) if op == "->" => {
                if saw_bar_after_arrow {
                    return MultiClauseStep::Fail;
                }
                saw_arrow = true;
                prev_surv_was_after_dot = false;
                prev_surv = j;
            }
            Token::Op(op, _) if op == "|" && saw_arrow => {
                saw_bar_after_arrow = true;
                prev_surv_was_after_dot = false;
                prev_surv = j;
            }
            _ => {
                prev_surv_was_after_dot = prev_surv_is_dot;
                prev_surv = j;
            }
        }
        j += 1;
    }

    while j < tokens.len() {
        j = skip_raw_discards_with_lctx(lctx, j, tokens.len());
        if j >= tokens.len() || matches!(tokens[j].token, Token::Semi) {
            return MultiClauseStep::End;
        }
        if matches!(&tokens[j].token, Token::Op(op, _) if op == "|") {
            return MultiClauseStep::NextOmitted(j);
        }
        if let Some((sp, _)) = any_recited_clause_bar_with_lctx(lctx, j) {
            if let Some(target) = match_name {
                if &src[sp.0..sp.1] == target {
                    return MultiClauseStep::NextRecited(j);
                }
            } else if let Some(ref mut list) = intercepts {
                list.push((sp, j));
            }
        }
        let next_after_j = skip_raw_discards_with_lctx(lctx, j + 1, tokens.len());
        let is_cont = newline_continues_stmt(
            &tokens[prev_surv],
            false,
            prev_surv_was_after_dot,
            &tokens[j],
            tokens.get(next_after_j),
            enclosing_in_curly,
            false,
        );
        if !is_cont {
            return MultiClauseStep::End;
        }
        let entry_prev_is_dot =
            matches!(&tokens[prev_surv].token, Token::Op(op, _) if op == ".");
        if let (Some(target), Some(cc)) = (match_name, cont_cache.as_deref_mut()) {
            let arrow_state = if saw_bar_after_arrow {
                2
            } else if saw_arrow {
                1
            } else {
                0
            };
            return resolve_cont_run(
                lctx,
                (j, enclosing_in_curly, arrow_state, entry_prev_is_dot),
                target,
                cc,
            );
        }
        match scan_cont_line_tokens(
            lctx,
            j,
            enclosing_in_curly,
            entry_prev_is_dot,
            saw_arrow,
            saw_bar_after_arrow,
        ) {
            ContLineOut::End => return MultiClauseStep::End,
            ContLineOut::Fail => return MultiClauseStep::Fail,
            ContLineOut::NextLine {
                next_j,
                last_prev_surv,
                last_was_after_dot,
                saw_arrow: sa,
                saw_bar_after_arrow: sba,
            } => {
                j = next_j;
                prev_surv = last_prev_surv;
                prev_surv_was_after_dot = last_was_after_dot;
                saw_arrow = sa;
                saw_bar_after_arrow = sba;
            }
        }
    }
    MultiClauseStep::End
}

fn ensure_omitted_multi_chain(
    lctx: &mut RawLookaheadCtx<'_>,
    start_i: usize,
    enclosing_in_curly: bool,
    multi_chains: &mut Vec<MultiChainInfo>,
    clause_to_chain: &mut HashMap<(usize, bool), (usize, usize)>,
) -> (usize, usize) {
    if let Some(&loc) = clause_to_chain.get(&(start_i, enclosing_in_curly)) {
        return loc;
    }
    let mut cur = start_i;
    let mut rel_step = 0usize;
    let mut clauses: Vec<usize> = Vec::new();
    let mut pending_intercepts: Vec<((usize, usize), usize, usize)> = Vec::new();
    let mut step_intercepts: Vec<((usize, usize), usize)> = Vec::new();
    let tail = loop {
        clauses.push(cur);
        step_intercepts.clear();
        let outcome = scan_multi_clause_body(
            lctx,
            cur + 1,
            enclosing_in_curly,
            None,
            Some(&mut step_intercepts),
            None,
        );
        for &(sp, r_idx) in &step_intercepts {
            pending_intercepts.push((sp, rel_step, r_idx));
        }
        match outcome {
            MultiClauseStep::End => break MultiChainTail::End,
            MultiClauseStep::Fail => break MultiChainTail::Fail,
            MultiClauseStep::NextOmitted(next_i) => {
                if let Some(&(next_cid, next_step)) =
                    clause_to_chain.get(&(next_i, enclosing_in_curly))
                {
                    break MultiChainTail::NextChain(next_cid, next_step);
                }
                cur = next_i;
                rel_step += 1;
            }
            MultiClauseStep::NextRecited(_) => unreachable!(),
        }
    };
    let count = clauses.len();
    if let MultiChainTail::NextChain(ncid, nstep) = tail {
        if nstep == multi_chains[ncid].start_step && nstep >= count {
            let new_start = nstep - count;
            let chain = &mut multi_chains[ncid];
            chain.start_step = new_start;
            for (rel, cur_i) in clauses.into_iter().enumerate() {
                clause_to_chain.insert((cur_i, enclosing_in_curly), (ncid, new_start + rel));
            }
            for (sp, rel_st, r_idx) in pending_intercepts {
                chain
                    .intercepts
                    .entry(lctx.src[sp.0..sp.1].to_string())
                    .or_default()
                    .entry(new_start + rel_st)
                    .or_insert(r_idx);
            }
            return (ncid, new_start);
        }
    }
    let chain_id = multi_chains.len();
    let base = usize::MAX / 2;
    let mut intercepts: HashMap<String, BTreeMap<usize, usize>> = HashMap::new();
    for (rel, cur_i) in clauses.into_iter().enumerate() {
        clause_to_chain.insert((cur_i, enclosing_in_curly), (chain_id, base + rel));
    }
    for (sp, rel_st, r_idx) in pending_intercepts {
        intercepts
            .entry(lctx.src[sp.0..sp.1].to_string())
            .or_default()
            .entry(base + rel_st)
            .or_insert(r_idx);
    }
    multi_chains.push(MultiChainInfo {
        start_step: base,
        intercepts,
        tail: Some(tail),
    });
    (chain_id, base)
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
    let mut visited_recited: Vec<usize> = Vec::new();
    let res = {
        let map = caches.open_to_close.as_ref().unwrap();
        let mut lctx = RawLookaheadCtx {
            src,
            tokens,
            open_to_close: Some(map),
            discard_end: &mut caches.raw_discard_end,
            next_is_bar: &mut caches.raw_next_is_bar,
            do_block_end: &mut caches.raw_do_block_end,
            following_do: &mut caches.raw_following_do,
            follow_from_clean: &mut caches.raw_follow_from_clean,
            follow_hard_false: &mut caches.raw_follow_hard_false,
            delim_end: &mut caches.raw_delim_end,
            handle_with_end: &mut caches.raw_handle_with_end,
            bind_eq_end: &mut caches.raw_bind_eq_end,
        };
        let mut i = first_clause_idx;
        let mut res = true;
        'clauses: while i < tokens.len() {
            i = skip_raw_discards_with_lctx(&mut lctx, i, tokens.len());
            if i >= tokens.len() {
                break;
            }
            if matches!(&tokens[i].token, Token::Op(op, _) if op == "|") {
                let (mut cid, mut step) = ensure_omitted_multi_chain(
                    &mut lctx,
                    i,
                    enclosing_in_curly,
                    &mut caches.multi_chains,
                    &mut caches.clause_to_chain,
                );
                loop {
                    let chain = &caches.multi_chains[cid];
                    if let Some(map) = chain.intercepts.get(name) {
                        if let Some((_, &recited_idx)) = map.range(step..).next() {
                            i = recited_idx;
                            continue 'clauses;
                        }
                    }
                    match chain.tail.unwrap() {
                        MultiChainTail::End => {
                            res = true;
                            break 'clauses;
                        }
                        MultiChainTail::Fail => {
                            res = false;
                            break 'clauses;
                        }
                        MultiChainTail::NextChain(ncid, nstep) => {
                            cid = ncid;
                            step = nstep;
                        }
                    }
                }
            }
            let Some((sp, bar_idx)) = any_recited_clause_bar_with_lctx(&mut lctx, i) else {
                break;
            };
            if &src[sp.0..sp.1] != name {
                break;
            }
            if let Some(&cached) = caches.multi_recited_res.get(&(i, enclosing_in_curly)) {
                res = cached;
                break;
            }
            visited_recited.push(i);
            match scan_multi_clause_body(
                &mut lctx,
                bar_idx + 1,
                enclosing_in_curly,
                Some(name),
                None,
                Some(&mut caches.cont_runs),
            ) {
                MultiClauseStep::End => {
                    res = true;
                    break;
                }
                MultiClauseStep::Fail => {
                    res = false;
                    break;
                }
                MultiClauseStep::NextOmitted(ni) | MultiClauseStep::NextRecited(ni) => {
                    i = ni;
                }
            }
        }
        res
    };
    for vr in visited_recited {
        caches
            .multi_recited_res
            .insert((vr, enclosing_in_curly), res);
    }
    res
}

fn detect_multi_header<'a>(
    ctx: &mut FmtScanCtx<'a>,
    name_idx: usize,
    colon_idx: usize,
    multi_idx: usize,
    delim_stack: &[OpenDelim],
    current_line_indent: usize,
) -> Option<ActiveMulti<'a>> {
    let src = ctx.src;
    let tokens = ctx.tokens;
    let caches = &mut ctx.caches;
    if !delim_stack
        .last()
        .is_none_or(|d| d.delim == Delim::DoEnd && d.block_kind == BlockKind::Normal)
    {
        return None;
    }
    let Token::Iden(name) = &tokens[name_idx].token else {
        return None;
    };
    if !is_valid_sig_binding_name(name) {
        return None;
    }
    if !matches!(&tokens[colon_idx].token, Token::Op(op, _) if op == "::") {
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
    let starts_bar = matches!(&tokens[k].token, Token::Op(op, _) if op == "|");
    let starts_recited = if starts_bar {
        false
    } else {
        let mut lctx = RawLookaheadCtx {
            src,
            tokens,
            open_to_close: caches.open_to_close.as_ref(),
            discard_end: &mut caches.raw_discard_end,
            next_is_bar: &mut caches.raw_next_is_bar,
            do_block_end: &mut caches.raw_do_block_end,
            following_do: &mut caches.raw_following_do,
            follow_from_clean: &mut caches.raw_follow_from_clean,
            follow_hard_false: &mut caches.raw_follow_hard_false,
            delim_end: &mut caches.raw_delim_end,
            handle_with_end: &mut caches.raw_handle_with_end,
            bind_eq_end: &mut caches.raw_bind_eq_end,
        };
        recited_multi_clause_bar_with_lctx(&mut lctx, k, name).is_some()
    };
    if !starts_bar && !starts_recited {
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
    first_prev_is_dot: bool,
) -> usize {
    let mut count = 0;
    let mut i = idx;
    let mut sim_depth = delim_stack.len();
    while i < tokens.len()
        && (matches!(tokens[i].token, Token::Close(_))
            || (!(i == idx && first_prev_is_dot)
                && is_end_close_token(tokens, i, &delim_stack[..sim_depth])))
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
    allow_leading_arrow: bool,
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
        if !matches!(op.as_str(), "@" | "$" | "..$" | "$$" | "..")
            && (allow_leading_arrow || op != "->")
            && !is_attached_unary
        {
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
pub(crate) fn test_precompute_cond_and_grammar_flags(src: &str) -> (Vec<usize>, Vec<bool>) {
    let lexed =
        crate::compiler::lex::Lexer::lex(crate::common::Source::named(src, "<fmt_pre_test>"))
            .expect("lex");
    let raw: Vec<RawToken<'_>> = lexed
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
    let do_positions: Vec<usize> = raw
        .iter()
        .enumerate()
        .filter_map(|(idx, t)| {
            (matches!(&t.token, Token::Iden(s) if s == "do")
                && idx > 0
                && matches!(
                    &raw[idx - 1].token,
                    Token::Iden(prev) if prev == "cond" || prev == "grammar"
                ))
            .then_some(idx)
        })
        .collect();
    let mut ctx = FmtScanCtx {
        src,
        tokens: &raw,
        caches: ScanCaches::default(),
    };
    let flags = precompute_cond_is_form(&mut ctx);
    let picked = do_positions.iter().map(|&idx| flags[idx]).collect();
    (do_positions, picked)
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

    #[test]
    fn wave13b15_audit_r13_multi_chain_and_grammar_precompute_parity() {
        fn lex_raw(src: &str) -> Vec<RawToken<'_>> {
            let lexed = Lexer::lex(Source::named(src, "<r13_fmt_parity>")).expect("lex");
            lexed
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
                .collect()
        }

        // 1. R13-A-HIGH-2 / R14-A-HIGH-2: randomized parity test for `MultiChainInfo`
        //    and `ContRunCache` vs fresh uncached `ScanCaches::default()` across 800 random
        //    multi-block programs with omitted `|` clauses, multiple distinct recited heads
        //    `a|b|c|d|e`, continuation `+`/`->`/`.`, secondary `| ... ->` arms, and `#_`
        //    discards, tested in BOTH forward and reverse query orders.
        let lines_vocab = [
            "| 0 +",
            "| 0 -> 1",
            "| 0 -> 1 +",
            "| 0 -> 1 | 2 -> 3",
            "a | 0 +",
            "a | 0 -> 1",
            "a | 0 -> 1 +",
            "b | 0 +",
            "b | 0 -> 2",
            "c | 0 +",
            "c | 0 -> 3 | 4 -> 5",
            "d | 0 +",
            "e | 0 .",
            "0 +",
            "f :: multi",
            "g :: multi",
            "#_ ignored",
            "x",
        ];
        let names = ["f", "g", "a", "b", "c", "d", "e", "other"];
        let mut seed: u64 = 0x517C_C1B7_2722_0A95;
        let next_rng = |s: &mut u64| -> usize {
            *s ^= *s << 13;
            *s ^= *s >> 7;
            *s ^= *s << 17;
            *s as usize
        };
        for case_idx in 0..800usize {
            let nlines = 4 + (next_rng(&mut seed) % 12);
            let mut src = String::new();
            for _ in 0..nlines {
                src.push_str(lines_vocab[next_rng(&mut seed) % lines_vocab.len()]);
                src.push('\n');
            }
            let raw = lex_raw(&src);
            let reverse_order = case_idx % 2 == 1;
            for &in_curly in &[false, true] {
                let mut shared = ScanCaches::default();
                let starts: Vec<usize> = if reverse_order {
                    (0..raw.len()).rev().collect()
                } else {
                    (0..raw.len()).collect()
                };
                for start in starts {
                    for &name in &names {
                        let cached = multi_block_allows_recite(
                            &src,
                            &raw,
                            start,
                            name,
                            in_curly,
                            &mut shared,
                        );
                        let mut fresh = ScanCaches::default();
                        let uncached = multi_block_allows_recite(
                            &src,
                            &raw,
                            start,
                            name,
                            in_curly,
                            &mut fresh,
                        );
                        assert_eq!(
                            cached, uncached,
                            "R14-A-HIGH-2 MultiChain/ContRun parity mismatch case={case_idx} rev={reverse_order} start={start} name={name} in_curly={in_curly} src={src:?}"
                        );
                    }
                }
            }
        }

        // 1b. R14-A-HIGH-2: distinct recited heads 19.38 KB perf reproducer (forward AND reverse).
        let mut r14_fwd = String::new();
        for i in 0..400 {
            r14_fwd.push_str(&format!("f{i} :: multi\n| 0 +\n"));
        }
        for i in 0..400 {
            r14_fwd.push_str(&format!("f{i} | 0 +\n"));
        }
        for _ in 0..1800 {
            r14_fwd.push_str("0 +\n");
        }
        assert!(r14_fwd.len() < 20_500);
        #[cfg(feature = "std")]
        let t_fwd = std::time::Instant::now();
        let _ = format_source(&r14_fwd).expect("R14-A-HIGH-2 forward format");
        #[cfg(feature = "std")]
        assert!(
            t_fwd.elapsed() < std::time::Duration::from_secs(2),
            "R14-A-HIGH-2 forward took {:?}",
            t_fwd.elapsed()
        );

        let mut r14_rev = String::new();
        for i in (0..400).rev() {
            r14_rev.push_str(&format!("f{i} :: multi\n| 0 +\n"));
        }
        for i in 0..400 {
            r14_rev.push_str(&format!("f{i} | 0 +\n"));
        }
        for _ in 0..1800 {
            r14_rev.push_str("0 +\n");
        }
        #[cfg(feature = "std")]
        let t_rev = std::time::Instant::now();
        let _ = format_source(&r14_rev).expect("R14-A-HIGH-2 reverse format");
        #[cfg(feature = "std")]
        assert!(
            t_rev.elapsed() < std::time::Duration::from_secs(2),
            "R14-A-HIGH-2 reverse took {:?}",
            t_rev.elapsed()
        );

        // 2. R13-B-HIGH-2: `precompute_cond_is_form` marks `grammar_do_is_form`
        //    accurately for `when-pipe grammar do ... end do | ... end`.
        let wp_gram = "when-pipe grammar do\n    rule r { \"a\" }\nend do\n    | x :: Int -> if-let Some [a] = y do a end\nend\n";
        let raw_wp = lex_raw(wp_gram);
        let first_do = raw_wp
            .iter()
            .position(|t| matches!(&t.token, Token::Iden(s) if s == "do"))
            .unwrap();
        let mut ctx = FmtScanCtx {
            src: wp_gram,
            tokens: &raw_wp,
            caches: ScanCaches::default(),
        };
        assert!(
            ctx.grammar_do_is_form(first_do),
            "R13-B-HIGH-2: grammar inside `when-pipe grammar do ... end do | ... end` must be marked as standalone grammar form"
        );
    }

    #[test]
    fn wave13b15_audit_r16_format_remediation_tests() {
        fn lex_raw(src: &str) -> Vec<RawToken<'_>> {
            let lexed = Lexer::lex(Source::named(src, "<r16_fmt>")).expect("lex");
            lexed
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
                .collect()
        }

        // 1. R16-A-MED-1: reverse-order queries on `ensure_omitted_multi_chain` must stay O(N)
        //    by prepending onto the existing `MultiChainInfo` head instead of forming a linked list.
        let mut rev_omitted = String::new();
        let n_clauses = 800usize;
        for i in 0..n_clauses {
            rev_omitted.push_str(&format!("| {i} -> {i}\n"));
        }
        let toks = lex_raw(&rev_omitted);
        let mut caches = ScanCaches::default();
        caches.ensure_open_to_close(&rev_omitted, &toks);
        let bar_indices: Vec<usize> = toks
            .iter()
            .enumerate()
            .filter_map(|(idx, t)| matches!(&t.token, Token::Op(op, _) if op == "|").then_some(idx))
            .collect();
        assert_eq!(bar_indices.len(), n_clauses);
        #[cfg(feature = "std")]
        let t0 = std::time::Instant::now();
        {
            let map = caches.open_to_close.as_ref().unwrap();
            let mut lctx = RawLookaheadCtx {
                src: &rev_omitted,
                tokens: &toks,
                open_to_close: Some(map),
                discard_end: &mut caches.raw_discard_end,
                next_is_bar: &mut caches.raw_next_is_bar,
                do_block_end: &mut caches.raw_do_block_end,
                following_do: &mut caches.raw_following_do,
                follow_from_clean: &mut caches.raw_follow_from_clean,
                follow_hard_false: &mut caches.raw_follow_hard_false,
                delim_end: &mut caches.raw_delim_end,
                handle_with_end: &mut caches.raw_handle_with_end,
                bind_eq_end: &mut caches.raw_bind_eq_end,
            };
            for &bar_i in bar_indices.iter().rev() {
                let _ = ensure_omitted_multi_chain(
                    &mut lctx,
                    bar_i,
                    false,
                    &mut caches.multi_chains,
                    &mut caches.clause_to_chain,
                );
            }
        }
        assert_eq!(
            caches.multi_chains.len(),
            1,
            "R16-A-MED-1: reverse-order omitted multi chain must coalesce into a single chain"
        );
        #[cfg(feature = "std")]
        assert!(
            t0.elapsed() < std::time::Duration::from_millis(500),
            "R16-A-MED-1 reverse chain build took {:?}",
            t0.elapsed()
        );

        // 2. R16-B-CRIT-1 / R16-A-HIGH-6: `where` guard boundary never leaks into following
        //    arm bodies, contract lambdas, or subsequent arms.
        let where_cases: &[(&str, &[bool])] = &[
            (
                "match 1 do\n    | x where x > 0 -> when-pipe cond do | true -> Some 1 end |> z -> z do | n -> n end\n    | _ -> 0\nend",
                &[true],
            ),
            (
                "type Pos = Int where n -> when-pipe cond do | true -> Some 1 end |> z -> z do | n -> n end",
                &[true],
            ),
            (
                "match x do\n    | a where ok -> 1\n    | b -> match cond do | 1 -> 2 end + f :: Int -> Int do | 3 -> 4 end\nend",
                &[true],
            ),
            (
                "match 1 do\n    | x where match cond do | true -> true end -> f do | _ -> 99 end\n    | _ -> 0\nend",
                &[false],
            ),
            (
                "match 1 do\n    | x where if grammar do () end == () -> f do 99 end\n    | _ -> 0\nend",
                &[false],
            ),
        ];
        for &(src, expected) in where_cases {
            let (_, got) = test_precompute_cond_and_grammar_flags(src);
            assert_eq!(got, expected, "R16 where-guard format flag mismatch on {src:?}");
            let formatted = format_source(src).expect("R16 where-guard case must format cleanly");
            let formatted2 = format_source(&formatted).expect("format idempotence");
            assert_eq!(formatted, formatted2, "R16 where-guard format not idempotent on {src:?}");
        }

        // 3. R16-B-HIGH-2 & R16-A-HIGH-4 & R16-A-HIGH-5: formatter parity on ineligible grammar
        //    headers and `when-pipe + match cond ... do ... else ... end`.
        for src in [
            "if false do 0 else if grammar do 1 end + module grammar do x -> 2 end do 3 else 4 end",
            "if false do 0 else if grammar do 1 end + match grammar do y -> 2 end do 3 else 4 end",
            "if false do 0 else if when-pipe cond do | _ -> 1 end + match cond do | _ -> 2 end do 42 else if true do 99 else 7 end",
            "if false do 0 else if when-pipe cond do | _ -> 1 end + match cond do | _ -> 2 end + grammar do 42 else if true do 99 else 7 end",
        ] {
            let f1 = format_source(src).unwrap_or_else(|e| panic!("format failed on {src:?}: {e}"));
            let f2 = format_source(&f1).unwrap_or_else(|e| panic!("re-format failed on {src:?}: {e}"));
            assert_eq!(f1, f2, "R16 format idempotence mismatch on {src:?}");
        }
    }

    #[test]
    fn wave13b15_audit_r17_format_remediation_tests() {
        // 1. R17-A-MED-1: `is_else_head` is derived strictly from absorbed `else if` heads
        //    so `else if grammar do ... end` inside `handle ... with` does not suppress `if`.
        let med1_src = "if false do 0 else if handle a else if grammar do token a { \"x\" } end with do | _ -> 2 end do 3 end";
        let (_, med1_flags) = test_precompute_cond_and_grammar_flags(med1_src);
        assert_eq!(
            med1_flags,
            vec![false],
            "R17-A-MED-1: inner `if grammar do ... end` inside `handle` owns its block"
        );
        let mf1 = format_source(med1_src).expect("R17-A-MED-1 format");
        let mf2 = format_source(&mf1).expect("R17-A-MED-1 re-format");
        assert_eq!(mf1, mf2, "R17-A-MED-1 format must be idempotent");

        // 2. R17-B-HIGH-5 / R17-A-MED-2: exact `is_actions_header` in format.rs.
        for &(src, expected) in &[
            ("match actions foo for + cond do | true -> 1 end", &[false][..]),
            ("if actions foo for + grammar do 1 end", &[false][..]),
            ("if actions A for 1 do 2 end", &[][..]),
        ] {
            let (_, got) = test_precompute_cond_and_grammar_flags(src);
            assert_eq!(got, expected, "R17 actions header flag mismatch on {src:?}");
            let f1 = format_source(src).unwrap_or_else(|e| panic!("format failed on {src:?}: {e}"));
            let f2 = format_source(&f1).unwrap_or_else(|e| panic!("re-format failed on {src:?}: {e}"));
            assert_eq!(f1, f2, "R17 actions header format idempotence on {src:?}");
        }

        // 3. R17-B-HIGH-4: formatter parity on tentative `when-pipe` above unsat `if`.
        let h4_src = "if false do 0 else if if when-pipe cond do | _ -> 1 end do 42 else 7 end do 99 end + f do 100 end";
        let h4_f1 = format_source(h4_src).expect("R17-B-HIGH-4 format");
        let h4_f2 = format_source(&h4_f1).expect("R17-B-HIGH-4 re-format");
        assert_eq!(h4_f1, h4_f2, "R17-B-HIGH-4 format must be idempotent");

        // 4. R17-A-HIGH-2 / HIGH-3 / HIGH-5: < 20 KB O(N) perf verification in format.rs.
        let perf_payloads = [
            (
                "R17-A-HIGH-2 where guard",
                format!(
                    "{}{}{}",
                    "if where ".repeat(600),
                    "cond ".repeat(2000),
                    "do end ".repeat(600)
                ),
            ),
            (
                "R17-A-HIGH-3 dot-else",
                format!(
                    "{}a{} {}",
                    "if ".repeat(950),
                    ".else".repeat(2000),
                    "do end ".repeat(950)
                ),
            ),
            (
                "R17-A-HIGH-3 handle-with",
                format!(
                    "{}a {}{}",
                    "if ".repeat(400),
                    "handle with do | _ -> 1 end ".repeat(550),
                    "do end ".repeat(400)
                ),
            ),
            (
                "R17-A-HIGH-5 cnt-gt-one gadget",
                format!(
                    "{}if if grammar do end if grammar do end do end do end do end {}{}",
                    "if grammar do end ".repeat(220),
                    "cond ".repeat(2000),
                    "if grammar do end do end ".repeat(220)
                ),
            ),
        ];
        for (label, payload) in &perf_payloads {
            assert!(payload.len() < 20_000, "{label} payload < 20 KB");
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let _ = test_precompute_cond_and_grammar_flags(payload);
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(500),
                "{label} format precompute took {:?}",
                t0.elapsed()
            );
        }
    }

    #[test]
    fn wave13b15_audit_r18_format_remediation_tests() {
        // 1. R18-B-HIGH-1 / R18-A-MED-1: `FollowingDoQuery` `has_top_level_else` in format.rs.
        for src in [
            "if false do 0 else if grammar do 1 end + if when-pipe cond do | _ -> 1 end do 42 else 7 end do 99 end",
            "if false do 0 else if grammar do 1 end + match if when-pipe cond do | _ -> 2 end do 3 else 4 end do x -> 5 end do 99 end",
            "if false do 0 else if grammar do 1 end + match if when-pipe cond do | _ -> 2 end + grammar do 3 else 4 end do x -> 5 end do 99 end",
        ] {
            let f1 = format_source(src).unwrap_or_else(|e| panic!("R18-B-HIGH-1 fmt failed on {src:?}: {e}"));
            let f2 = format_source(&f1).unwrap_or_else(|e| panic!("R18-B-HIGH-1 refmt failed: {e}"));
            assert_eq!(f1, f2, "R18-B-HIGH-1 format must be idempotent on {src:?}");
            // Must keep single outer `if` (no broken split turning `+ match ...` into a top-level line).
            let tree = crate::compiler::read::Reader::read(
                crate::compiler::lex::Lexer::lex(Source::named(&f1, "<r18_b1_fmt>")).expect("lex"),
            )
            .expect("read");
            let crate::construct::token::TokenTree::Block(ref lines) = tree.item else {
                panic!("expected root Block");
            };
            assert_eq!(
                lines.len(),
                1,
                "R18-B-HIGH-1 formatted output must stay a single top-level `if` expression:\n{f1}"
            );
            assert_eq!(lines[0].item.len(), 3, "single `if cond block`:\n{f1}");
        }

        // 2. R18-A-LOW-1: spaced `.` in `actions A for B . C` vs tight `B.C`.
        {
            let spaced = "if false do 0 else if actions A for B . C do 1 end do 2 end";
            let fs1 = format_source(spaced).expect("format spaced");
            let fs2 = format_source(&fs1).expect("reformat spaced");
            assert_eq!(fs1, fs2, "R18-A-LOW-1 spaced format idempotent");

            let tight = "if false do 0 else if actions A for B.C do 1 end do 2 end";
            let ft1 = format_source(tight).expect("format tight");
            let ft2 = format_source(&ft1).expect("reformat tight");
            assert_eq!(ft1, ft2, "R18-A-LOW-1 tight format idempotent");
        }

        // 3. R18-B-LOW-1: `#_` discards inside `actions` header in `raw_actions_header_has_for`.
        for src in [
            "actions #_ note A for G do\n    rule x = v -> v\nend",
            "actions A #_ note for G do\n    rule x = v -> v\nend",
            "actions A for #_ note G do\n    rule x = v -> v\nend",
            "actions #_ note A #_ note2 for #_ note3 M.G do\n    rule x = v -> v\nend",
            "if false do 0 else if actions #_ note A for G do 1 end do 2 end",
        ] {
            let f1 = format_source(src).unwrap_or_else(|e| panic!("R18-B-LOW-1 fmt failed on {src:?}: {e}"));
            let f2 = format_source(&f1).unwrap_or_else(|e| panic!("R18-B-LOW-1 refmt failed: {e}"));
            assert_eq!(f1, f2, "R18-B-LOW-1 format must be idempotent on {src:?}");
            // Verify `format_tokens` recognized the `actions` header (no unbalanced do/end).
            let tree = crate::compiler::read::Reader::read(
                crate::compiler::lex::Lexer::lex(Source::named(&f1, "<r18_b_l1>")).expect("lex"),
            )
            .expect("read");
            let crate::construct::token::TokenTree::Block(ref lines) = tree.item else {
                panic!("expected root Block");
            };
            assert_eq!(lines.len(), 1, "R18-B-LOW-1 must remain one top-level form:\n{f1}");
        }

        // 4. R18-A-HIGH-2 / HIGH-3 / HIGH-4 / HIGH-5 / HIGH-6: < 20 KB O(N) perf in format.rs.
        let perf_payloads = [
            (
                "R18-A-HIGH-2 module unclosed",
                format!("{}cond do | _ -> 1 end", "module ".repeat(2800)),
            ),
            (
                "R18-A-HIGH-2 impl unclosed",
                format!("{}cond do | _ -> 1 end", "impl ".repeat(3950)),
            ),
            (
                "R18-A-HIGH-2 module closed",
                format!(
                    "{}{}cond do | _ -> 1 end",
                    "module ".repeat(1200),
                    "do 1 end ".repeat(1200)
                ),
            ),
            (
                "R18-A-HIGH-2 handle with",
                format!("{}cond do | _ -> 1 end", "handle with ".repeat(1600)),
            ),
            (
                "R18-A-HIGH-3 handle with =",
                format!("{}with = 1 cond do | _ -> 1 end", "handle ".repeat(2800)),
            ),
            (
                "R18-A-HIGH-3 handle grammar with",
                format!(
                    "{}grammar with do 1 end cond do | _ -> 1 end",
                    "handle ".repeat(2600)
                ),
            ),
            (
                "R18-A-HIGH-4 next_exposed_split_in",
                format!(
                    "{}{}{}{}cond do|_->1 end",
                    "if-let:= ".repeat(760),
                    "handle handle else with ".repeat(360),
                    "=1 ".repeat(760),
                    "with ".repeat(360)
                ),
            ),
            (
                "R18-A-HIGH-5 find_where_guard_end",
                format!(
                    "{}{}cond do | _ -> 1 end",
                    "where if-let ".repeat(1150),
                    "= 1 ".repeat(1150)
                ),
            ),
        ];
        for (label, payload) in &perf_payloads {
            assert!(payload.len() < 20_000, "{label} payload < 20 KB");
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let _ = test_precompute_cond_and_grammar_flags(payload);
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(250),
                "{label} format precompute took {:?}",
                t0.elapsed()
            );
        }

        // R18-A-HIGH-6 full `format_source` timing check.
        {
            let h6 = format!(
                "if false do 0 else if handle {}{}with|_->0 end",
                "match cond do|end ".repeat(550),
                "do end ".repeat(1400)
            );
            assert!(h6.len() < 20_000, "R18-A-HIGH-6 payload < 20 KB");
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let _ = format_source(&h6);
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(250),
                "R18-A-HIGH-6 format_source took {:?}",
                t0.elapsed()
            );
        }
    }

    #[test]
    fn wave13b15_audit_r19_format_remediation_tests() {
        // 1. R19-B-HIGH-4: preserve `BindBeforeEq` scope for absorbed `else if-let` / `else when-match`.
        {
            let repro1 =
                "if false do 0 else if-let x if grammar do token a = \"x\" end == g = v do 1 end";
            let (_, flags1) = test_precompute_cond_and_grammar_flags(repro1);
            assert_eq!(
                flags1,
                vec![true],
                "R19-B-HIGH-4 Repro 1: `grammar_do_is_form` must be true"
            );
            let f1 = format_source(repro1).expect("format repro1");
            let f1_2 = format_source(&f1).expect("reformat repro1");
            assert_eq!(f1, f1_2, "R19-B-HIGH-4 Repro 1 format must be idempotent");

            let repro2 = "if false do 0 else if-let x if x == 1 = match cond do | true -> 1 end do a -> 2 end do 3 end";
            let (_, flags2) = test_precompute_cond_and_grammar_flags(repro2);
            assert_eq!(
                flags2,
                vec![true],
                "R19-B-HIGH-4 Repro 2: `cond_do_is_form` must be true"
            );
            let f2 = format_source(repro2).expect("format repro2");
            let f2_2 = format_source(&f2).expect("reformat repro2");
            assert_eq!(f2, f2_2, "R19-B-HIGH-4 Repro 2 format must be idempotent");
            assert!(
                f2.contains("| true -> 1") && f2.contains("a -> 2"),
                "R19-B-HIGH-4 Repro 2 must keep match arm formatting:\n{f2}"
            );

            // End-to-end VM eval of valid `else when-match` with `if` guard + `grammar`/`match cond`.
            let eval_src = "v = 1\nif false do 0 else when-match x if x == 1 = match cond do | true -> 1 end do a -> a end do 42 end";
            let closure = crate::compile_with_prelude(Source::source(eval_src))
                .unwrap_or_else(|e| panic!("R19-B-HIGH-4 eval compile failed: {e}"));
            let val = crate::run(closure)
                .unwrap_or_else(|e| panic!("R19-B-HIGH-4 eval failed: {e:?}"));
            assert_eq!(val, crate::Data::Integer(42), "R19-B-HIGH-4 eval mismatch");
            let fe1 = format_source(eval_src).expect("format eval_src");
            let fe2 = format_source(&fe1).expect("reformat eval_src");
            assert_eq!(fe1, fe2, "R19-B-HIGH-4 eval_src format idempotent");
        }

        // 2. R19-B-HIGH-3: exact reproducer in format.rs.
        {
            let repro = "where handle if-let x with do | _ -> 1 end where match cond do | _ -> 2 end + 0 = 3 do | _ -> 4 end";
            let (_, flags) = test_precompute_cond_and_grammar_flags(repro);
            assert_eq!(
                flags,
                vec![false],
                "R19-B-HIGH-3: `cond` in `match cond do | _ -> 2 end` must not be standalone form"
            );
        }

        // 3. R19-A-LOW-1 & R19-B-LOW-1: bar-led `actions` & `0x0B` in `actions A for B\x0b.C`.
        for src in [
            "if false do 0 else if actions A for G do | _ -> 1 end do 2 end",
            "if false do 0 else if actions A for B\x0b.C do 1 end do 2 end",
        ] {
            let f1 = format_source(src)
                .unwrap_or_else(|e| panic!("R19 low format failed on {src:?}: {e}"));
            let f2 = format_source(&f1)
                .unwrap_or_else(|e| panic!("R19 low reformat failed on {src:?}: {e}"));
            assert_eq!(f1, f2, "R19 low format must be idempotent on {src:?}");
        }

        // 4. R19-A-HIGH-1 & R19-A-HIGH-2: < 20 KB O(N) perf in format.rs.
        let r19_perf = [
            (
                "R19-A-HIGH-1 if-let if handle with :: =",
                format!(
                    "{}{}{}cond do|_->1 end",
                    "if-let if handle ".repeat(420),
                    "if ".repeat(2800),
                    "with :: = ".repeat(420)
                ),
            ),
            (
                "R19-A-HIGH-1 handle if-let with :: =",
                format!(
                    "{}{}cond do | _ -> 1 end",
                    "handle if-let ".repeat(800),
                    "with :: = ".repeat(800)
                ),
            ),
            (
                "R19-A-HIGH-1 if-let if handle with =",
                format!(
                    "{}{}{}cond do|_->1 end",
                    "if-let if handle ".repeat(420),
                    "if ".repeat(2800),
                    "with = ".repeat(420)
                ),
            ),
            (
                "R19-A-HIGH-2 tentative if commas",
                format!(
                    "{}if {}{}",
                    "if match cond do|end grammar do end ".repeat(220),
                    ",".repeat(9500),
                    "do end ".repeat(221)
                ),
            ),
            (
                "R19-A-HIGH-2 tentative if eqs",
                format!(
                    "{}if {}{}",
                    "if match cond do|end grammar do end ".repeat(220),
                    "= ".repeat(5000),
                    "do end ".repeat(221)
                ),
            ),
        ];
        for (label, payload) in &r19_perf {
            assert!(
                payload.len() < 20_000,
                "{label} payload < 20 KB ({} bytes)",
                payload.len()
            );
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let _ = test_precompute_cond_and_grammar_flags(payload);
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(250),
                "{label} format precompute took {:?}",
                t0.elapsed()
            );
        }
    }

    #[test]
    fn wave13b15_audit_r20_format_remediation_tests() {
        // 1. R20-A-HIGH-5 & R20-B-HIGH-2: format parity & idempotence for all 4 `tent_bar_adj`
        //    reproducers (5A, 5B, A, B) plus `Repro B` no-cond4 valid variant.
        let r20_tent_cases: &[(&str, &str, usize)] = &[
            (
                "R20 Repro 5A",
                "cond = 1\nif false do 0 else if match cond do | 1 -> true end do (_ -> 42) end do 0 end",
                4,
            ),
            (
                "R20 Repro 5B",
                "cond = 1\nif false do 0 else if if match cond do | 1 -> true end do true end do 42 end + do 0 end",
                5,
            ),
            (
                "R20 Repro A",
                "grammar = true\nif false do 0 else if grammar do 1 end + match cond do | true -> 1 end do\n  1 -> 10\n  _ -> 20\nend",
                8,
            ),
            (
                "R20 Repro B",
                "if false do 0 else if match match cond do | true -> 1 end + match cond do | true -> 2 end do | _ -> 3 end + cond do | true -> 4 end do a -> a end do b -> b == 3 end do 42 end",
                3,
            ),
            (
                "R20 Repro B no-cond4",
                "if false do 0 else if match match cond do | true -> 1 | else -> 0 end + match cond do | true -> 2 | else -> 0 end do | _ -> 3 end do a -> a end do b -> b == 4 end do 42 else 0 end",
                3,
            ),
        ];
        for &(label, src, expected_last_line_len) in r20_tent_cases {
            let f1 = format_source(src)
                .unwrap_or_else(|e| panic!("{label} format failed: {e}"));
            let f2 = format_source(&f1)
                .unwrap_or_else(|e| panic!("{label} reformat failed: {e}"));
            assert_eq!(f1, f2, "{label} format must be idempotent:\n{f1}");
            let tree = Reader::read(Lexer::lex(Source::named(&f1, "<r20_fmt>")).expect("lex"))
                .expect("read");
            let crate::construct::token::TokenTree::Block(ref lines) = tree.item else {
                panic!("expected root Block");
            };
            let last = lines.last().expect("non-empty lines");
            assert_eq!(
                last.item.len(),
                expected_last_line_len,
                "{label} formatted token tree shape mismatch:\n{f1}"
            );
        }

        // 2. R20-A-MED-1 / R20-B-MED-1: `FmtDoOwner::BindBeforeEq` must NOT pop on pipe-lambda
        //    `->` (`|> a ->` / `|?> (a, b) ->` / `|> #_ note a ->`), preserving exact
        //    `BlockKind::Normal` for the `if-let` body and `BlockKind::Match` for outer `match`.
        let r20_med1_cases = [
            (
                "R20-MED-1 Repro 1",
                "match if-let x if x |> a -> a == 1 = 1 do\n    f :: Int -> Int\n    f = n -> n\n    f 2\nelse\n    3\nend do\n    y :: Int -> y\nend",
                "f :: Int -> Int",
                "y :: Int -> y",
            ),
            (
                "R20-MED-1 Repro 2",
                "match if-let x if x |> y -> y == 1 = v do\n    a -> a\nend do\n    f :: Int -> f 42\nend",
                "a -> a",
                "f :: Int -> f 42",
            ),
            (
                "R20-MED-1 tuple param & |?>",
                "match if-let x if x |?> (a, b) -> a == b = 1 do\n    f :: Int -> Int\n    f = n -> n\n    f 2\nelse\n    3\nend do\n    | y -> y\nend",
                "f :: Int -> Int",
                "| y -> y",
            ),
            (
                "R20-MED-1 inline repro 1",
                "match if-let x if x |> a -> a == 1 = 1 do f :: Int -> Int; f = n -> n; f 2 else 3 end do y :: Int -> y end",
                "f :: Int -> Int",
                "y :: Int -> y",
            ),
            (
                "R20-MED-1 inline repro 2",
                "match if-let x if x |> y -> y == 1 = v do a -> a end do f :: Int -> f 42 end",
                "a -> a",
                "f :: Int -> f 42",
            ),
        ];
        for (label, src, expect_normal, expect_match) in r20_med1_cases {
            let f1 = format_source(src)
                .unwrap_or_else(|e| panic!("{label} format failed: {e}"));
            let f2 = format_source(&f1)
                .unwrap_or_else(|e| panic!("{label} reformat failed: {e}"));
            assert_eq!(f1, f2, "{label} format must be idempotent:\n{f1}");
            assert!(
                f1.contains(expect_normal) && f1.contains(expect_match),
                "{label} must preserve both Normal and Match body contents:\n{f1}"
            );
            // Verify `if-let` body did not get polluted with `| ` match-arm prefix on `f :: Int -> Int`.
            assert!(
                !f1.contains("| f :: Int -> Int"),
                "{label} misclassified if-let body as Match block:\n{f1}"
            );
        }

        // 3. R20-A-HIGH-2: 19.37 KB comma cascade O(N) perf in format.rs.
        {
            let payload = format!(
                "{}{} do end",
                "if match cond do|end grammar do end ".repeat(260),
                ",".repeat(10_000)
            );
            assert!(
                payload.len() < 20_000,
                "R20-A-HIGH-2 payload < 20 KB ({} bytes)",
                payload.len()
            );
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let _ = test_precompute_cond_and_grammar_flags(&payload);
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(100),
                "R20-A-HIGH-2 format precompute took {:?}",
                t0.elapsed()
            );
        }
    }

    #[test]
    fn wave13b15_audit_r21_format_remediation_tests() {
        // 1. R21-B-HIGH-1 & R21-B-HIGH-2: format parity & idempotence for barless arms after
        //    intervening tokens / `#_\n` discards and `match if ... do _ -> true end`.
        let r21_cases = [
            (
                "R21-B-HIGH-1 else-if + 1",
                "if false do 0 else if match cond do | true -> 1 | else -> 0 end + 1 do 2 -> true; _ -> false end do 42 else 0 end",
            ),
            (
                "R21-B-HIGH-1 else-if grammar + 1",
                "if false do 0 else if grammar do 1 end + match cond do | true -> 1 | else -> 0 end + 1 do 2 -> true; _ -> false end",
            ),
            (
                "R21-B-HIGH-1 else-if #_\\n note",
                "if false do 0 else if match cond do | true -> 1 | else -> 0 end #_\n note do 1 -> true; _ -> false end do 42 else 0 end",
            ),
            (
                "R21-B-HIGH-1 else-if grammar #_\\n note",
                "if false do 0 else if grammar do 1 end + match cond do | true -> 1 | else -> 0 end #_\n note do 1 -> true; _ -> false end",
            ),
            (
                "R21-B-HIGH-2 match if match",
                "cond = true\nif false do 0 else if match if match cond do | true -> true end do a -> a end do _ -> true end do 42 else 0 end",
            ),
            (
                "R21-B-HIGH-2 match if grammar",
                "grammar = true\nif false do 0 else if match if grammar do 1 end do _ -> true end do 42 else 0 end",
            ),
        ];
        for (label, src) in r21_cases {
            let f1 = format_source(src)
                .unwrap_or_else(|e| panic!("{label} format failed: {e}"));
            let f2 = format_source(&f1)
                .unwrap_or_else(|e| panic!("{label} reformat failed: {e}"));
            assert_eq!(f1, f2, "{label} format must be idempotent:\n{f1}");
        }

        // 2. R21-B-HIGH-3: `if-let f :: Int -> Int = ...`, multi-token/curried/thunk pipe
        //    lambdas, and shadowed `if-let where x |> f -> y = match z do a -> a end`.
        {
            let ty_ann = "match if-let f :: Int -> Int = Some (n -> n + 1) do\n    a -> f a\nend do\n    _ -> 42\nend";
            let closure = crate::compile_with_prelude(Source::source(ty_ann))
                .unwrap_or_else(|e| panic!("R21-B-HIGH-3 ty_ann compile failed: {e}"));
            let val = crate::run(closure)
                .unwrap_or_else(|e| panic!("R21-B-HIGH-3 ty_ann eval failed: {e:?}"));
            assert_eq!(val, crate::Data::Integer(42), "R21-B-HIGH-3 ty_ann eval mismatch");
            let f1 = format_source(ty_ann).expect("format ty_ann");
            let f2 = format_source(&f1).expect("reformat ty_ann");
            assert_eq!(f1, f2, "R21-B-HIGH-3 ty_ann format idempotent:\n{f1}");
            assert!(
                f1.contains("    a -> f a\n") && !f1.contains("| a -> f a"),
                "R21-B-HIGH-3 must preserve lambda body in if-let:\n{f1}"
            );

            for (label, src) in [
                (
                    "R21-B-HIGH-3 multi-token pipe lambda",
                    "match if-let x if x |> a b -> a + b == 1 = 1 do\n    f :: Int -> Int\n    f = n -> n\n    f 2\nelse\n    3\nend do\n    y -> y\nend",
                ),
                (
                    "R21-B-HIGH-3 curried pipe lambda",
                    "match if-let x if x |> a -> b -> a + b == 1 = 1 do\n    f :: Int -> Int\n    f = n -> n\n    f 2\nelse\n    3\nend do\n    y -> y\nend",
                ),
                (
                    "R21-B-HIGH-3 thunk pipe lambda",
                    "match if-let x if x |> -> 1 = 1 do\n    f :: Int -> Int\n    f = n -> n\n    f 2\nelse\n    3\nend do\n    y -> y\nend",
                ),
            ] {
                let p1 = format_source(src)
                    .unwrap_or_else(|e| panic!("{label} format failed: {e}"));
                let p2 = format_source(&p1)
                    .unwrap_or_else(|e| panic!("{label} reformat failed: {e}"));
                assert_eq!(p1, p2, "{label} format must be idempotent:\n{p1}");
                assert!(
                    !p1.contains("| f :: Int -> Int"),
                    "{label} misclassified if-let body as Match:\n{p1}"
                );
            }

            let shadowed =
                "match v do\n    | if-let where x |> f -> y = match z do\n        a -> a\n    end\nend";
            let s1 = format_source(shadowed).expect("format shadowed if-let");
            let s2 = format_source(&s1).expect("reformat shadowed if-let");
            assert_eq!(s1, s2, "R21-B-HIGH-3 shadowed if-let format idempotent:\n{s1}");
            assert!(
                s1.contains("match z do") && s1.contains("a -> a"),
                "R21-B-HIGH-3 shadowed if-let must preserve inner match:\n{s1}"
            );

            // Adversarial < 20 KB `if-let` without `=` runs in linear time.
            let no_eq_dos = format!("{}x", "if-let a ".repeat(2000));
            assert!(no_eq_dos.len() < 20_000, "no_eq_dos < 20 KB ({})", no_eq_dos.len());
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let _ = format_source(&no_eq_dos).expect("format no_eq_dos");
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(200),
                "R21-B-HIGH-3 no_eq_dos format_source took {:?}",
                t0.elapsed()
            );
        }

        fn lex_raw_tokens(s: &str) -> Result<Vec<RawToken<'_>>, Syntax> {
            let lexed = Lexer::lex(Source::named(s, "<r21_raw>"))?;
            Ok(lexed
                .item
                .into_iter()
                .filter(|t| !matches!(t.item, Token::Sep))
                .map(|t| {
                    let end = t.span.end();
                    let start = end.saturating_sub(t.span.len());
                    RawToken {
                        token: t.item,
                        text: &s[start..end],
                        start,
                        end,
                    }
                })
                .collect())
        }

        // 3. R21-B-MED-1: `raw_do_block_info_cached(lctx, do_idx).2` handles multi-line OR-patterns
        //    and continuation-line patterns in parity with `Reader` and `control.rs`.
        {
            for (label, src) in [
                (
                    "R21-B-MED-1 multiline OR pattern",
                    "match x do\n    1\n    | 2 -> 20\n    _ -> 0\nend",
                ),
                (
                    "R21-B-MED-1 continuation line pattern",
                    "match x do\n    a +\n    b -> 1\n    _ -> 0\nend",
                ),
            ] {
                let f1 = format_source(src)
                    .unwrap_or_else(|e| panic!("{label} format failed: {e}"));
                let f2 = format_source(&f1)
                    .unwrap_or_else(|e| panic!("{label} reformat failed: {e}"));
                assert_eq!(f1, f2, "{label} format must be idempotent:\n{f1}");
                let raw = lex_raw_tokens(src).expect("lex_raw_tokens");
                let mut caches = ScanCaches::default();
                caches.ensure_open_to_close(src, &raw);
                let map = caches.open_to_close.as_ref().unwrap();
                let do_idx = raw
                    .iter()
                    .position(|t| matches!(&t.token, Token::Iden(w) if w == "do"))
                    .unwrap();
                let mut lctx = RawLookaheadCtx {
                    src,
                    tokens: &raw,
                    open_to_close: Some(map),
                    discard_end: &mut caches.raw_discard_end,
                    next_is_bar: &mut caches.raw_next_is_bar,
                    do_block_end: &mut caches.raw_do_block_end,
                    following_do: &mut caches.raw_following_do,
                    follow_from_clean: &mut caches.raw_follow_from_clean,
                    follow_hard_false: &mut caches.raw_follow_hard_false,
                    delim_end: &mut caches.raw_delim_end,
                    handle_with_end: &mut caches.raw_handle_with_end,
                    bind_eq_end: &mut caches.raw_bind_eq_end,
                };
                assert!(
                    raw_do_block_info_cached(&mut lctx, do_idx).2,
                    "{label}: raw_do_block_info_cached.2 must report can_be_arms=true"
                );
            }
        }

        // 4. R21-A-HIGH-1 & R21-A-HIGH-2 in `format.rs`: exact poisoning reproducer, O(N) DoS
        //    timing, and 10,000-trial `RawLookaheadCtx` cached-vs-uncached parity fuzzer.
        {
            let check_raw_parity = |src: &str, label: &str| {
                let Ok(raw) = lex_raw_tokens(src) else {
                    return;
                };
                let do_indices: Vec<usize> = (0..raw.len())
                    .filter(|&i| {
                        let prev_is_dot = i > 0
                            && matches!(&raw[i - 1].token, Token::Op(op, _) if op == ".");
                        matches!(raw[i].token, Token::Open(Delim::DoEnd))
                            || (!prev_is_dot && is_do_open_with_curly(&raw, i, false))
                    })
                    .collect();
                if do_indices.is_empty() {
                    return;
                }
                let mut caches = ScanCaches::default();
                for &d in do_indices.iter().rev().chain(do_indices.iter()) {
                    let cached = {
                        let mut lctx = RawLookaheadCtx {
                            src,
                            tokens: &raw,
                            open_to_close: None,
                            discard_end: &mut caches.raw_discard_end,
                            next_is_bar: &mut caches.raw_next_is_bar,
                            do_block_end: &mut caches.raw_do_block_end,
                            following_do: &mut caches.raw_following_do,
                            follow_from_clean: &mut caches.raw_follow_from_clean,
                            follow_hard_false: &mut caches.raw_follow_hard_false,
                            delim_end: &mut caches.raw_delim_end,
                            handle_with_end: &mut caches.raw_handle_with_end,
                            bind_eq_end: &mut caches.raw_bind_eq_end,
                        };
                        raw_do_has_following_do_cached(&mut lctx, d)
                    };
                    let mut fresh = ScanCaches::default();
                    let uncached = {
                        let mut lctx = RawLookaheadCtx {
                            src,
                            tokens: &raw,
                            open_to_close: None,
                            discard_end: &mut fresh.raw_discard_end,
                            next_is_bar: &mut fresh.raw_next_is_bar,
                            do_block_end: &mut fresh.raw_do_block_end,
                            following_do: &mut fresh.raw_following_do,
                            follow_from_clean: &mut fresh.raw_follow_from_clean,
                            follow_hard_false: &mut fresh.raw_follow_hard_false,
                            delim_end: &mut fresh.raw_delim_end,
                            handle_with_end: &mut fresh.raw_handle_with_end,
                            bind_eq_end: &mut fresh.raw_bind_eq_end,
                        };
                        raw_do_has_following_do_cached(&mut lctx, d)
                    };
                    assert_eq!(
                        cached, uncached,
                        "{label}: RawLookaheadCtx cache mismatch at do_idx={d} src={src:?}"
                    );
                }
            };

            let poison_src = "if true do 1 else if if true do 1 else if grammar do token t = \"t\" end match a match a cond do | 1 end match a cond do | 1 end do | 1 end grammar do token t = \"t\" end do | 1 end do x -> 1 end";
            check_raw_parity(poison_src, "R21-A-HIGH-1 format");

            let unit = "match a match a cond do | 1 end match a cond do | 1 end do | 1 end do a -> 1 end ";
            for (label, payload, expect_ok) in [
                (
                    "R21-A-HIGH-2 format do 0 end (valid)",
                    format!("if true do 1 else if {}do 0 end", unit.repeat(240)),
                    true,
                ),
                (
                    "R21-A-HIGH-2 format do a -> 1 end (valid)",
                    format!("if true do 1 else if {}do a -> 1 end", unit.repeat(240)),
                    true,
                ),
                (
                    "R21-A-HIGH-2 format extra end (prompt repro)",
                    format!("if true do 1 else if {}do 0 end end", unit.repeat(240)),
                    false,
                ),
            ] {
                assert!(payload.len() < 20_000, "{label} < 20 KB ({})", payload.len());
                #[cfg(feature = "std")]
                let t0 = std::time::Instant::now();
                let res = format_source(&payload);
                if expect_ok {
                    let _ = res.unwrap_or_else(|e| panic!("{label}: {e}"));
                }
                #[cfg(feature = "std")]
                assert!(
                    t0.elapsed() < std::time::Duration::from_millis(200),
                    "{label} took {:?}",
                    t0.elapsed()
                );
            }

            let vocab = [
                "if",
                "else if",
                "match",
                "cond",
                "grammar",
                "handle",
                "with",
                "if-let",
                "=",
                "+",
                ",",
                "#_\n note",
                "do | 1 end",
                "do x -> 1 end",
                "do 0 end",
                "do 1 else 2 end",
                "do token t = \"t\" end",
            ];
            let mut rng: u64 = 0x21F0_0D12_3456_789A;
            let next_u = |s: &mut u64| -> usize {
                *s ^= *s << 13;
                *s ^= *s >> 7;
                *s ^= *s << 17;
                *s as usize
            };
            for trial in 0..10_000usize {
                let n = 4 + (next_u(&mut rng) % 10);
                let mut src = String::from("if true do 1 else if ");
                for _ in 0..n {
                    src.push_str(vocab[next_u(&mut rng) % vocab.len()]);
                    src.push(' ');
                }
                src.push_str("end");
                check_raw_parity(&src, &format!("R21 10k RawLookaheadCtx trial={trial}"));
            }
        }
    }

    #[test]
    fn wave13b15_audit_r22_format_remediation_tests() {
        fn lex_raw_tokens(s: &str) -> Result<Vec<RawToken<'_>>, Syntax> {
            let lexed = Lexer::lex(Source::named(s, "<r22_raw>"))?;
            Ok(lexed
                .item
                .into_iter()
                .filter(|t| !matches!(t.item, Token::Sep))
                .map(|t| {
                    let end = t.span.end();
                    let start = end.saturating_sub(t.span.len());
                    RawToken {
                        token: t.item,
                        text: &s[start..end],
                        start,
                        end,
                    }
                })
                .collect())
        }

        let check_raw_parity = |src: &str, label: &str| {
            let Ok(raw) = lex_raw_tokens(src) else {
                return;
            };
            let do_indices: Vec<usize> = (0..raw.len())
                .filter(|&i| {
                    let prev_is_dot = i > 0
                        && matches!(&raw[i - 1].token, Token::Op(op, _) if op == ".");
                    matches!(raw[i].token, Token::Open(Delim::DoEnd))
                        || (!prev_is_dot && is_do_open_with_curly(&raw, i, false))
                })
                .collect();
            if do_indices.is_empty() {
                return;
            }
            let mut caches = ScanCaches::default();
            for &d in do_indices.iter().rev().chain(do_indices.iter()) {
                let cached = {
                    let mut lctx = RawLookaheadCtx {
                        src,
                        tokens: &raw,
                        open_to_close: None,
                        discard_end: &mut caches.raw_discard_end,
                        next_is_bar: &mut caches.raw_next_is_bar,
                        do_block_end: &mut caches.raw_do_block_end,
                        following_do: &mut caches.raw_following_do,
                        follow_from_clean: &mut caches.raw_follow_from_clean,
                        follow_hard_false: &mut caches.raw_follow_hard_false,
                        delim_end: &mut caches.raw_delim_end,
                        handle_with_end: &mut caches.raw_handle_with_end,
                        bind_eq_end: &mut caches.raw_bind_eq_end,
                    };
                    raw_do_has_following_do_cached(&mut lctx, d)
                };
                let mut fresh = ScanCaches::default();
                let uncached = {
                    let mut lctx = RawLookaheadCtx {
                        src,
                        tokens: &raw,
                        open_to_close: None,
                        discard_end: &mut fresh.raw_discard_end,
                        next_is_bar: &mut fresh.raw_next_is_bar,
                        do_block_end: &mut fresh.raw_do_block_end,
                        following_do: &mut fresh.raw_following_do,
                        follow_from_clean: &mut fresh.raw_follow_from_clean,
                        follow_hard_false: &mut fresh.raw_follow_hard_false,
                        delim_end: &mut fresh.raw_delim_end,
                        handle_with_end: &mut fresh.raw_handle_with_end,
                        bind_eq_end: &mut fresh.raw_bind_eq_end,
                    };
                    raw_do_has_following_do_cached(&mut lctx, d)
                };
                assert_eq!(
                    cached, uncached,
                    "{label}: RawLookaheadCtx cache mismatch at do_idx={d} src={src:?}"
                );
            }
        };

        // 1. R22-B-HIGH-2, R22-B-HIGH-3 Cases A/B/C, and R22-B-MED-2a format idempotence.
        for (label, src) in [
            (
                "R22-B-HIGH-2",
                "x = v -> v + 1\nif false do 0 else if match x do 1 end do y -> true end do 42 end\n",
            ),
            (
                "R22-B-HIGH-3 Case A",
                "if match a + if grammar do token x { \"x\" } end + if grammar do token y { \"y\" } end do z -> z end do 3 end do | _ -> true end do 5 end\n",
            ),
            (
                "R22-B-HIGH-3 Case B",
                "if false do 0 else if if match a + match cond do | _ -> 1 end + match cond do | _ -> 2 end do | _ -> 3 end do y -> y end do | _ -> 4 end do 5 end do 6 end\n",
            ),
            (
                "R22-B-HIGH-3 Case C",
                "when-pipe if grammar do token x { \"x\" } end + if grammar do token y { \"y\" } end do 1 end do | _ -> 2 end\n",
            ),
            (
                "R22-B-MED-2a",
                "[if-let Ok if-let as v = Some (Ok 1) do v end]\n",
            ),
        ] {
            let f1 = format_source(src).unwrap_or_else(|e| panic!("{label} fmt1 failed: {e}"));
            let f2 = format_source(&f1).unwrap_or_else(|e| panic!("{label} fmt2 failed: {e}"));
            assert_eq!(f1, f2, "{label}: format_source must be idempotent");
            check_raw_parity(src, label);
        }

        // 2. R22-B-LOW-1: `raw_do_block_info_cached.2` (`can_be_arms`) parity.
        {
            for (src, expected) in [
                ("do a -> 1; | b -> 2; else 3 end", false),
                ("do | b -> 2; else 3 end", true),
                ("do a -> 1; | b -> 2 end", true),
                ("do a -> 1; x.else -> 2 end", true),
            ] {
                let raw = lex_raw_tokens(src).expect("lex");
                let mut caches = ScanCaches::default();
                let do_idx = raw
                    .iter()
                    .position(|t| matches!(&t.token, Token::Iden(w) if w == "do"))
                    .unwrap();
                let mut lctx = RawLookaheadCtx {
                    src,
                    tokens: &raw,
                    open_to_close: None,
                    discard_end: &mut caches.raw_discard_end,
                    next_is_bar: &mut caches.raw_next_is_bar,
                    do_block_end: &mut caches.raw_do_block_end,
                    following_do: &mut caches.raw_following_do,
                    follow_from_clean: &mut caches.raw_follow_from_clean,
                    follow_hard_false: &mut caches.raw_follow_hard_false,
                    delim_end: &mut caches.raw_delim_end,
                    handle_with_end: &mut caches.raw_handle_with_end,
                    bind_eq_end: &mut caches.raw_bind_eq_end,
                };
                assert_eq!(
                    raw_do_block_info_cached(&mut lctx, do_idx).2,
                    expected,
                    "R22-B-LOW-1 raw_do_block_info_cached can_be_arms mismatch on {src:?}"
                );
            }
        }

        // 3. R22-A-HIGH-1 & R22-A-HIGH-4: < 19 KB / < 20 KB O(N) CPU DoS regressions.
        {
            let bar_dos = format!(
                "if a do 1 else if {}{}{}do 0 end end",
                "match cond do | _ -> 1 end grammar G do x end ".repeat(160),
                "x ".repeat(4500),
                "do | _ -> 1 end ".repeat(160)
            );
            let barless_dos = format!(
                "if a do 1 else if {}{}{}do 0 end end",
                "match cond do | _ -> 1 end grammar G do x end ".repeat(160),
                "x ".repeat(4500),
                "do a -> b end ".repeat(160)
            );
            let pure_req_dos = format!(
                "{}{}",
                "match match cond do | _ -> 1 end ".repeat(320),
                "do a -> b end ".repeat(640)
            );
            let mixed_dos = format!(
                "{}{}",
                "if match cond do | _ -> 1 end ".repeat(320),
                "do a -> b end ".repeat(640)
            );
            for (label, payload, limit) in [
                ("R22-A-HIGH-1 bar-headed format", bar_dos, 19_000usize),
                ("R22-A-HIGH-1 barless-arms format", barless_dos, 19_000),
                ("R22-A-HIGH-4 pure Require format", pure_req_dos, 20_000),
                ("R22-A-HIGH-4 mixed if/match format", mixed_dos, 20_000),
            ] {
                assert!(
                    payload.len() < limit,
                    "{label} payload must be < {limit} bytes ({})",
                    payload.len()
                );
                #[cfg(feature = "std")]
                let t0 = std::time::Instant::now();
                let _ = format_source(&payload);
                #[cfg(feature = "std")]
                assert!(
                    t0.elapsed() < std::time::Duration::from_millis(100),
                    "{label} took {:?}",
                    t0.elapsed()
                );
            }
        }

        // 4. 10,000-trial `RawLookaheadCtx` cached-vs-uncached parity fuzzer.
        {
            let vocab = [
                "if",
                "else if",
                "match",
                "cond",
                "when-pipe",
                "grammar G do x end",
                "grammar do rule r { 'a' } end",
                "if grammar do x end",
                "match x do 1 end",
                "when-pipe cond do | _ -> 1 end",
                "handle",
                "with",
                "if-let",
                "=",
                "+",
                ",",
                "do | _ -> 1 end",
                "do a -> b end",
                "do 0 end",
                "do 1 else 2 end",
                "do a -> 1; | b -> 2; else 3 end",
            ];
            let mut rng: u64 = 0x22F0_0D12_3456_789A;
            let next_u = |s: &mut u64| -> usize {
                *s ^= *s << 13;
                *s ^= *s >> 7;
                *s ^= *s << 17;
                *s as usize
            };
            for trial in 0..10_000usize {
                let n = 4 + (next_u(&mut rng) % 10);
                let mut src = String::from("if true do 1 else if ");
                for _ in 0..n {
                    src.push_str(vocab[next_u(&mut rng) % vocab.len()]);
                    src.push(' ');
                }
                src.push_str("end");
                check_raw_parity(&src, &format!("R22 10k RawLookaheadCtx trial={trial}"));
            }
        }
    }

    #[test]
    fn wave13b15_audit_r23_format_remediation_tests() {
        fn lex_raw_tokens(src: &str) -> Vec<RawToken<'_>> {
            let lexed = crate::compiler::lex::Lexer::lex(crate::common::Source::named(
                src,
                "<r23_fmt>",
            ))
            .expect("lex R23");
            lexed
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
                .collect()
        }

        // 1. R23-B-LOW-1: `raw_find_bind_eq_idx` must track `last_surv_was_curly_entry_lit`
        //    so `{ if-let a, "k" if-let b = Some 1 do b end }` agrees with `FmtScopeState::prev_allows_cond_bind`.
        {
            let src = "{ if-let a, \"k\" if-let b = Some 1 do b end }";
            let tokens = lex_raw_tokens(src);
            let mut ctx = FmtScanCtx {
                src,
                tokens: &tokens,
                caches: ScanCaches::default(),
            };
            let outer_kw = tokens
                .iter()
                .position(|t| matches!(&t.token, Token::Iden(w) if w == "if-let"))
                .unwrap();
            let inner_kw = tokens
                .iter()
                .enumerate()
                .skip(outer_kw + 1)
                .find_map(|(i, t)| matches!(&t.token, Token::Iden(w) if w == "if-let").then_some(i))
                .unwrap();
            let eq_idx = tokens
                .iter()
                .position(|t| matches!(&t.token, Token::Op(op, _) if op == "="))
                .unwrap();
            assert_eq!(
                raw_find_bind_eq_idx(&mut ctx, outer_kw, true, true),
                None,
                "R23-B-LOW-1 outer `if-let` must not steal inner `=` after curly entry string key"
            );
            assert_eq!(
                raw_find_bind_eq_idx(&mut ctx, inner_kw, true, true),
                Some((eq_idx, None)),
                "R23-B-LOW-1 inner `if-let` after curly entry string key must own `=`"
            );
            let f1 = format_source(src).expect("R23-B-LOW-1 fmt1");
            let f2 = format_source(&f1).expect("R23-B-LOW-1 fmt2");
            assert_eq!(f1, f2, "R23-B-LOW-1 formatting must be idempotent");
        }

        // 2. Formatting idempotency and cond-flag parity for R23-B-HIGH-1, R23-B-HIGH-2,
        //    and R23-B-MED-1 programs.
        for (label, src, expected_cond) in [
            (
                "R23-B-HIGH-1 ordinary pipe call in match arm where",
                "match 4 do | x where match cond do | true -> x | false -> 0 end |> is-even -> cond do | true -> 42 | else -> 0 end | _ -> 0 end\n",
                vec![false, true],
            ),
            (
                "R23-B-HIGH-1 parenthesized pipe lambda in match arm where",
                "match 4 do | x where match cond do | true -> x | false -> 0 end |> (a -> a == 4) -> cond do | true -> 42 | else -> 0 end | _ -> 0 end\n",
                vec![false, true],
            ),
            (
                "R23-B-HIGH-2 barless arms under tentative Disallow + Require",
                "if false do 0 else if if grammar do () end == () and match cond do | true -> 1 | else -> 0 end + 1 do 2 -> true; _ -> false end do 42 else 0 end\n",
                vec![true],
            ),
            (
                "R23-B-MED-1 disqualified if-let if inside list",
                "[if-let if true do 1 else 0 end, cond do | true -> 2 | else -> 0 end]\n",
                vec![true],
            ),
        ] {
            let f1 = format_source(src).unwrap_or_else(|e| panic!("{label} fmt1: {e}"));
            let f2 = format_source(&f1).unwrap_or_else(|e| panic!("{label} fmt2: {e}"));
            assert_eq!(f1, f2, "{label} fmt idempotent");
            let (_, flags) = test_precompute_cond_and_grammar_flags(src);
            let tokens = lex_raw_tokens(src);
            let cond_flags: Vec<bool> = tokens
                .iter()
                .filter_map(|t| match &t.token {
                    Token::Iden(w) if w == "cond" => Some(true),
                    Token::Iden(w) if w == "grammar" => Some(false),
                    _ => None,
                })
                .zip(flags.iter().copied())
                .filter_map(|(is_c, fl)| is_c.then_some(fl))
                .collect();
            assert_eq!(cond_flags, expected_cond, "{label} cond flags mismatch");
        }
    }

    #[test]
    fn wave13b15_audit_r24_format_remediation_tests() {
        fn lex_raw_tokens(src: &str) -> Vec<RawToken<'_>> {
            let lexed = crate::compiler::lex::Lexer::lex(crate::common::Source::named(
                src,
                "<r24_fmt>",
            ))
            .expect("lex R24");
            lexed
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
                .collect()
        }

        fn cond_do_flags(src: &str) -> Vec<bool> {
            let (do_pos, flags) = test_precompute_cond_and_grammar_flags(src);
            let tokens = lex_raw_tokens(src);
            do_pos
                .iter()
                .zip(flags.iter().copied())
                .filter_map(|(&dp, fl)| {
                    (dp > 0 && matches!(&tokens[dp - 1].token, Token::Iden(w) if w == "cond"))
                        .then_some(fl)
                })
                .collect()
        }

        // 1. R24-A-HIGH-1: < 20 KB `f handle ... with where ...` formats in < 100 ms.
        {
            let dos_payload = format!(
                "cond do | true -> 1 end; {}{}a {}",
                "f handle ".repeat(500),
                "a+".repeat(4500),
                "with where ".repeat(500)
            );
            assert!(
                dos_payload.len() < 20_000,
                "R24-A-HIGH-1 payload must be < 20 KB ({} bytes)",
                dos_payload.len()
            );
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let _ = format_source(&dos_payload);
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(100),
                "R24-A-HIGH-1 format.rs took {:?}",
                t0.elapsed()
            );
        }

        // 2. R24-B-HIGH-1, R24-B-HIGH-2, and R24-B-HIGH-3: exact `cond` flags + idempotent format.
        for (label, src, expected_cond_do) in [
            (
                "R24-B-HIGH-1 Form A raise barless arm",
                "cond = true; f = g -> g 1; handle raise 4 with do raise x where match cond do | true -> x > 0 | else -> false end -> f do a -> a end | raise _ -> y = 0 end\n",
                vec![false],
            ),
            (
                "R24-B-HIGH-1 Form B effect var barless arm",
                "effect Ask = Int -> Int; ask = Ask; cond = true; f = g -> g 1; handle ask 4 with do ask x where match cond do | true -> x > 0 | else -> false end -> f do a -> a end | ask _ -> y = 0 end\n",
                vec![false],
            ),
            (
                "R24-B-HIGH-1 nested parent without direct cond",
                "run = cond -> do handle ask 4 with do ask x where match cond do | true -> x > 0 | else -> false end -> f do a -> a end | ask _ -> y = 0 end end\n",
                vec![false],
            ),
            (
                "R24-B-HIGH-1 shadowed import fn clause",
                "import x where x |> a -> a > 0 = cond do | true -> 42 | else -> 0 end\n",
                vec![true],
            ),
            (
                "R24-B-HIGH-2 type trailing where",
                "cond = true; type Pos = Int where match x -> match cond do | true -> 1 | else -> 0 end do | _ -> (z -> z > 0) end\n",
                vec![false],
            ),
            (
                "R24-B-HIGH-2 record trailing where",
                "cond = true; record R = { v :: Int } where match x -> match cond do | true -> 1 | else -> 0 end do | _ -> (z -> z.v > 0) end\n",
                vec![false],
            ),
            (
                "R24-B-HIGH-2 opaque type trailing where",
                "cond = true; opaque type Pos = Int where match x -> match cond do | true -> 1 | else -> 0 end do | _ -> (z -> z > 0) end\n",
                vec![false],
            ),
            (
                "R24-B-HIGH-2 opaque record trailing where",
                "cond = true; opaque record R = { v :: Int } where match x -> match cond do | true -> 1 | else -> 0 end do | _ -> (z -> z.v > 0) end\n",
                vec![false],
            ),
            (
                "R24-B-HIGH-3 Repro A",
                "cond = true; if false do 0 else if match cond do | true -> 1 | else -> 0 end + match cond do | true -> 2 | else -> 0 end + 1 do 2 -> true; _ -> false end do x -> x end\n",
                vec![true, false],
            ),
            (
                "R24-B-HIGH-3 Repro B",
                "if false do 0 else if match if grammar do () end + if grammar do () end + 1 do 2 -> true end do 3 -> false end do x -> x end\n",
                vec![],
            ),
        ] {
            let f1 = format_source(src).unwrap_or_else(|e| panic!("{label} fmt1: {e}"));
            let f2 = format_source(&f1).unwrap_or_else(|e| panic!("{label} fmt2: {e}"));
            assert_eq!(f1, f2, "{label} fmt idempotent");
            assert_eq!(
                cond_do_flags(src),
                expected_cond_do,
                "{label} cond-do flags mismatch"
            );
        }
    }
}
