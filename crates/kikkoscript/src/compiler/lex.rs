use alloc::borrow::Cow;
use core::{f64, str::FromStr};

use crate::{
    common::{
        Lit,
        Rat,
        regex::{GrammarRuleKind, RegexFlags, RegexProgram, MAX_REGEX_PATTERN_BYTES},
        Source,
        Span, Spanned,
    },
    compat::*,
    compiler::syntax::{Note, Syntax},
    construct::token::{
        skip_discard_in_tokens_cached, Delim, DoEndElseTracker, OpSpacing, SrcLookaheadCache,
        Token, TokenLookaheadCache, Tokens,
    },
};

const MAX_INTERPOLATION_DEPTH: usize = 64;
const MAX_INTERP_SCAN_DEPTH: usize = 32;
const MAX_GRAMMAR_FLAGS_DEPTH: usize = 64;
pub(crate) const MAX_PLACEHOLDER_ARITY: u16 = 16;

#[inline]
fn is_non_nl_ws(c: char) -> bool {
    c != '\n' && c.is_whitespace()
}

#[inline]
fn skip_non_nl_ws(src: &str, mut pos: usize, end: usize) -> usize {
    let bytes = src.as_bytes();
    while pos < end {
        let b = bytes[pos];
        if is_ascii_ws_non_nl(b) {
            pos += 1;
        } else if b >= 0x80 {
            let c = src[pos..end].chars().next().unwrap();
            if is_non_nl_ws(c) {
                pos += c.len_utf8();
            } else {
                break;
            }
        } else {
            break;
        }
    }
    pos
}

/// Skips whitespace (including newlines) and `;;` / `;;;` / `;;;;` line comments starting at `pos`.
#[inline]
fn skip_ws_nl_and_comments(src: &str, mut pos: usize, end: usize) -> usize {
    let bytes = src.as_bytes();
    while pos < end {
        let b = bytes[pos];
        if is_ascii_ws(b) {
            pos += 1;
        } else if b == b';' && pos + 1 < end && bytes[pos + 1] == b';' {
            pos += 2;
            while pos < end && bytes[pos] != b'\n' {
                pos += 1;
            }
        } else if b >= 0x80 {
            let c = src[pos..end].chars().next().unwrap();
            if c.is_whitespace() {
                pos += c.len_utf8();
            } else {
                break;
            }
        } else {
            break;
        }
    }
    pos
}

#[inline]
const fn is_op_byte(b: u8) -> bool {
    matches!(
        b,
        b'!' | b'$'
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
    Curly { is_nominal: bool },
    Paren,
    List,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DiscardPhase {
    Idle,
    WantForm,
    AfterAt,
    AfterAtPub,
    WantDotField,
    AttachDotField,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DiscardAttach {
    None,
    TightDotOnly,
    LabelOrDot,
}

/// Incremental O(1)-per-token `#_` discard tracker shared by per-delimiter
/// lexer frames ([`FrameState`]) and `grammar`/`actions` statement-start
/// tracking ([`LineStartState`]).
#[derive(Debug, Clone, Copy)]
struct DiscardTracker {
    pending_discards: usize,
    discard_phase: DiscardPhase,
    discard_attach: DiscardAttach,
    poisoned: bool,
}

impl DiscardTracker {
    #[inline]
    const fn new() -> Self {
        Self {
            pending_discards: 0,
            discard_phase: DiscardPhase::Idle,
            discard_attach: DiscardAttach::None,
            poisoned: false,
        }
    }

    #[inline]
    const fn in_pending_discard(&self) -> bool {
        self.pending_discards > 0 || !matches!(self.discard_phase, DiscardPhase::Idle)
    }

    #[inline]
    const fn is_curly_label_attach(&self) -> bool {
        !self.poisoned
            && matches!(self.discard_attach, DiscardAttach::LabelOrDot)
            && matches!(
                self.discard_phase,
                DiscardPhase::Idle | DiscardPhase::WantForm
            )
    }

    #[inline]
    fn finish_one_discarded_form(&mut self, attach: DiscardAttach) {
        self.pending_discards = self.pending_discards.saturating_sub(1);
        self.discard_attach = attach;
        self.discard_phase = if self.pending_discards > 0 {
            DiscardPhase::WantForm
        } else {
            DiscardPhase::Idle
        };
    }

    /// Updates discard state when an opening delimiter enters a nested group.
    /// Returns `true` when the group is consumed by `#_` (or the tracker is poisoned).
    fn on_group(&mut self, is_curly: bool) -> bool {
        if self.poisoned {
            return true;
        }
        if is_curly && self.is_curly_label_attach() {
            self.discard_attach = DiscardAttach::TightDotOnly;
            return true;
        }
        self.discard_attach = DiscardAttach::None;
        if self.in_pending_discard() {
            match self.discard_phase {
                DiscardPhase::WantDotField | DiscardPhase::AttachDotField => {
                    self.poisoned = true;
                }
                DiscardPhase::AfterAtPub if is_curly => {
                    self.finish_one_discarded_form(DiscardAttach::None);
                }
                DiscardPhase::WantForm
                | DiscardPhase::AfterAt
                | DiscardPhase::AfterAtPub
                | DiscardPhase::Idle => {
                    self.finish_one_discarded_form(DiscardAttach::TightDotOnly);
                }
            }
            return true;
        }
        false
    }

    /// Updates discard state when an atomic expression is lexed.
    /// Returns `true` when the atom is consumed by `#_` (or the tracker is poisoned).
    fn on_atom(&mut self) -> bool {
        if self.poisoned {
            return true;
        }
        self.discard_attach = DiscardAttach::None;
        if self.in_pending_discard() {
            match self.discard_phase {
                DiscardPhase::WantDotField | DiscardPhase::AttachDotField => {
                    self.poisoned = true;
                }
                DiscardPhase::WantForm
                | DiscardPhase::AfterAt
                | DiscardPhase::AfterAtPub
                | DiscardPhase::Idle => {
                    self.finish_one_discarded_form(DiscardAttach::TightDotOnly);
                }
            }
            return true;
        }
        false
    }

    /// Updates discard state for a single non-opener token.
    /// Returns `true` when the token is consumed by `#_` (or the tracker is poisoned).
    fn on_token(&mut self, tok: &Token) -> bool {
        if self.poisoned {
            return true;
        }
        if matches!(tok, Token::Op(op, sp) if op == "." && sp.is_tight())
            && self.discard_attach != DiscardAttach::None
            && matches!(
                self.discard_phase,
                DiscardPhase::Idle | DiscardPhase::WantForm
            )
        {
            self.discard_phase = DiscardPhase::AttachDotField;
            self.discard_attach = DiscardAttach::None;
            return true;
        }
        self.discard_attach = DiscardAttach::None;

        if matches!(tok, Token::Discard) {
            if matches!(
                self.discard_phase,
                DiscardPhase::WantDotField | DiscardPhase::AttachDotField
            ) {
                self.poisoned = true;
                return true;
            }
            self.pending_discards += 1;
            self.discard_phase = DiscardPhase::WantForm;
            return true;
        }

        if self.in_pending_discard() {
            match self.discard_phase {
                DiscardPhase::WantDotField | DiscardPhase::AttachDotField => {
                    let valid_field = matches!(tok, Token::Iden(_) | Token::Label(_))
                        || matches!(tok, Token::Lit(Lit::Integer(n)) if *n >= 0);
                    if !valid_field {
                        self.poisoned = true;
                        return true;
                    }
                    if self.discard_phase == DiscardPhase::WantDotField {
                        self.finish_one_discarded_form(DiscardAttach::TightDotOnly);
                    } else {
                        self.discard_attach = DiscardAttach::TightDotOnly;
                        self.discard_phase = if self.pending_discards > 0 {
                            DiscardPhase::WantForm
                        } else {
                            DiscardPhase::Idle
                        };
                    }
                    return true;
                }
                DiscardPhase::AfterAt => {
                    if matches!(tok, Token::Sep) {
                        self.discard_phase = DiscardPhase::WantForm;
                        return true;
                    }
                    if matches!(tok, Token::Iden(s) if s == "pub") {
                        self.discard_phase = DiscardPhase::AfterAtPub;
                        return true;
                    }
                    self.discard_phase = DiscardPhase::WantForm;
                }
                DiscardPhase::AfterAtPub => {
                    if matches!(tok, Token::Sep) {
                        self.discard_phase = DiscardPhase::WantForm;
                        return true;
                    }
                    self.discard_phase = DiscardPhase::WantForm;
                }
                DiscardPhase::WantForm | DiscardPhase::Idle => {
                    if matches!(tok, Token::Sep) {
                        return true;
                    }
                }
            }
            match tok {
                Token::Close(_) | Token::Semi => self.poisoned = true,
                Token::Iden(s) if s == "end" || s == "do" => self.poisoned = true,
                Token::Op(op, spacing)
                    if (matches!(op.as_str(), "-" | "+" | "." | "..") && spacing.is_prefix())
                        || op == "@" =>
                {
                    if op == "." {
                        self.discard_phase = DiscardPhase::WantDotField;
                    } else if op == "@" {
                        self.discard_phase = DiscardPhase::AfterAt;
                    } else {
                        self.discard_phase = DiscardPhase::WantForm;
                    }
                }
                Token::Label(_) => {
                    self.finish_one_discarded_form(DiscardAttach::LabelOrDot);
                }
                _ => {
                    self.finish_one_discarded_form(DiscardAttach::TightDotOnly);
                }
            }
            return true;
        }
        false
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum GrammarHeaderState {
    None,
    AfterGrammar,
    AfterGrammarDollar,
    AfterGrammarName,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ActionsHeaderState {
    None,
    AfterActions,
    AfterName,
    AfterFor,
    AfterTarget,
    AfterTargetDot,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum CondBindState {
    #[default]
    None,
    /// Immediately after surviving `if-let` / `when-match` (0 surviving pattern tokens yet).
    JustSawKw,
    /// Reading pattern tokens after `if-let` / `when-match` (>= 1 surviving pattern token).
    InPat,
    /// Immediately after surviving `else` or non-opening `do` inside `JustSawKw`/`InPat`
    /// (if next surviving token is `=` or `::`, it was a field/binding name; otherwise clears).
    InPatAfterBreakKw,
}

impl CondBindState {
    #[inline]
    fn on_other(&mut self) {
        *self = match *self {
            Self::JustSawKw | Self::InPat => Self::InPat,
            Self::None | Self::InPatAfterBreakKw => Self::None,
        };
    }

    #[inline]
    fn on_cond_bind_kw(&mut self, allowed_at_start: bool) {
        *self = match *self {
            Self::None | Self::InPatAfterBreakKw => {
                if allowed_at_start {
                    Self::JustSawKw
                } else {
                    Self::None
                }
            }
            Self::JustSawKw | Self::InPat => Self::InPat,
        };
    }

    #[inline]
    fn on_comma(&mut self) {
        *self = match *self {
            Self::InPat => Self::InPat,
            Self::None | Self::JustSawKw | Self::InPatAfterBreakKw => Self::None,
        };
    }

    #[inline]
    fn on_splitting_sep(&mut self, in_list: bool) {
        if in_list {
            self.on_comma();
        } else {
            *self = Self::None;
        }
    }

    #[inline]
    fn on_break_kw(&mut self) {
        *self = match *self {
            Self::JustSawKw | Self::InPat => Self::InPatAfterBreakKw,
            Self::None | Self::InPatAfterBreakKw => Self::None,
        };
    }

    #[inline]
    fn on_eq(&mut self) -> bool {
        let was_cond_bind = matches!(*self, Self::InPat | Self::InPatAfterBreakKw);
        *self = Self::None;
        was_cond_bind
    }

    #[inline]
    fn on_ascription(&mut self) {
        *self = match *self {
            Self::InPat | Self::InPatAfterBreakKw => Self::InPat,
            Self::None | Self::JustSawKw => Self::None,
        };
    }
}

/// Incremental O(1)-per-token state tracked per active delimiter frame (plus the
/// root depth-0 frame) for `if-let`/`when-match` conditional binds, `Token::Sep`
/// line continuation, map-key literal entry starts, `grammar`/`actions` header
/// recognition, surviving `.` tracking, and nominal `Label { ... }` opener
/// detection across arbitrary-length `#_` discards.
#[derive(Debug, Clone, Copy)]
struct FrameState {
    cond_bind: CondBindState,
    last_eq_was_cond_bind: bool,
    last_sig_was_label: bool,
    after_splitting_sep: bool,
    last_non_sep_was_after_dot: bool,
    grammar_hdr: GrammarHeaderState,
    actions_hdr: ActionsHeaderState,
    last_non_sep_idx: Option<usize>,
    last_brace_key_lit_idx: Option<usize>,
    discard: DiscardTracker,
}

impl FrameState {
    #[inline]
    const fn new() -> Self {
        Self {
            cond_bind: CondBindState::None,
            last_eq_was_cond_bind: false,
            last_sig_was_label: false,
            after_splitting_sep: false,
            last_non_sep_was_after_dot: false,
            grammar_hdr: GrammarHeaderState::None,
            actions_hdr: ActionsHeaderState::None,
            last_non_sep_idx: None,
            last_brace_key_lit_idx: None,
            discard: DiscardTracker::new(),
        }
    }
}

#[derive(Debug)]
struct DelimFrame {
    delim: LexDelim,
    was_discarded: bool,
    state: FrameState,
}

/// Incremental O(1)-per-token line-start tracker maintained per active
/// `grammar` / `actions` frame at its top delimiter depth.
#[derive(Debug, Clone, Copy)]
struct LineStartState {
    stmt_start: usize,
    line_has_discard: bool,
    line_non_empty: bool,
    after_sep: bool,
    after_op: bool,
    after_kw_cont: bool,
    last_was_dot: bool,
    discard: DiscardTracker,
    poisoned: bool,
}

impl LineStartState {
    #[inline]
    const fn new(stmt_start: usize) -> Self {
        Self {
            stmt_start,
            line_has_discard: false,
            line_non_empty: false,
            after_sep: false,
            after_op: false,
            after_kw_cont: false,
            last_was_dot: false,
            discard: DiscardTracker::new(),
            poisoned: false,
        }
    }

    #[inline]
    fn reset_to(&mut self, new_start: usize) {
        *self = Self::new(new_start);
    }

    #[inline]
    const fn is_poisoned(&self) -> bool {
        self.poisoned || self.discard.poisoned
    }

    #[inline]
    const fn in_pending_discard(&self) -> bool {
        self.discard.in_pending_discard()
    }

    /// Updates state when an opening delimiter (`(`, `#(`, `[`, `{`, `#{`,
    /// or `do`) enters a nested group at the frame's top delimiter depth.
    fn on_group(&mut self, is_curly: bool) {
        if self.is_poisoned() || self.discard.on_group(is_curly) {
            return;
        }
        self.line_non_empty = true;
        self.after_sep = false;
        self.after_op = false;
        self.after_kw_cont = false;
        self.last_was_dot = false;
    }

    /// Updates state when an atomic expression (string literal, interpolated
    /// string, ad-hoc regex, grammar rule, or action `:sym` name) is pushed at
    /// the frame's top delimiter depth.
    fn on_atom(&mut self) {
        if self.is_poisoned() || self.discard.on_atom() {
            return;
        }
        self.line_non_empty = true;
        self.after_sep = false;
        self.after_op = false;
        self.after_kw_cont = false;
        self.last_was_dot = false;
    }

    /// Updates state in O(1) when a single non-opener token is pushed at the
    /// frame's top delimiter depth.
    fn on_token(&mut self, tok: &Token, next_tok_idx: usize) {
        if self.is_poisoned() {
            return;
        }
        if matches!(tok, Token::Discard) {
            self.line_has_discard = true;
        }
        if self.discard.on_token(tok) {
            return;
        }

        match tok {
            Token::Sep => {
                if !self.line_non_empty {
                    if !self.line_has_discard {
                        self.stmt_start = next_tok_idx;
                    }
                    self.after_sep = true;
                } else if !self.after_op && !self.after_kw_cont {
                    if !self.line_has_discard {
                        self.stmt_start = next_tok_idx;
                        self.line_non_empty = false;
                        self.after_sep = false;
                        self.last_was_dot = false;
                    } else {
                        self.after_sep = true;
                    }
                } else {
                    self.after_sep = true;
                }
            }
            Token::Semi => {
                if !self.line_has_discard {
                    self.stmt_start = next_tok_idx;
                }
                self.line_non_empty = false;
                self.after_sep = false;
                self.after_op = false;
                self.after_kw_cont = false;
                self.last_was_dot = false;
            }
            Token::Op(op, _) => {
                self.line_non_empty = true;
                self.after_sep = false;
                self.after_op = true;
                self.after_kw_cont = false;
                self.last_was_dot = op == ".";
            }
            Token::Iden(s) => {
                let ends_with_cont_kw = !self.last_was_dot
                    && matches!(s.as_str(), "if" | "and" | "or" | "mod" | "rem" | "with");
                self.line_non_empty = true;
                self.after_sep = false;
                self.after_op = false;
                self.after_kw_cont = ends_with_cont_kw;
                self.last_was_dot = false;
            }
            Token::Label(_) | Token::Lit(_) | Token::Placeholder(_) => {
                self.line_non_empty = true;
                self.after_sep = false;
                self.after_op = false;
                self.after_kw_cont = false;
                self.last_was_dot = false;
            }
            Token::Close(_) => {
                self.line_non_empty = true;
                self.poisoned = true;
            }
            Token::Open(_) | Token::Discard => {}
        }
    }
}

#[derive(Debug, Clone, Copy)]
enum LexStep {
    Handled,
    Token { idx: usize, prev_do_depth: usize },
}

#[derive(Debug, Clone, Copy)]
struct GrammarLexFrame {
    do_depth: usize,
    paren_depth: usize,
    bracket_depth: usize,
    curly_depth: usize,
    line: LineStartState,
    flags: RegexFlags,
    saw_flags: bool,
    saw_rule: bool,
}

#[derive(Debug, Clone, Copy)]
struct ActionsLexFrame {
    do_depth: usize,
    paren_depth: usize,
    bracket_depth: usize,
    curly_depth: usize,
    line: LineStartState,
}

/// Returns `true` only when `slice` could possibly open a `grammar ... do` or
/// `actions ... do` block. Every grammar/actions header requires a literal
/// `grammar` or `actions` identifier followed later by a literal `do` keyword,
/// so slices failing this check can never push a grammar or actions lex frame
/// and may skip per-token delimiter, discard, and header tracking safely.
#[inline]
fn slice_may_contain_grammar_or_actions(slice: &str) -> bool {
    slice
        .find("grammar")
        .is_some_and(|i| slice[i + "grammar".len()..].contains("do"))
        || slice
            .find("actions")
            .is_some_and(|i| slice[i + "actions".len()..].contains("do"))
}

#[derive(Debug)]
pub struct Lexer {
    source: Arc<Source>,
    range_start: usize,
    index: usize,
    end: usize,
    depth: usize,
    flags_depth: usize,
    track_grammar_context: bool,
    tokens: Tokens,
    do_depth: usize,
    paren_depth: usize,
    bracket_depth: usize,
    curly_depth: usize,
    root_frame: FrameState,
    delim_stack: Vec<DelimFrame>,
    grammar_frames: Vec<GrammarLexFrame>,
    actions_frames: Vec<ActionsLexFrame>,
    src_lookahead_cache: SrcLookaheadCache,
}

/// Returns `true` when `tokens` contains a `;` statement separator at
/// delimiter depth 0, tracking nested delimiters, `do ... end` blocks,
/// same-line `else if ... do` chains, and `{ do }` / `{ end }` record punning
/// identically to [`Reader`](crate::compiler::read::Reader).
pub(crate) fn has_top_level_semi_in_tokens(tokens: &[Spanned<Token>]) -> bool {
    enum SpliceFrame {
        DoEnd(DoEndElseTracker),
        Curly {
            is_nominal: bool,
            at_entry_start: bool,
            after_comma: bool,
        },
        Other(Delim),
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum PrevTok {
        None,
        Dot,
        RuleKw,
        Label,
        Other,
    }

    let mut stack: Vec<SpliceFrame> = Vec::new();
    let mut lookahead_cache = TokenLookaheadCache::default();
    let mut prev = PrevTok::None;
    let mut after_sep = false;

    let mut idx = 0usize;
    while idx < tokens.len() {
        let tok = &tokens[idx];
        let next = tokens.get(idx + 1).map(|t| &t.item);
        match &tok.item {
            Token::Semi => {
                if stack.is_empty() {
                    return true;
                }
                if let Some(SpliceFrame::DoEnd(tracker)) = stack.last_mut() {
                    tracker.on_semi();
                }
                prev = PrevTok::None;
                after_sep = false;
            }
            Token::Sep => {
                match stack.last_mut() {
                    Some(SpliceFrame::DoEnd(tracker)) => tracker.on_sep(),
                    Some(SpliceFrame::Curly {
                        ref mut at_entry_start,
                        ref mut after_comma,
                        ..
                    }) => {
                        *at_entry_start = true;
                        *after_comma = false;
                    }
                    _ => {}
                }
                after_sep = true;
            }
            Token::Open(delim) => {
                let in_flat_group = matches!(
                    stack.last(),
                    Some(SpliceFrame::Other(
                        Delim::Paren | Delim::FnParen | Delim::Square
                    ))
                );
                let is_nom =
                    *delim == Delim::Curly && prev == PrevTok::Label && (!after_sep || in_flat_group);
                if let Some(SpliceFrame::Curly {
                    ref mut at_entry_start,
                    ref mut after_comma,
                    ..
                }) = stack.last_mut()
                {
                    *at_entry_start = false;
                    *after_comma = false;
                }
                match delim {
                    Delim::DoEnd => stack.push(SpliceFrame::DoEnd(DoEndElseTracker::default())),
                    Delim::Curly => stack.push(SpliceFrame::Curly {
                        is_nominal: is_nom,
                        at_entry_start: true,
                        after_comma: false,
                    }),
                    other => stack.push(SpliceFrame::Other(other.clone())),
                }
                prev = PrevTok::None;
                after_sep = false;
            }
            Token::Close(delim) => {
                let matches_top = match (stack.last(), delim) {
                    (Some(SpliceFrame::DoEnd(_)), Delim::DoEnd) => true,
                    (Some(SpliceFrame::Curly { .. }), Delim::Curly) => true,
                    (Some(SpliceFrame::Other(Delim::Set)), Delim::Curly) => true,
                    (Some(SpliceFrame::Other(Delim::FnParen)), Delim::Paren) => true,
                    (Some(SpliceFrame::Other(d)), c) => d == c,
                    _ => false,
                };
                if matches_top {
                    stack.pop();
                    if let Some(SpliceFrame::DoEnd(tracker)) = stack.last_mut() {
                        tracker.on_nested_group_complete();
                    }
                }
                prev = PrevTok::Other;
                after_sep = false;
            }
            Token::Iden(s) if s == "do" || s == "end" => {
                let is_do = s == "do";
                let next_is_eq = matches!(next, Some(Token::Op(op, _)) if op == "=");
                let next_is_colon = matches!(next, Some(Token::Op(op, _)) if op == "::");
                let before_comma = matches!(next, Some(Token::Op(op, _)) if op == ",");
                let next_is_field_op = next_is_eq || next_is_colon;
                let after_rule_kw = prev == PrevTok::RuleKw
                    && (matches!(next, Some(Token::Open(Delim::Curly)))
                        || matches!(
                            next,
                            Some(Token::Lit(Lit::Regex(rx))) if rx.grammar_origin().is_some()
                        ));
                let curly_exempt = match stack.last() {
                    Some(&SpliceFrame::Curly {
                        is_nominal,
                        at_entry_start,
                        after_comma,
                    }) => {
                        let next_is_close_curly = matches!(next, Some(Token::Close(Delim::Curly)));
                        let next_sep_then_close = matches!(next, Some(Token::Sep))
                            && tokens
                                .get(idx + 2..)
                                .and_then(|rest| rest.iter().find(|t| !matches!(t.item, Token::Sep)))
                                .is_some_and(|t| matches!(t.item, Token::Close(Delim::Curly)));
                        next_is_colon
                            || (at_entry_start && before_comma)
                            || ((is_nominal || after_comma)
                                && at_entry_start
                                && if is_do {
                                    next_is_close_curly || next_sep_then_close
                                } else {
                                    next_is_close_curly || matches!(next, Some(Token::Sep))
                                })
                    }
                    _ => false,
                };
                let is_exempt = prev == PrevTok::Dot || after_rule_kw || next_is_eq || curly_exempt;
                if !is_exempt {
                    if is_do {
                        let is_chain = match stack.last_mut() {
                            Some(SpliceFrame::DoEnd(tracker)) => {
                                tracker.resolve_do_in_tokens(tokens, idx + 1, 0, &mut lookahead_cache)
                            }
                            _ => false,
                        };
                        if !is_chain {
                            if let Some(SpliceFrame::Curly {
                                ref mut at_entry_start,
                                ref mut after_comma,
                                ..
                            }) = stack.last_mut()
                            {
                                *at_entry_start = false;
                                *after_comma = false;
                            }
                            stack.push(SpliceFrame::DoEnd(DoEndElseTracker::default()));
                        }
                        prev = PrevTok::None;
                    } else {
                        if matches!(stack.last(), Some(SpliceFrame::DoEnd(_))) {
                            stack.pop();
                            if let Some(SpliceFrame::DoEnd(tracker)) = stack.last_mut() {
                                tracker.on_nested_group_complete();
                            }
                        }
                        prev = PrevTok::Other;
                    }
                } else {
                    if let Some(SpliceFrame::Curly {
                        ref mut at_entry_start,
                        ref mut after_comma,
                        ..
                    }) = stack.last_mut()
                    {
                        *at_entry_start = false;
                        *after_comma = false;
                    }
                    if let Some(SpliceFrame::DoEnd(tracker)) = stack.last_mut() {
                        tracker.on_word(s, prev == PrevTok::Dot, next_is_field_op);
                    }
                    prev = PrevTok::Other;
                }
                after_sep = false;
            }
            Token::Iden(s) => {
                if let Some(SpliceFrame::Curly {
                    ref mut at_entry_start,
                    ref mut after_comma,
                    ..
                }) = stack.last_mut()
                {
                    *at_entry_start = false;
                    *after_comma = false;
                }
                let next_is_field_op =
                    matches!(next, Some(Token::Op(op, _)) if op == "=" || op == "::");
                if let Some(SpliceFrame::DoEnd(tracker)) = stack.last_mut() {
                    tracker.on_word(s, prev == PrevTok::Dot, next_is_field_op);
                }
                prev = if prev != PrevTok::Dot
                    && matches!(s.as_str(), "token" | "rule" | "regex")
                {
                    PrevTok::RuleKw
                } else {
                    PrevTok::Other
                };
                after_sep = false;
            }
            Token::Op(op, spacing) => {
                if let Some(SpliceFrame::Curly {
                    ref mut at_entry_start,
                    ref mut after_comma,
                    ..
                }) = stack.last_mut()
                {
                    if op == "," {
                        *at_entry_start = true;
                        *after_comma = true;
                    } else {
                        *at_entry_start = false;
                        *after_comma = false;
                    }
                }
                if let Some(SpliceFrame::DoEnd(tracker)) = stack.last_mut() {
                    tracker.on_op_with_spacing(op, *spacing);
                }
                prev = if op == "." {
                    PrevTok::Dot
                } else {
                    PrevTok::Other
                };
                after_sep = false;
            }
            Token::Label(_) => {
                if let Some(SpliceFrame::Curly {
                    ref mut at_entry_start,
                    ref mut after_comma,
                    ..
                }) = stack.last_mut()
                {
                    *at_entry_start = false;
                    *after_comma = false;
                }
                if let Some(SpliceFrame::DoEnd(tracker)) = stack.last_mut() {
                    tracker.on_atom();
                }
                prev = PrevTok::Label;
                after_sep = false;
            }
            Token::Lit(_) | Token::Placeholder(_) => {
                if let Some(SpliceFrame::Curly {
                    ref mut at_entry_start,
                    ref mut after_comma,
                    ..
                }) = stack.last_mut()
                {
                    *at_entry_start = false;
                    *after_comma = false;
                }
                if let Some(SpliceFrame::DoEnd(tracker)) = stack.last_mut() {
                    tracker.on_nested_group_complete();
                }
                prev = PrevTok::Other;
                after_sep = false;
            }
            Token::Discard => {
                let (next_idx, saw_sep) =
                    skip_discard_in_tokens_cached(tokens, idx, &mut lookahead_cache);
                if saw_sep {
                    after_sep = true;
                    if let Some(SpliceFrame::DoEnd(tracker)) = stack.last_mut() {
                        tracker.on_sep();
                    }
                }
                idx = if next_idx > idx { next_idx } else { idx + 1 };
                continue;
            }
        }
        idx += 1;
    }

    false
}

/// Returns `true` when source slice `source.contents[start..end]` contains a
/// real top-level `;` statement separator (ignoring `;;` comments, string/regex
/// literals, and `#_`-discarded forms such as `#_ "a;b"` or `#_ do a = 1; b = 2 end`).
pub(crate) fn has_top_level_semi_in_range(
    source: &Arc<Source>,
    start: usize,
    end: usize,
) -> bool {
    if start >= end
        || end > source.contents.len()
        || !source.contents.is_char_boundary(start)
        || !source.contents.is_char_boundary(end)
    {
        return false;
    }
    if !source.contents[start..end].contains(';') {
        return false;
    }
    Lexer::lex_range(Arc::clone(source), start, end, 0, 0)
        .is_ok_and(|toks| has_top_level_semi_in_tokens(&toks))
}

impl Lexer {
    /// Lexes a source file into a stream of tokens.
    pub fn lex(source: Arc<Source>) -> Result<Spanned<Tokens>, Syntax> {
        let len = source.contents.len();
        let span = Span::new(&source, 0, len);
        let tokens = Self::lex_range(source, 0, len, 0, 0)?;
        Ok(Spanned::new(tokens, span))
    }

    /// Lexes byte slice `start..end` of `source`, preserving exact original
    /// source spans (used recursively for `${expr}` string interpolation).
    pub(crate) fn lex_range(
        source: Arc<Source>,
        start: usize,
        end: usize,
        depth: usize,
        flags_depth: usize,
    ) -> Result<Tokens, Syntax> {
        let track_grammar_context = flags_depth > 0
            || slice_may_contain_grammar_or_actions(&source.contents[start..end]);
        Self::lex_range_with_tracking(
            source,
            start,
            end,
            depth,
            flags_depth,
            track_grammar_context,
        )
    }

    fn lex_range_with_tracking(
        source: Arc<Source>,
        start: usize,
        end: usize,
        depth: usize,
        flags_depth: usize,
        track_grammar_context: bool,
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
            flags_depth,
            track_grammar_context,
            tokens: Vec::with_capacity((end.saturating_sub(start) / 4).min(cap_limit)),
            do_depth: 0,
            paren_depth: 0,
            bracket_depth: 0,
            curly_depth: 0,
            root_frame: FrameState::new(),
            delim_stack: vec![],
            grammar_frames: vec![],
            actions_frames: vec![],
            src_lookahead_cache: SrcLookaheadCache::default(),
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
            let _ = lexer.lex_one_step()?;
            lexer.strip();
        }

        Ok(lexer.tokens)
    }

    /// Executes a single top-level lexing step (dispatching nested `grammar` /
    /// `actions` bodies, strings, ad-hoc regexes, or a single tracked token).
    /// Shared identically by [`Lexer::lex_range`] and [`Lexer::lex_grammar_flags`].
    fn lex_one_step(&mut self) -> Result<LexStep, Syntax> {
        let first_byte = self.source.contents.as_bytes()[self.index];

        if self.track_grammar_context {
            if self.in_grammar_body() {
                if self.can_be_stmt_start_fast(true) {
                    if let Some(flags_kind) =
                        looks_like_grammar_flags(&self.source.contents[self.index..self.end])
                    {
                        if self.at_grammar_stmt_start() {
                            match flags_kind {
                                GrammarFlagsLookahead::Set => {
                                    self.lex_grammar_flags()?;
                                }
                                GrammarFlagsLookahead::DiscardBetween => {
                                    let after_flags = self.index + 5;
                                    let discard_pos = skip_non_nl_ws(
                                        &self.source.contents,
                                        after_flags,
                                        self.end,
                                    );
                                    return Err(Syntax::error(
                                        "Unexpected `#_` between `flags` and `#{...}` in `grammar` block",
                                        &Span::new(&self.source, discard_pos, 2),
                                    ));
                                }
                            }
                            return Ok(LexStep::Handled);
                        }
                    } else if looks_like_grammar_rule(&self.source.contents[self.index..self.end])
                        && self.at_grammar_stmt_start()
                    {
                        self.lex_grammar_rule()?;
                        return Ok(LexStep::Handled);
                    }
                }
            } else if self.in_actions_body()
                && self.can_be_stmt_start_fast(false)
                && looks_like_actions_sym_name(&self.source.contents[self.index..self.end])
                && self.at_grammar_stmt_start()
            {
                self.lex_actions_sym_name()?;
                return Ok(LexStep::Handled);
            }
        }

        if first_byte == b'"' {
            let qcount = count_leading_byte(&self.source.contents[self.index..self.end], b'"');
            if qcount >= 3 {
                self.lex_multi_double_string(qcount)?;
            } else if qcount == 2 {
                let sp = Span::new(&self.source, self.index, 2);
                self.tokens
                    .push(Spanned::new(Token::Lit(Lit::String(String::new())), sp));
                self.index += 2;
            } else {
                self.lex_single_double_string()?;
            }
            self.on_lexed_atom();
            Ok(LexStep::Handled)
        } else if first_byte == b'\'' {
            let qcount = count_leading_byte(&self.source.contents[self.index..self.end], b'\'');
            if qcount >= 3 {
                let (tok, len) = self.lex_multi_single_string(qcount)?;
                let sp = Span::new(&self.source, self.index, len);
                self.tokens.push(Spanned::new(tok, sp));
                self.index += len;
            } else if qcount == 2 {
                let sp = Span::new(&self.source, self.index, 2);
                self.tokens
                    .push(Spanned::new(Token::Lit(Lit::String(String::new())), sp));
                self.index += 2;
            } else {
                let (tok, len) = self.single_quoted_string()?;
                let sp = Span::new(&self.source, self.index, len);
                self.tokens.push(Spanned::new(tok, sp));
                self.index += len;
            }
            self.on_lexed_atom();
            Ok(LexStep::Handled)
        } else if first_byte == b'/' && self.can_start_ad_hoc_regex() {
            let (tok, len) = self.lex_ad_hoc_regex()?;
            let sp = Span::new(&self.source, self.index, len);
            self.tokens.push(Spanned::new(tok, sp));
            self.index += len;
            self.on_lexed_atom();
            Ok(LexStep::Handled)
        } else {
            let token = self.next_token()?;
            let (idx, prev_do_depth) = self.push_tracked_token(token);
            Ok(LexStep::Token { idx, prev_do_depth })
        }
    }

    fn in_grammar_body(&self) -> bool {
        self.do_depth > 0
            && self.grammar_frames.last().is_some_and(|f| {
                f.do_depth == self.do_depth
                    && f.paren_depth == self.paren_depth
                    && f.bracket_depth == self.bracket_depth
                    && f.curly_depth == self.curly_depth
            })
    }

    fn in_actions_body(&self) -> bool {
        self.do_depth > 0
            && self.actions_frames.last().is_some_and(|f| {
                f.do_depth == self.do_depth
                    && f.paren_depth == self.paren_depth
                    && f.bracket_depth == self.bracket_depth
                    && f.curly_depth == self.curly_depth
            })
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
        self.on_lexed_atom();
        Ok(())
    }

    #[inline]
    fn active_frame_ref(&self) -> Option<(bool, usize)> {
        if self.in_grammar_body() {
            Some((true, self.grammar_frames.len() - 1))
        } else if self.in_actions_body() {
            Some((false, self.actions_frames.len() - 1))
        } else {
            None
        }
    }

    #[inline]
    fn active_line_state(&self) -> Option<(bool, LineStartState)> {
        if self.in_grammar_body() {
            self.grammar_frames.last().map(|f| (true, f.line))
        } else if self.in_actions_body() {
            self.actions_frames.last().map(|f| (false, f.line))
        } else {
            None
        }
    }

    #[inline]
    fn active_line_state_mut(&mut self, is_grammar: bool) -> Option<&mut LineStartState> {
        if is_grammar {
            self.grammar_frames.last_mut().map(|f| &mut f.line)
        } else {
            self.actions_frames.last_mut().map(|f| &mut f.line)
        }
    }

    #[inline]
    fn current_frame(&self) -> &FrameState {
        self.delim_stack
            .last()
            .map_or(&self.root_frame, |f| &f.state)
    }

    #[inline]
    fn current_frame_mut(&mut self) -> &mut FrameState {
        self.delim_stack
            .last_mut()
            .map_or(&mut self.root_frame, |f| &mut f.state)
    }

    #[inline]
    fn current_delim(&self) -> Option<&LexDelim> {
        self.delim_stack.last().map(|f| &f.delim)
    }

    #[inline]
    fn current_delim_mut(&mut self) -> Option<&mut LexDelim> {
        self.delim_stack.last_mut().map(|f| &mut f.delim)
    }

    /// Returns `true` when the most recent surviving non-`Sep` token in the
    /// current delimiter frame is `.` (which always continues lines across
    /// `Token::Sep` and ignores `#_` discards).
    #[inline]
    fn prev_surviving_is_dot(&self) -> bool {
        self.current_frame()
            .last_non_sep_idx
            .is_some_and(|i| matches!(&self.tokens[i].item, Token::Op(op, _) if op == "."))
    }

    /// Returns `true` when `self.tokens[tok_idx]` (the current frame's latest
    /// surviving non-`Sep` token) causes `Reader::block` or `Reader::list` to
    /// continue the logical line across a following `Token::Sep`.
    #[inline]
    fn is_line_continuing_token(&self, tok_idx: usize, in_brace: bool) -> bool {
        match &self.tokens[tok_idx].item {
            Token::Op(op, _) => !(in_brace && op == ","),
            Token::Iden(kw) => {
                !self.current_frame().last_non_sep_was_after_dot
                    && matches!(kw.as_str(), "if" | "and" | "or" | "mod" | "rem" | "with")
            }
            _ => false,
        }
    }

    /// Returns `true` when the next surviving token in the current `{ ... }`
    /// frame begins a new entry (right after `{`, `,`, or an entry-splitting
    /// newline, ignoring `#_` discards).
    #[inline]
    fn is_at_brace_entry_start(&self) -> bool {
        if !matches!(self.current_delim(), Some(LexDelim::Curly { .. })) {
            return false;
        }
        let frame = self.current_frame();
        frame.last_non_sep_idx.is_none()
            || frame.after_splitting_sep
            || frame
                .last_non_sep_idx
                .is_some_and(|p| matches!(&self.tokens[p].item, Token::Op(op, _) if op == ","))
    }

    #[inline]
    fn push_tracked_token(&mut self, token: Spanned<Token>) -> (usize, usize) {
        if !self.track_grammar_context {
            let idx = self.tokens.len();
            self.tokens.push(token);
            return (idx, 0);
        }
        self.push_tracked_token_slow(token)
    }

    fn push_tracked_token_slow(&mut self, token: Spanned<Token>) -> (usize, usize) {
        let prev_do_depth = self.do_depth;
        let depth_before = (
            self.do_depth,
            self.paren_depth,
            self.bracket_depth,
            self.curly_depth,
        );
        let top_frame = self.active_frame_ref();
        let idx = self.tokens.len();
        self.track_do_end(&token, idx);
        let depth_after = (
            self.do_depth,
            self.paren_depth,
            self.bracket_depth,
            self.curly_depth,
        );
        self.tokens.push(token);
        let next_len = idx + 1;

        if let Some((is_grammar, frame_idx)) = top_frame {
            let depth_increased = depth_after.0 > depth_before.0
                || depth_after.1 > depth_before.1
                || depth_after.2 > depth_before.2
                || depth_after.3 > depth_before.3;
            let depth_same = depth_after == depth_before;
            if is_grammar {
                if let Some(frame) = self.grammar_frames.get_mut(frame_idx) {
                    if depth_increased {
                        let is_curly = matches!(self.tokens[idx].item, Token::Open(Delim::Curly));
                        frame.line.on_group(is_curly);
                    } else if depth_same {
                        frame.line.on_token(&self.tokens[idx].item, next_len);
                    }
                }
            } else if let Some(frame) = self.actions_frames.get_mut(frame_idx) {
                if depth_increased {
                    let is_curly = matches!(self.tokens[idx].item, Token::Open(Delim::Curly));
                    frame.line.on_group(is_curly);
                } else if depth_same {
                    frame.line.on_token(&self.tokens[idx].item, next_len);
                }
            }
        }

        (idx, prev_do_depth)
    }

    /// O(1) read-only pre-filter checked before scanning line lookaheads for
    /// `flags #{...}`, grammar rules, or `actions` `:sym` names so each
    /// lookahead runs at most once per logical line.
    #[inline]
    fn can_be_stmt_start_fast(&self, is_grammar: bool) -> bool {
        let state = if is_grammar {
            self.grammar_frames.last().map(|f| f.line)
        } else {
            self.actions_frames.last().map(|f| f.line)
        };
        let Some(state) = state else {
            return false;
        };
        if state.is_poisoned() {
            return false;
        }
        if state.stmt_start >= self.tokens.len() {
            return true;
        }
        !(state.in_pending_discard()
            || (state.line_non_empty
                && (!state.after_sep || state.after_op || state.after_kw_cont)))
    }

    fn at_grammar_stmt_start(&mut self) -> bool {
        let Some((is_grammar, state)) = self.active_line_state() else {
            return false;
        };
        if state.is_poisoned() {
            return false;
        }
        if state.stmt_start >= self.tokens.len() {
            return true;
        }
        if state.in_pending_discard() {
            return false;
        }
        if state.line_non_empty && (!state.after_sep || state.after_op || state.after_kw_cont) {
            return false;
        }
        if !state.line_has_discard {
            let new_start = self.tokens.len();
            if let Some(st) = self.active_line_state_mut(is_grammar) {
                st.reset_to(new_start);
            }
            return true;
        }
        let slice = &self.tokens[state.stmt_start..];
        match crate::compiler::read::Reader::check_stmt_start(slice) {
            crate::compiler::read::StmtStartCheck::AtStart { clean_advance } => {
                let new_start = state.stmt_start + clean_advance;
                if let Some(st) = self.active_line_state_mut(is_grammar) {
                    st.reset_to(new_start);
                }
                true
            }
            crate::compiler::read::StmtStartCheck::PendingDiscard
            | crate::compiler::read::StmtStartCheck::Malformed => {
                if let Some(st) = self.active_line_state_mut(is_grammar) {
                    st.poisoned = true;
                }
                false
            }
            crate::compiler::read::StmtStartCheck::NonEmpty => {
                if let Some(st) = self.active_line_state_mut(is_grammar) {
                    st.line_non_empty = true;
                    st.after_sep = false;
                }
                false
            }
        }
    }

    #[inline]
    fn on_lexed_atom(&mut self) {
        if !self.track_grammar_context {
            return;
        }
        self.on_lexed_atom_slow();
    }

    fn on_lexed_atom_slow(&mut self) {
        let last_idx = self.tokens.len().checked_sub(1);
        let is_label = last_idx.is_some_and(|idx| matches!(self.tokens[idx].item, Token::Label(_)));
        let consumed_by_discard = if let Some(idx) = last_idx {
            let is_lit = matches!(self.tokens[idx].item, Token::Lit(_));
            let at_brace_entry_start = is_lit && self.is_at_brace_entry_start();
            let prev_is_dot = self.prev_surviving_is_dot();
            let in_list = matches!(self.current_delim(), Some(LexDelim::List));
            let frame = self.current_frame_mut();
            if frame.discard.on_atom() {
                true
            } else {
                if at_brace_entry_start {
                    frame.last_brace_key_lit_idx = Some(idx);
                }
                if frame.after_splitting_sep {
                    frame.cond_bind.on_splitting_sep(in_list);
                }
                frame.cond_bind.on_other();
                frame.last_non_sep_was_after_dot = prev_is_dot;
                frame.grammar_hdr = GrammarHeaderState::None;
                frame.actions_hdr = ActionsHeaderState::None;
                frame.last_sig_was_label = is_label;
                frame.after_splitting_sep = false;
                frame.last_non_sep_idx = Some(idx);
                false
            }
        } else {
            false
        };
        if !consumed_by_discard {
            if let Some(LexDelim::DoEnd(tracker)) = self.current_delim_mut() {
                if is_label {
                    tracker.on_atom();
                } else {
                    tracker.on_nested_group_complete();
                }
            }
        }
        if let Some((is_grammar, frame_idx)) = self.active_frame_ref() {
            if is_grammar {
                self.grammar_frames[frame_idx].line.on_atom();
            } else {
                self.actions_frames[frame_idx].line.on_atom();
            }
        }
    }

    /// Returns `true` when the surviving tokens preceding `grammar` (or
    /// `actions`) in the current delimiter frame place the header in a valid
    /// expression-start position, using only O(1) surviving [`FrameState`]
    /// latches (immune to intervening `#_` discards and newlines).
    #[inline]
    fn prev_surviving_allows_grammar_header(&self) -> bool {
        let frame = self.current_frame();
        if frame.after_splitting_sep {
            return true;
        }
        let Some(idx) = frame.last_non_sep_idx else {
            return true;
        };
        match &self.tokens[idx].item {
            Token::Op(op, _) => match op.as_str() {
                "=" => !frame.last_eq_was_cond_bind,
                ":=" | "->" | "=>" | "," | ".." => true,
                _ => false,
            },
            Token::Iden(kw) => {
                !frame.last_non_sep_was_after_dot
                    && matches!(kw.as_str(), "do" | "else" | "defer")
            }
            Token::Lit(_) => frame.last_brace_key_lit_idx == Some(idx),
            _ => false,
        }
    }

    /// Returns `true` when the surviving tokens preceding `if-let` or
    /// `when-match` in the current delimiter frame place the keyword at a valid
    /// conditional-bind macro-invocation start position, matching `Expander`.
    #[inline]
    fn prev_surviving_allows_cond_bind(&self) -> bool {
        let frame = self.current_frame();
        if frame.after_splitting_sep {
            return true;
        }
        let Some(idx) = frame.last_non_sep_idx else {
            return true;
        };
        match &self.tokens[idx].item {
            Token::Op(op, _) => {
                !frame.last_non_sep_was_after_dot
                    && matches!(
                        op.as_str(),
                        "=" | ":=" | "->" | "=>" | "::" | "," | ".." | "|>" | "|?>"
                    )
            }
            Token::Iden(kw) => {
                !frame.last_non_sep_was_after_dot
                    && matches!(
                        kw.as_str(),
                        "do" | "else" | "defer" | "if" | "match" | "where"
                    )
            }
            Token::Lit(_) => frame.last_brace_key_lit_idx == Some(idx),
            _ => false,
        }
    }

    /// Checks the surviving per-frame `grammar [Name]` header latch in O(1)
    /// time (excluding field accesses such as `obj.grammar do`, conditional or
    /// scrutinee heads such as `if grammar do` or `match grammar do`,
    /// `if-let`/`when-match` bindings, line-continued operators/keywords,
    /// discarded tokens, and call arguments such as `f grammar do`).
    #[inline]
    fn is_grammar_header(&self) -> bool {
        let frame = self.current_frame();
        !frame.after_splitting_sep
            && matches!(
                frame.grammar_hdr,
                GrammarHeaderState::AfterGrammar | GrammarHeaderState::AfterGrammarName
            )
    }

    /// Checks the surviving per-frame `actions Name for seg(.seg)*` header
    /// latch in O(1) time while rejecting call expressions such as
    /// `f actions a for b do ... end`.
    #[inline]
    fn is_actions_header(&self) -> bool {
        let frame = self.current_frame();
        !frame.after_splitting_sep && frame.actions_hdr == ActionsHeaderState::AfterTarget
    }

    /// Updates surviving per-frame latches for a non-discarded, non-opener
    /// `Token::Iden`.
    #[inline]
    fn record_surviving_iden(
        &mut self,
        s: &str,
        tok_idx: usize,
        prev_is_dot: bool,
        next_is_field_op: bool,
    ) {
        let in_list = matches!(self.current_delim(), Some(LexDelim::List));
        let continues_line = !prev_is_dot
            && matches!(s, "and" | "or" | "mod" | "rem" | "with")
            && (in_list || !next_is_field_op);
        let prev_allows_grammar = self.prev_surviving_allows_grammar_header();
        let prev_allows_cond_bind = self.prev_surviving_allows_cond_bind();
        let frame = self.current_frame_mut();
        if frame.after_splitting_sep && !continues_line {
            frame.cond_bind.on_splitting_sep(in_list);
            frame.grammar_hdr = GrammarHeaderState::None;
            frame.actions_hdr = ActionsHeaderState::None;
        }
        let next_grammar_hdr = match frame.grammar_hdr {
            GrammarHeaderState::AfterGrammar | GrammarHeaderState::AfterGrammarDollar => {
                GrammarHeaderState::AfterGrammarName
            }
            GrammarHeaderState::None | GrammarHeaderState::AfterGrammarName => {
                if s == "grammar" && !prev_is_dot && prev_allows_grammar {
                    GrammarHeaderState::AfterGrammar
                } else {
                    GrammarHeaderState::None
                }
            }
        };
        let next_actions_hdr = match frame.actions_hdr {
            ActionsHeaderState::AfterActions => ActionsHeaderState::AfterName,
            ActionsHeaderState::AfterName if s == "for" => ActionsHeaderState::AfterFor,
            ActionsHeaderState::AfterFor | ActionsHeaderState::AfterTargetDot => {
                ActionsHeaderState::AfterTarget
            }
            _ => {
                if s == "actions" && !prev_is_dot && prev_allows_grammar {
                    ActionsHeaderState::AfterActions
                } else {
                    ActionsHeaderState::None
                }
            }
        };
        if !prev_is_dot {
            match s {
                "if-let" | "when-match" => {
                    frame.cond_bind.on_cond_bind_kw(prev_allows_cond_bind);
                }
                "else" | "do" => frame.cond_bind.on_break_kw(),
                _ => frame.cond_bind.on_other(),
            }
        } else {
            frame.cond_bind.on_other();
        }
        frame.grammar_hdr = next_grammar_hdr;
        frame.actions_hdr = next_actions_hdr;
        frame.last_non_sep_was_after_dot = prev_is_dot;
        frame.last_sig_was_label = false;
        frame.after_splitting_sep = false;
        frame.last_non_sep_idx = Some(tok_idx);
    }

    /// Returns `true` in O(1) time when an opening `{` begins a nominal record
    /// literal (`Label { ... }`, `(Label\n { ... })`, or `Label #_ <form> { ... }`
    /// across arbitrary-length `#_` discards), mirroring `Reader::block`,
    /// `Reader::list`, `Reader::form`, and `Reader::discard_one`.
    #[inline]
    fn is_nominal_curly_opener(&self) -> bool {
        let frame = self.current_frame();
        if frame.discard.is_curly_label_attach() {
            return true;
        }
        if frame.discard.in_pending_discard() || frame.discard.poisoned {
            return false;
        }
        frame.last_sig_was_label
    }

    /// Tracks `do ... end` nesting and per-delimiter frame state in O(1) per
    /// token to know when we are inside a `grammar [Name] do ... end` or
    /// `actions Name for Grammar do ... end` body.
    fn track_do_end(&mut self, tok: &Spanned<Token>, tok_idx: usize) {
        match &tok.item {
            Token::Open(delim) => {
                let is_curly = matches!(delim, Delim::Curly);
                let is_nominal = is_curly && self.is_nominal_curly_opener();
                let prev_is_dot = self.prev_surviving_is_dot();
                let in_list = matches!(self.current_delim(), Some(LexDelim::List));
                let was_discarded = {
                    let frame = self.current_frame_mut();
                    if frame.discard.on_group(is_curly) {
                        true
                    } else {
                        if frame.after_splitting_sep {
                            frame.cond_bind.on_splitting_sep(in_list);
                        }
                        frame.cond_bind.on_other();
                        frame.last_non_sep_was_after_dot = prev_is_dot;
                        frame.grammar_hdr = GrammarHeaderState::None;
                        frame.actions_hdr = ActionsHeaderState::None;
                        frame.last_sig_was_label = false;
                        frame.after_splitting_sep = false;
                        frame.last_non_sep_idx = Some(tok_idx);
                        false
                    }
                };
                let lex_delim = match delim {
                    Delim::Paren | Delim::FnParen => {
                        self.paren_depth += 1;
                        LexDelim::Paren
                    }
                    Delim::Square => {
                        self.bracket_depth += 1;
                        LexDelim::List
                    }
                    Delim::Curly => {
                        self.curly_depth += 1;
                        LexDelim::Curly { is_nominal }
                    }
                    Delim::Set => {
                        self.curly_depth += 1;
                        LexDelim::List
                    }
                    Delim::DoEnd => LexDelim::DoEnd(DoEndElseTracker::default()),
                };
                self.delim_stack.push(DelimFrame {
                    delim: lex_delim,
                    was_discarded,
                    state: FrameState::new(),
                });
            }
            Token::Close(delim) => {
                match delim {
                    Delim::Paren | Delim::FnParen => {
                        self.paren_depth = self.paren_depth.saturating_sub(1);
                    }
                    Delim::Square => self.bracket_depth = self.bracket_depth.saturating_sub(1),
                    Delim::Curly | Delim::Set => {
                        self.curly_depth = self.curly_depth.saturating_sub(1);
                    }
                    Delim::DoEnd => {}
                }
                if matches!(
                    self.current_delim(),
                    Some(LexDelim::List | LexDelim::Paren | LexDelim::Curly { .. })
                ) {
                    let closed = self.delim_stack.pop().unwrap();
                    if !closed.was_discarded {
                        let frame = self.current_frame_mut();
                        frame.last_non_sep_was_after_dot = false;
                        frame.grammar_hdr = GrammarHeaderState::None;
                        frame.actions_hdr = ActionsHeaderState::None;
                        frame.last_sig_was_label = false;
                        frame.after_splitting_sep = false;
                        frame.last_non_sep_idx = Some(tok_idx);
                        if let Some(LexDelim::DoEnd(tracker)) = self.current_delim_mut() {
                            tracker.on_nested_group_complete();
                        }
                    }
                } else {
                    let prev_is_dot = self.prev_surviving_is_dot();
                    let frame = self.current_frame_mut();
                    if !frame.discard.on_token(&tok.item) {
                        if frame.after_splitting_sep {
                            frame.cond_bind = CondBindState::None;
                        }
                        frame.cond_bind.on_other();
                        frame.last_non_sep_was_after_dot = prev_is_dot;
                        frame.grammar_hdr = GrammarHeaderState::None;
                        frame.actions_hdr = ActionsHeaderState::None;
                        frame.last_sig_was_label = false;
                        frame.after_splitting_sep = false;
                        frame.last_non_sep_idx = Some(tok_idx);
                    }
                }
            }
            Token::Sep => {
                let in_paren = matches!(self.current_delim(), Some(LexDelim::Paren));
                let in_brace = matches!(self.current_delim(), Some(LexDelim::Curly { .. }));
                let consumed = self.current_frame_mut().discard.on_token(&tok.item);
                if !consumed {
                    let prev_non_sep = self.current_frame().last_non_sep_idx;
                    let continues_line = in_paren
                        || prev_non_sep
                            .is_some_and(|p| self.is_line_continuing_token(p, in_brace));
                    let frame = self.current_frame_mut();
                    frame.after_splitting_sep = !continues_line;
                    if !in_paren {
                        frame.last_sig_was_label = false;
                    }
                }
                if let Some(LexDelim::DoEnd(tracker)) = self.current_delim_mut() {
                    tracker.on_sep();
                }
            }
            Token::Semi => {
                let consumed = self.current_frame_mut().discard.on_token(&tok.item);
                if !consumed {
                    let in_list = matches!(self.current_delim(), Some(LexDelim::List));
                    let frame = self.current_frame_mut();
                    frame.cond_bind.on_splitting_sep(in_list);
                    frame.grammar_hdr = GrammarHeaderState::None;
                    frame.actions_hdr = ActionsHeaderState::None;
                    frame.last_non_sep_was_after_dot = false;
                    frame.last_sig_was_label = false;
                    frame.after_splitting_sep = true;
                    frame.last_non_sep_idx = None;
                }
                if let Some(LexDelim::DoEnd(tracker)) = self.current_delim_mut() {
                    tracker.on_semi();
                }
            }
            Token::Op(op, spacing) => {
                let prev_is_dot = self.prev_surviving_is_dot();
                let in_list = matches!(self.current_delim(), Some(LexDelim::List));
                let op_starts_new_line = (!in_list && op == "@")
                    || matches!(op.as_str(), "$" | "..$" | "$$" | ".." | "->")
                    || (matches!(op.as_str(), "-" | "+" | ".") && spacing.is_prefix());
                let consumed = {
                    let frame = self.current_frame_mut();
                    if frame.discard.on_token(&tok.item) {
                        true
                    } else {
                        if frame.after_splitting_sep && op_starts_new_line {
                            frame.cond_bind.on_splitting_sep(in_list);
                            frame.grammar_hdr = GrammarHeaderState::None;
                            frame.actions_hdr = ActionsHeaderState::None;
                        }
                        frame.grammar_hdr = if op == "$"
                            && frame.grammar_hdr == GrammarHeaderState::AfterGrammar
                        {
                            GrammarHeaderState::AfterGrammarDollar
                        } else {
                            GrammarHeaderState::None
                        };
                        frame.actions_hdr = if op == "."
                            && (spacing.is_tight() || spacing.is_synthetic())
                            && frame.actions_hdr == ActionsHeaderState::AfterTarget
                        {
                            ActionsHeaderState::AfterTargetDot
                        } else {
                            ActionsHeaderState::None
                        };
                        frame.last_non_sep_was_after_dot = prev_is_dot;
                        frame.last_sig_was_label = false;
                        frame.after_splitting_sep = false;
                        frame.last_non_sep_idx = Some(tok_idx);
                        match op.as_str() {
                            "=" => {
                                frame.last_eq_was_cond_bind = frame.cond_bind.on_eq();
                            }
                            "::" => {
                                frame.cond_bind.on_ascription();
                            }
                            ":=" | "->" | "=>" => {
                                frame.cond_bind = CondBindState::None;
                            }
                            "," => {
                                frame.cond_bind.on_comma();
                            }
                            _ => {
                                frame.cond_bind.on_other();
                            }
                        }
                        false
                    }
                };
                if !consumed {
                    if let Some(LexDelim::DoEnd(tracker)) = self.current_delim_mut() {
                        tracker.on_op_with_spacing(op, *spacing);
                    }
                }
            }
            Token::Label(_) => {
                let prev_is_dot = self.prev_surviving_is_dot();
                let in_list = matches!(self.current_delim(), Some(LexDelim::List));
                let consumed = {
                    let frame = self.current_frame_mut();
                    if frame.discard.on_token(&tok.item) {
                        true
                    } else {
                        if frame.after_splitting_sep {
                            frame.cond_bind.on_splitting_sep(in_list);
                            frame.grammar_hdr = GrammarHeaderState::None;
                            frame.actions_hdr = ActionsHeaderState::None;
                        }
                        frame.cond_bind.on_other();
                        frame.grammar_hdr = match frame.grammar_hdr {
                            GrammarHeaderState::AfterGrammar
                            | GrammarHeaderState::AfterGrammarDollar => {
                                GrammarHeaderState::AfterGrammarName
                            }
                            _ => GrammarHeaderState::None,
                        };
                        frame.actions_hdr = match frame.actions_hdr {
                            ActionsHeaderState::AfterActions => ActionsHeaderState::AfterName,
                            ActionsHeaderState::AfterFor | ActionsHeaderState::AfterTargetDot => {
                                ActionsHeaderState::AfterTarget
                            }
                            _ => ActionsHeaderState::None,
                        };
                        frame.last_non_sep_was_after_dot = prev_is_dot;
                        frame.last_sig_was_label = true;
                        frame.after_splitting_sep = false;
                        frame.last_non_sep_idx = Some(tok_idx);
                        false
                    }
                };
                if !consumed {
                    if let Some(LexDelim::DoEnd(tracker)) = self.current_delim_mut() {
                        tracker.on_atom();
                    }
                }
            }
            Token::Lit(_) | Token::Placeholder(_) => {
                let at_brace_entry_start =
                    matches!(tok.item, Token::Lit(_)) && self.is_at_brace_entry_start();
                let prev_is_dot = self.prev_surviving_is_dot();
                let in_list = matches!(self.current_delim(), Some(LexDelim::List));
                let consumed = {
                    let frame = self.current_frame_mut();
                    if frame.discard.on_token(&tok.item) {
                        true
                    } else {
                        if at_brace_entry_start {
                            frame.last_brace_key_lit_idx = Some(tok_idx);
                        }
                        if frame.after_splitting_sep {
                            frame.cond_bind.on_splitting_sep(in_list);
                        }
                        frame.cond_bind.on_other();
                        frame.last_non_sep_was_after_dot = prev_is_dot;
                        frame.grammar_hdr = GrammarHeaderState::None;
                        frame.actions_hdr = ActionsHeaderState::None;
                        frame.last_sig_was_label = false;
                        frame.after_splitting_sep = false;
                        frame.last_non_sep_idx = Some(tok_idx);
                        false
                    }
                };
                if !consumed {
                    if let Some(LexDelim::DoEnd(tracker)) = self.current_delim_mut() {
                        tracker.on_nested_group_complete();
                    }
                }
            }
            Token::Discard => {
                let _ = self.current_frame_mut().discard.on_token(&tok.item);
            }
            Token::Iden(s) => {
                // Consume discarded `.field` targets (`#_.do`, `#_ x.do`,
                // `#_.end`, `#_ x.end`) before checking `do`/`end` delimiters.
                if matches!(
                    self.current_frame().discard.discard_phase,
                    DiscardPhase::WantDotField | DiscardPhase::AttachDotField
                ) {
                    let _ = self.current_frame_mut().discard.on_token(&tok.item);
                    return;
                }
                let is_do_or_end = matches!(s.as_str(), "do" | "end");
                let (in_do_end, tracker_active) = match self.current_delim() {
                    Some(LexDelim::DoEnd(t)) => (true, t.is_active()),
                    _ => (false, false),
                };
                let frame = self.current_frame();
                let in_pending_discard = frame.discard.in_pending_discard();
                let needs_cont_kw_lookahead = !in_pending_discard
                    && matches!(s.as_str(), "and" | "or" | "mod" | "rem" | "with")
                    && frame.after_splitting_sep
                    && (frame.cond_bind != CondBindState::None
                        || frame.grammar_hdr != GrammarHeaderState::None
                        || frame.actions_hdr != ActionsHeaderState::None)
                    && !matches!(self.current_delim(), Some(LexDelim::List | LexDelim::Paren));
                let needs_lookahead = is_do_or_end
                    || (in_do_end && (s == "else" || tracker_active))
                    || needs_cont_kw_lookahead;
                if !needs_lookahead {
                    if self.current_frame_mut().discard.on_token(&tok.item) {
                        return;
                    }
                    let prev_is_dot = self.prev_surviving_is_dot();
                    self.record_surviving_iden(s, tok_idx, prev_is_dot, false);
                    if let Some(LexDelim::DoEnd(tracker)) = self.current_delim_mut() {
                        tracker.on_atom();
                    }
                    return;
                }
                let prev_is_dot = self.prev_surviving_is_dot();
                // Look ahead past horizontal whitespace (and newlines/comments when checking
                // for closing `}` in curly `do` record puns) to mirror `Reader::is_do_opener` /
                // `Reader::is_end_closer_at` (`end = ...`, `{ end :: Int }`, `Rec { do }`).
                // Note that `end :: Type` outside `{ ... }` is a block type ascription and
                // MUST close `do`, whereas `DoEndElseTracker` mirrors `Reader::block` by
                // treating any `=` or `::` as a field/ascription operator (e.g.
                // `else if some-pipe :: Bool do ... end`).
                let (in_curly, in_nominal_curly) = match self.current_delim() {
                    Some(LexDelim::Curly { is_nominal }) => (true, *is_nominal),
                    _ => (false, false),
                };
                let bytes = self.source.contents.as_bytes();
                let p = skip_non_nl_ws(&self.source.contents, self.index, self.end);
                let followed_by_eq = p < self.end
                    && bytes[p] == b'='
                    && (p + 1 >= self.end || bytes[p + 1] == b',' || !is_op_byte(bytes[p + 1]));
                let followed_by_ascription = p + 1 < self.end
                    && bytes[p] == b':'
                    && bytes[p + 1] == b':'
                    && (p + 2 >= self.end || bytes[p + 2] == b',' || !is_op_byte(bytes[p + 2]));
                let is_field_pun = if !in_pending_discard && in_curly && s == "do" {
                    let followed_by_comma = p < self.end && bytes[p] == b',';
                    let last_non_sep = self
                        .current_frame()
                        .last_non_sep_idx
                        .map(|i| &self.tokens[i].item);
                    let after_comma =
                        matches!(last_non_sep, Some(Token::Op(op, _)) if op == ",");
                    let at_entry_start = self.is_at_brace_entry_start();
                    let followed_by_pun_term = if in_nominal_curly || after_comma {
                        let p_nl = skip_ws_nl_and_comments(
                            &self.source.contents,
                            self.index,
                            self.end,
                        );
                        p_nl < self.end && bytes[p_nl] == b'}'
                    } else {
                        false
                    };
                    (at_entry_start && followed_by_comma)
                        || ((in_nominal_curly || after_comma)
                            && at_entry_start
                            && followed_by_pun_term)
                } else {
                    false
                };
                let opens_discarded_do = in_pending_discard && s == "do";
                let suppress_do_end = !in_pending_discard
                    && (followed_by_eq || (in_curly && followed_by_ascription) || is_field_pun);
                if opens_discarded_do || (is_do_or_end && !prev_is_dot && !suppress_do_end) {
                    if s == "do" {
                        if !in_pending_discard {
                            let is_chain_do = match self.delim_stack.last_mut() {
                                Some(DelimFrame {
                                    delim: LexDelim::DoEnd(tracker),
                                    ..
                                }) if tracker.is_active() => tracker.resolve_do_in_src(
                                    &self.source.contents,
                                    self.index,
                                    self.end,
                                    &mut self.src_lookahead_cache,
                                ),
                                _ => false,
                            };
                            if is_chain_do {
                                let frame = self.current_frame_mut();
                                frame.discard.discard_attach = DiscardAttach::None;
                                frame.last_non_sep_was_after_dot = false;
                                frame.grammar_hdr = GrammarHeaderState::None;
                                frame.actions_hdr = ActionsHeaderState::None;
                                frame.last_sig_was_label = false;
                                frame.after_splitting_sep = false;
                                frame.last_non_sep_idx = Some(tok_idx);
                                frame.cond_bind = CondBindState::None;
                                return;
                            }
                        }
                        let is_grammar = !in_pending_discard && self.is_grammar_header();
                        let is_actions = !in_pending_discard && self.is_actions_header();
                        let in_list = matches!(self.current_delim(), Some(LexDelim::List));
                        let was_discarded = {
                            let frame = self.current_frame_mut();
                            if frame.discard.on_group(false) {
                                true
                            } else {
                                if frame.after_splitting_sep {
                                    frame.cond_bind.on_splitting_sep(in_list);
                                }
                                frame.cond_bind.on_other();
                                frame.last_non_sep_was_after_dot = false;
                                frame.grammar_hdr = GrammarHeaderState::None;
                                frame.actions_hdr = ActionsHeaderState::None;
                                frame.last_sig_was_label = false;
                                frame.after_splitting_sep = false;
                                frame.last_non_sep_idx = Some(tok_idx);
                                false
                            }
                        };
                        self.do_depth += 1;
                        self.delim_stack.push(DelimFrame {
                            delim: LexDelim::DoEnd(DoEndElseTracker::default()),
                            was_discarded,
                            state: FrameState::new(),
                        });
                        if is_grammar {
                            self.grammar_frames.push(GrammarLexFrame {
                                do_depth: self.do_depth,
                                paren_depth: self.paren_depth,
                                bracket_depth: self.bracket_depth,
                                curly_depth: self.curly_depth,
                                line: LineStartState::new(self.tokens.len() + 1),
                                flags: RegexFlags::default(),
                                saw_flags: false,
                                saw_rule: false,
                            });
                        }
                        if is_actions {
                            self.actions_frames.push(ActionsLexFrame {
                                do_depth: self.do_depth,
                                paren_depth: self.paren_depth,
                                bracket_depth: self.bracket_depth,
                                curly_depth: self.curly_depth,
                                line: LineStartState::new(self.tokens.len() + 1),
                            });
                        }
                        return;
                    } else if s == "end" && !in_pending_discard && self.do_depth > 0 && in_do_end {
                        if self.grammar_frames.last().is_some_and(|f| {
                            f.do_depth == self.do_depth
                                && f.paren_depth == self.paren_depth
                                && f.bracket_depth == self.bracket_depth
                                && f.curly_depth == self.curly_depth
                        }) {
                            self.grammar_frames.pop();
                        }
                        if self.actions_frames.last().is_some_and(|f| {
                            f.do_depth == self.do_depth
                                && f.paren_depth == self.paren_depth
                                && f.bracket_depth == self.bracket_depth
                                && f.curly_depth == self.curly_depth
                        }) {
                            self.actions_frames.pop();
                        }
                        self.do_depth -= 1;
                        let closed = self.delim_stack.pop().unwrap();
                        if !closed.was_discarded {
                            let frame = self.current_frame_mut();
                            frame.last_non_sep_was_after_dot = false;
                            frame.grammar_hdr = GrammarHeaderState::None;
                            frame.actions_hdr = ActionsHeaderState::None;
                            frame.last_sig_was_label = false;
                            frame.after_splitting_sep = false;
                            frame.last_non_sep_idx = Some(tok_idx);
                            if let Some(LexDelim::DoEnd(tracker)) = self.current_delim_mut() {
                                tracker.on_nested_group_complete();
                            }
                        }
                        return;
                    }
                }
                if self.current_frame_mut().discard.on_token(&tok.item) {
                    return;
                }
                let next_is_field_op = followed_by_eq || followed_by_ascription;
                self.record_surviving_iden(s, tok_idx, prev_is_dot, next_is_field_op);
                if let Some(LexDelim::DoEnd(tracker)) = self.current_delim_mut() {
                    tracker.on_token(&tok.item, prev_is_dot, next_is_field_op);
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
            Some(Token::Op(_, _) | Token::Open(_) | Token::Sep | Token::Semi | Token::Discard)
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
            } else if b == b';' && idx + 1 < end && bytes[idx + 1] == b';' {
                // Strip line comment (`;;`, `;;;`, `;;;;` to end of line).
                idx += 2;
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

        let inner_tokens = Self::lex_range(
            Arc::clone(&self.source),
            expr_start,
            expr_end,
            self.depth + 1,
            self.flags_depth,
        )?;
        let has_top_level_semi = has_top_level_semi_in_tokens(&inner_tokens);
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
        let wrap_delim = if has_top_level_semi {
            Delim::DoEnd
        } else {
            Delim::Paren
        };
        self.tokens
            .push(Spanned::new(Token::Open(wrap_delim.clone()), expr_span));
        self.tokens.extend(inner_tokens);
        let close_span = Span::point(&self.source, expr_end);
        self.tokens
            .push(Spanned::new(Token::Close(wrap_delim), close_span.clone()));
        self.tokens
            .push(Spanned::new(Token::Close(Delim::Paren), close_span));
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
        if raw_body.len() > MAX_REGEX_PATTERN_BYTES {
            return Err(Syntax::error(
                &format!(
                    "Regex pattern length ({} bytes) exceeds maximum limit ({} bytes)",
                    raw_body.len(),
                    MAX_REGEX_PATTERN_BYTES
                ),
                &Span::new(&self.source, start, close_end - start),
            ));
        }
        let pattern: Cow<'_, str> = if raw_body.contains("\r\n") {
            Cow::Owned(raw_body.replace("\r\n", "\n"))
        } else {
            Cow::Borrowed(raw_body)
        };
        let prev_is_val = matches!(
            self.tokens.last().map(|t| &t.item),
            Some(
                Token::Iden(_)
                    | Token::Placeholder(_)
                    | Token::Lit(Lit::Integer(_) | Lit::Float(_) | Lit::Decimal(_))
                    | Token::Close(Delim::Paren)
            )
        );
        let compiled = RegexProgram::compile(&pattern, RegexFlags::default()).map_err(|msg| {
            let msg_str = msg.to_string();
            let div_hint = if prev_is_val
                && !pattern.is_empty()
                && !msg_str.contains("PCRE")
                && !msg_str.contains("adverb")
            {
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

    /// Lexes a grammar-level `flags #{...}` directive inside `grammar [Name] do ... end`,
    /// emitting the exact balanced token stream (`flags`, `#{`, ..., `}`) while
    /// validating and recording the grammar's lexical regex flags on the active frame.
    fn lex_grammar_flags(&mut self) -> Result<(), Syntax> {
        let flags_start = self.index;
        let flags_span = Span::new(&self.source, flags_start, 5);
        if self.flags_depth >= MAX_GRAMMAR_FLAGS_DEPTH {
            return Err(Syntax::error(
                &format!(
                    "Maximum nested `grammar` depth ({}) exceeded inside `flags #{{...}}`",
                    MAX_GRAMMAR_FLAGS_DEPTH
                ),
                &flags_span,
            ));
        }
        self.flags_depth += 1;
        let res = self.lex_grammar_flags_body(flags_span);
        self.flags_depth -= 1;
        res
    }

    fn lex_grammar_flags_body(&mut self, flags_span: Span) -> Result<(), Syntax> {
        if let Some(frame) = self.grammar_frames.last() {
            if frame.saw_flags {
                return Err(Syntax::error(
                    "Duplicate `flags` directive in `grammar` block",
                    &flags_span,
                ));
            }
            if frame.saw_rule {
                return Err(Syntax::error(
                    "`flags #{...}` directive must appear before any rule in a `grammar` block",
                    &flags_span,
                ));
            }
        }

        let flags_tok = Spanned::new(Token::Iden("flags".to_string()), flags_span);
        self.index += 5;
        self.push_tracked_token(flags_tok);
        self.strip();

        let open_tok = self.next_token()?;
        let open_span = open_tok.span.clone();
        let (open_idx, _) = self.push_tracked_token(open_tok);
        self.strip();

        let mut group_stack: Vec<Delim> = vec![Delim::Set];
        let mut close_idx: Option<usize> = None;

        while self.index < self.end {
            if let LexStep::Token { idx, prev_do_depth } = self.lex_one_step()? {
                let tok_span = self.tokens[idx].span.clone();
                let mut finished = false;
                match &self.tokens[idx].item {
                    Token::Open(d) => {
                        group_stack.push(d.clone());
                    }
                    Token::Close(d) => {
                        let matches_top = match (group_stack.last(), d) {
                            (Some(Delim::Set | Delim::Curly), Delim::Curly) => true,
                            (Some(Delim::FnParen), Delim::Paren) => true,
                            (Some(open), close) => open == close,
                            _ => false,
                        };
                        if !matches_top {
                            return Err(Syntax::error(
                                &format!(
                                    "Mismatched closing delimiter {} inside `flags #{{...}}`",
                                    d
                                ),
                                &tok_span,
                            ));
                        }
                        group_stack.pop();
                        if group_stack.is_empty() {
                            finished = true;
                        }
                    }
                    Token::Iden(_) => {
                        if self.do_depth > prev_do_depth {
                            group_stack.push(Delim::DoEnd);
                        } else if self.do_depth < prev_do_depth {
                            if group_stack.last() != Some(&Delim::DoEnd) {
                                return Err(Syntax::error(
                                    "Mismatched `end` inside `flags #{...}`",
                                    &tok_span,
                                ));
                            }
                            group_stack.pop();
                        }
                    }
                    _ => {}
                }
                if finished {
                    close_idx = Some(idx);
                    break;
                }
            }
            self.strip();
        }

        let Some(c_idx) = close_idx else {
            return Err(Syntax::error(
                "Unterminated `flags #{...}` directive in `grammar` block",
                &open_span,
            ));
        };

        let set_span = Span::combine(&open_span, &self.tokens[c_idx].span);
        let set_items = crate::compiler::read::Reader::read_set_slice(
            &self.tokens[open_idx..=c_idx],
            set_span.clone(),
        )?;
        let parsed_flags =
            crate::compiler::parse::validate_grammar_flag_set(&set_items, set_span)?;
        if let Some(frame) = self.grammar_frames.last_mut() {
            frame.flags = parsed_flags;
            frame.saw_flags = true;
        }

        // Reject trailing non-comment/non-`end` tokens on the same line as
        // `flags #{...}` so forms like `flags #{:a} token foo { \d+ }` fail
        // with a crisp diagnostic instead of mis-lexing the trailing tokens.
        self.strip();
        if self.index < self.end {
            let rest = &self.source.contents[self.index..self.end];
            let is_end_kw =
                rest.starts_with("end") && take_ident_len_from(rest, 0, rest.len(), 1) == 3;
            if !rest.starts_with('\n') && !rest.starts_with("#_") && !is_end_kw {
                return Err(Syntax::error(
                    "Unexpected trailing tokens after `flags #{...}` directive inside `grammar`",
                    &Span::point(&self.source, self.index),
                ));
            }
        }
        Ok(())
    }

    /// Lexes one `[proto|multi] token|rule|regex name[:sym<...>|:sym('...')][($p1, ...)] { ... }`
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
            if after.chars().next().is_some_and(is_non_nl_ws) {
                is_proto = true;
                pos = skip_non_nl_ws(&self.source.contents, pos + 5, self.end);
            }
        } else if let Some(after) = rest_initial.strip_prefix("multi") {
            if after.chars().next().is_some_and(is_non_nl_ws) {
                is_multi = true;
                pos = skip_non_nl_ws(&self.source.contents, pos + 5, self.end);
            }
        }

        let rest = &self.source.contents[pos..self.end];

        let (kind, rule_kind, kw_len, base_flags) = if rest.starts_with("token") {
            (
                "token",
                GrammarRuleKind::Token,
                5usize,
                RegexFlags {
                    ratchet: true,
                    ..RegexFlags::default()
                },
            )
        } else if rest.starts_with("rule") {
            (
                "rule",
                GrammarRuleKind::Rule,
                4usize,
                RegexFlags {
                    ratchet: true,
                    sigspace: true,
                    ..RegexFlags::default()
                },
            )
        } else {
            ("regex", GrammarRuleKind::Regex, 5usize, RegexFlags::default())
        };

        pos += kw_len;

        let frame_flags = if let Some(frame) = self.grammar_frames.last_mut() {
            frame.saw_rule = true;
            frame.flags
        } else {
            RegexFlags::default()
        };
        let flags = RegexFlags {
            ignore_case: base_flags.ignore_case || frame_flags.ignore_case,
            ratchet: base_flags.ratchet,
            sigspace: base_flags.sigspace,
            ascii: base_flags.ascii || frame_flags.ascii,
        };

        let kw_span = Span::new(&self.source, start, pos - start);

        // Skip non-newline horizontal whitespace before rule name.
        pos = skip_non_nl_ws(&self.source.contents, pos, self.end);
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
                pos = skip_non_nl_ws(&self.source.contents, pos, self.end);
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

                pos = skip_non_nl_ws(&self.source.contents, pos, self.end);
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

        // Skip non-newline horizontal whitespace before `{`.
        pos = skip_non_nl_ws(&self.source.contents, pos, self.end);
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

        let raw_body = &self.source.contents[body_start..body_end];
        if raw_body.len() > MAX_REGEX_PATTERN_BYTES {
            return Err(Syntax::error(
                &format!(
                    "Regex pattern length ({} bytes) in `{} {}` exceeds maximum limit ({} bytes)",
                    raw_body.len(),
                    kind,
                    rule_name,
                    MAX_REGEX_PATTERN_BYTES
                ),
                &Span::new(&self.source, body_open, close_end - body_open),
            ));
        }
        let pattern: Cow<'_, str> = if raw_body.contains("\r\n") {
            Cow::Owned(raw_body.replace("\r\n", "\n"))
        } else {
            Cow::Borrowed(raw_body)
        };
        let compiled =
            RegexProgram::compile_full(&pattern, flags, sym_lit.as_deref(), &rule_params)
                .map_err(|msg| {
                    Syntax::error(
                        &format!("Invalid regex in `{} {}`: {}", kind, rule_name, msg),
                        &Span::new(&self.source, body_open, close_end - body_open),
                    )
                })?
                .with_grammar_origin(rule_kind, frame_flags);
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
        self.on_lexed_atom();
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

    /// Lexes a Clojure-style placeholder argument (`%` or `%1`..`%16`) outside
    /// regex/grammar raw bodies, rejecting `%0`, leading zeros (`%01`), trailing
    /// identifier chars like `%1a` or `%foo`, and indices above [`MAX_PLACEHOLDER_ARITY`].
    fn lex_placeholder(&self) -> Result<(Token, usize), Syntax> {
        let bytes = self.source.contents.as_bytes();
        let mut pos = self.index + 1;
        let is_ident_tail = |idx: usize| -> bool {
            if idx >= self.end {
                return false;
            }
            let nb = bytes[idx];
            if nb < 0x80 {
                nb.is_ascii_alphabetic() || nb == b'_'
            } else {
                self.source.contents[idx..self.end]
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_alphabetic())
            }
        };
        if pos < self.end && bytes[pos].is_ascii_digit() {
            while pos < self.end && bytes[pos].is_ascii_digit() {
                pos += 1;
            }
            if is_ident_tail(pos) {
                let mut bad_end = pos;
                while bad_end < self.end {
                    let ch = self.source.contents[bad_end..self.end]
                        .chars()
                        .next()
                        .unwrap();
                    if ch.is_alphanumeric() || ch == '_' {
                        bad_end += ch.len_utf8();
                    } else {
                        break;
                    }
                }
                let raw = &self.source.contents[self.index..bad_end];
                return Err(Syntax::error(
                    &format!(
                        "Invalid placeholder `{}`: expected `%` or `%1`..`%{}` without trailing identifier characters",
                        raw, MAX_PLACEHOLDER_ARITY
                    ),
                    &Span::new(&self.source, self.index, bad_end - self.index),
                ));
            }
            let digits = &self.source.contents[self.index + 1..pos];
            let len = pos - self.index;
            let span = Span::new(&self.source, self.index, len);
            if digits.starts_with('0') {
                return Err(Syntax::error(
                    if digits == "0" {
                        "Placeholder index must be at least 1 (use `%` or `%1` for the first argument, not `%0`)"
                    } else {
                        "Placeholder index must not have leading zeros (use `%1`..`%16`)"
                    },
                    &span,
                ));
            }
            return match u16::from_str(digits) {
                Ok(n) if (1..=MAX_PLACEHOLDER_ARITY).contains(&n) => {
                    Ok((Token::Placeholder(Some(n)), len))
                }
                _ => Err(Syntax::error(
                    &format!(
                        "Placeholder `%{}` exceeds maximum arity {} (use an explicit `x -> ...` lambda for higher arity)",
                        digits, MAX_PLACEHOLDER_ARITY
                    ),
                    &span,
                )),
            };
        }
        if is_ident_tail(pos) {
            let mut bad_end = pos;
            while bad_end < self.end {
                let ch = self.source.contents[bad_end..self.end]
                    .chars()
                    .next()
                    .unwrap();
                if ch.is_alphanumeric() || ch == '_' {
                    bad_end += ch.len_utf8();
                } else {
                    break;
                }
            }
            let raw = &self.source.contents[self.index..bad_end];
            return Err(Syntax::error(
                &format!(
                    "Invalid placeholder `{}`: expected `%` or `%1`..`%{}` without trailing identifier characters",
                    raw, MAX_PLACEHOLDER_ARITY
                ),
                &Span::new(&self.source, self.index, bad_end - self.index),
            ));
        }
        Ok((Token::Placeholder(None), 1))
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

            b';' => (Token::Semi, 1),

            b'(' if self.index + 1 < self.end && bytes[self.index + 1] == b')' => {
                (Token::Lit(Lit::Unit), 2)
            }

            b'#' if self.index + 1 < self.end && bytes[self.index + 1] == b'(' => {
                (Token::Open(Delim::FnParen), 2)
            }

            b'#' if self.index + 1 < self.end && bytes[self.index + 1] == b'{' => {
                (Token::Open(Delim::Set), 2)
            }

            b'#' if self.index + 1 < self.end && bytes[self.index + 1] == b'_' => {
                (Token::Discard, 2)
            }

            b'%' => self.lex_placeholder()?,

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
                } else {
                    total = scan - (self.index + 1);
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

#[inline]
fn bytes_contain_eq_spaced(bytes: &[u8]) -> bool {
    bytes.windows(3).any(|w| w == b" = ")
}

#[inline]
fn bytes_start_with_single_eq_after_ws(bytes: &[u8]) -> bool {
    let mut i = 0usize;
    while i < bytes.len() && matches!(bytes[i], b' ' | b'\t') {
        i += 1;
    }
    bytes.get(i) == Some(&b'=') && !matches!(bytes.get(i + 1), Some(b'=' | b'>'))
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
    if let Some(inner) = tail.strip_prefix(":sym<") {
        // `lex_actions_sym_name` enforces a 1,024-byte cap on `:sym<...>`
        // content; scanning up to `1_025 + 64` bytes covers every valid
        // variant plus bounded diagnostic headroom for slightly overlong ones.
        let bytes = inner.as_bytes();
        let scan_limit = bytes.len().min(1_089);
        let mut line_end = 0usize;
        let mut gt_idx = None;
        while line_end < scan_limit {
            let b = bytes[line_end];
            if b == b'\n' {
                break;
            }
            if b == b'>' {
                gt_idx = Some(line_end);
                break;
            }
            line_end += 1;
        }
        match gt_idx {
            Some(gt) => {
                if bytes_start_with_single_eq_after_ws(&bytes[gt + 1..]) {
                    return true;
                }
                // Unterminated `:sym<int = ctx -> ...` where `>` only appeared later inside `->`.
                bytes_contain_eq_spaced(&bytes[..gt])
            }
            // Still trigger on unterminated `:sym<... = ...` within the bounded
            // prefix so the lexer reports a crisp unterminated `:sym<...>` diagnostic.
            None => bytes_contain_eq_spaced(&bytes[..line_end]),
        }
    } else if let Some(inner) = tail.strip_prefix(":sym(") {
        // A valid 1,024-byte escaped `:sym('...')` uses up to
        // `1 + 2 * 1024 + 1 + 1 = 2_051` raw bytes; cap at 2,056 bytes so
        // every valid escaped variant and near-boundary overlong variant is
        // recognized while remaining O(1)-bounded.
        let bytes = inner.as_bytes();
        let scan_limit = bytes.len().min(2_056);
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
            Some(rp) => bytes_start_with_single_eq_after_ws(&bytes[rp + 1..]),
            None => bytes_contain_eq_spaced(&bytes[..i]),
        }
    } else {
        false
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum GrammarFlagsLookahead {
    Set,
    DiscardBetween,
}

fn looks_like_grammar_flags(rest: &str) -> Option<GrammarFlagsLookahead> {
    if !rest.starts_with("flags") {
        return None;
    }
    if take_ident_len_from(rest, 0, rest.len(), 1) != 5 {
        return None;
    }
    let after = &rest[5..];
    let after_ws = after.trim_start_matches(|c: char| c != '\n' && c.is_whitespace());
    if after_ws.starts_with("#{") {
        Some(GrammarFlagsLookahead::Set)
    } else if after_ws.starts_with("#_") {
        Some(GrammarFlagsLookahead::DiscardBetween)
    } else {
        None
    }
}

fn looks_like_grammar_rule(rest: &str) -> bool {
    let mut s = rest;
    for prefix in ["proto", "multi"] {
        if let Some(after) = s.strip_prefix(prefix) {
            if after.chars().next().is_some_and(is_non_nl_ws) {
                s = after.trim_start_matches(is_non_nl_ws);
                break;
            }
        }
    }
    for kw in ["token", "rule", "regex"] {
        if let Some(after) = s.strip_prefix(kw) {
            if after.chars().next().is_some_and(is_non_nl_ws) {
                return true;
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
        if b == b';' && pos + 1 < limit && bytes[pos + 1] == b';' {
            // Line comment (`;;`, `;;;`, `;;;;`) to end of line inside regex body.
            pos += 2;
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
                ';' if cur + 1 < limit && bytes[cur + 1] == b';' => {
                    in_comment = true;
                    cur += 2;
                    continue;
                }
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
                ';' if cur + 1 < limit && bytes[cur + 1] == b';' => {
                    in_comment = true;
                    cur += 2;
                    continue;
                }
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
        let after_discard = start >= 2 && bytes[start - 2] == b'#' && bytes[start - 1] == b'_';
        if !(after_discard
            || prev.is_ascii_whitespace()
            || matches!(prev, b'(' | b'[' | b'{' | b',' | b';' | b'=' | b'|' | b'>'))
        {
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
        fn operators(s in "[!$&*+\\-.:<=>?@^|~]+") {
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
    fn grammar_flags_directive_and_retired_adverbs_lex_cleanly() {
        // Declarative grammar-level `flags #{:a}` and `flags #{:a, :i}` apply
        // uniformly to all rules in the grammar.
        let ok = Lexer::lex(Source::source(
            "grammar G do\n    flags #{:a}\n    token num { \\d+ }\n    rule kw { :i 'hi' }\n    regex sp { \\s+ }\n    proto token lit { <*> }\n    multi token lit:sym<d> { \\d+ }\nend",
        ))
        .expect("grammar with flags #{:a} must lex cleanly")
        .item;
        let rx_rules: Vec<_> = ok
            .iter()
            .filter_map(|t| match &t.item {
                Token::Lit(Lit::Regex(rx)) => Some(rx),
                _ => None,
            })
            .collect();
        assert_eq!(rx_rules.len(), 5, "expected five compiled regex rules");
        assert!(rx_rules.iter().all(|rx| rx.flags().ascii));
        assert!(rx_rules[1].flags().ignore_case);

        let anon_ok = Lexer::lex(Source::source(
            "grammar do\n    flags #{:a, :i}\n    token word { 'hi' }\nend",
        ))
        .expect("anonymous grammar with flags #{:a, :i} must lex cleanly")
        .item;
        let anon_rx = anon_ok
            .iter()
            .find_map(|t| match &t.item {
                Token::Lit(Lit::Regex(rx)) => Some(rx),
                _ => None,
            })
            .expect("expected compiled regex rule");
        assert!(anon_rx.flags().ascii && anon_rx.flags().ignore_case);

        // Unknown flag inside `flags #{...}` fails lexing cleanly.
        let err = Lexer::lex(Source::source(
            "grammar G do\n    flags #{:bogus}\n    token num { \\d+ }\nend",
        ))
        .expect_err("unknown grammar flag must fail lexing");
        let msg = format!("{}", err);
        assert!(msg.contains("bogus"), "got: {}", msg);

        // Retired per-rule `token:a` does NOT enter grammar rule lexing.
        let retired_toks = Lexer::lex(Source::source(
            "grammar G do\n    token:a num { '1' }\nend",
        ))
        .expect("non-rule tokens still lex for parser rejection")
        .item;
        assert!(
            !retired_toks
                .iter()
                .any(|t| matches!(&t.item, Token::Lit(Lit::Regex(_)))),
            "retired `token:a` must not compile as a grammar rule"
        );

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

        // Single `#_ flags #{:a}` is an incomplete discard before `flags`, so
        // `flags #{:a}` must NOT apply `:a` to subsequent rules in the lexer.
        let single_discard = Lexer::lex(Source::source(
            "grammar G do\n    #_ flags #{:a}\n    token num { \\d+ }\nend",
        ))
        .expect("single `#_ flags #{:a}` still lexes for parser rejection")
        .item;
        let single_rx = single_discard
            .iter()
            .find_map(|t| match &t.item {
                Token::Lit(Lit::Regex(rx)) => Some(rx),
                _ => None,
            })
            .expect("token num must lex as regex");
        assert!(
            !single_rx.flags().ascii,
            "`#_ flags #{{:a}}` must not apply `:a` to subsequent rules"
        );
    }

    #[test]
    fn lex_range_bounds_initial_token_capacity_by_depth() {
        let padding: String = core::iter::repeat_n('a', 262_144).collect();

        // Depth 0 caps initial capacity at 4096 even for large single-comment files.
        let comment_src = format!(";; {}\n1", padding);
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
        let deep_tokens =
            Lexer::lex_range(Arc::clone(&nested_src), 0, nested_src.contents.len(), 60, 0)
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
        valid_nested.push_str(";; ");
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
        deep_nested.push_str(";; ");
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

    #[test]
    fn wave12e_audit_grammar_stmt_start_linear_time_and_discard_semantics() {
        // 1. Exact `#_` discard semantics before `flags #{:a}` and rules:
        //    `#_ 1 flags #{:a}` applies `:a`.
        let completed_discard = Lexer::lex(Source::source(
            "grammar G do\n    #_ 1 flags #{:a}\n    token num { \\d+ }\nend",
        ))
        .expect("completed `#_ 1 flags #{:a}` must lex cleanly")
        .item;
        let rx_completed = completed_discard
            .iter()
            .find_map(|t| match &t.item {
                Token::Lit(Lit::Regex(rx)) => Some(rx),
                _ => None,
            })
            .expect("expected compiled rule");
        assert!(rx_completed.flags().ascii);
        assert_eq!(
            rx_completed.grammar_origin(),
            Some((
                GrammarRuleKind::Token,
                RegexFlags {
                    ascii: true,
                    ..RegexFlags::default()
                }
            ))
        );

        //    `#_ flags #{:a}` (single discard) does NOT apply `:a`.
        let single_discard = Lexer::lex(Source::source(
            "grammar G do\n    #_ flags #{:a}\n    token num { \\d+ }\nend",
        ))
        .expect("single `#_ flags #{:a}` lexes for parser rejection")
        .item;
        let rx_single = single_discard
            .iter()
            .find_map(|t| match &t.item {
                Token::Lit(Lit::Regex(rx)) => Some(rx),
                _ => None,
            })
            .expect("expected compiled rule");
        assert!(!rx_single.flags().ascii);

        //    `#_ #_ flags #{:a}` and `#_ #_\n flags #{:a}` discard both tokens and do NOT apply `:a`.
        for src in [
            "grammar G do\n    #_ #_ flags #{:a}\n    token num { \\d+ }\nend",
            "grammar G do\n    #_ #_\n    flags #{:a}\n    token num { \\d+ }\nend",
            "grammar G do\n    #_ #_ Foo { a = 1 }.bar flags #{:a}\n    token num { \\d+ }\nend",
        ] {
            let toks = Lexer::lex(Source::source(src))
                .expect("stacked discard before flags must lex cleanly")
                .item;
            let rx = toks
                .iter()
                .find_map(|t| match &t.item {
                    Token::Lit(Lit::Regex(rx)) => Some(rx),
                    _ => None,
                })
                .expect("expected compiled rule");
            assert!(!rx.flags().ascii, "flags must not apply in: {src}");
        }

        //    Completed `#_ @pub { x } flags #{:a}` and `#_ Foo { end }.bar flags #{:a}` DO apply `:a`.
        for src in [
            "grammar G do\n    #_ @pub { x } flags #{:a}\n    token num { \\d+ }\nend",
            "grammar G do\n    #_ Foo { end }.bar flags #{:a}\n    token num { \\d+ }\nend",
        ] {
            let toks = Lexer::lex(Source::source(src))
                .expect("completed form discard before flags must lex cleanly")
                .item;
            let rx = toks
                .iter()
                .find_map(|t| match &t.item {
                    Token::Lit(Lit::Regex(rx)) => Some(rx),
                    _ => None,
                })
                .expect("expected compiled rule");
            assert!(rx.flags().ascii, "flags must apply in: {src}");
        }

        // 2. Pathological linear-time inputs (must NOT degrade to O(N^2) CPU or heap cloning):
        //    (a) `..f #_ 1 ` + `"token x " * 4000`
        let patho_non_empty_with_discard = format!(
            "grammar G do\n    ..f #_ 1 {}\nend",
            "token x ".repeat(4000)
        );
        //    (b) `"#_ " * 2000` + `"token x " * 1000` + `"token y { \\d+ }"`
        //        (exact 2000 discards followed by 2000 discarded tokens then a live rule)
        let patho_stacked_discards_exact = format!(
            "grammar G do\n    {}{}token y {{ \\d+ }}\nend",
            "#_ ".repeat(2000),
            "token x ".repeat(1000)
        );
        //    (c) `"#_ " * 4000` + `"token x " * 2000` (all pending discards)
        let patho_stacked_discards_all = format!(
            "grammar G do\n    {}{}\nend",
            "#_ ".repeat(4000),
            "token x ".repeat(2000)
        );
        //    (d) `..f ` + `"token x " * 8000`
        let patho_non_empty_plain = format!(
            "grammar G do\n    ..f {}\nend",
            "token x ".repeat(8000)
        );
        //    (e) Malformed `#_ ( #_ )` followed by 4000 `\n token x` lines
        let patho_malformed = format!(
            "grammar G do\n    #_ ( #_ ){}\nend",
            "\n    token x".repeat(4000)
        );

        #[cfg(feature = "std")]
        let start_time = std::time::Instant::now();

        let t_a = Lexer::lex(Source::source(&patho_non_empty_with_discard))
            .expect("pathological non-empty discard line must lex linearly")
            .item;
        assert!(!t_a.iter().any(|t| matches!(t.item, Token::Lit(Lit::Regex(_)))));

        let t_b = Lexer::lex(Source::source(&patho_stacked_discards_exact))
            .expect("pathological 2000 stacked discards + live rule must lex linearly")
            .item;
        let live_rules = t_b
            .iter()
            .filter(|t| matches!(t.item, Token::Lit(Lit::Regex(_))))
            .count();
        assert_eq!(live_rules, 1, "only the post-discard rule must compile");

        let t_c = Lexer::lex(Source::source(&patho_stacked_discards_all))
            .expect("pathological 4000 stacked discards must lex linearly")
            .item;
        assert!(!t_c.iter().any(|t| matches!(t.item, Token::Lit(Lit::Regex(_)))));

        let t_d = Lexer::lex(Source::source(&patho_non_empty_plain))
            .expect("pathological 8000 trailing tokens must lex linearly")
            .item;
        assert!(!t_d.iter().any(|t| matches!(t.item, Token::Lit(Lit::Regex(_)))));

        let t_e = Lexer::lex(Source::source(&patho_malformed))
            .expect("pathological malformed discard lines must lex linearly")
            .item;
        assert!(!t_e.iter().any(|t| matches!(t.item, Token::Lit(Lit::Regex(_)))));

        #[cfg(feature = "std")]
        assert!(
            start_time.elapsed() < std::time::Duration::from_secs(5),
            "linear-time pathological lexer suite took {:?} (expected well under 5s)",
            start_time.elapsed()
        );
    }

    #[test]
    fn wave12e_audit_round2_linear_time_and_flags_depth_across_interp() {
        // 1. [A-H1] Panel A O(N^2) triggers must complete strictly in linear time:
        //    (a) `grammar G do\n #_ do = 1\n` + `"token x\n" * 4000` + `end`
        let patho_discard_do_eq = format!(
            "grammar G do\n    #_ do = 1\n{}end",
            "    token x\n".repeat(4000)
        );
        //    (b) `grammar G do\n else if x\n #_ do\n` + `"token x\n" * 4000` + `end`
        let patho_else_if_discard_do = format!(
            "grammar G do\n    else if x\n    #_ do\n{}end",
            "    token x\n".repeat(4000)
        );
        //    (c) `actions A for G do\n #_ do = 1\n` + `"a:sym<x> = 1\n" * 4000` + `end`
        let patho_actions_discard_do_eq = format!(
            "actions A for G do\n    #_ do = 1\n{}end",
            "    a:sym<x> = 1\n".repeat(4000)
        );
        //    (d) Malformed `#_ ( #_ )` after 2000 tokens + 4000 `\n token x` lines
        let patho_late_malformed = format!(
            "grammar G do\n    #_ 1 {}#_ ( #_ ){}\nend",
            "foo ".repeat(2000),
            "\n    token x".repeat(4000)
        );

        #[cfg(feature = "std")]
        let start_time = std::time::Instant::now();

        for (label, src) in [
            ("grammar #_ do = 1", patho_discard_do_eq.as_str()),
            ("grammar else if x / #_ do", patho_else_if_discard_do.as_str()),
            ("actions #_ do = 1", patho_actions_discard_do_eq.as_str()),
            ("grammar late malformed discard", patho_late_malformed.as_str()),
        ] {
            let toks = Lexer::lex(Source::source(src))
                .unwrap_or_else(|e| panic!("linear-time case `{label}` failed lexing: {e}"))
                .item;
            assert!(
                !toks.iter().any(|t| matches!(t.item, Token::Lit(Lit::Regex(_)))),
                "poisoned case `{label}` must not compile spurious rules"
            );
        }

        #[cfg(feature = "std")]
        assert!(
            start_time.elapsed() < std::time::Duration::from_secs(5),
            "round 2 linear-time lexer suite took {:?} (expected well under 5s)",
            start_time.elapsed()
        );

        // 2. [A-M3] Nested `flags #{ #_ (` across `"${ ... }"` string interpolation
        //    must accumulate `flags_depth` and reject cleanly at MAX_GRAMMAR_FLAGS_DEPTH
        //    without overflowing the stack.
        let mut single_interp_bridge = String::new();
        for _ in 0..35 {
            single_interp_bridge.push_str("grammar do\nflags #{ #_ (");
        }
        single_interp_bridge.push_str("\"${ ");
        for _ in 0..35 {
            single_interp_bridge.push_str("grammar do\nflags #{ #_ (");
        }
        single_interp_bridge.push('1');
        for _ in 0..35 {
            single_interp_bridge.push_str("), :a }\nend");
        }
        single_interp_bridge.push_str(" }\"");
        for _ in 0..35 {
            single_interp_bridge.push_str("), :a }\nend");
        }
        let err_single = Lexer::lex(Source::source(&single_interp_bridge))
            .expect_err("flags nesting across single string interpolation must fail at depth cap");
        assert!(
            format!("{}", err_single).contains("Maximum nested `grammar` depth"),
            "unexpected diagnostic: {}",
            err_single
        );

        // Multiple interpolations (10 < MAX_INTERP_SCAN_DEPTH=32), each nesting 7 flags
        // (total 70 > MAX_GRAMMAR_FLAGS_DEPTH=64).
        let mut multi_interp_bridge = String::new();
        for _ in 0..10 {
            for _ in 0..7 {
                multi_interp_bridge.push_str("grammar do\nflags #{ #_ (");
            }
            multi_interp_bridge.push_str("\"${ ");
        }
        multi_interp_bridge.push('1');
        for _ in 0..10 {
            multi_interp_bridge.push_str(" }\"");
            for _ in 0..7 {
                multi_interp_bridge.push_str("), :a }\nend");
            }
        }
        let err_multi = Lexer::lex(Source::source(&multi_interp_bridge))
            .expect_err("flags nesting across multiple interpolations must fail at depth cap");
        assert!(
            format!("{}", err_multi).contains("Maximum nested `grammar` depth"),
            "unexpected diagnostic: {}",
            err_multi
        );

        // Shallow valid `flags` across string interpolation still lexes cleanly and
        // preserves independent flag scopes.
        let shallow_ok = Lexer::lex(Source::source(
            "grammar Outer do\n    flags #{ #_ (\"${ grammar Inner do\n        flags #{:i}\n        token w { 'hi' }\n    end }\"), :a }\n    token num { \\d+ }\nend",
        ))
        .expect("shallow flags across string interpolation must lex cleanly")
        .item;
        let rx_list: Vec<_> = shallow_ok
            .iter()
            .filter_map(|t| match &t.item {
                Token::Lit(Lit::Regex(rx)) => Some(rx),
                _ => None,
            })
            .collect();
        assert_eq!(rx_list.len(), 2);
        assert!(rx_list[0].flags().ignore_case && !rx_list[0].flags().ascii);
        assert!(rx_list[1].flags().ascii && !rx_list[1].flags().ignore_case);
    }

    #[test]
    fn wave12e_audit_round3_linear_cond_bind_and_sep_continuation() {
        // 1. [A3-H1] Deep nested paren prefixes before repeated `) = grammar do` /
        //    `) = grammar do end` must run strictly in linear time with O(1) per-frame
        //    conditional-bind tracking (no O(N^2) backward scan).
        let open_parens = "(".repeat(4000);
        let patho_unclosed = format!(
            "{}a{}",
            open_parens,
            ") = grammar do".repeat(4000)
        );
        let patho_closed = format!(
            "{}a{}",
            open_parens,
            ") = grammar do end".repeat(4000)
        );

        #[cfg(feature = "std")]
        let start_time = std::time::Instant::now();

        let toks_unclosed = Lexer::lex(Source::source(&patho_unclosed))
            .expect("pathological nested parens + `) = grammar do` must lex linearly")
            .item;
        assert!(!toks_unclosed.is_empty());

        let toks_closed = Lexer::lex(Source::source(&patho_closed))
            .expect("pathological nested parens + `) = grammar do end` must lex linearly")
            .item;
        assert!(!toks_closed.is_empty());

        #[cfg(feature = "std")]
        assert!(
            start_time.elapsed() < std::time::Duration::from_secs(5),
            "round 3 linear-time conditional-bind lexer suite took {:?} (expected well under 5s)",
            start_time.elapsed()
        );

        // Nested delimiters inside `if-let` / `when-match` patterns preserve
        // outer `cond_bind` so `= grammar do` does not enter grammar mode.
        for non_grammar in [
            "if-let Some (a, b) = grammar do\n    token x { :k 1 }\nend\ndo a end",
            "if-let Rec { a = 1 } = grammar do\n    token x { :k 1 }\nend\ndo a end",
            "when-match Ok (a, b) = grammar do\n    token x { :k 1 }\nend\ndo a end",
            // [B3-H1] Newline-continued non-grammar positions must not enter grammar mode.
            "(f\n grammar do\n    token x { :k 1 }\nend)",
            "if-let Some v =\n grammar do\n    token x { :k 1 }\nend\ndo v end",
            "if-let Some v =\n ;; comment\n grammar do\n    token x { :k 1 }\nend\ndo v end",
            "x |>\n grammar do\n    token x { :k 1 }\nend",
            "1 +\n grammar do\n    token x { :k 1 }\nend",
            "obj.\ngrammar do\n    token x { :k 1 }\nend",
            "if\n grammar do\n    token x { :k 1 }\nend do 1 end",
            "x and\n grammar do\n    token x { :k 1 }\nend",
            // [A3-M2 / B3-H2] Non-entry-start map literals must not enter grammar mode.
            "{ :a f 1 grammar do\n    token x { :k 1 }\nend }",
            "{ :k :f grammar do\n    token x { :k 1 }\nend }",
            "Rec { f = :x grammar do\n    token x { :k 1 }\nend }",
            "Rec { f =\n :x grammar do\n    token x { :k 1 }\nend }",
            "{ obj.0 grammar do\n    token x { :k 1 }\nend }",
            // Discarded `grammar` across newline must not enter grammar mode.
            "x = 1 #_\n grammar do\n    token x { :k 1 }\nend",
        ] {
            let toks = Lexer::lex(Source::source(non_grammar))
                .unwrap_or_else(|e| panic!("expected plain lexing for `{non_grammar}`, got: {e}"))
                .item;
            assert!(
                !toks.iter().any(|t| matches!(t.item, Token::Lit(Lit::Regex(_)))),
                "must NOT enter grammar mode for: {non_grammar}"
            );
        }

        // [B3-H1 / A3-M1] Valid grammar headers across newlines and nominal/brace maps.
        for valid_grammar in [
            "(\n grammar do\n    flags #{:a}\n    token num { \\d+ }\nend)",
            "x =\n grammar do\n    flags #{:a}\n    token num { \\d+ }\nend",
            "x =\n ;; comment\n grammar do\n    flags #{:a}\n    token num { \\d+ }\nend",
            "grammar Outer do\n    ..\n    grammar do\n        flags #{:a}\n        token num { \\d+ }\n    end\nend",
            "Some { :g grammar do\n    flags #{:a}\n    token num { \\d+ }\nend }",
            "{ :a 1\n :g grammar do\n    flags #{:a}\n    token num { \\d+ }\nend }",
            "{ :a 1,\n :g grammar do\n    flags #{:a}\n    token num { \\d+ }\nend }",
            "{ :a 1, :g grammar do\n    flags #{:a}\n    token num { \\d+ }\nend }",
            "obj.if\n grammar do\n    flags #{:a}\n    token num { \\d+ }\nend",
        ] {
            let toks = Lexer::lex(Source::source(valid_grammar))
                .unwrap_or_else(|e| panic!("expected valid grammar lexing for `{valid_grammar}`, got: {e}"))
                .item;
            let rx = toks
                .iter()
                .find_map(|t| match &t.item {
                    Token::Lit(Lit::Regex(rx)) => Some(rx),
                    _ => None,
                })
                .unwrap_or_else(|| panic!("expected compiled regex rule for: {valid_grammar}"));
            assert!(
                rx.flags().ascii,
                "expected `:a` flag applied for: {valid_grammar}"
            );
        }

        // [A3-L1] Arbitrary-length `#_ (...)` (> 80 tokens) between `Label` and `{ do }`.
        let many_ones = core::iter::repeat_n("1", 50).collect::<Vec<_>>().join(", ");
        let long_discard_flags = format!(
            "grammar LongDiscard do\n    flags #{{ #_ (Span #_ ({many_ones}) {{ do }}), :a }}\n    token num {{ \\d+ }}\nend"
        );
        let toks = Lexer::lex(Source::source(&long_discard_flags))
            .expect("long `#_ (...)` before `{ do }` inside `flags` must lex cleanly")
            .item;
        let rx = toks
            .iter()
            .find_map(|t| match &t.item {
                Token::Lit(Lit::Regex(rx)) => Some(rx),
                _ => None,
            })
            .expect("expected compiled rule after long discard in flags");
        assert!(rx.flags().ascii);
    }

    #[test]
    fn wave12e_audit_round4_surviving_frame_latches_and_discard_alignment() {
        // 1. [A4-H1 / B4-H1 / A4-M1 / A4-H2] Non-grammar positions that must NOT
        //    enter grammar mode (intervening discarded `,`/`=`, surviving `.` across
        //    newlines/discards, bare tuple patterns, `if-let else =`, `if-let do =`,
        //    and discarded `grammar` keyword).
        for non_grammar in [
            "f #_ , grammar do\n    flags #{:a}\n    token num { :a 1 }\nend",
            "f #_ , grammar do\n    token num { :k 1 }\nend",
            "f #_\n , grammar do\n    token num { :k 1 }\nend",
            "(f\n #_ , grammar do\n    token num { :k 1 }\nend)",
            "if-let Some x = #_ , grammar do\n    token num { :k 1 }\nend",
            "f #_ = grammar do\n    token x = 1\nend",
            "g = #_ grammar do\n    token num { :k 1 }\nend",
            "#_ . if-let Some x = grammar do\n    token num { :k 1 }\nend",
            "obj.\nelse grammar do\n    token num { :k 1 }\nend",
            "obj.\ndefer grammar do\n    token num { :k 1 }\nend",
            "if-let a, b = grammar do\n    token x { :a 1 }\nend",
            "when-match a, b = grammar do\n    token x { :a 1 }\nend",
            "(if-let a, b = grammar do\n    token x { :a 1 }\nend)",
            "if-let else = grammar do\n    token x { :a 1 }\nend",
            "if-let do = grammar do\n    token x { :a 1 }\nend",
        ] {
            let toks = Lexer::lex(Source::source(non_grammar))
                .unwrap_or_else(|e| panic!("expected plain lexing for `{non_grammar}`, got: {e}"))
                .item;
            assert!(
                !toks.iter().any(|t| matches!(t.item, Token::Lit(Lit::Regex(_)))),
                "must NOT enter grammar mode for: {non_grammar}"
            );
        }

        // 2. [A4-H1 / B4-H1 / A4-M1 / A4-H2 / B4-M1 / A4-L1] Valid grammar headers
        //    and surviving-`.` / discard-aligned bodies that MUST enter grammar mode
        //    and apply `:a` cleanly.
        for valid_grammar in [
            "g = #_ \"doc\" grammar do\n    flags #{:a}\n    token num { \\d+ }\nend",
            "x = 1\n#_ \"doc\" grammar do\n    flags #{:a}\n    token num { \\d+ }\nend",
            "x =\n#_ 1 grammar do\n    flags #{:a}\n    token num { \\d+ }\nend",
            "{ :g #_ 1 grammar do\n    flags #{:a}\n    token num { \\d+ }\nend }",
            "g = #_ (foo) grammar do\n    flags #{:a}\n    token num { \\d+ }\nend",
            "g = grammar #_ 1 do\n    flags #{:a}\n    token num { \\d+ }\nend",
            "g = grammar #_ 1 G #_ 2 do\n    flags #{:a}\n    token num { \\d+ }\nend",
            "obj.\nif\ngrammar do\n    flags #{:a}\n    token num { \\d+ }\nend",
            "obj.\nif-let x = grammar do\n    flags #{:a}\n    token num { \\d+ }\nend",
            "if-let = grammar do\n    flags #{:a}\n    token num { \\d+ }\nend",
            "Rec { if-let = grammar do\n    flags #{:a}\n    token num { \\d+ }\nend }",
            // [A4-M1] Surviving `.` across `\n` / `#_` inside grammar spreads and `flags`
            "grammar G do\n    flags #{ #_ (r.\n do), :a }\n    .. (rec.\n do)\n    .. (rec.#_ 1 do)\n    .. base.\n end\n    token num { \\d+ }\nend",
            // [B4-M1] Discarded `do = 1\n end`, `{ #_ do :: Int\n end }`, `#_.do`, `#_ x.do`
            "grammar G do\n    #_ do = 1\n    end\n    #_ { #_ do :: Int\n    end }\n    #_.do\n    #_ x.do\n    #_.end\n    #_ x.end\n    flags #{:a}\n    token num { \\d+ }\nend",
            // [A4-L1] Discarded `(\n)` inside `else if` chain in discarded `do ... end`
            "grammar G do\n    #_ do\n        if true do 1 else #_ (\n        ) if true do 2 end\n    end\n    flags #{:a}\n    token num { \\d+ }\nend",
        ] {
            let toks = Lexer::lex(Source::source(valid_grammar))
                .unwrap_or_else(|e| {
                    panic!("expected valid grammar lexing for `{valid_grammar}`, got: {e}")
                })
                .item;
            let rx = toks
                .iter()
                .find_map(|t| match &t.item {
                    Token::Lit(Lit::Regex(rx)) => Some(rx),
                    _ => None,
                })
                .unwrap_or_else(|| panic!("expected compiled regex rule for: {valid_grammar}"));
            assert!(
                rx.flags().ascii,
                "expected `:a` flag applied for: {valid_grammar}"
            );
        }

        // 3. [A4-M1] `token top { 'a' } #_ . end` MUST close the grammar frame on `end`
        //    so trailing `token outside { :k 1 }` is NOT lexed as a grammar rule.
        let close_after_discard_dot = "grammar G do\n    token top { 'a' } #_ . end\ntoken outside { :k 1 }\n";
        let toks = Lexer::lex(Source::source(close_after_discard_dot))
            .expect("`token top { 'a' } #_ . end` must close grammar cleanly")
            .item;
        let rx_count = toks
            .iter()
            .filter(|t| matches!(t.item, Token::Lit(Lit::Regex(_))))
            .count();
        assert_eq!(
            rx_count, 1,
            "trailing `token outside` after `#_ . end` must not be lexed in grammar mode"
        );

        // 4. [A4-M1] `ctx.\n end` inside `actions` MUST NOT close the actions frame early.
        let actions_dot_nl_end = "actions Eval for G do\n    a = ctx -> ctx.\n    end\n    op:sym<+> = _ -> 1\nend\n";
        let act_toks = Lexer::lex(Source::source(actions_dot_nl_end))
            .expect("`ctx.\\n end` inside actions must lex cleanly")
            .item;
        assert!(
            act_toks
                .iter()
                .any(|t| matches!(&t.item, Token::Iden(s) if s == "op:sym<+>")),
            "actions frame must remain active after `ctx.\\n end`"
        );
    }

    #[test]
    fn wave12e_audit_round5_actions_linear_and_cond_bind_state_machine() {
        // 1. [A5-H1] Pathological single-line `:sym<` and `:sym()` repetitions inside
        //    `actions` must run in strictly linear time via `can_be_stmt_start_fast`.
        let patho_sym_angle = format!(
            "actions A for G do\n    {}\nend",
            "a:sym< ".repeat(4000)
        );
        let patho_sym_paren = format!(
            "actions A for G do\n    {}\nend",
            "a:sym() ".repeat(4000)
        );

        #[cfg(feature = "std")]
        let start_time = std::time::Instant::now();

        let toks_angle = Lexer::lex(Source::source(&patho_sym_angle))
            .expect("pathological `a:sym< ` line must lex linearly")
            .item;
        assert!(!toks_angle.is_empty());

        let toks_paren = Lexer::lex(Source::source(&patho_sym_paren))
            .expect("pathological `a:sym() ` line must lex linearly")
            .item;
        assert!(!toks_paren.is_empty());

        #[cfg(feature = "std")]
        assert!(
            start_time.elapsed() < std::time::Duration::from_secs(5),
            "round 5 linear-time actions lexer suite took {:?} (expected well under 5s)",
            start_time.elapsed()
        );

        // Valid `:sym` action bindings still lex as canonicalized identifiers.
        let valid_actions = Lexer::lex(Source::source(
            "actions A for G do\n    lit:sym<int> = ctx -> 1\n    op:sym('->') = ctx -> 2\nend",
        ))
        .expect("valid actions block must lex cleanly")
        .item;
        assert!(valid_actions
            .iter()
            .any(|t| matches!(&t.item, Token::Iden(s) if s == "lit:sym<int>")));
        assert!(valid_actions
            .iter()
            .any(|t| matches!(&t.item, Token::Iden(s) if s == "op:sym<->>")));

        // 2. [A5-H2 / B5-M1] Multiline `if-let`/`when-match` patterns across `\n=` /
        //    `\n|` / `\n,` / `\n::` and `else #_ 0 =` must NOT enter grammar mode.
        for non_grammar in [
            "if-let Some x\n= grammar do\n    token f { :a 1 }\nend",
            "when-match Some x\n= grammar do\n    token f { :a 1 }\nend",
            "if-let (a, b)\n= grammar do\n    token f { :a 1 }\nend",
            "if-let A\n| B = grammar do\n    token f { :a 1 }\nend",
            "if-let a\n, b = grammar do\n    token f { :a 1 }\nend",
            "if-let Some x\n:: Option[Int] = grammar do\n    token f { :a 1 }\nend",
            "if-let a else #_ 0 = grammar do\n    token f { :a 1 }\nend",
            "if-let a else #_ 0 :: Any = grammar do\n    token f { :a 1 }\nend",
            "if-let a else\n= grammar do\n    token f { :a 1 }\nend",
            "if true do\n    if-let a else #_ 0 = grammar do\n        token f { :a 1 }\n    end\nend",
        ] {
            let toks = Lexer::lex(Source::source(non_grammar))
                .unwrap_or_else(|e| panic!("expected plain lexing for `{non_grammar}`, got: {e}"))
                .item;
            assert!(
                !toks.iter().any(|t| matches!(t.item, Token::Lit(Lit::Regex(_)))),
                "must NOT enter grammar mode for: {non_grammar}"
            );
        }

        // 3. [A5-H3 / B5-M1 / A5-L1] Zero-token `if-let` before `#_ 0 =` / `\n=` /
        //    `#_ 0 ::`, `else b =`, nominal pun followed by `with =`, and
        //    `grammar $\n name do ... end` MUST enter grammar mode with `:a`.
        for valid_grammar in [
            "if-let #_ 0 = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend",
            "Rec { if-let #_ 0 = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend }",
            "(if-let\n = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend)",
            "if-let\n= grammar do\n    flags #{:a}\n    token top { \\d+ }\nend",
            "if-let #_ 0 :: { top :: Regex } = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend",
            "(if-let #_ 1 :: Any, x = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend)",
            "Rec {\n    if-let\n    with = grammar do\n        flags #{:a}\n        token top { \\d+ }\n    end\n}",
            "if-let a else b = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend",
            "macro make-g = [name] -> quote do\n    grammar $\n    name do\n        flags #{:a}\n        token top { \\d+ }\n    end\nend",
        ] {
            let toks = Lexer::lex(Source::source(valid_grammar))
                .unwrap_or_else(|e| {
                    panic!("expected valid grammar lexing for `{valid_grammar}`, got: {e}")
                })
                .item;
            let rx = toks
                .iter()
                .find_map(|t| match &t.item {
                    Token::Lit(Lit::Regex(rx)) => Some(rx),
                    _ => None,
                })
                .unwrap_or_else(|| panic!("expected compiled regex rule for: {valid_grammar}"));
            assert!(
                rx.flags().ascii,
                "expected `:a` flag applied for: {valid_grammar}"
            );
        }

        // 4. [A5-M1 / B5-M2] Non-header `actions` call arguments must NOT enter actions mode.
        let non_actions = Lexer::lex(Source::source(
            "f actions A for G do\n    lit:sym<int> = ctx -> 1\nend",
        ))
        .expect("call with `actions` argument must lex as plain tokens")
        .item;
        assert!(
            !non_actions
                .iter()
                .any(|t| matches!(&t.item, Token::Iden(s) if s == "lit:sym<int>")),
            "`f actions A for G do ... end` must not enter actions mode"
        );

        // 5. [B5-L1] `DoEndElseTracker` fast path inside `do ... end` preserves
        //    nested `do ... end` tracking before `else if` (including `cond do` in `else if`).
        let bar_check = Lexer::lex(Source::source(
            "if true do\n    match foo do\n        | x -> x\n    end\nelse if cond do | a -> true | else -> false end do\n    grammar do\n        flags #{:a}\n        token top { \\d+ }\n    end\nend",
        ))
        .expect("`else if` with nested `match` and `cond do` must lex cleanly")
        .item;
        let bar_rx = bar_check
            .iter()
            .find_map(|t| match &t.item {
                Token::Lit(Lit::Regex(rx)) => Some(rx),
                _ => None,
            })
            .expect("expected compiled regex in `else if` branch");
        assert!(bar_rx.flags().ascii);
    }

    #[test]
    fn wave12e_audit_round6_actions_bounds_cond_bind_and_header_sep() {
        // 1. [A6-H1] Sequential single-line `actions` blocks with `:sym<` / `:sym()` /
        //    overlong `:sym(` must lex in strictly linear time without scanning to EOF.
        let patho_angle_seq = "actions A for G do a:sym< end , ".repeat(4000);
        let patho_paren_seq = "actions A for G do a:sym() end , ".repeat(4000);
        let patho_long_paren =
            format!("actions A for G do a:sym({} ) end , ", " ".repeat(2050)).repeat(500);

        #[cfg(feature = "std")]
        let start_time = std::time::Instant::now();

        assert!(!Lexer::lex(Source::source(&patho_angle_seq))
            .expect("sequential `a:sym<` actions blocks must lex linearly")
            .item
            .is_empty());
        assert!(!Lexer::lex(Source::source(&patho_paren_seq))
            .expect("sequential `a:sym()` actions blocks must lex linearly")
            .item
            .is_empty());
        assert!(!Lexer::lex(Source::source(&patho_long_paren))
            .expect("sequential long `a:sym(...)` actions blocks must lex linearly")
            .item
            .is_empty());

        #[cfg(feature = "std")]
        assert!(
            start_time.elapsed() < std::time::Duration::from_secs(5),
            "round 6 linear-time actions lexer suite took {:?} (expected well under 5s)",
            start_time.elapsed()
        );

        // Max-length (1024-byte) `:sym<...>` still lexes as a canonicalized identifier,
        // and multibyte UTF-8 near the 1025/2048 scan caps never panics.
        let max_sym_body = "x".repeat(1_024);
        let max_sym_src = format!(
            "actions A for G do\n    lit:sym<{max_sym_body}> = ctx -> 1\nend"
        );
        let max_sym_toks = Lexer::lex(Source::source(&max_sym_src))
            .expect("1024-byte `:sym<...>` must lex cleanly")
            .item;
        let expected_sym_name = format!("lit:sym<{max_sym_body}>");
        assert!(max_sym_toks
            .iter()
            .any(|t| matches!(&t.item, Token::Iden(s) if s == &expected_sym_name)));

        let utf8_angle = format!(
            "actions A for G do\n    a:sym<{} end\n",
            "\u{00e9}".repeat(600)
        );
        assert!(Lexer::lex(Source::source(&utf8_angle)).is_ok());
        let utf8_paren = format!(
            "actions A for G do\n    a:sym({} ) end\n",
            "\u{00e9}".repeat(1100)
        );
        assert!(Lexer::lex(Source::source(&utf8_paren)).is_ok());

        // 2. [A6-H2] Bare tuple patterns in `[...]`, `{...}`, `#{...}`
        //    preserve `CondBindState::InPat` across `,` so `grammar` / `actions` RHS
        //    does NOT enter grammar/actions mode.
        for non_grammar in [
            "[if-let a, b = grammar do\n    token f { :a 1 }\nend]",
            "{ k = if-let a, b = grammar do\n    token f { :a 1 }\nend }",
            "{ :k if-let a, b = grammar do\n    token f { :a 1 }\nend }",
            "[1, if-let a, b = grammar do\n    token f { :a 1 }\nend]",
            "#{ if-let a, b = grammar do\n    token f { :a 1 }\nend }",
            "[when-match a, b = grammar do\n    token f { :a 1 }\nend]",
            "if-let if-let = grammar do\n    token f { :a 1 }\nend",
        ] {
            let toks = Lexer::lex(Source::source(non_grammar))
                .unwrap_or_else(|e| panic!("expected plain lexing for `{non_grammar}`, got: {e}"))
                .item;
            assert!(
                !toks.iter().any(|t| matches!(t.item, Token::Lit(Lit::Regex(_)))),
                "must NOT enter grammar mode for: {non_grammar}"
            );
        }

        let tuple_actions = Lexer::lex(Source::source(
            "[if-let a, b = actions A for G do\n    lit:sym<int> = ctx -> 1\nend]",
        ))
        .expect("`[if-let a, b = actions ...]` must lex cleanly")
        .item;
        assert!(
            !tuple_actions
                .iter()
                .any(|t| matches!(&t.item, Token::Iden(s) if s == "lit:sym<int>")),
            "`[if-let a, b = actions ...]` must not enter actions mode"
        );

        // 3. [A6-H3] Non-start `if-let` (`f if-let y = ...`, `Pair if-let y = ...`),
        //    zero-token `(if-let, x = ...)`, `if-let a else, x = ...`, and sibling
        //    element after a completed `if-let` MUST enter grammar/actions mode.
        for valid_grammar in [
            "f if-let y = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend",
            "Pair if-let y = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend",
            "(if-let, x = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend)",
            "[if-let, x = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend]",
            "if-let a else, x = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend",
            "[if-let a, b = 1 do 2 end, x = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend]",
        ] {
            let toks = Lexer::lex(Source::source(valid_grammar))
                .unwrap_or_else(|e| {
                    panic!("expected valid grammar lexing for `{valid_grammar}`, got: {e}")
                })
                .item;
            let rx = toks
                .iter()
                .find_map(|t| match &t.item {
                    Token::Lit(Lit::Regex(rx)) => Some(rx),
                    _ => None,
                })
                .unwrap_or_else(|| panic!("expected compiled regex rule for: {valid_grammar}"));
            assert!(
                rx.flags().ascii,
                "expected `:a` flag applied for: {valid_grammar}"
            );
        }

        let fn_actions = Lexer::lex(Source::source(
            "f if-let y = actions A for G do\n    lit:sym<int> = ctx -> 1\nend",
        ))
        .expect("`f if-let y = actions ...` must lex cleanly")
        .item;
        assert!(
            fn_actions
                .iter()
                .any(|t| matches!(&t.item, Token::Iden(s) if s == "lit:sym<int>")),
            "`f if-let y = actions A for G do ...` must enter actions mode"
        );

        // 4. [B6-L1] Deferred `grammar_hdr` / `actions_hdr` clearing across `Token::Sep`
        //    for continuation-head keywords (`and`, `or`, `with`) while still splitting
        //    before `do` or non-continuation identifiers/labels.
        for valid_cont_grammar in [
            "grammar\nand do\n    flags #{:a}\n    token top { \\d+ }\nend",
            "grammar\nand\ndo\n    flags #{:a}\n    token top { \\d+ }\nend",
            "actions\nwith = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend",
        ] {
            let toks = Lexer::lex(Source::source(valid_cont_grammar))
                .unwrap_or_else(|e| {
                    panic!("expected valid grammar lexing for `{valid_cont_grammar}`, got: {e}")
                })
                .item;
            let rx = toks
                .iter()
                .find_map(|t| match &t.item {
                    Token::Lit(Lit::Regex(rx)) => Some(rx),
                    _ => None,
                })
                .unwrap_or_else(|| {
                    panic!("expected compiled regex rule for: {valid_cont_grammar}")
                });
            assert!(
                rx.flags().ascii,
                "expected `:a` flag applied for: {valid_cont_grammar}"
            );
        }

        for valid_cont_actions in [
            "actions\nwith for G do\n    lit:sym<int> = ctx -> 1\nend",
            "actions A for\nwith do\n    lit:sym<int> = ctx -> 1\nend",
        ] {
            let toks = Lexer::lex(Source::source(valid_cont_actions))
                .unwrap_or_else(|e| {
                    panic!("expected valid actions lexing for `{valid_cont_actions}`, got: {e}")
                })
                .item;
            assert!(
                toks.iter()
                    .any(|t| matches!(&t.item, Token::Iden(s) if s == "lit:sym<int>")),
                "expected actions mode for: {valid_cont_actions}"
            );
        }

        for split_non_grammar in [
            "grammar G\ndo\n    token f { :a 1 }\nend",
            "grammar\nG do\n    token f { :a 1 }\nend",
            "grammar\nfoo do\n    token f { :a 1 }\nend",
        ] {
            let toks = Lexer::lex(Source::source(split_non_grammar))
                .unwrap_or_else(|e| {
                    panic!("expected plain lexing for `{split_non_grammar}`, got: {e}")
                })
                .item;
            assert!(
                !toks.iter().any(|t| matches!(t.item, Token::Lit(Lit::Regex(_)))),
                "split newline must NOT enter grammar mode for: {split_non_grammar}"
            );
        }

        for split_non_actions in [
            "actions A for G\ndo\n    lit:sym<int> = ctx -> 1\nend",
            "actions\nA for G do\n    lit:sym<int> = ctx -> 1\nend",
            "actions A for\nG do\n    lit:sym<int> = ctx -> 1\nend",
        ] {
            let toks = Lexer::lex(Source::source(split_non_actions))
                .unwrap_or_else(|e| {
                    panic!("expected plain lexing for `{split_non_actions}`, got: {e}")
                })
                .item;
            assert!(
                !toks
                    .iter()
                    .any(|t| matches!(&t.item, Token::Iden(s) if s == "lit:sym<int>")),
                "split newline must NOT enter actions mode for: {split_non_actions}"
            );
        }
    }

    #[test]
    fn wave12e_audit_round7_synthetic_comma_cond_bind_and_sym_caps() {
        // 1. [A7-H1 / B7-H1] Multiline bare-tuple `if-let` / `when-match` patterns
        //    inside `[...]` and `#{...}` synthesize `,` in `Reader::list`, so
        //    `CondBindState::on_splitting_sep(true)` preserves `InPat` across
        //    splitting newlines for every second-line token category.
        for (label, src) in [
            (
                "list multiline when-match flags",
                "[when-match Some a\n b = grammar do\n    flags #{:foo}\nend]",
            ),
            (
                "set multiline when-match flags",
                "#{ when-match Some a\n b = grammar do\n    flags #{:foo}\nend }",
            ),
            (
                "list multiline if-let token",
                "[if-let a\n b = grammar do\n    token f { :foo 1 }\nend]",
            ),
            (
                "list multiline if-let paren second line",
                "[if-let a\n (b) = grammar do\n    flags #{:foo}\nend]",
            ),
            (
                "list multiline if-let label second line",
                "[if-let a\n Foo = grammar do\n    flags #{:foo}\nend]",
            ),
            (
                "list multiline if-let int lit second line",
                "[if-let a\n 1 = grammar do\n    flags #{:foo}\nend]",
            ),
            (
                "list multiline if-let string atom second line",
                "[if-let a\n \"x\" = grammar do\n    flags #{:foo}\nend]",
            ),
            (
                "list multiline if-let prefix unary second line",
                "[if-let a\n -1 = grammar do\n    flags #{:foo}\nend]",
            ),
            (
                "list multiline if-let kw second line",
                "[if-let a\n if-let = grammar do\n    flags #{:foo}\nend]",
            ),
            (
                "list multiline if-let do-block second line",
                "[if-let a\n do 1 end\n b = grammar do\n    flags #{:foo}\nend]",
            ),
            (
                "set multiline if-let label second line",
                "#{ if-let a\n Foo = grammar do\n    flags #{:foo}\nend }",
            ),
        ] {
            let toks = Lexer::lex(Source::source(src))
                .unwrap_or_else(|e| panic!("expected plain lexing for {label}: {e}"))
                .item;
            assert!(
                !toks.iter().any(|t| matches!(t.item, Token::Lit(Lit::Regex(_)))),
                "must NOT enter grammar mode for {label}"
            );
        }

        let multiline_actions = Lexer::lex(Source::source(
            "[if-let a\n b = actions A for G do\n    lit:sym<int> = ctx -> 1\nend]",
        ))
        .expect("multiline `[if-let a\\n b = actions ...]` must lex cleanly")
        .item;
        assert!(
            !multiline_actions
                .iter()
                .any(|t| matches!(&t.item, Token::Iden(s) if s == "lit:sym<int>")),
            "multiline `[if-let a\\n b = actions ...]` must NOT enter actions mode"
        );

        // Contrast: 0-token `[if-let\n b = ...]`, `[if-let a else\n b = ...]`,
        // and multiline `{...}` / `Rec {...}` (not `LexDelim::List`) MUST still
        // clear `cond_bind` so `grammar` enters grammar mode cleanly.
        for (label, src) in [
            (
                "zero-token list multiline if-let",
                "[if-let\n b = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend]",
            ),
            (
                "else-break list multiline if-let",
                "[if-let a else\n b = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend]",
            ),
            (
                "curly map multiline if-let",
                "{ :k if-let a\n :k2 b = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend }",
            ),
            (
                "nominal record multiline if-let",
                "Rec { k = if-let a\n b = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend }",
            ),
        ] {
            let toks = Lexer::lex(Source::source(src))
                .unwrap_or_else(|e| panic!("expected valid grammar lexing for {label}: {e}"))
                .item;
            let rx = toks
                .iter()
                .find_map(|t| match &t.item {
                    Token::Lit(Lit::Regex(rx)) => Some(rx),
                    _ => None,
                })
                .unwrap_or_else(|| panic!("expected compiled regex rule for {label}"));
            assert!(rx.flags().ascii, "expected `:a` flag applied for {label}");
        }

        // 2. [A7-L1 / B7-M1] `looks_like_actions_sym_name` accepts a full 1,024-byte
        //    escaped `:sym('...')` (2,051 raw bytes) and lets slightly overlong
        //    1,025-byte `:sym<...>` / `:sym('...')` hit the 1,024-byte diagnostic.
        let escaped_1024 = "\\\\".repeat(1_024);
        let decoded_1024 = "\\".repeat(1_024);
        let escaped_actions_src = format!(
            "actions A for G do\n    op:sym('{escaped_1024}') = ctx -> 1\nend"
        );
        let escaped_toks = Lexer::lex(Source::source(&escaped_actions_src))
            .expect("1024-byte escaped `:sym('...')` in actions must lex cleanly")
            .item;
        let expected_escaped_name = format!("op:sym<{decoded_1024}>");
        assert!(
            escaped_toks
                .iter()
                .any(|t| matches!(&t.item, Token::Iden(s) if s == &expected_escaped_name)),
            "1024-byte escaped `:sym('...')` must canonicalize in actions mode"
        );

        let overlong_angle_src = format!(
            "actions A for G do\n    lit:sym<{}> = ctx -> 1\nend",
            "a".repeat(1_025)
        );
        let overlong_angle_err = Lexer::lex(Source::source(&overlong_angle_src))
            .expect_err("1025-byte `:sym<...>` in actions must fail");
        let overlong_angle_msg = format!("{}", overlong_angle_err);
        assert!(
            overlong_angle_msg.contains("exceeds maximum length of 1024 bytes"),
            "expected 1024-byte length diagnostic for `:sym<...>`, got: {overlong_angle_msg}"
        );

        let overlong_escaped_src = format!(
            "actions A for G do\n    op:sym('{}') = ctx -> 1\nend",
            "\\\\".repeat(1_025)
        );
        let overlong_escaped_err = Lexer::lex(Source::source(&overlong_escaped_src))
            .expect_err("1025-byte escaped `:sym('...')` in actions must fail");
        let overlong_escaped_msg = format!("{}", overlong_escaped_err);
        assert!(
            overlong_escaped_msg.contains("exceeds maximum length of 1024 bytes"),
            "expected 1024-byte length diagnostic for `:sym('...')`, got: {overlong_escaped_msg}"
        );
    }

    #[test]
    fn non_grammar_fast_path_matches_full_tracking_and_covers_prelude() {
        let sample = r#"
;; Representative plain module covering do/end, if-let, when-match,
;; discards, nominal records, maps/sets, interpolations, and ad-hoc regexes.
record Point = { x :: Int, y :: Int }
record Holder = { do :: Int, end :: Int }

compute = (p, opt) -> do
    #_ (ignored-expr + 1)
    #_ p.x
    base = Point #_ 99 { x = p.x + 1, y = p.y * 2 }
    pun = Holder { do = 1, end = 2 }
    tag = if-let Some v = opt do
        "val=${v + base.x}"
    else if base.y > 0 do
        """
        multi=${base.y}
        """
    else
        'raw'
    end
    picked = when-match Some n = opt do
        n + pun.do
    end
    rx = /:i \d+ 'ok'/
    cfg = { :db/host "localhost", :db/port 5432 }
    inc-fn = #(% + 1)
    flags = #{ :a, :b }
    match picked do
        | Some z -> (tag, rx, cfg, flags, z)
        | None -> (tag, rx, cfg, flags, 0)
    end
end
"#;

        assert!(
            !slice_may_contain_grammar_or_actions(sample),
            "representative non-grammar sample must hit fast path"
        );
        let sample_src = Source::source(sample);
        let fast_sample = Lexer::lex(Arc::clone(&sample_src))
            .expect("fast path sample must lex")
            .item;
        let tracked_sample = Lexer::lex_range_with_tracking(
            Arc::clone(&sample_src),
            0,
            sample_src.contents.len(),
            0,
            0,
            true,
        )
        .expect("tracked path sample must lex");
        assert_eq!(
            fast_sample, tracked_sample,
            "fast path and full tracking must emit identical token streams on non-grammar module"
        );

        // `prelude.kk` mentions `std.grammar` only in a trailing comment with no
        // following `do`, so it must take the fast path and emit identical tokens.
        let prelude = crate::prelude::PRELUDE_SOURCE;
        assert!(
            !prelude.contains("actions"),
            "prelude.kk must not contain `actions`"
        );
        assert!(
            !slice_may_contain_grammar_or_actions(prelude),
            "prelude.kk must hit the non-grammar lexer fast path"
        );
        let prelude_src = Source::builtin_std(prelude, "<prelude>");
        let fast_prelude = Lexer::lex(Arc::clone(&prelude_src))
            .expect("fast path prelude must lex")
            .item;
        let tracked_prelude = Lexer::lex_range_with_tracking(
            Arc::clone(&prelude_src),
            0,
            prelude_src.contents.len(),
            0,
            0,
            true,
        )
        .expect("tracked path prelude must lex");
        assert_eq!(
            fast_prelude, tracked_prelude,
            "fast path and full tracking must emit identical token streams on prelude.kk"
        );

        // Edge cases where `grammar` appears tightly adjacent to a preceding token
        // and still opens a grammar block must enable full tracking.
        for edge in [
            "{ 0xagrammar do\n    token top { \\d+ }\nend }",
            "x = #_ +.grammar do\n    token top { \\d+ }\nend",
        ] {
            assert!(
                slice_may_contain_grammar_or_actions(edge),
                "grammar edge case must enable tracking: {edge}"
            );
            let toks = Lexer::lex(Source::source(edge))
                .unwrap_or_else(|e| panic!("expected grammar lexing for `{edge}`, got: {e}"))
                .item;
            assert!(
                toks.iter().any(|t| matches!(t.item, Token::Lit(Lit::Regex(_)))),
                "expected compiled grammar rule for `{edge}`"
            );
        }
    }

    #[test]
    fn wave13b15_audit_r4_interpolation_splice_monotonic_spans() {
        let mut src = String::from("s = \"${\nf :: multi\nf | 0 -> 1\nf | 1 -> 2\nf 1\n}\"\n");
        for i in 0..30 {
            src.push_str(&format!("t{i} = {i}\n"));
        }
        let toks = Lexer::lex(Source::source(&src))
            .expect("multiline interpolation with recited multi must lex")
            .item;
        for pair in toks.windows(2) {
            assert!(
                pair[0].span.start() <= pair[1].span.start(),
                "token span.start() regressed from {} ({:?}) to {} ({:?})",
                pair[0].span.start(),
                pair[0].item,
                pair[1].span.start(),
                pair[1].item
            );
        }
    }
}
