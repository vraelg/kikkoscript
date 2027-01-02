#![allow(non_local_definitions)] // proptest-derive 0.3.0 expands impl inside const

use core::fmt::Display;

use crate::{
    common::{Lit, Spanned},
    compat::*,
};

#[derive(Debug, Clone, PartialEq)]
#[cfg_attr(all(test, feature = "std"), derive(proptest_derive::Arbitrary))]
pub enum Delim {
    Paren,
    /// Clojure-style placeholder anonymous function (`#(...)`).
    FnParen,
    Curly,
    Set,
    Square,
    DoEnd,
}

impl Display for Delim {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Delim::Paren => f.write_str("parenthesis"),
            Delim::FnParen => f.write_str("anonymous function (`#(...)`)"),
            Delim::Curly => f.write_str("curly brackets"),
            Delim::Set => f.write_str("set literal (`#{ ... }`)"),
            Delim::Square => f.write_str("square brackets"),
            Delim::DoEnd => f.write_str("`do ... end` block"),
        }
    }
}

/// Whitespace adjacency recorded by [`Lexer`](crate::compiler::lex::Lexer) for
/// an operator token so the reader, macro `quote`, formatter, and Pratt parser
/// apply identical whitespace-sensitive rules across raw source and macro-expanded
/// token trees.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
#[cfg_attr(all(test, feature = "std"), derive(proptest_derive::Arbitrary))]
pub enum OpSpacing {
    /// Whitespace/delimiter/boundary on both sides (`a + b`, `a ~ b`).
    #[default]
    Spaced,
    /// Attached directly to adjacent tokens on both sides (`1+2`, `rec.field`, `foo~bar`).
    Tight,
    /// Whitespace/open-delimiter before, attached directly after (`-5`, `+3`, `.name`).
    Prefix,
    /// Attached directly before, whitespace/close-delimiter after (`a, b`, or typo `a- b`).
    Postfix,
    /// Manually constructed by a macro (`Op "+"`, `Op "-"`) without source spacing metadata.
    Synthetic,
}

impl OpSpacing {
    #[inline]
    pub const fn from_adj(space_before: bool, space_after: bool) -> Self {
        match (space_before, space_after) {
            (true, true) => Self::Spaced,
            (false, false) => Self::Tight,
            (true, false) => Self::Prefix,
            (false, true) => Self::Postfix,
        }
    }

    #[inline]
    pub const fn is_prefix(self) -> bool {
        matches!(self, Self::Prefix)
    }

    #[inline]
    pub const fn is_symmetric(self) -> bool {
        matches!(self, Self::Spaced | Self::Tight | Self::Synthetic)
    }

    #[inline]
    pub const fn is_tight(self) -> bool {
        matches!(self, Self::Tight)
    }

    #[inline]
    pub const fn is_postfix(self) -> bool {
        matches!(self, Self::Postfix)
    }

    #[inline]
    pub const fn is_synthetic(self) -> bool {
        matches!(self, Self::Synthetic)
    }
}

pub type Tokens = Vec<Spanned<Token>>;

#[derive(Debug, Clone, PartialEq)]
#[cfg_attr(all(test, feature = "std"), derive(proptest_derive::Arbitrary))]
pub enum Token {
    // Grouping
    Open(Delim),
    Close(Delim),
    Sep,
    /// Explicit single-line statement separator (`;`), valid inside code blocks.
    Semi,
    /// Clojure-style structural discard prefix (`#_`), consumed by [`Reader`](crate::compiler::read::Reader).
    Discard,

    // Leafs
    Iden(String),
    Label(String),
    Op(String, OpSpacing),
    Lit(Lit),
    /// Placeholder argument inside `#(...)` (`None` = `%`, `Some(n)` = `%n` for `n >= 1`).
    Placeholder(Option<u16>),
}

pub type TokenTrees = Vec<Spanned<TokenTree>>;

/// These are the different tokens the lexer will output.
/// `Token`s with data contain that data,
/// e.g. a boolean will be a `Lit::Boolean(...)`, not just a string.
/// `Token`s can be spanned using `Spanned<Token>`.
#[derive(Debug, PartialEq)]
pub enum TokenTree {
    // Grouping
    Block(Vec<Spanned<TokenTrees>>),
    Brace(Vec<Spanned<TokenTrees>>),
    Set(TokenTrees),
    List(TokenTrees),
    Form(TokenTrees),
    /// Clojure-style placeholder anonymous function (`#(...)`).
    FnForm(TokenTrees),

    // Leafs
    Iden(String),
    Label(String),
    Op(String, OpSpacing),
    Lit(Lit),
    /// Placeholder argument inside `#(...)` (`None` = `%`, `Some(n)` = `%n` for `n >= 1`).
    Placeholder(Option<u16>),
}

/// Owned decomposition of [`TokenTree`] so callers can move variants out by
/// value while [`TokenTree`] implements iterative [`Drop`].
#[derive(Debug)]
pub enum TokenTreeParts {
    Block(Vec<Spanned<TokenTrees>>),
    Brace(Vec<Spanned<TokenTrees>>),
    Set(TokenTrees),
    List(TokenTrees),
    Form(TokenTrees),
    FnForm(TokenTrees),
    Iden(String),
    Label(String),
    Op(String, OpSpacing),
    Lit(Lit),
    Placeholder(Option<u16>),
}

impl TokenTree {
    /// Moves the inner payload out of an owned [`TokenTree`], leaving behind an
    /// empty leaf/container so dropping `self` is O(1).
    #[inline]
    pub fn into_parts(mut self) -> TokenTreeParts {
        match &mut self {
            TokenTree::Block(lines) => TokenTreeParts::Block(core::mem::take(lines)),
            TokenTree::Brace(lines) => TokenTreeParts::Brace(core::mem::take(lines)),
            TokenTree::Set(toks) => TokenTreeParts::Set(core::mem::take(toks)),
            TokenTree::List(toks) => TokenTreeParts::List(core::mem::take(toks)),
            TokenTree::Form(toks) => TokenTreeParts::Form(core::mem::take(toks)),
            TokenTree::FnForm(toks) => TokenTreeParts::FnForm(core::mem::take(toks)),
            TokenTree::Iden(s) => TokenTreeParts::Iden(core::mem::take(s)),
            TokenTree::Label(s) => TokenTreeParts::Label(core::mem::take(s)),
            TokenTree::Op(s, sp) => TokenTreeParts::Op(core::mem::take(s), *sp),
            TokenTree::Lit(l) => TokenTreeParts::Lit(core::mem::replace(l, Lit::Unit)),
            TokenTree::Placeholder(p) => TokenTreeParts::Placeholder(*p),
        }
    }

    #[inline]
    fn is_drop_leaf(&self) -> bool {
        matches!(
            self,
            TokenTree::Iden(_)
                | TokenTree::Label(_)
                | TokenTree::Op(_, _)
                | TokenTree::Lit(_)
                | TokenTree::Placeholder(_)
        )
    }

    fn drain_children(&mut self, stack: &mut Vec<TokenTree>) {
        match self {
            TokenTree::Block(lines) | TokenTree::Brace(lines) => {
                for line in core::mem::take(lines) {
                    for tok in line.item {
                        if !tok.item.is_drop_leaf() {
                            stack.push(tok.item);
                        }
                    }
                }
            }
            TokenTree::Set(toks)
            | TokenTree::List(toks)
            | TokenTree::Form(toks)
            | TokenTree::FnForm(toks) => {
                for tok in core::mem::take(toks) {
                    if !tok.item.is_drop_leaf() {
                        stack.push(tok.item);
                    }
                }
            }
            TokenTree::Iden(_)
            | TokenTree::Label(_)
            | TokenTree::Op(_, _)
            | TokenTree::Lit(_)
            | TokenTree::Placeholder(_) => {}
        }
    }
}

impl Drop for TokenTree {
    fn drop(&mut self) {
        if self.is_drop_leaf() {
            return;
        }
        let mut stack: Vec<TokenTree> = Vec::new();
        self.drain_children(&mut stack);
        while let Some(mut cur) = stack.pop() {
            if !cur.is_drop_leaf() {
                cur.drain_children(&mut stack);
            }
        }
    }
}

impl Clone for TokenTree {
    /// Iteratively clones `TokenTree` using an explicit heap stack so deeply
    /// nested token trees never overflow 2 MiB debug thread stacks.
    fn clone(&self) -> Self {
        match self {
            TokenTree::Iden(s) => return TokenTree::Iden(s.clone()),
            TokenTree::Label(s) => return TokenTree::Label(s.clone()),
            TokenTree::Op(s, sp) => return TokenTree::Op(s.clone(), *sp),
            TokenTree::Lit(l) => return TokenTree::Lit(l.clone()),
            TokenTree::Placeholder(p) => return TokenTree::Placeholder(*p),
            _ => {}
        }

        enum LinesKind {
            Block,
            Brace,
        }
        enum FlatKind {
            Set,
            List,
            Form,
            FnForm,
        }
        enum CloneFrame<'a> {
            Lines {
                kind: LinesKind,
                lines: &'a [Spanned<TokenTrees>],
                line_idx: usize,
                tok_idx: usize,
                out_lines: Vec<Spanned<TokenTrees>>,
                cur_line_toks: TokenTrees,
            },
            Flat {
                kind: FlatKind,
                toks: &'a [Spanned<TokenTree>],
                idx: usize,
                out: TokenTrees,
            },
        }

        let mut stack: Vec<CloneFrame<'_>> = Vec::new();
        let mut cur: Option<&TokenTree> = Some(self);
        let mut ready: Option<TokenTree> = None;

        loop {
            if let Some(node) = cur.take() {
                match node {
                    TokenTree::Iden(s) => ready = Some(TokenTree::Iden(s.clone())),
                    TokenTree::Label(s) => ready = Some(TokenTree::Label(s.clone())),
                    TokenTree::Op(s, sp) => ready = Some(TokenTree::Op(s.clone(), *sp)),
                    TokenTree::Lit(l) => ready = Some(TokenTree::Lit(l.clone())),
                    TokenTree::Placeholder(p) => ready = Some(TokenTree::Placeholder(*p)),
                    TokenTree::Block(lines) => {
                        if lines.is_empty() {
                            ready = Some(TokenTree::Block(Vec::new()));
                        } else {
                            let first_cap = lines[0].item.len();
                            stack.push(CloneFrame::Lines {
                                kind: LinesKind::Block,
                                lines,
                                line_idx: 0,
                                tok_idx: 0,
                                out_lines: Vec::with_capacity(lines.len()),
                                cur_line_toks: Vec::with_capacity(first_cap),
                            });
                        }
                    }
                    TokenTree::Brace(lines) => {
                        if lines.is_empty() {
                            ready = Some(TokenTree::Brace(Vec::new()));
                        } else {
                            let first_cap = lines[0].item.len();
                            stack.push(CloneFrame::Lines {
                                kind: LinesKind::Brace,
                                lines,
                                line_idx: 0,
                                tok_idx: 0,
                                out_lines: Vec::with_capacity(lines.len()),
                                cur_line_toks: Vec::with_capacity(first_cap),
                            });
                        }
                    }
                    TokenTree::Set(toks) => {
                        if toks.is_empty() {
                            ready = Some(TokenTree::Set(Vec::new()));
                        } else {
                            stack.push(CloneFrame::Flat {
                                kind: FlatKind::Set,
                                toks,
                                idx: 0,
                                out: Vec::with_capacity(toks.len()),
                            });
                        }
                    }
                    TokenTree::List(toks) => {
                        if toks.is_empty() {
                            ready = Some(TokenTree::List(Vec::new()));
                        } else {
                            stack.push(CloneFrame::Flat {
                                kind: FlatKind::List,
                                toks,
                                idx: 0,
                                out: Vec::with_capacity(toks.len()),
                            });
                        }
                    }
                    TokenTree::Form(toks) => {
                        if toks.is_empty() {
                            ready = Some(TokenTree::Form(Vec::new()));
                        } else {
                            stack.push(CloneFrame::Flat {
                                kind: FlatKind::Form,
                                toks,
                                idx: 0,
                                out: Vec::with_capacity(toks.len()),
                            });
                        }
                    }
                    TokenTree::FnForm(toks) => {
                        if toks.is_empty() {
                            ready = Some(TokenTree::FnForm(Vec::new()));
                        } else {
                            stack.push(CloneFrame::Flat {
                                kind: FlatKind::FnForm,
                                toks,
                                idx: 0,
                                out: Vec::with_capacity(toks.len()),
                            });
                        }
                    }
                }
                continue;
            }

            let Some(top) = stack.last_mut() else {
                return ready.expect("iterative TokenTree::clone produces a result");
            };

            match top {
                CloneFrame::Lines {
                    lines,
                    line_idx,
                    tok_idx,
                    out_lines,
                    cur_line_toks,
                    ..
                } => {
                    if let Some(val) = ready.take() {
                        let tok_span = lines[*line_idx].item[*tok_idx].span.clone();
                        cur_line_toks.push(Spanned::new(val, tok_span));
                        *tok_idx += 1;
                    }
                    while *line_idx < lines.len() && *tok_idx >= lines[*line_idx].item.len() {
                        let line_span = lines[*line_idx].span.clone();
                        let next_cap = lines.get(*line_idx + 1).map_or(0, |l| l.item.len());
                        let done_line =
                            core::mem::replace(cur_line_toks, Vec::with_capacity(next_cap));
                        out_lines.push(Spanned::new(done_line, line_span));
                        *line_idx += 1;
                        *tok_idx = 0;
                    }
                    if *line_idx < lines.len() {
                        cur = Some(&lines[*line_idx].item[*tok_idx].item);
                    } else {
                        let CloneFrame::Lines {
                            kind, out_lines, ..
                        } = stack.pop().unwrap()
                        else {
                            unreachable!();
                        };
                        ready = Some(match kind {
                            LinesKind::Block => TokenTree::Block(out_lines),
                            LinesKind::Brace => TokenTree::Brace(out_lines),
                        });
                    }
                }
                CloneFrame::Flat {
                    toks, idx, out, ..
                } => {
                    if let Some(val) = ready.take() {
                        let tok_span = toks[*idx].span.clone();
                        out.push(Spanned::new(val, tok_span));
                        *idx += 1;
                    }
                    if *idx < toks.len() {
                        cur = Some(&toks[*idx].item);
                    } else {
                        let CloneFrame::Flat { kind, out, .. } = stack.pop().unwrap() else {
                            unreachable!();
                        };
                        ready = Some(match kind {
                            FlatKind::Set => TokenTree::Set(out),
                            FlatKind::List => TokenTree::List(out),
                            FlatKind::Form => TokenTree::Form(out),
                            FlatKind::FnForm => TokenTree::FnForm(out),
                        });
                    }
                }
            }
        }
    }
}

impl Display for TokenTree {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        // Pretty formatting for diagnostics; use `Debug` for structural dumps.
        use TokenTree::*;
        match self {
            Block(_) => f.write_str("code block (`do ... end`)"),
            Brace(_) => f.write_str("tokens grouped by curly brackets"),
            Set(_) => f.write_str("set literal (`#{ ... }`)"),
            List(_) => f.write_str("tokens grouped by square brackets"),
            Form(_) => f.write_str("a group of tokens"),
            FnForm(_) => f.write_str("anonymous function (`#(...)`)"),
            Iden(i) => write!(f, "identifier `{}`", i),
            Label(i) => write!(f, "type identifier `{}`", i),
            Op(o, _) => write!(f, "operator `{}`", o),
            Lit(l) => write!(f, "literal `{}`", l),
            Placeholder(None) => f.write_str("placeholder `%`"),
            Placeholder(Some(n)) => write!(f, "placeholder `%{}`", n),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResIden {
    Macro,
    Type,
    Trait,
    Impl,
    Effect,
    Handle,
    Handler,
    Raise,
    Warn,
    Restart,
    Defer,
    Mut,
    If,
    Match,
    Mod,
    Use,
}

impl ResIden {
    pub fn try_new(name: &str) -> Option<ResIden> {
        use ResIden::*;
        Some(match name {
            "macro" => Macro,
            "type" => Type,
            "trait" => Trait,
            "impl" => Impl,
            "effect" => Effect,
            "handle" => Handle,
            "handler" => Handler,
            "raise" => Raise,
            "warn" => Warn,
            "restart" => Restart,
            "defer" => Defer,
            "mut" => Mut,
            "if" => If,
            "match" => Match,
            "module" => Mod,
            "use" => Use,
            _ => {
                return None;
            }
        })
    }
}

/// Returns `true` when `name` is a valid binding name for standalone type
/// signatures (`name :: T`) and multi-dispatch declarations (`name :: multi`).
#[inline]
pub(crate) fn is_valid_sig_binding_name(name: &str) -> bool {
    name != "_"
        && ResIden::try_new(name).is_none()
        && !matches!(
            name,
            "else" | "and" | "or" | "mod" | "rem" | "with" | "do" | "end" | "as"
        )
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SkipPrev {
    None,
    Dot,
    RuleKw,
    Label,
    Other,
}

/// Cached top-level metadata for a scanned `do ... end` block: the post-`end`
/// index/offset, whether any top-level `else` appears, whether the block is
/// eligible as a `grammar` body, and whether it can serve as `match` arms.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct DoBlockInfo {
    pub(crate) end: usize,
    pub(crate) has_else: bool,
    pub(crate) eligible_grammar: bool,
    pub(crate) can_be_arms: bool,
}

/// Tracks top-level block structure while scanning a `do ... end` block so
/// `do_block_end` memoizes `has_top_level_else`, `eligible_grammar`, and
/// `can_be_arms` in a single pass, matching `block_is_eligible_grammar_body`
/// and `block_can_be_match_arms`.
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct GrammarBodyTrack {
    pub(crate) has_top_level_else: bool,
    any_non_empty: bool,
    any_without_arrow: bool,
    on_stmt: bool,
    stmt_has_arrow: bool,
    disqualified_bar: bool,
    bar_arm_found: bool,
    first_line_is_bar: bool,
}

impl GrammarBodyTrack {
    #[inline]
    pub(crate) fn on_stmt_sep(&mut self) {
        if self.on_stmt {
            if !self.stmt_has_arrow {
                self.any_without_arrow = true;
            }
            self.on_stmt = false;
            self.stmt_has_arrow = false;
        }
    }

    #[inline]
    pub(crate) fn on_op(&mut self, op: &str) {
        if op == "|" && !self.on_stmt {
            if !self.any_non_empty {
                self.first_line_is_bar = true;
                self.disqualified_bar = true;
                self.bar_arm_found = true;
            } else if !self.any_without_arrow {
                self.disqualified_bar = true;
                if !self.has_top_level_else {
                    self.bar_arm_found = true;
                }
            }
        }
        if op == "->" {
            self.stmt_has_arrow = true;
        }
        self.any_non_empty = true;
        self.on_stmt = true;
    }

    #[inline]
    pub(crate) fn on_else(&mut self) {
        self.has_top_level_else = true;
        self.any_non_empty = true;
        self.on_stmt = true;
    }

    #[inline]
    pub(crate) fn on_other_token(&mut self) {
        self.any_non_empty = true;
        self.on_stmt = true;
    }

    #[inline]
    pub(crate) fn is_eligible_grammar(&self) -> bool {
        if self.has_top_level_else || self.disqualified_bar {
            return false;
        }
        let any_without_arrow =
            self.any_without_arrow || (self.on_stmt && !self.stmt_has_arrow);
        !(self.any_non_empty && !any_without_arrow)
    }

    #[inline]
    pub(crate) fn can_be_arms(&self) -> bool {
        if self.first_line_is_bar {
            return true;
        }
        if self.has_top_level_else || !self.any_non_empty {
            return false;
        }
        if self.bar_arm_found {
            return true;
        }
        !(self.any_without_arrow || (self.on_stmt && !self.stmt_has_arrow))
    }

    #[inline]
    pub(crate) fn into_info(self, end: usize) -> DoBlockInfo {
        DoBlockInfo {
            end,
            has_else: self.has_top_level_else,
            eligible_grammar: self.is_eligible_grammar(),
            can_be_arms: self.can_be_arms(),
        }
    }
}

enum SkipGroup {
    DoEnd {
        after_do_idx: usize,
        tracker: DoEndElseTracker,
        grammar_track: GrammarBodyTrack,
        prev_continues_nl: bool,
        pending_nl: bool,
    },
    Curly {
        open_idx: usize,
        is_nominal: bool,
        at_entry_start: bool,
        after_comma: bool,
    },
    Other {
        open_idx: usize,
        delim: Delim,
    },
}

struct SkipDiscardFrame {
    start_idx: usize,
    base_depth: usize,
    saved_prev: SkipPrev,
    saved_after_sep: bool,
    saw_sep: bool,
}

/// Per-pass memoization cache for `#_` discard-form skipping, `do |`
/// bar-block lookahead, balanced delimiter jumps, and `else if` header
/// following-`do` queries over a single token stream, guaranteeing strictly
/// O(N) work with an iterative explicit heap work-stack.
#[derive(Debug, Default)]
pub(crate) struct TokenLookaheadCache {
    discard_end: HashMap<usize, (usize, bool)>,
    next_is_bar: HashMap<usize, bool>,
    delim_end: HashMap<usize, usize>,
    do_block_end: HashMap<usize, Option<DoBlockInfo>>,
    following_do: HashMap<usize, bool>,
    follow_from_clean: HashMap<usize, CleanFollowVerdict>,
    follow_hard_false: HashMap<usize, u8>,
    handle_with_end: HashMap<usize, usize>,
    bind_eq_end: HashMap<usize, (usize, bool)>,
}

/// Per-pass memoization cache for `#_` discard-form skipping, `do |`
/// bar-block lookahead, balanced delimiter jumps, and `else if` header
/// following-`do` queries over a single raw source string (`Lexer` / REPL
/// `is_balanced_input`), guaranteeing strictly O(N) work with an iterative
/// explicit heap work-stack.
#[derive(Debug, Default)]
pub(crate) struct SrcLookaheadCache {
    discard_end: HashMap<usize, (usize, bool)>,
    next_is_bar: HashMap<usize, bool>,
    delim_end: HashMap<usize, usize>,
    do_block_end: HashMap<usize, Option<DoBlockInfo>>,
    following_do: HashMap<usize, bool>,
    follow_from_clean: HashMap<usize, CleanFollowVerdict>,
    follow_hard_false: HashMap<usize, u8>,
    handle_with_end: HashMap<usize, usize>,
    bind_eq_end: HashMap<usize, (usize, bool)>,
}

#[inline]
fn skip_tight_field_chain_in_tokens(tokens: &[Spanned<Token>], mut pos: usize) -> usize {
    while pos + 1 < tokens.len()
        && matches!(&tokens[pos].item, Token::Op(op, sp) if op == "." && sp.is_tight())
    {
        let valid_field = matches!(
            &tokens[pos + 1].item,
            Token::Iden(_) | Token::Label(_)
        ) || matches!(
            &tokens[pos + 1].item,
            Token::Lit(Lit::Integer(n)) if *n >= 0
        );
        if !valid_field {
            break;
        }
        pos += 2;
    }
    pos
}

#[inline]
fn clear_skip_curly_entry(group_stack: &mut [SkipGroup]) {
    if let Some(SkipGroup::Curly {
        ref mut at_entry_start,
        ref mut after_comma,
        ..
    }) = group_stack.last_mut()
    {
        *at_entry_start = false;
        *after_comma = false;
    }
}

#[inline]
fn group_top_tracker_mut(group_stack: &mut [SkipGroup]) -> Option<&mut DoEndElseTracker> {
    match group_stack.last_mut() {
        Some(SkipGroup::DoEnd { tracker, .. }) => Some(tracker),
        _ => None,
    }
}

enum TokScanMode {
    Discard {
        start_idx: usize,
        discard_stack: Vec<SkipDiscardFrame>,
    },
    DoBlock {
        after_do_idx: usize,
    },
}

enum PendingTokSub {
    Bar { do_pos: usize },
    GrammarCheck { do_pos: usize, next_is_bar: bool },
    Follow { do_pos: usize, next_is_bar: bool },
}

struct TokGroupScanFrame {
    mode: TokScanMode,
    pos: usize,
    group_stack: Vec<SkipGroup>,
    prev: SkipPrev,
    after_sep: bool,
    pending: Option<PendingTokSub>,
}

#[derive(Clone, Copy)]
enum TokFollowPhase {
    WaitBlockEnd,
    ScanAfter,
    WaitDiscard,
    WaitBar { do_pos: usize },
    WaitSkipDo {
        do_pos: usize,
        grammar_action: WaitGrammarAction,
    },
}

struct TokFollowFrame {
    after_do_idx: usize,
    phase: TokFollowPhase,
    pos: usize,
    owners: FollowOwnerState,
    prev: SkipPrev,
    prev_is_op: bool,
    after_sep: bool,
    after_op: bool,
    after_kw_cont: bool,
    visited_clean: Vec<CleanCheckpoint>,
    visited_suffix: Vec<SuffixCheckpoint>,
    saw_soft_stop: bool,
}

enum TokLookFrame {
    GroupScan(Box<TokGroupScanFrame>),
    BarQuery { start_idx: usize, pos: usize },
    FollowDo(Box<TokFollowFrame>),
}

enum TokLookVal {
    Discard(usize, bool),
    Bool(bool),
    DoEnd(Option<DoBlockInfo>),
}

enum TokStepAction {
    Push(TokLookFrame),
    Return(TokLookVal),
}

fn new_tok_discard_frame(discard_idx: usize) -> TokLookFrame {
    TokLookFrame::GroupScan(Box::new(TokGroupScanFrame {
        mode: TokScanMode::Discard {
            start_idx: discard_idx,
            discard_stack: vec![SkipDiscardFrame {
                start_idx: discard_idx,
                base_depth: 0,
                saved_prev: SkipPrev::None,
                saved_after_sep: false,
                saw_sep: false,
            }],
        },
        pos: discard_idx + 1,
        group_stack: Vec::new(),
        prev: SkipPrev::None,
        after_sep: false,
        pending: None,
    }))
}

fn new_tok_do_block_frame(after_do_idx: usize) -> TokLookFrame {
    TokLookFrame::GroupScan(Box::new(TokGroupScanFrame {
        mode: TokScanMode::DoBlock { after_do_idx },
        pos: after_do_idx,
        group_stack: vec![SkipGroup::DoEnd {
            after_do_idx,
            tracker: DoEndElseTracker::default(),
            grammar_track: GrammarBodyTrack::default(),
            prev_continues_nl: false,
            pending_nl: false,
        }],
        prev: SkipPrev::None,
        after_sep: false,
        pending: None,
    }))
}

fn new_tok_follow_frame(after_do_idx: usize) -> TokLookFrame {
    TokLookFrame::FollowDo(Box::new(TokFollowFrame {
        after_do_idx,
        phase: TokFollowPhase::WaitBlockEnd,
        pos: after_do_idx,
        owners: FollowOwnerState::default(),
        prev: SkipPrev::Other,
        prev_is_op: false,
        after_sep: false,
        after_op: false,
        after_kw_cont: false,
        visited_clean: Vec::new(),
        visited_suffix: Vec::new(),
        saw_soft_stop: false,
    }))
}

fn pop_tok_discard_frame(
    index_base: usize,
    cache: &mut TokenLookaheadCache,
    frame: &mut TokGroupScanFrame,
) -> Option<(usize, bool)> {
    let TokScanMode::Discard {
        ref mut discard_stack,
        ..
    } = frame.mode
    else {
        return None;
    };
    let done = discard_stack.pop()?;
    cache.discard_end.insert(
        index_base + done.start_idx,
        (index_base + frame.pos, done.saw_sep),
    );
    if let Some(parent) = discard_stack.last_mut() {
        if parent.base_depth == done.base_depth {
            parent.saw_sep |= done.saw_sep;
        } else if done.saw_sep {
            apply_tok_group_sep(&mut frame.group_stack, true);
        }
    }
    frame.prev = done.saved_prev;
    frame.after_sep = done.saved_after_sep;
    if discard_stack.is_empty() {
        Some((frame.pos, done.saw_sep))
    } else {
        None
    }
}

fn complete_one_tok_discard(
    tokens: &[Spanned<Token>],
    index_base: usize,
    cache: &mut TokenLookaheadCache,
    frame: &mut TokGroupScanFrame,
) -> Option<(usize, bool)> {
    frame.pos = skip_tight_field_chain_in_tokens(tokens, frame.pos);
    pop_tok_discard_frame(index_base, cache, frame)
}

fn step_tok_discard_base(
    tokens: &[Spanned<Token>],
    index_base: usize,
    cache: &mut TokenLookaheadCache,
    frame: &mut TokGroupScanFrame,
) -> Option<(usize, bool)> {
    if !matches!(frame.mode, TokScanMode::Discard { .. }) {
        return None;
    }
    let cur_pos = frame.pos;
    match &tokens[cur_pos].item {
        Token::Sep => {
            if let TokScanMode::Discard { discard_stack, .. } = &mut frame.mode {
                if let Some(top) = discard_stack.last_mut() {
                    top.saw_sep = true;
                }
            }
            frame.pos += 1;
        }
        Token::Discard => {
            if let Some(&(abs_end, saw_sep)) = cache.discard_end.get(&(index_base + cur_pos)) {
                if abs_end > index_base + cur_pos {
                    if saw_sep {
                        if let TokScanMode::Discard { discard_stack, .. } = &mut frame.mode {
                            if let Some(top) = discard_stack.last_mut() {
                                top.saw_sep = true;
                            }
                        }
                    }
                    frame.pos = abs_end - index_base;
                    return None;
                }
            }
            let base_depth = frame.group_stack.len();
            if let TokScanMode::Discard { discard_stack, .. } = &mut frame.mode {
                let (saved_prev, saved_after_sep) = discard_stack
                    .last()
                    .map_or((frame.prev, frame.after_sep), |d| {
                        (d.saved_prev, d.saved_after_sep)
                    });
                discard_stack.push(SkipDiscardFrame {
                    start_idx: cur_pos,
                    base_depth,
                    saved_prev,
                    saved_after_sep,
                    saw_sep: false,
                });
            }
            frame.pos += 1;
        }
        Token::Close(_) | Token::Semi => {
            return pop_tok_discard_frame(index_base, cache, frame);
        }
        Token::Iden(s) if s == "end" => {
            return pop_tok_discard_frame(index_base, cache, frame);
        }
        Token::Open(delim) => {
            if *delim == Delim::DoEnd {
                if let Some(&cached) = cache.do_block_end.get(&(index_base + cur_pos + 1)) {
                    frame.pos = cached.map_or(tokens.len(), |info| info.end - index_base);
                    return complete_one_tok_discard(tokens, index_base, cache, frame);
                }
                frame.group_stack.push(SkipGroup::DoEnd {
                    after_do_idx: cur_pos + 1,
                    tracker: DoEndElseTracker::default(),
                    grammar_track: GrammarBodyTrack::default(),
                    prev_continues_nl: false,
                    pending_nl: false,
                });
            } else if let Some(&abs_end) = cache.delim_end.get(&(index_base + cur_pos)) {
                if abs_end > index_base + cur_pos {
                    frame.pos = abs_end - index_base;
                    return complete_one_tok_discard(tokens, index_base, cache, frame);
                }
                push_tok_open_group(&mut frame.group_stack, delim, cur_pos, false);
            } else {
                push_tok_open_group(&mut frame.group_stack, delim, cur_pos, false);
            }
            frame.prev = SkipPrev::None;
            frame.after_sep = false;
            frame.pos += 1;
        }
        Token::Iden(s) if s == "do" => {
            if let Some(&cached) = cache.do_block_end.get(&(index_base + cur_pos + 1)) {
                frame.pos = cached.map_or(tokens.len(), |info| info.end - index_base);
                return complete_one_tok_discard(tokens, index_base, cache, frame);
            }
            frame.group_stack.push(SkipGroup::DoEnd {
                after_do_idx: cur_pos + 1,
                tracker: DoEndElseTracker::default(),
                grammar_track: GrammarBodyTrack::default(),
                prev_continues_nl: false,
                pending_nl: false,
            });
            frame.prev = SkipPrev::None;
            frame.after_sep = false;
            frame.pos += 1;
        }
        Token::Op(op, spacing)
            if (matches!(op.as_str(), "-" | "+" | "." | "..") && spacing.is_prefix())
                || op == "@" =>
        {
            if op == "." {
                frame.pos += 1;
                let valid_field = tokens.get(frame.pos).is_some_and(|t| {
                    matches!(&t.item, Token::Iden(_) | Token::Label(_))
                        || matches!(&t.item, Token::Lit(Lit::Integer(n)) if *n >= 0)
                });
                if !valid_field {
                    return pop_tok_discard_frame(index_base, cache, frame);
                }
                frame.pos += 1;
                return complete_one_tok_discard(tokens, index_base, cache, frame);
            } else if op == "@"
                && matches!(
                    tokens.get(cur_pos + 1).map(|t| &t.item),
                    Some(Token::Iden(s)) if s == "pub"
                )
            {
                frame.pos += 2;
                if matches!(
                    tokens.get(frame.pos).map(|t| &t.item),
                    Some(Token::Open(Delim::Curly))
                ) {
                    if let Some(&abs_end) = cache.delim_end.get(&(index_base + frame.pos)) {
                        if abs_end > index_base + frame.pos {
                            frame.pos = abs_end - index_base;
                            return complete_one_tok_discard(tokens, index_base, cache, frame);
                        }
                    }
                    let open_idx = frame.pos;
                    frame.group_stack.push(SkipGroup::Curly {
                        open_idx,
                        is_nominal: false,
                        at_entry_start: true,
                        after_comma: false,
                    });
                    frame.prev = SkipPrev::None;
                    frame.after_sep = false;
                    frame.pos += 1;
                }
            } else {
                frame.pos += 1;
            }
        }
        Token::Label(_)
            if matches!(
                tokens.get(cur_pos + 1).map(|t| &t.item),
                Some(Token::Open(Delim::Curly))
            ) =>
        {
            let open_idx = cur_pos + 1;
            if let Some(&abs_end) = cache.delim_end.get(&(index_base + open_idx)) {
                if abs_end > index_base + open_idx {
                    frame.pos = abs_end - index_base;
                    return complete_one_tok_discard(tokens, index_base, cache, frame);
                }
            }
            frame.group_stack.push(SkipGroup::Curly {
                open_idx,
                is_nominal: true,
                at_entry_start: true,
                after_comma: false,
            });
            frame.prev = SkipPrev::None;
            frame.after_sep = false;
            frame.pos = open_idx + 1;
        }
        _ => {
            frame.pos += 1;
            if let Some(done) = complete_one_tok_discard(tokens, index_base, cache, frame) {
                return Some(done);
            }
        }
    }
    None
}

#[inline]
fn tok_do_flush_pending_nl(group_stack: &mut [SkipGroup], splits_stmt: bool) {
    if let Some(SkipGroup::DoEnd {
        grammar_track,
        pending_nl,
        ..
    }) = group_stack.last_mut()
    {
        if *pending_nl {
            if splits_stmt {
                grammar_track.on_stmt_sep();
            }
            *pending_nl = false;
        }
    }
}

#[inline]
fn tok_do_on_nested_group_complete(group_stack: &mut [SkipGroup]) {
    if let Some(SkipGroup::DoEnd {
        tracker,
        grammar_track,
        prev_continues_nl,
        pending_nl,
        ..
    }) = group_stack.last_mut()
    {
        if *pending_nl {
            grammar_track.on_stmt_sep();
            *pending_nl = false;
        }
        *prev_continues_nl = false;
        tracker.on_nested_group_complete();
        grammar_track.on_other_token();
    }
}

#[inline]
fn tok_do_on_word(
    group_stack: &mut [SkipGroup],
    word: &str,
    prev_is_dot: bool,
    next_is_field_op: bool,
    allow_else_and_cont: bool,
) {
    if let Some(SkipGroup::DoEnd {
        tracker,
        grammar_track,
        prev_continues_nl,
        pending_nl,
        ..
    }) = group_stack.last_mut()
    {
        let is_cont_head = allow_else_and_cont
            && !prev_is_dot
            && !next_is_field_op
            && matches!(word, "and" | "or" | "mod" | "rem" | "with");
        if *pending_nl {
            if !is_cont_head {
                grammar_track.on_stmt_sep();
            }
            *pending_nl = false;
        }
        if allow_else_and_cont && word == "else" && !prev_is_dot && !next_is_field_op {
            grammar_track.on_else();
        } else {
            grammar_track.on_other_token();
        }
        *prev_continues_nl = allow_else_and_cont
            && !prev_is_dot
            && !next_is_field_op
            && matches!(word, "if" | "and" | "or" | "mod" | "rem" | "with");
        tracker.on_word(word, prev_is_dot, next_is_field_op);
    }
}

#[inline]
fn tok_do_on_op(group_stack: &mut [SkipGroup], op: &str, spacing: OpSpacing) {
    if let Some(SkipGroup::DoEnd {
        tracker,
        grammar_track,
        prev_continues_nl,
        pending_nl,
        ..
    }) = group_stack.last_mut()
    {
        let is_attached_unary = matches!(op, "-" | "+" | ".") && spacing.is_prefix();
        let breaks_nl =
            matches!(op, "@" | "$" | "..$" | "$$" | ".." | "->") || is_attached_unary;
        if *pending_nl {
            if breaks_nl {
                grammar_track.on_stmt_sep();
            }
            *pending_nl = false;
        }
        *prev_continues_nl = true;
        tracker.on_op_with_spacing(op, spacing);
        grammar_track.on_op(op);
    }
}

#[inline]
fn push_tok_open_group(
    group_stack: &mut Vec<SkipGroup>,
    delim: &Delim,
    open_idx: usize,
    is_nominal: bool,
) {
    match delim {
        Delim::DoEnd => group_stack.push(SkipGroup::DoEnd {
            after_do_idx: open_idx + 1,
            tracker: DoEndElseTracker::default(),
            grammar_track: GrammarBodyTrack::default(),
            prev_continues_nl: false,
            pending_nl: false,
        }),
        Delim::Curly => group_stack.push(SkipGroup::Curly {
            open_idx,
            is_nominal,
            at_entry_start: true,
            after_comma: false,
        }),
        other => group_stack.push(SkipGroup::Other {
            open_idx,
            delim: other.clone(),
        }),
    }
}

fn finish_tok_group_pop(
    tokens: &[Spanned<Token>],
    index_base: usize,
    cache: &mut TokenLookaheadCache,
    frame: &mut TokGroupScanFrame,
    popped: SkipGroup,
) -> Option<TokLookVal> {
    match popped {
        SkipGroup::DoEnd {
            after_do_idx,
            grammar_track,
            ..
        } => {
            let abs_info = grammar_track.into_info(index_base + frame.pos);
            cache
                .do_block_end
                .insert(index_base + after_do_idx, Some(abs_info));
            if matches!(frame.mode, TokScanMode::DoBlock { .. }) && frame.group_stack.is_empty() {
                return Some(TokLookVal::DoEnd(Some(DoBlockInfo {
                    end: frame.pos,
                    ..abs_info
                })));
            }
        }
        SkipGroup::Curly { open_idx, .. } | SkipGroup::Other { open_idx, .. } => {
            cache
                .delim_end
                .insert(index_base + open_idx, index_base + frame.pos);
        }
    }
    let at_discard_base = match &frame.mode {
        TokScanMode::Discard { discard_stack, .. } => discard_stack
            .last()
            .is_some_and(|d| d.base_depth == frame.group_stack.len()),
        TokScanMode::DoBlock { .. } => false,
    };
    if at_discard_base {
        if let Some((end_pos, saw_sep)) =
            complete_one_tok_discard(tokens, index_base, cache, frame)
        {
            return Some(TokLookVal::Discard(end_pos, saw_sep));
        }
        return None;
    }
    tok_do_on_nested_group_complete(&mut frame.group_stack);
    frame.prev = SkipPrev::Other;
    frame.after_sep = false;
    None
}

fn apply_tok_do_decision(
    tokens: &[Spanned<Token>],
    index_base: usize,
    cache: &mut TokenLookaheadCache,
    frame: &mut TokGroupScanFrame,
    do_pos: usize,
    next_is_bar: bool,
    has_following_do: bool,
) -> Option<TokLookVal> {
    let is_chain = group_top_tracker_mut(&mut frame.group_stack)
        .is_some_and(|tr| tr.on_do_with_lookahead(next_is_bar, has_following_do));
    let after_do = do_pos + 1;
    if is_chain {
        if let Some(&cached) = cache.do_block_end.get(&(index_base + after_do)) {
            match cached {
                Some(info) => {
                    frame.pos = info.end - index_base;
                    if let Some(mut popped) = frame.group_stack.pop() {
                        if let SkipGroup::DoEnd {
                            ref mut grammar_track,
                            ..
                        } = popped
                        {
                            grammar_track.has_top_level_else |= info.has_else;
                        }
                        if let Some(val) =
                            finish_tok_group_pop(tokens, index_base, cache, frame, popped)
                        {
                            return Some(val);
                        }
                    }
                    return None;
                }
                None => {
                    frame.pos = tokens.len();
                    return None;
                }
            }
        }
        if let Some(SkipGroup::DoEnd {
            prev_continues_nl,
            pending_nl,
            ..
        }) = frame.group_stack.last_mut()
        {
            *prev_continues_nl = false;
            *pending_nl = false;
        }
        frame.prev = SkipPrev::None;
        frame.after_sep = false;
        frame.pos = after_do;
        return None;
    }
    clear_skip_curly_entry(&mut frame.group_stack);
    tok_do_flush_pending_nl(&mut frame.group_stack, true);
    if let Some(&cached) = cache.do_block_end.get(&(index_base + after_do)) {
        match cached {
            Some(info) => {
                frame.pos = info.end - index_base;
                tok_do_on_nested_group_complete(&mut frame.group_stack);
                frame.prev = SkipPrev::Other;
                frame.after_sep = false;
                return None;
            }
            None => {
                frame.pos = tokens.len();
                return None;
            }
        }
    }
    frame.group_stack.push(SkipGroup::DoEnd {
        after_do_idx: after_do,
        tracker: DoEndElseTracker::default(),
        grammar_track: GrammarBodyTrack::default(),
        prev_continues_nl: false,
        pending_nl: false,
    });
    frame.prev = SkipPrev::None;
    frame.after_sep = false;
    frame.pos = after_do;
    None
}

fn step_tok_do_after_grammar(
    tokens: &[Spanned<Token>],
    index_base: usize,
    cache: &mut TokenLookaheadCache,
    frame: &mut TokGroupScanFrame,
    do_pos: usize,
    next_is_bar: bool,
) -> Option<TokStepAction> {
    let needs_follow = group_top_tracker_mut(&mut frame.group_stack)
        .is_some_and(|tr| tr.needs_following_do_lookahead(next_is_bar));
    let has_follow = if needs_follow {
        if let Some(&cached) = cache.following_do.get(&(index_base + do_pos + 1)) {
            cached
        } else {
            frame.pending = Some(PendingTokSub::Follow {
                do_pos,
                next_is_bar,
            });
            return Some(TokStepAction::Push(new_tok_follow_frame(do_pos + 1)));
        }
    } else {
        false
    };
    apply_tok_do_decision(
        tokens,
        index_base,
        cache,
        frame,
        do_pos,
        next_is_bar,
        has_follow,
    )
    .map(TokStepAction::Return)
}

fn step_tok_do_after_bar(
    tokens: &[Spanned<Token>],
    index_base: usize,
    cache: &mut TokenLookaheadCache,
    frame: &mut TokGroupScanFrame,
    do_pos: usize,
    next_is_bar: bool,
) -> Option<TokStepAction> {
    let needs_info = group_top_tracker_mut(&mut frame.group_stack)
        .is_some_and(|tr| tr.needs_block_info_check(next_is_bar));
    if needs_info {
        if let Some(&cached) = cache.do_block_end.get(&(index_base + do_pos + 1)) {
            let (has_else, elig, can_be_arms) = cached.map_or((false, true, false), |info| {
                (info.has_else, info.eligible_grammar, info.can_be_arms)
            });
            if let Some(tr) = group_top_tracker_mut(&mut frame.group_stack) {
                tr.apply_block_info_check(has_else, elig, can_be_arms);
            }
        } else {
            frame.pending = Some(PendingTokSub::GrammarCheck {
                do_pos,
                next_is_bar,
            });
            return Some(TokStepAction::Push(new_tok_do_block_frame(do_pos + 1)));
        }
    }
    step_tok_do_after_grammar(tokens, index_base, cache, frame, do_pos, next_is_bar)
}

fn apply_tok_group_sep(group_stack: &mut [SkipGroup], is_discard_sep: bool) {
    match group_stack.last_mut() {
        Some(SkipGroup::DoEnd {
            tracker,
            prev_continues_nl,
            pending_nl,
            ..
        }) => {
            tracker.on_sep();
            if !is_discard_sep && !*prev_continues_nl {
                *pending_nl = true;
            }
        }
        Some(SkipGroup::Curly {
            ref mut at_entry_start,
            ref mut after_comma,
            ..
        }) => {
            *at_entry_start = true;
            *after_comma = false;
        }
        _ => {}
    }
}

fn finish_tok_group_eof(
    tokens_len: usize,
    index_base: usize,
    cache: &mut TokenLookaheadCache,
    frame: &mut TokGroupScanFrame,
) -> TokStepAction {
    for g in frame.group_stack.drain(..) {
        match g {
            SkipGroup::DoEnd { after_do_idx, .. } => {
                cache.do_block_end.insert(index_base + after_do_idx, None);
            }
            SkipGroup::Curly { open_idx, .. } | SkipGroup::Other { open_idx, .. } => {
                cache
                    .delim_end
                    .insert(index_base + open_idx, index_base + tokens_len);
            }
        }
    }
    match &mut frame.mode {
        TokScanMode::Discard {
            start_idx,
            discard_stack,
        } => {
            let mut final_saw_sep = false;
            while let Some(done) = discard_stack.pop() {
                cache.discard_end.insert(
                    index_base + done.start_idx,
                    (index_base + frame.pos, done.saw_sep),
                );
                if let Some(parent) = discard_stack.last_mut() {
                    if parent.base_depth == done.base_depth {
                        parent.saw_sep |= done.saw_sep;
                    }
                } else {
                    final_saw_sep = done.saw_sep;
                }
            }
            cache
                .discard_end
                .entry(index_base + *start_idx)
                .or_insert((index_base + frame.pos, final_saw_sep));
            TokStepAction::Return(TokLookVal::Discard(frame.pos, final_saw_sep))
        }
        TokScanMode::DoBlock { after_do_idx } => {
            cache.do_block_end.insert(index_base + *after_do_idx, None);
            TokStepAction::Return(TokLookVal::DoEnd(None))
        }
    }
}

fn step_tok_group_scan(
    tokens: &[Spanned<Token>],
    index_base: usize,
    cache: &mut TokenLookaheadCache,
    frame: &mut TokGroupScanFrame,
    mut resumed: Option<TokLookVal>,
) -> TokStepAction {
    if let Some(pending) = frame.pending.take() {
        let val = resumed.take().expect("resumed value for pending sub-query");
        let pending_act = match pending {
            PendingTokSub::Bar { do_pos } => {
                let TokLookVal::Bool(next_is_bar) = val else {
                    unreachable!();
                };
                step_tok_do_after_bar(tokens, index_base, cache, frame, do_pos, next_is_bar)
            }
            PendingTokSub::GrammarCheck {
                do_pos,
                next_is_bar,
            } => {
                let TokLookVal::DoEnd(info) = val else {
                    unreachable!();
                };
                let (has_else, elig, can_be_arms) = info.map_or((false, true, false), |bi| {
                    (bi.has_else, bi.eligible_grammar, bi.can_be_arms)
                });
                if let Some(tr) = group_top_tracker_mut(&mut frame.group_stack) {
                    tr.apply_block_info_check(has_else, elig, can_be_arms);
                }
                step_tok_do_after_grammar(tokens, index_base, cache, frame, do_pos, next_is_bar)
            }
            PendingTokSub::Follow {
                do_pos,
                next_is_bar,
            } => {
                let TokLookVal::Bool(has_follow) = val else {
                    unreachable!();
                };
                apply_tok_do_decision(
                    tokens,
                    index_base,
                    cache,
                    frame,
                    do_pos,
                    next_is_bar,
                    has_follow,
                )
                .map(TokStepAction::Return)
            }
        };
        if let Some(act) = pending_act {
            return act;
        }
    } else if let Some(TokLookVal::Discard(next_pos, saw_sep)) = resumed.take() {
        if saw_sep {
            apply_tok_group_sep(&mut frame.group_stack, true);
        }
        frame.pos = if next_pos > frame.pos {
            next_pos
        } else {
            frame.pos + 1
        };
    }

    while frame.pos < tokens.len() {
        let at_discard_base = match &frame.mode {
            TokScanMode::Discard { discard_stack, .. } => discard_stack
                .last()
                .is_some_and(|d| d.base_depth == frame.group_stack.len()),
            TokScanMode::DoBlock { .. } => false,
        };
        if at_discard_base {
            if let Some((end_pos, saw_sep)) =
                step_tok_discard_base(tokens, index_base, cache, frame)
            {
                return TokStepAction::Return(TokLookVal::Discard(end_pos, saw_sep));
            }
            continue;
        }

        let pos = frame.pos;
        let next = tokens.get(pos + 1).map(|t| &t.item);
        match &tokens[pos].item {
            Token::Discard => {
                if let Some(&(abs_end, saw_sep)) = cache.discard_end.get(&(index_base + pos)) {
                    if abs_end > index_base + pos {
                        if saw_sep {
                            apply_tok_group_sep(&mut frame.group_stack, true);
                        }
                        frame.pos = abs_end - index_base;
                        continue;
                    }
                }
                match &mut frame.mode {
                    TokScanMode::Discard { discard_stack, .. } => {
                        discard_stack.push(SkipDiscardFrame {
                            start_idx: pos,
                            base_depth: frame.group_stack.len(),
                            saved_prev: frame.prev,
                            saved_after_sep: frame.after_sep,
                            saw_sep: false,
                        });
                        frame.pos += 1;
                    }
                    TokScanMode::DoBlock { .. } => {
                        return TokStepAction::Push(new_tok_discard_frame(pos));
                    }
                }
            }
            Token::Sep => {
                apply_tok_group_sep(&mut frame.group_stack, false);
                frame.after_sep = true;
                frame.pos += 1;
            }
            Token::Semi => {
                if let Some(SkipGroup::DoEnd {
                    tracker,
                    grammar_track,
                    prev_continues_nl,
                    pending_nl,
                    ..
                }) = frame.group_stack.last_mut()
                {
                    tracker.on_semi();
                    grammar_track.on_stmt_sep();
                    *prev_continues_nl = false;
                    *pending_nl = false;
                }
                frame.prev = SkipPrev::None;
                frame.after_sep = false;
                frame.pos += 1;
            }
            Token::Open(delim) => {
                if *delim == Delim::DoEnd {
                    if let Some(&cached) = cache.do_block_end.get(&(index_base + pos + 1)) {
                        match cached {
                            Some(info) => {
                                clear_skip_curly_entry(&mut frame.group_stack);
                                tok_do_on_nested_group_complete(&mut frame.group_stack);
                                frame.prev = SkipPrev::Other;
                                frame.after_sep = false;
                                frame.pos = info.end - index_base;
                                continue;
                            }
                            None => {
                                frame.pos = tokens.len();
                                break;
                            }
                        }
                    }
                } else if let Some(&abs_end) = cache.delim_end.get(&(index_base + pos)) {
                    if abs_end > index_base + pos {
                        clear_skip_curly_entry(&mut frame.group_stack);
                        tok_do_on_nested_group_complete(&mut frame.group_stack);
                        frame.prev = SkipPrev::Other;
                        frame.after_sep = false;
                        frame.pos = abs_end - index_base;
                        continue;
                    }
                }
                let in_flat_group = matches!(
                    frame.group_stack.last(),
                    Some(SkipGroup::Other {
                        delim: Delim::Paren | Delim::FnParen | Delim::Square,
                        ..
                    })
                );
                let is_nom = *delim == Delim::Curly
                    && frame.prev == SkipPrev::Label
                    && (!frame.after_sep || in_flat_group);
                clear_skip_curly_entry(&mut frame.group_stack);
                tok_do_flush_pending_nl(&mut frame.group_stack, true);
                push_tok_open_group(&mut frame.group_stack, delim, pos, is_nom);
                frame.prev = SkipPrev::None;
                frame.after_sep = false;
                frame.pos += 1;
            }
            Token::Close(delim) => {
                let matches_top = match (frame.group_stack.last(), delim) {
                    (Some(SkipGroup::DoEnd { .. }), Delim::DoEnd) => true,
                    (Some(SkipGroup::Curly { .. }), Delim::Curly) => true,
                    (Some(SkipGroup::Other { delim: Delim::Set, .. }), Delim::Curly) => true,
                    (Some(SkipGroup::Other { delim: Delim::FnParen, .. }), Delim::Paren) => true,
                    (Some(SkipGroup::Other { delim: d, .. }), c) => d == c,
                    _ => false,
                };
                frame.pos += 1;
                if matches_top {
                    let popped = frame.group_stack.pop().unwrap();
                    if let Some(done) =
                        finish_tok_group_pop(tokens, index_base, cache, frame, popped)
                    {
                        return TokStepAction::Return(done);
                    }
                } else {
                    frame.prev = SkipPrev::Other;
                    frame.after_sep = false;
                }
            }
            Token::Iden(s) if s == "do" || s == "end" => {
                let is_do = s == "do";
                let next_is_eq = matches!(next, Some(Token::Op(op, _)) if op == "=");
                let next_is_colon = matches!(next, Some(Token::Op(op, _)) if op == "::");
                let before_comma = matches!(next, Some(Token::Op(op, _)) if op == ",");
                let next_is_field_op = next_is_eq || next_is_colon;
                let after_rule_kw = frame.prev == SkipPrev::RuleKw
                    && (matches!(next, Some(Token::Open(Delim::Curly)))
                        || matches!(
                            next,
                            Some(Token::Lit(Lit::Regex(rx))) if rx.grammar_origin().is_some()
                        ));
                let curly_exempt = match frame.group_stack.last() {
                    Some(&SkipGroup::Curly {
                        is_nominal,
                        at_entry_start,
                        after_comma,
                        ..
                    }) => {
                        let next_is_close_curly = matches!(next, Some(Token::Close(Delim::Curly)));
                        let next_sep_then_close = matches!(next, Some(Token::Sep))
                            && tokens
                                .get(pos + 2..)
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
                let is_exempt =
                    frame.prev == SkipPrev::Dot || after_rule_kw || next_is_eq || curly_exempt;
                if !is_exempt {
                    if is_do {
                        let needs_bar = group_top_tracker_mut(&mut frame.group_stack)
                            .is_some_and(|tr| tr.needs_do_bar_lookahead());
                        let next_is_bar = if needs_bar {
                            if let Some(&cached) = cache.next_is_bar.get(&(index_base + pos + 1)) {
                                cached
                            } else {
                                frame.pending = Some(PendingTokSub::Bar { do_pos: pos });
                                return TokStepAction::Push(TokLookFrame::BarQuery {
                                    start_idx: pos + 1,
                                    pos: pos + 1,
                                });
                            }
                        } else {
                            false
                        };
                        if let Some(act) =
                            step_tok_do_after_bar(tokens, index_base, cache, frame, pos, next_is_bar)
                        {
                            return act;
                        }
                    } else {
                        frame.pos += 1;
                        if matches!(frame.group_stack.last(), Some(SkipGroup::DoEnd { .. })) {
                            let popped = frame.group_stack.pop().unwrap();
                            if let Some(done) =
                                finish_tok_group_pop(tokens, index_base, cache, frame, popped)
                            {
                                return TokStepAction::Return(done);
                            }
                        } else {
                            frame.prev = SkipPrev::Other;
                            frame.after_sep = false;
                        }
                    }
                } else {
                    clear_skip_curly_entry(&mut frame.group_stack);
                    tok_do_on_word(
                        &mut frame.group_stack,
                        s,
                        frame.prev == SkipPrev::Dot,
                        next_is_field_op,
                        false,
                    );
                    frame.prev = SkipPrev::Other;
                    frame.after_sep = false;
                    frame.pos += 1;
                }
            }
            Token::Iden(s) => {
                clear_skip_curly_entry(&mut frame.group_stack);
                let next_is_field_op =
                    matches!(next, Some(Token::Op(op, _)) if op == "=" || op == "::");
                tok_do_on_word(
                    &mut frame.group_stack,
                    s,
                    frame.prev == SkipPrev::Dot,
                    next_is_field_op,
                    true,
                );
                frame.prev = if frame.prev != SkipPrev::Dot
                    && matches!(s.as_str(), "token" | "rule" | "regex")
                {
                    SkipPrev::RuleKw
                } else {
                    SkipPrev::Other
                };
                frame.after_sep = false;
                frame.pos += 1;
            }
            Token::Op(op, spacing) => {
                if let Some(SkipGroup::Curly {
                    ref mut at_entry_start,
                    ref mut after_comma,
                    ..
                }) = frame.group_stack.last_mut()
                {
                    if op == "," {
                        *at_entry_start = true;
                        *after_comma = true;
                    } else {
                        *at_entry_start = false;
                        *after_comma = false;
                    }
                }
                tok_do_on_op(&mut frame.group_stack, op, *spacing);
                frame.prev = if op == "." {
                    SkipPrev::Dot
                } else {
                    SkipPrev::Other
                };
                frame.after_sep = false;
                frame.pos += 1;
            }
            Token::Label(_) => {
                clear_skip_curly_entry(&mut frame.group_stack);
                if let Some(SkipGroup::DoEnd {
                    tracker,
                    grammar_track,
                    prev_continues_nl,
                    pending_nl,
                    ..
                }) = frame.group_stack.last_mut()
                {
                    if *pending_nl {
                        grammar_track.on_stmt_sep();
                        *pending_nl = false;
                    }
                    *prev_continues_nl = false;
                    tracker.on_atom();
                    grammar_track.on_other_token();
                }
                frame.prev = SkipPrev::Label;
                frame.after_sep = false;
                frame.pos += 1;
            }
            Token::Lit(_) | Token::Placeholder(_) => {
                clear_skip_curly_entry(&mut frame.group_stack);
                tok_do_on_nested_group_complete(&mut frame.group_stack);
                frame.prev = SkipPrev::Other;
                frame.after_sep = false;
                frame.pos += 1;
            }
        }
    }

    finish_tok_group_eof(tokens.len(), index_base, cache, frame)
}

fn step_tok_bar_query(
    tokens: &[Spanned<Token>],
    index_base: usize,
    cache: &mut TokenLookaheadCache,
    start_idx: usize,
    pos: &mut usize,
    resumed: Option<TokLookVal>,
) -> TokStepAction {
    if let Some(TokLookVal::Discard(next_pos, _)) = resumed {
        if next_pos <= *pos {
            cache.next_is_bar.insert(index_base + start_idx, false);
            return TokStepAction::Return(TokLookVal::Bool(false));
        }
        *pos = next_pos;
    }
    while *pos < tokens.len() {
        match &tokens[*pos].item {
            Token::Sep => *pos += 1,
            Token::Discard => {
                if let Some(&(abs_end, _)) = cache.discard_end.get(&(index_base + *pos)) {
                    if abs_end <= index_base + *pos {
                        cache.next_is_bar.insert(index_base + start_idx, false);
                        return TokStepAction::Return(TokLookVal::Bool(false));
                    }
                    *pos = abs_end - index_base;
                    continue;
                }
                return TokStepAction::Push(new_tok_discard_frame(*pos));
            }
            Token::Op(op, _) => {
                let res = op == "|";
                cache.next_is_bar.insert(index_base + start_idx, res);
                return TokStepAction::Return(TokLookVal::Bool(res));
            }
            _ => {
                cache.next_is_bar.insert(index_base + start_idx, false);
                return TokStepAction::Return(TokLookVal::Bool(false));
            }
        }
    }
    cache.next_is_bar.insert(index_base + start_idx, false);
    TokStepAction::Return(TokLookVal::Bool(false))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum FollowDoAction {
    ReturnTrue,
    SkipBlock,
    SkipGrammarReplay,
    SkipGrammarTentative(usize),
    ReturnTrueIfIneligibleGrammar,
    WaitElseCheck,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum WaitGrammarAction {
    None,
    ReplayIfIneligible,
    UndoTentativeAndReplay(usize),
    ReturnTrueIfIneligible,
    ReplayWithElse,
}

impl WaitGrammarAction {
    #[inline]
    pub(crate) fn from_follow_action(action: FollowDoAction) -> Self {
        match action {
            FollowDoAction::SkipGrammarTentative(a) => Self::UndoTentativeAndReplay(a),
            FollowDoAction::SkipGrammarReplay => Self::ReplayIfIneligible,
            FollowDoAction::ReturnTrueIfIneligibleGrammar => Self::ReturnTrueIfIneligible,
            FollowDoAction::WaitElseCheck => Self::ReplayWithElse,
            _ => Self::None,
        }
    }

    /// Applies the deferred grammar-eligibility, top-level-`else`, and
    /// `can_be_arms` decision once `DoBlockInfo` is known. Returns `true`
    /// when the enclosing `FollowingDoQuery` must immediately return `true`.
    #[inline]
    pub(crate) fn apply(self, owners: &mut FollowOwnerState, info: DoBlockInfo) -> bool {
        match self {
            Self::None => false,
            Self::ReturnTrueIfIneligible => !info.eligible_grammar,
            Self::UndoTentativeAndReplay(a) => {
                if !info.eligible_grammar {
                    owners.undo_grammar_tentative(a);
                    return follow_owners_on_do_with_info(
                        owners,
                        false,
                        false,
                        info.has_else,
                        info.can_be_arms,
                    ) == FollowDoAction::ReturnTrue;
                }
                false
            }
            Self::ReplayIfIneligible => {
                if !info.eligible_grammar {
                    return follow_owners_on_do_with_info(
                        owners,
                        false,
                        false,
                        info.has_else,
                        info.can_be_arms,
                    ) == FollowDoAction::ReturnTrue;
                }
                false
            }
            Self::ReplayWithElse => {
                follow_owners_on_do_with_info(
                    owners,
                    false,
                    false,
                    info.has_else,
                    info.can_be_arms,
                ) == FollowDoAction::ReturnTrue
            }
        }
    }
}

pub(crate) const HF_NO_SPECIAL: u8 = 1 << 0;
pub(crate) const HF_ALLOW_HANDLE: u8 = 1 << 1;
pub(crate) const HF_ALLOW_BIND: u8 = 1 << 2;
pub(crate) const HF_ALLOW_BIND_H: u8 = 1 << 3;
pub(crate) const HF_TOP_BIND: u8 = 1 << 4;
pub(crate) const HF_TOP_BIND_H: u8 = 1 << 5;

/// Sound depth-scoped memoization verdict for clean tentative-only checkpoints
/// in `FollowingDoQuery` scans across `TokenLookahead`, `SrcLookahead`, and
/// `format.rs::RawLookaheadCtx`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CleanFollowVerdict {
    /// Any clean tentative-only stack at `key` reaches `false`
    /// without encountering an unhandled bar-headed `do`.
    FalseAll,
    /// Any clean tentative-only stack with `!has_exposed_bar()` reaches `false`;
    /// stacks with `has_exposed_bar()` reach the first unhandled bar-headed `do`
    /// at `bar_do_pos` before any unhandled non-bar `do`.
    FalseNoBar { bar_do_pos: usize },
    /// Any clean tentative-only stack at `key` reaches `true`
    /// without encountering an unhandled bar-headed `do`.
    TrueAll,
    /// Any clean tentative-only stack with `!has_exposed_bar()` reaches `true`;
    /// stacks with `has_exposed_bar()` reach the first unhandled bar-headed `do`
    /// at `bar_do_pos` before any unhandled non-bar `do`.
    TrueNoBar { bar_do_pos: usize },
    /// Starting from a clean stack reaches its first unhandled non-bar `do` at
    /// `do_pos`. When `bar_do_pos` is `Some(bpos)`, an unhandled bar-headed `do`
    /// appeared before `do_pos`, so callers with `has_exposed_bar()` jump to
    /// `bpos` instead.
    TrueAtDo {
        do_pos: usize,
        bar_do_pos: Option<usize>,
    },
    /// First unhandled bar-headed `do` from a clean stack occurs at this
    /// position (with no earlier unhandled non-bar `do`); callers with
    /// `has_exposed_bar()` jump directly to it.
    BarDoAt(usize),
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct CleanCheckpoint {
    pub(crate) key: usize,
    pub(crate) depth: usize,
    pub(crate) first_bar_do_pos: Option<usize>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CleanProbeAction {
    Continue,
    Return(bool, Option<usize>),
    JumpToDo(usize),
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct SuffixCheckpoint {
    pub(crate) key: usize,
    pub(crate) depth: usize,
    min_eq_depth: usize,
    min_if_depth: usize,
    min_bar_do_depth: usize,
    saw_with: bool,
}

#[inline]
fn is_non_tent_req_owner(owner: &InnerDoOwner) -> bool {
    match *owner {
        InnerDoOwner::ActionsHeader(
            ActionsHdrPhase::ExpectName
                | ActionsHdrPhase::ExpectFor
                | ActionsHdrPhase::ExpectTarget,
        ) => false,
        InnerDoOwner::ExpectDo {
            needs_expr: true,
            bar_mode: BarBodyMode::Require { tentative_bar, .. },
            ..
        } if tentative_bar > 0 => false,
        _ => true,
    }
}

#[derive(Debug, Clone, Default)]
struct FollowAuxIndices {
    handle_before_with: Vec<(usize, Option<usize>)>,
    bind_before_eq: Vec<(usize, Option<usize>, usize)>,
    tentative_disallow: BTreeSet<usize>,
    tentative_require: BTreeSet<usize>,
    tentative_optional: BTreeSet<usize>,
    non_tent_req_indices: BTreeSet<usize>,
    bar_indices: Vec<usize>,
    non_bar_indices: Vec<usize>,
}

#[derive(Debug, Clone)]
pub(crate) struct FollowOwnerState {
    pub(crate) inner: Vec<InnerDoOwner>,
    unsat_indices: Vec<usize>,
    aux: Option<Box<FollowAuxIndices>>,
    min_touched_depth: usize,
    clean_min_touched: usize,
    clean_unhandled_bar_do: bool,
    clean_first_bar_do: Option<usize>,
    pending_min_eq_depth: usize,
    pending_min_if_depth: usize,
    pending_min_bar_do_depth: usize,
    pending_saw_with: bool,
    unmatched_with_count: usize,
    prev_was_cond: bool,
}

impl Default for FollowOwnerState {
    #[inline]
    fn default() -> Self {
        Self {
            inner: Vec::new(),
            unsat_indices: Vec::new(),
            aux: None,
            min_touched_depth: usize::MAX,
            clean_min_touched: usize::MAX,
            clean_unhandled_bar_do: false,
            clean_first_bar_do: None,
            pending_min_eq_depth: usize::MAX,
            pending_min_if_depth: usize::MAX,
            pending_min_bar_do_depth: usize::MAX,
            pending_saw_with: false,
            unmatched_with_count: 0,
            prev_was_cond: false,
        }
    }
}

impl FollowOwnerState {
    #[inline]
    fn aux_mut(&mut self) -> &mut FollowAuxIndices {
        self.aux
            .get_or_insert_with(|| Box::new(FollowAuxIndices::default()))
    }

    #[inline]
    pub(crate) fn has_non_tentative(&self) -> bool {
        !self.unsat_indices.is_empty()
    }

    #[inline]
    pub(crate) fn last_non_tent_req_idx(&self) -> Option<usize> {
        self.aux
            .as_deref()
            .and_then(|aux| aux.non_tent_req_indices.iter().next_back().copied())
    }

    #[inline]
    pub(crate) fn top_exposed_forbids_top_level_else(&self) -> bool {
        if let Some(InnerDoOwner::ExpectDo {
            needs_expr: true,
            has_expr,
            prev_is_op,
            bar_mode: BarBodyMode::Require { tentative_bar, .. },
        }) = self.inner.last()
        {
            if *tentative_bar > 0 && !(*has_expr && !*prev_is_op) {
                return false;
            }
        }
        let Some(idx) = self.last_non_tent_req_idx() else {
            return false;
        };
        let skipped = idx + 1 < self.inner.len();
        matches!(
            self.inner[idx],
            InnerDoOwner::ExpectDo {
                needs_expr: true,
                has_expr,
                prev_is_op,
                bar_mode: BarBodyMode::Optional { tentative_bar, .. },
            } if tentative_bar > 0 && ((has_expr && !prev_is_op) || skipped)
        )
    }

    #[inline]
    pub(crate) fn finalize_trailing_forbid_else(&mut self) -> bool {
        if !self.top_exposed_forbids_top_level_else() {
            return false;
        }
        while matches!(
            self.inner.last(),
            Some(InnerDoOwner::ExpectDo {
                bar_mode: BarBodyMode::Require { tentative_bar, .. }
                    | BarBodyMode::Optional { tentative_bar, .. },
                ..
            }) if *tentative_bar > 0
        ) {
            self.pop();
            mark_expect_do_expr_complete(&mut self.inner);
        }
        true
    }

    #[inline]
    pub(crate) fn has_exposed_bar(&self) -> bool {
        let Some(aux) = self.aux.as_deref() else {
            return false;
        };
        let unsat_top = self.unsat_indices.last().copied();
        aux.bar_indices
            .last()
            .is_some_and(|&bi| unsat_top.is_none_or(|u| bi >= u))
    }

    #[inline]
    pub(crate) fn has_exposed_non_bar(&self) -> bool {
        let Some(&u) = self.unsat_indices.last() else {
            return true;
        };
        self.aux
            .as_deref()
            .is_some_and(|aux| aux.non_bar_indices.last().is_some_and(|&nb| nb >= u))
    }

    #[inline]
    pub(crate) fn has_handle_before_with(&self) -> bool {
        self.aux
            .as_deref()
            .is_some_and(|a| !a.handle_before_with.is_empty())
    }

    #[inline]
    pub(crate) fn has_bind_before_eq(&self) -> bool {
        self.aux
            .as_deref()
            .is_some_and(|a| !a.bind_before_eq.is_empty())
    }

    #[inline]
    fn effective_top_idx(&self) -> Option<usize> {
        let mut len = self.inner.len();
        while len > 0 {
            if matches!(
                self.inner[len - 1],
                InnerDoOwner::ActionsHeader(
                    ActionsHdrPhase::ExpectName
                        | ActionsHdrPhase::ExpectFor
                        | ActionsHdrPhase::ExpectTarget
                )
            ) {
                len -= 1;
            } else {
                break;
            }
        }
        len.checked_sub(1)
    }

    #[inline]
    pub(crate) fn top_is_tentative_require(&self) -> bool {
        let Some(top) = self.effective_top_idx() else {
            return false;
        };
        let canceled_hdr = top + 1 < self.inner.len();
        matches!(
            self.inner[top],
            InnerDoOwner::ExpectDo {
                needs_expr: true,
                has_expr,
                prev_is_op,
                bar_mode: BarBodyMode::Require { tentative_bar, .. },
            } if tentative_bar > 0 && ((has_expr && !prev_is_op) || canceled_hdr)
        )
    }

    #[inline]
    pub(crate) fn top_tentative_over_unsat_require(&self) -> bool {
        let Some(top) = self.effective_top_idx() else {
            return false;
        };
        let canceled_hdr = top + 1 < self.inner.len();
        let top_tent = matches!(
            self.inner[top],
            InnerDoOwner::ExpectDo {
                needs_expr: true,
                has_expr,
                prev_is_op,
                bar_mode,
            } if bar_mode.is_tentative() && ((has_expr && !prev_is_op) || canceled_hdr)
        );
        if !top_tent {
            return false;
        }
        self.unsat_indices.last().is_some_and(|&a| {
            matches!(
                self.inner[a],
                InnerDoOwner::ExpectDo {
                    needs_expr: true,
                    bar_mode: BarBodyMode::Require {
                        tentative_bar: 0, ..
                    },
                    ..
                }
            )
        })
    }

    #[inline]
    pub(crate) fn top_is_unsat_require(&self) -> bool {
        let Some(top) = self.effective_top_idx() else {
            return false;
        };
        let canceled_hdr = top + 1 < self.inner.len();
        matches!(
            self.inner[top],
            InnerDoOwner::ExpectDo {
                needs_expr: true,
                has_expr,
                prev_is_op,
                bar_mode: BarBodyMode::Require {
                    tentative_bar: 0,
                    ..
                },
            } if (has_expr && !prev_is_op) || canceled_hdr
        )
    }

    #[inline]
    pub(crate) fn needs_barless_arms_check(&self) -> bool {
        self.top_is_tentative_require()
            || self.top_tentative_over_unsat_require()
            || self.top_is_unsat_require()
    }

    #[inline]
    pub(crate) fn is_clean_for_memo(&self) -> bool {
        !self.has_non_tentative()
            && !self.has_handle_before_with()
            && !self.prev_was_cond
            && self.inner.last().is_none_or(|o| {
                matches!(
                    *o,
                    InnerDoOwner::ExpectDo {
                        has_expr: true,
                        prev_is_op: false,
                        ..
                    }
                )
            })
    }

    #[inline]
    pub(crate) fn hard_false_query_bit(&self) -> Option<u8> {
        let has_handle = self.has_handle_before_with();
        match self.inner.last() {
            Some(InnerDoOwner::GrammarHeader { .. } | InnerDoOwner::ActionsHeader(_)) => None,
            Some(InnerDoOwner::BindBeforeEq) => Some(if has_handle {
                HF_TOP_BIND_H
            } else {
                HF_TOP_BIND
            }),
            _ => Some(match (self.has_bind_before_eq(), has_handle) {
                (false, false) => HF_NO_SPECIAL,
                (false, true) => HF_ALLOW_HANDLE,
                (true, false) => HF_ALLOW_BIND,
                (true, true) => HF_ALLOW_BIND_H,
            }),
        }
    }

    #[inline]
    pub(crate) fn mark_clean_unhandled_bar_do(&mut self) {
        self.clean_unhandled_bar_do = true;
    }

    #[inline]
    pub(crate) fn take_clean_unhandled_bar_do(&mut self) -> bool {
        core::mem::replace(&mut self.clean_unhandled_bar_do, false)
    }

    #[inline]
    pub(crate) fn mark_clean_first_bar_do(&mut self, bar_do_pos: usize) {
        self.clean_first_bar_do = Some(match self.clean_first_bar_do {
            Some(prev) => prev.min(bar_do_pos),
            None => bar_do_pos,
        });
    }

    #[inline]
    pub(crate) fn clean_min_touched(&self) -> usize {
        self.clean_min_touched
    }

    #[inline]
    fn take_clean_deltas(&mut self) -> (usize, Option<usize>) {
        (
            core::mem::replace(&mut self.clean_min_touched, usize::MAX),
            self.clean_first_bar_do.take(),
        )
    }

    #[inline]
    pub(crate) fn mark_saw_unmatched_with(&mut self) {
        self.pending_saw_with = true;
    }

    #[inline]
    pub(crate) fn record_unmatched_with_skip(&mut self) {
        self.unmatched_with_count += 1;
        self.pending_saw_with = true;
    }

    #[inline]
    pub(crate) fn mark_eq_at(&mut self, depth: usize) {
        if depth < self.pending_min_eq_depth {
            self.pending_min_eq_depth = depth;
        }
    }

    #[inline]
    pub(crate) fn mark_if_at(&mut self, depth: usize) {
        if depth < self.pending_min_if_depth {
            self.pending_min_if_depth = depth;
        }
    }

    #[inline]
    pub(crate) fn mark_bar_do_at(&mut self, depth: usize) {
        if depth < self.pending_min_bar_do_depth {
            self.pending_min_bar_do_depth = depth;
        }
    }

    #[inline]
    fn touch(&mut self, stable_len: usize) {
        if stable_len < self.min_touched_depth {
            self.min_touched_depth = stable_len;
        }
        if stable_len < self.clean_min_touched {
            self.clean_min_touched = stable_len;
        }
    }

    #[inline]
    fn take_pending_deltas(&mut self) -> (usize, usize, usize, usize, bool) {
        (
            core::mem::replace(&mut self.min_touched_depth, usize::MAX),
            core::mem::replace(&mut self.pending_min_eq_depth, usize::MAX),
            core::mem::replace(&mut self.pending_min_if_depth, usize::MAX),
            core::mem::replace(&mut self.pending_min_bar_do_depth, usize::MAX),
            core::mem::replace(&mut self.pending_saw_with, false),
        )
    }

    #[inline]
    fn push(&mut self, owner: InnerDoOwner) {
        let idx = self.inner.len();
        if owner.is_non_tentative() {
            self.unsat_indices.push(idx);
        }
        if is_non_tent_req_owner(&owner) {
            self.aux_mut().non_tent_req_indices.insert(idx);
        }
        if let InnerDoOwner::ExpectDo { bar_mode, .. } = owner {
            if bar_mode.accepts_bar(true) {
                self.aux_mut().bar_indices.push(idx);
            }
            if bar_mode.accepts_bar(false) {
                self.aux_mut().non_bar_indices.push(idx);
            }
        }
        if matches!(owner, InnerDoOwner::HandleBeforeWith) {
            self.aux_mut().handle_before_with.push((idx, None));
        }
        if matches!(owner, InnerDoOwner::BindBeforeEq) {
            let wc = self.unmatched_with_count;
            self.aux_mut().bind_before_eq.push((idx, None, wc));
        }
        self.inner.push(owner);
    }

    #[inline]
    fn push_handle(&mut self, start_pos: Option<usize>) {
        let idx = self.inner.len();
        self.unsat_indices.push(idx);
        let aux = self.aux_mut();
        aux.non_tent_req_indices.insert(idx);
        aux.handle_before_with.push((idx, start_pos));
        self.inner.push(InnerDoOwner::HandleBeforeWith);
    }

    #[inline]
    fn push_bind(&mut self, start_pos: Option<usize>) {
        let idx = self.inner.len();
        self.unsat_indices.push(idx);
        let wc = self.unmatched_with_count;
        let aux = self.aux_mut();
        aux.non_tent_req_indices.insert(idx);
        aux.bind_before_eq.push((idx, start_pos, wc));
        self.inner.push(InnerDoOwner::BindBeforeEq);
    }

    #[inline]
    pub(crate) fn pop(&mut self) -> Option<InnerDoOwner> {
        let idx = self.inner.len().checked_sub(1)?;
        self.touch(idx);
        if self.unsat_indices.last().copied() == Some(idx) {
            self.unsat_indices.pop();
        }
        if let Some(aux) = self.aux.as_deref_mut() {
            aux.tentative_disallow.remove(&idx);
            aux.tentative_require.remove(&idx);
            aux.tentative_optional.remove(&idx);
            aux.non_tent_req_indices.remove(&idx);
            if aux
                .handle_before_with
                .last()
                .is_some_and(|&(i, _)| i == idx)
            {
                aux.handle_before_with.pop();
            }
            if aux
                .bind_before_eq
                .last()
                .is_some_and(|&(i, _, _)| i == idx)
            {
                aux.bind_before_eq.pop();
            }
            if aux.bar_indices.last().copied() == Some(idx) {
                aux.bar_indices.pop();
            }
            if aux.non_bar_indices.last().copied() == Some(idx) {
                aux.non_bar_indices.pop();
            }
        }
        self.inner.pop()
    }

    #[inline]
    fn clear(&mut self) {
        self.touch(0);
        self.inner.clear();
        self.unsat_indices.clear();
        self.prev_was_cond = false;
        if let Some(aux) = self.aux.as_deref_mut() {
            aux.handle_before_with.clear();
            aux.bind_before_eq.clear();
            aux.tentative_disallow.clear();
            aux.tentative_require.clear();
            aux.tentative_optional.clear();
            aux.non_tent_req_indices.clear();
            aux.bar_indices.clear();
            aux.non_bar_indices.clear();
        }
    }

    #[inline]
    fn truncate_to(&mut self, new_len: usize) {
        while self.inner.len() > new_len {
            self.pop();
        }
    }

    /// Rewinds only the speculative tentative mark placed on `self.inner[a]` by
    /// `mark_top_unsat_tentative_for_grammar` when the `do ... end` block turns
    /// out not to be an eligible grammar body, preserving `self.inner[a + 1..]`
    /// so `follow_owners_on_do` can be replayed cleanly.
    #[inline]
    pub(crate) fn undo_grammar_tentative(&mut self, a: usize) {
        if a >= self.inner.len() {
            return;
        }
        self.touch(a);
        if let InnerDoOwner::ExpectDo {
            ref mut bar_mode, ..
        } = self.inner[a]
        {
            match bar_mode {
                BarBodyMode::Disallow { tentative } => *tentative = 0,
                BarBodyMode::Optional { tentative_bar, .. } => *tentative_bar = 0,
                BarBodyMode::Require { .. } => {}
            }
        }
        if self.unsat_indices.last().copied() != Some(a) {
            self.unsat_indices.push(a);
        }
        if let Some(aux) = self.aux.as_deref_mut() {
            aux.tentative_disallow.remove(&a);
            aux.tentative_require.remove(&a);
            aux.tentative_optional.remove(&a);
        }
        if is_non_tent_req_owner(&self.inner[a]) {
            self.aux_mut().non_tent_req_indices.insert(a);
        }
    }

    #[inline]
    fn has_mixed_tentative_above(&self, a: usize, top: usize) -> bool {
        if a >= top {
            return false;
        }
        let Some(aux) = self.aux.as_deref() else {
            return false;
        };
        let range = (a + 1)..=top;
        match self.inner[a] {
            InnerDoOwner::ExpectDo {
                bar_mode: BarBodyMode::Disallow { .. },
                ..
            } => {
                aux.tentative_require.range(range.clone()).next().is_some()
                    || aux.tentative_optional.range(range).next().is_some()
            }
            InnerDoOwner::ExpectDo {
                bar_mode: BarBodyMode::Require { .. },
                ..
            } => {
                aux.tentative_disallow.range(range.clone()).next().is_some()
                    || aux.tentative_optional.range(range).next().is_some()
            }
            InnerDoOwner::ExpectDo {
                bar_mode: BarBodyMode::Optional { .. },
                ..
            } => {
                aux.tentative_disallow.range(range.clone()).next().is_some()
                    || aux.tentative_require.range(range).next().is_some()
            }
            _ => true,
        }
    }

    #[inline]
    fn mark_top_unsat(&mut self) {
        if let Some(top) = self.inner.len().checked_sub(1) {
            self.touch(top);
            if self.unsat_indices.last().copied() != Some(top) {
                self.unsat_indices.push(top);
            }
            if let Some(aux) = self.aux.as_deref_mut() {
                aux.tentative_disallow.remove(&top);
                aux.tentative_require.remove(&top);
                aux.tentative_optional.remove(&top);
            }
            if is_non_tent_req_owner(&self.inner[top]) {
                self.aux_mut().non_tent_req_indices.insert(top);
            }
        }
    }

    #[inline]
    fn unmark_unsat_at(&mut self, idx: usize) {
        self.touch(idx);
        if self.unsat_indices.last().copied() == Some(idx) {
            self.unsat_indices.pop();
        }
        match self.inner[idx] {
            InnerDoOwner::ExpectDo {
                bar_mode: BarBodyMode::Disallow { tentative },
                ..
            } if tentative > 0 => {
                self.aux_mut().tentative_disallow.insert(idx);
            }
            InnerDoOwner::ExpectDo {
                bar_mode: BarBodyMode::Require { tentative_bar, .. },
                ..
            } if tentative_bar > 0 => {
                self.aux_mut().tentative_require.insert(idx);
            }
            InnerDoOwner::ExpectDo {
                bar_mode: BarBodyMode::Optional { tentative_bar, .. },
                ..
            } if tentative_bar > 0 => {
                self.aux_mut().tentative_optional.insert(idx);
            }
            _ => {}
        }
        if !is_non_tent_req_owner(&self.inner[idx]) {
            if let Some(aux) = self.aux.as_deref_mut() {
                aux.non_tent_req_indices.remove(&idx);
            }
        }
    }

    #[inline]
    fn unmark_top_unsat(&mut self) {
        if let Some(top) = self.inner.len().checked_sub(1) {
            self.unmark_unsat_at(top);
        }
    }

    #[inline]
    fn resolve_bind_eq(&mut self) -> Option<Option<(usize, bool)>> {
        if !matches!(self.inner.last(), Some(InnerDoOwner::BindBeforeEq)) {
            return None;
        }
        let top = self.inner.len() - 1;
        self.touch(top);
        let wc = self.unmatched_with_count;
        let matched_start = self.aux.as_deref_mut().and_then(|aux| {
            if aux
                .bind_before_eq
                .last()
                .is_some_and(|&(i, _, _)| i == top)
            {
                let (_, start_pos, saved_wc) = aux.bind_before_eq.pop().unwrap();
                start_pos.map(|sp| (sp, wc != saved_wc))
            } else {
                None
            }
        });
        *self.inner.last_mut().unwrap() = InnerDoOwner::ExpectDo {
            needs_expr: true,
            has_expr: false,
            prev_is_op: true,
            bar_mode: BarBodyMode::Disallow { tentative: 0 },
        };
        self.aux_mut().non_bar_indices.push(top);
        Some(matched_start)
    }

    #[inline]
    fn resolve_with(&mut self) -> Option<Option<usize>> {
        let (pos, start_pos) = self.aux.as_deref_mut()?.handle_before_with.pop()?;
        self.touch(pos);
        self.inner.truncate(pos + 1);
        while self.unsat_indices.last().is_some_and(|&u| u > pos) {
            self.unsat_indices.pop();
        }
        if let Some(aux) = self.aux.as_deref_mut() {
            if !aux.tentative_disallow.is_empty() {
                aux.tentative_disallow.split_off(&(pos + 1));
            }
            if !aux.tentative_require.is_empty() {
                aux.tentative_require.split_off(&(pos + 1));
            }
            if !aux.tentative_optional.is_empty() {
                aux.tentative_optional.split_off(&(pos + 1));
            }
            if !aux.non_tent_req_indices.is_empty() {
                aux.non_tent_req_indices.split_off(&(pos + 1));
            }
            while aux
                .bind_before_eq
                .last()
                .is_some_and(|&(b, _, _)| b > pos)
            {
                aux.bind_before_eq.pop();
            }
            while aux.bar_indices.last().is_some_and(|&b| b > pos) {
                aux.bar_indices.pop();
            }
            while aux.non_bar_indices.last().is_some_and(|&b| b > pos) {
                aux.non_bar_indices.pop();
            }
            aux.bar_indices.push(pos);
        }
        *self.inner.last_mut().unwrap() = InnerDoOwner::ExpectDo {
            needs_expr: false,
            has_expr: false,
            prev_is_op: false,
            bar_mode: BarBodyMode::Require {
                prev_was_cond: false,
                tentative_bar: 0,
            },
        };
        Some(start_pos)
    }
}

#[inline]
fn sync_visited_suffix(
    owners: &mut FollowOwnerState,
    visited_suffix: &mut Vec<SuffixCheckpoint>,
) {
    let (stable, mut eq_d, mut if_d, mut bar_d, mut saw_w) = owners.take_pending_deltas();
    while visited_suffix.last().is_some_and(|cp| cp.depth > stable) {
        let popped = visited_suffix.pop().unwrap();
        eq_d = eq_d.min(popped.min_eq_depth);
        if_d = if_d.min(popped.min_if_depth);
        bar_d = bar_d.min(popped.min_bar_do_depth);
        saw_w |= popped.saw_with;
    }
    if let Some(top) = visited_suffix.last_mut() {
        top.min_eq_depth = top.min_eq_depth.min(eq_d);
        top.min_if_depth = top.min_if_depth.min(if_d);
        top.min_bar_do_depth = top.min_bar_do_depth.min(bar_d);
        top.saw_with |= saw_w;
    }
}

/// Checks the 6-bit hard-false suffix cache at `key`, propagating any missing
/// depth-scoped guarantees on a cache hit so transitive suffix writes stay
/// sound. Returns `true` on a cache hit; otherwise records the checkpoint in
/// `visited_suffix`.
#[inline]
pub(crate) fn check_and_record_hard_false(
    follow_hard_false: &HashMap<usize, u8>,
    owners: &mut FollowOwnerState,
    visited_suffix: &mut Vec<SuffixCheckpoint>,
    key: usize,
) -> bool {
    let Some(req_bit) = owners.hard_false_query_bit() else {
        return false;
    };
    sync_visited_suffix(owners, visited_suffix);
    let depth = owners.inner.len();
    if let Some(&mask) = follow_hard_false.get(&key) {
        if (mask & req_bit) != 0 {
            if (mask & HF_ALLOW_HANDLE) == 0 {
                owners.mark_saw_unmatched_with();
            }
            if (mask & HF_ALLOW_BIND) == 0 {
                owners.mark_bar_do_at(depth);
            }
            if (mask & HF_TOP_BIND) == 0 {
                owners.mark_eq_at(depth);
                owners.mark_if_at(depth);
            }
            return true;
        }
    }
    if visited_suffix.last().is_none_or(|cp| cp.key != key) {
        visited_suffix.push(SuffixCheckpoint {
            key,
            depth,
            min_eq_depth: usize::MAX,
            min_if_depth: usize::MAX,
            min_bar_do_depth: usize::MAX,
            saw_with: false,
        });
    }
    false
}

#[inline]
fn insert_clean_verdict(
    map: &mut HashMap<usize, CleanFollowVerdict>,
    key: usize,
    verdict: CleanFollowVerdict,
) {
    map.entry(key)
        .and_modify(|existing| {
            let upgrade = matches!(
                (*existing, verdict),
                (CleanFollowVerdict::BarDoAt(_), _)
                    | (
                        CleanFollowVerdict::FalseNoBar { .. },
                        CleanFollowVerdict::FalseAll
                    )
                    | (
                        CleanFollowVerdict::TrueNoBar { .. },
                        CleanFollowVerdict::TrueAll
                    )
                    | (
                        CleanFollowVerdict::TrueAtDo { .. },
                        CleanFollowVerdict::TrueAll
                    )
                    | (
                        CleanFollowVerdict::TrueAtDo {
                            bar_do_pos: Some(_),
                            ..
                        },
                        CleanFollowVerdict::TrueNoBar { .. }
                            | CleanFollowVerdict::TrueAtDo {
                                bar_do_pos: None,
                                ..
                            }
                    )
            );
            if upgrade && *existing != verdict {
                *existing = verdict;
            }
        })
        .or_insert(verdict);
}

#[inline]
pub(crate) fn sync_visited_clean(
    owners: &mut FollowOwnerState,
    visited_clean: &mut Vec<CleanCheckpoint>,
) {
    let (stable, first_bar) = owners.take_clean_deltas();
    while visited_clean.last().is_some_and(|cp| cp.depth > stable) {
        visited_clean.pop();
    }
    if let Some(bar_do_pos) = first_bar {
        for cp in visited_clean.iter_mut().rev() {
            if let Some(prev) = cp.first_bar_do_pos {
                if prev <= bar_do_pos {
                    break;
                }
            }
            cp.first_bar_do_pos = Some(bar_do_pos);
        }
    }
}

#[inline]
pub(crate) fn prepare_clean_bar_do(
    owners: &mut FollowOwnerState,
    visited_clean: &mut Vec<CleanCheckpoint>,
    next_is_bar: bool,
) -> Option<usize> {
    if next_is_bar && !owners.has_non_tentative() {
        sync_visited_clean(owners, visited_clean);
        Some(owners.inner.len())
    } else {
        None
    }
}

#[inline]
pub(crate) fn finish_clean_bar_do(
    follow_from_clean: &mut HashMap<usize, CleanFollowVerdict>,
    owners: &mut FollowOwnerState,
    visited_clean: &mut Vec<CleanCheckpoint>,
    pre_len: Option<usize>,
    abs_do_pos: usize,
) {
    let Some(pre_len) = pre_len else {
        let _ = owners.take_clean_unhandled_bar_do();
        return;
    };
    if owners.take_clean_unhandled_bar_do() {
        owners.mark_clean_first_bar_do(abs_do_pos);
        sync_visited_clean(owners, visited_clean);
        return;
    }
    let stable = owners.clean_min_touched();
    if pre_len > 0 && stable < pre_len {
        let _ = owners.take_clean_deltas();
        while visited_clean.last().is_some_and(|cp| cp.depth > stable) {
            let cp = visited_clean.pop().unwrap();
            let bar_pos = cp.first_bar_do_pos.unwrap_or(abs_do_pos);
            insert_clean_verdict(
                follow_from_clean,
                cp.key,
                CleanFollowVerdict::BarDoAt(bar_pos),
            );
        }
    }
}

#[inline]
fn taint_suffix_for_jump(owners: &mut FollowOwnerState) {
    let d = owners.inner.len();
    owners.mark_saw_unmatched_with();
    owners.mark_eq_at(d);
    owners.mark_if_at(d);
    owners.mark_bar_do_at(d);
}

#[inline]
pub(crate) fn check_and_record_clean(
    follow_from_clean: &HashMap<usize, CleanFollowVerdict>,
    owners: &mut FollowOwnerState,
    visited_clean: &mut Vec<CleanCheckpoint>,
    key: usize,
) -> CleanProbeAction {
    if !owners.is_clean_for_memo() {
        return CleanProbeAction::Continue;
    }
    sync_visited_clean(owners, visited_clean);
    if let Some(&verdict) = follow_from_clean.get(&key) {
        let has_bar = owners.has_exposed_bar();
        match verdict {
            CleanFollowVerdict::FalseAll => return CleanProbeAction::Return(false, None),
            CleanFollowVerdict::FalseNoBar { bar_do_pos } => {
                if !has_bar {
                    owners.mark_clean_first_bar_do(bar_do_pos);
                    return CleanProbeAction::Return(false, None);
                } else if bar_do_pos > key {
                    taint_suffix_for_jump(owners);
                    return CleanProbeAction::JumpToDo(bar_do_pos);
                }
            }
            CleanFollowVerdict::TrueAll => return CleanProbeAction::Return(true, None),
            CleanFollowVerdict::TrueNoBar { bar_do_pos } => {
                if !has_bar {
                    owners.mark_clean_first_bar_do(bar_do_pos);
                    return CleanProbeAction::Return(true, None);
                } else if bar_do_pos > key {
                    taint_suffix_for_jump(owners);
                    return CleanProbeAction::JumpToDo(bar_do_pos);
                }
            }
            CleanFollowVerdict::TrueAtDo { do_pos, bar_do_pos } => {
                if let Some(bpos) = bar_do_pos {
                    if has_bar {
                        if bpos > key {
                            taint_suffix_for_jump(owners);
                            return CleanProbeAction::JumpToDo(bpos);
                        }
                    } else {
                        owners.mark_clean_first_bar_do(bpos);
                        return CleanProbeAction::Return(true, Some(do_pos));
                    }
                } else if !owners.top_is_tentative_require() {
                    return CleanProbeAction::Return(true, Some(do_pos));
                } else if do_pos > key {
                    taint_suffix_for_jump(owners);
                    return CleanProbeAction::JumpToDo(do_pos);
                }
            }
            CleanFollowVerdict::BarDoAt(bar_do_pos) => {
                if has_bar && bar_do_pos > key {
                    taint_suffix_for_jump(owners);
                    return CleanProbeAction::JumpToDo(bar_do_pos);
                }
            }
        }
    }
    let depth = owners.inner.len();
    if visited_clean.last().is_none_or(|cp| cp.key != key) {
        visited_clean.push(CleanCheckpoint {
            key,
            depth,
            first_bar_do_pos: None,
        });
    }
    CleanProbeAction::Continue
}

#[inline]
pub(crate) fn apply_grammar_action_with_clean(
    follow_from_clean: &mut HashMap<usize, CleanFollowVerdict>,
    owners: &mut FollowOwnerState,
    visited_clean: &mut Vec<CleanCheckpoint>,
    grammar_action: WaitGrammarAction,
    info: DoBlockInfo,
    do_pos: usize,
) -> bool {
    if grammar_action == WaitGrammarAction::None {
        return false;
    }
    let track_consumed_do = !owners.has_non_tentative()
        && !matches!(grammar_action, WaitGrammarAction::UndoTentativeAndReplay(_));
    let pre_len = if track_consumed_do {
        sync_visited_clean(owners, visited_clean);
        owners.inner.len()
    } else {
        0
    };
    if grammar_action.apply(owners, info) {
        return true;
    }
    if track_consumed_do && pre_len > 0 && owners.clean_min_touched() < pre_len {
        while visited_clean.last().is_some_and(|cp| cp.depth == pre_len) {
            let cp = visited_clean.pop().unwrap();
            insert_clean_verdict(
                follow_from_clean,
                cp.key,
                CleanFollowVerdict::TrueAtDo {
                    do_pos,
                    bar_do_pos: cp.first_bar_do_pos,
                },
            );
        }
    }
    false
}

#[inline]
pub(crate) fn commit_clean_follow(
    follow_from_clean: &mut HashMap<usize, CleanFollowVerdict>,
    owners: &mut FollowOwnerState,
    visited_clean: &mut Vec<CleanCheckpoint>,
    res: bool,
    hit_do_pos: Option<usize>,
) {
    sync_visited_clean(owners, visited_clean);
    let final_len = owners.inner.len();
    for cp in visited_clean.drain(..) {
        let verdict = if !res {
            match cp.first_bar_do_pos {
                Some(bar_do_pos) => CleanFollowVerdict::FalseNoBar { bar_do_pos },
                None => CleanFollowVerdict::FalseAll,
            }
        } else if final_len > cp.depth || hit_do_pos.is_none() {
            match cp.first_bar_do_pos {
                Some(bar_do_pos) => CleanFollowVerdict::TrueNoBar { bar_do_pos },
                None => CleanFollowVerdict::TrueAll,
            }
        } else {
            CleanFollowVerdict::TrueAtDo {
                do_pos: hit_do_pos.unwrap(),
                bar_do_pos: cp.first_bar_do_pos,
            }
        };
        insert_clean_verdict(follow_from_clean, cp.key, verdict);
    }
}

/// Commits all untouched suffix checkpoints in `visited_suffix` to the 6-bit
/// `follow_hard_false` table when a following-`do` scan ends in a hard `false`.
#[inline]
pub(crate) fn commit_hard_false(
    follow_hard_false: &mut HashMap<usize, u8>,
    owners: &mut FollowOwnerState,
    visited_suffix: &mut Vec<SuffixCheckpoint>,
    res: bool,
    saw_soft_stop: bool,
) {
    if !res && !saw_soft_stop {
        sync_visited_suffix(owners, visited_suffix);
        let mut acc_eq = usize::MAX;
        let mut acc_if = usize::MAX;
        let mut acc_bar = usize::MAX;
        let mut acc_with = false;
        for cp in visited_suffix.drain(..).rev() {
            acc_eq = acc_eq.min(cp.min_eq_depth);
            acc_if = acc_if.min(cp.min_if_depth);
            acc_bar = acc_bar.min(cp.min_bar_do_depth);
            acc_with |= cp.saw_with;
            let mut bits = HF_NO_SPECIAL;
            if !acc_with {
                bits |= HF_ALLOW_HANDLE;
            }
            if acc_bar > cp.depth {
                bits |= HF_ALLOW_BIND;
                if !acc_with {
                    bits |= HF_ALLOW_BIND_H;
                }
            }
            if acc_eq > cp.depth && acc_if > cp.depth {
                bits |= HF_TOP_BIND;
                if !acc_with {
                    bits |= HF_TOP_BIND_H;
                }
            }
            *follow_hard_false.entry(cp.key).or_insert(0) |= bits;
        }
    } else {
        visited_suffix.clear();
    }
}

#[inline]
fn is_header_cancel_kw(word: &str) -> bool {
    matches!(
        word,
        "else"
            | "if"
            | "if-let"
            | "when-match"
            | "match"
            | "when-pipe"
            | "some-pipe"
            | "handle"
            | "restart"
            | "with"
            | "handler"
            | "on-effect"
            | "on-raise"
            | "on-warn"
            | "on-restart"
            | "module"
            | "grammar"
            | "actions"
            | "and"
            | "or"
            | "mod"
            | "rem"
            | "quote"
            | "comment"
            | "defer"
            | "raise"
            | "warn"
            | "where"
            | "true"
            | "false"
            | "nil"
    )
}

#[inline]
fn mark_expect_do_expr_complete(inner: &mut [InnerDoOwner]) {
    if let Some(InnerDoOwner::ExpectDo {
        ref mut has_expr,
        ref mut prev_is_op,
        ref mut bar_mode,
        ..
    }) = inner.last_mut()
    {
        *has_expr = true;
        *prev_is_op = false;
        bar_mode.clear_prev_was_cond();
    }
}

#[inline]
fn cancel_speculative_header(owners: &mut FollowOwnerState) -> bool {
    match owners.inner.last() {
        Some(InnerDoOwner::GrammarHeader { .. } | InnerDoOwner::ActionsHeader(_)) => {
            owners.pop();
            mark_expect_do_expr_complete(&mut owners.inner);
            true
        }
        _ => false,
    }
}

/// Marks the immediately enclosing (or nearest unsatisfied ancestor beneath a
/// tentative barrier) `Disallow` or `Optional` owner tentative on a speculative
/// `grammar` block, returning `Some(idx)` with the exact stack index marked
/// tentative so an ineligible body can roll back `idx` and any barriers above it.
#[inline]
fn mark_top_unsat_tentative_for_grammar(owners: &mut FollowOwnerState) -> Option<usize> {
    let top_idx = owners.inner.len().checked_sub(1);
    if let Some(InnerDoOwner::ExpectDo {
        needs_expr: true,
        ref mut has_expr,
        ref mut prev_is_op,
        bar_mode,
    }) = owners.inner.last_mut()
    {
        match bar_mode {
            BarBodyMode::Disallow { tentative } if *tentative == 0 => {
                *tentative = 1;
                *has_expr = true;
                *prev_is_op = false;
                owners.unmark_top_unsat();
                return top_idx;
            }
            BarBodyMode::Optional {
                prev_was_cond,
                tentative_bar,
            } if *tentative_bar == 0 => {
                *tentative_bar = 1;
                *prev_was_cond = false;
                *has_expr = true;
                *prev_is_op = false;
                owners.unmark_top_unsat();
                return top_idx;
            }
            _ => {}
        }
    }
    if matches!(
        owners.inner.last(),
        Some(InnerDoOwner::ExpectDo { bar_mode, .. }) if bar_mode.is_tentative()
    ) {
        if let Some(&a) = owners.unsat_indices.last() {
            if let InnerDoOwner::ExpectDo {
                needs_expr: true,
                ref mut has_expr,
                ref mut prev_is_op,
                ref mut bar_mode,
            } = owners.inner[a]
            {
                let accepted = match bar_mode {
                    BarBodyMode::Disallow { tentative } if *tentative == 0 => {
                        *tentative = 1;
                        true
                    }
                    BarBodyMode::Optional {
                        prev_was_cond,
                        tentative_bar,
                    } if *tentative_bar == 0 => {
                        *tentative_bar = 1;
                        *prev_was_cond = false;
                        true
                    }
                    _ => false,
                };
                if accepted {
                    *has_expr = true;
                    *prev_is_op = false;
                    owners.unmark_unsat_at(a);
                    mark_expect_do_expr_complete(&mut owners.inner);
                    return Some(a);
                }
            }
        }
    }
    mark_expect_do_expr_complete(&mut owners.inner);
    None
}

/// Handles `cond do | ... end` when the top owner is already tentative: if an
/// unsatisfied `Require` or `Optional` ancestor sits beneath the tentative
/// barrier, mark it tentative in place while keeping the barrier intact.
#[inline]
fn try_cond_bar_over_tentative(owners: &mut FollowOwnerState) -> bool {
    if !matches!(
        owners.inner.last(),
        Some(InnerDoOwner::ExpectDo { bar_mode, .. }) if bar_mode.is_tentative()
    ) {
        return false;
    }
    if let Some(&a) = owners.unsat_indices.last() {
        if let InnerDoOwner::ExpectDo {
            needs_expr: true,
            ref mut has_expr,
            ref mut prev_is_op,
            ref mut bar_mode,
        } = owners.inner[a]
        {
            if !bar_mode.is_tentative() && bar_mode.accepts_bar(true) {
                *has_expr = true;
                *prev_is_op = false;
                bar_mode.set_tentative(1);
                owners.unmark_unsat_at(a);
            }
        }
    }
    mark_expect_do_expr_complete(&mut owners.inner);
    true
}

/// Multi-frame tentative cascade with mixed-kind shielding in O(1) amortized
/// time via `owners.unsat_indices`.
#[inline]
fn transfer_tentative_upward(
    owners: &mut FollowOwnerState,
    next_is_bar: bool,
    barless_arms: bool,
) {
    let Some(InnerDoOwner::ExpectDo {
        bar_mode: top_mode, ..
    }) = owners.inner.last().copied()
    else {
        return;
    };
    let top_cnt = top_mode.tentative_count();
    if top_cnt == 0 {
        return;
    }
    let top = owners.inner.len() - 1;
    let top_accepts_unbarred =
        barless_arms && matches!(top_mode, BarBodyMode::Require { .. });
    let top_accepts = top_mode.accepts_bar(next_is_bar) || top_accepts_unbarred;
    let unsat_candidate = owners.unsat_indices.last().copied().filter(|&a| {
        matches!(
            owners.inner[a],
            InnerDoOwner::ExpectDo {
                needs_expr: true,
                bar_mode,
                ..
            } if !bar_mode.is_tentative()
                && (bar_mode.accepts_bar(next_is_bar)
                    || (barless_arms && matches!(bar_mode, BarBodyMode::Require { .. })))
        )
    });
    if let Some(a) = unsat_candidate {
        owners.touch(a);
        let has_barrier = !(a + 1 == top && top_cnt == 1)
            && owners.has_mixed_tentative_above(a, top);
        if !has_barrier && top_accepts {
            let mut pending_sum = 0u32;
            for frame in &owners.inner[a + 1..] {
                if let InnerDoOwner::ExpectDo { bar_mode, .. } = *frame {
                    if bar_mode.accepts_bar(next_is_bar)
                        || (barless_arms && matches!(bar_mode, BarBodyMode::Require { .. }))
                    {
                        pending_sum = pending_sum.saturating_add(bar_mode.tentative_count());
                    }
                }
            }
            owners.truncate_to(a + 1);
            if let InnerDoOwner::ExpectDo {
                ref mut has_expr,
                ref mut prev_is_op,
                ref mut bar_mode,
                ..
            } = owners.inner[a]
            {
                *has_expr = true;
                *prev_is_op = false;
                bar_mode.set_tentative(pending_sum.max(1));
            }
            owners.unmark_top_unsat();
        } else {
            // Intervening barrier or non-accepting top: pop/decrement top while
            // keeping barrier frames intact, and mark `owners.inner[a]` tentative
            // in place at `cnt = 1`.
            if top_accepts {
                if top_cnt > 1 {
                    owners.touch(top);
                    if let Some(InnerDoOwner::ExpectDo {
                        ref mut bar_mode, ..
                    }) = owners.inner.last_mut()
                    {
                        bar_mode.dec_tentative();
                    }
                } else {
                    owners.pop();
                    mark_expect_do_expr_complete(&mut owners.inner);
                }
            }
            if let InnerDoOwner::ExpectDo {
                ref mut has_expr,
                ref mut prev_is_op,
                ref mut bar_mode,
                ..
            } = owners.inner[a]
            {
                *has_expr = true;
                *prev_is_op = false;
                bar_mode.set_tentative(1);
            }
            owners.unmark_unsat_at(a);
        }
        return;
    }
    if top_accepts {
        if let Some(top) = owners.inner.len().checked_sub(1) {
            owners.touch(top);
        }
        if let Some(InnerDoOwner::ExpectDo {
            ref mut bar_mode, ..
        }) = owners.inner.last_mut()
        {
            if !bar_mode.dec_tentative() {
                owners.pop();
                mark_expect_do_expr_complete(&mut owners.inner);
            }
        }
    }
}

pub(crate) fn follow_owners_on_group_complete(owners: &mut FollowOwnerState) {
    owners.prev_was_cond = false;
    cancel_speculative_header(owners);
    mark_expect_do_expr_complete(&mut owners.inner);
}

pub(crate) fn follow_owners_on_atom(owners: &mut FollowOwnerState) {
    owners.prev_was_cond = false;
    match owners.inner.last_mut() {
        Some(InnerDoOwner::GrammarHeader { seen_name }) if !*seen_name => {
            *seen_name = true;
            return;
        }
        Some(InnerDoOwner::ActionsHeader(phase)) => match *phase {
            ActionsHdrPhase::ExpectName => {
                *phase = ActionsHdrPhase::ExpectFor;
                return;
            }
            ActionsHdrPhase::ExpectTarget => {
                *phase = ActionsHdrPhase::ReadyOrDot;
                owners.mark_top_unsat();
                return;
            }
            ActionsHdrPhase::ExpectFor | ActionsHdrPhase::ReadyOrDot => {
                cancel_speculative_header(owners);
            }
        },
        Some(InnerDoOwner::GrammarHeader { .. }) => {
            cancel_speculative_header(owners);
        }
        _ => {}
    }
    mark_expect_do_expr_complete(&mut owners.inner);
}

/// Computes `OpSpacing` for an operator covering `op_start..op_end` inside
/// `src[range_start..end]`, matching `Lexer::op_spacing_for`.
#[inline]
pub(crate) fn src_op_spacing(
    src: &str,
    range_start: usize,
    op_start: usize,
    op_end: usize,
    end: usize,
) -> OpSpacing {
    let bytes = src.as_bytes();
    let space_before = if op_start <= range_start {
        true
    } else {
        let prev_b = bytes[op_start - 1];
        if prev_b < 0x80 {
            prev_b.is_ascii_whitespace()
                || prev_b == 0x0B
                || matches!(prev_b, b'(' | b'[' | b'{' | b',' | b';')
        } else {
            src[range_start..op_start]
                .chars()
                .next_back()
                .is_none_or(|c| c.is_whitespace())
        }
    };
    let space_after = if op_end >= end {
        true
    } else {
        let next_b = bytes[op_end];
        if next_b < 0x80 {
            next_b.is_ascii_whitespace()
                || next_b == 0x0B
                || matches!(next_b, b')' | b']' | b'}' | b',' | b';')
        } else {
            src[op_end..end]
                .chars()
                .next()
                .is_none_or(|c| c.is_whitespace())
        }
    };
    OpSpacing::from_adj(space_before, space_after)
}

pub(crate) fn follow_owners_on_op(
    owners: &mut FollowOwnerState,
    op: &str,
    spacing: OpSpacing,
) -> Option<(usize, bool)> {
    owners.prev_was_cond = false;
    if op == "." && (spacing.is_tight() || spacing.is_synthetic()) {
        if let Some(InnerDoOwner::ActionsHeader(phase @ ActionsHdrPhase::ReadyOrDot)) =
            owners.inner.last_mut()
        {
            *phase = ActionsHdrPhase::ExpectTarget;
            owners.unmark_top_unsat();
            return None;
        }
    }
    cancel_speculative_header(owners);
    if op == "=" {
        if let Some(matched_bind_start) = owners.resolve_bind_eq() {
            return matched_bind_start;
        }
        owners.mark_eq_at(owners.inner.len());
    }
    if let Some(InnerDoOwner::ExpectDo {
        ref mut prev_is_op,
        ref mut bar_mode,
        ..
    }) = owners.inner.last_mut()
    {
        *prev_is_op = true;
        bar_mode.clear_prev_was_cond();
    }
    None
}

/// Applies an O(1) cached `handle`/`restart` ... `with` jump to a
/// `FollowingDoQuery` owner stack, canceling any pending speculative header
/// and pushing the resolved `ExpectDo(Require)` owner for the `with` arms.
pub(crate) fn follow_owners_on_handle_skip(owners: &mut FollowOwnerState) {
    owners.prev_was_cond = false;
    cancel_speculative_header(owners);
    owners.push(InnerDoOwner::ExpectDo {
        needs_expr: false,
        has_expr: false,
        prev_is_op: false,
        bar_mode: BarBodyMode::Require {
            prev_was_cond: false,
            tentative_bar: 0,
        },
    });
}

/// Applies an O(1) cached `if-let`/`when-match` ... `=` jump to a
/// `FollowingDoQuery` owner stack, canceling any pending speculative header
/// and pushing the resolved `ExpectDo(Disallow)` owner.
pub(crate) fn follow_owners_on_bind_skip(owners: &mut FollowOwnerState) {
    owners.prev_was_cond = false;
    cancel_speculative_header(owners);
    owners.push(InnerDoOwner::ExpectDo {
        needs_expr: true,
        has_expr: false,
        prev_is_op: true,
        bar_mode: BarBodyMode::Disallow { tentative: 0 },
    });
}

/// Applies a surviving non-`do`/non-`end` identifier to a `FollowingDoQuery`
/// owner stack. Returns `(sets_prev_op, stop_now, matched_handle_start)`.
pub(crate) fn follow_owners_on_word(
    owners: &mut FollowOwnerState,
    word: &str,
    prev_is_dot: bool,
    next_is_field_op: bool,
    word_pos: usize,
) -> (bool, bool, Option<usize>) {
    if prev_is_dot || next_is_field_op {
        follow_owners_on_atom(owners);
        return (false, false, None);
    }
    owners.prev_was_cond = false;
    match owners.inner.last_mut() {
        Some(InnerDoOwner::ActionsHeader(phase)) => match *phase {
            ActionsHdrPhase::ExpectName if !is_header_cancel_kw(word) => {
                *phase = ActionsHdrPhase::ExpectFor;
                return (false, false, None);
            }
            ActionsHdrPhase::ExpectFor if word == "for" => {
                *phase = ActionsHdrPhase::ExpectTarget;
                return (false, false, None);
            }
            ActionsHdrPhase::ExpectTarget if !is_header_cancel_kw(word) => {
                *phase = ActionsHdrPhase::ReadyOrDot;
                owners.mark_top_unsat();
                return (false, false, None);
            }
            _ => {
                cancel_speculative_header(owners);
            }
        },
        Some(InnerDoOwner::GrammarHeader { seen_name }) => {
            if !*seen_name && !is_header_cancel_kw(word) {
                *seen_name = true;
                return (false, false, None);
            }
            cancel_speculative_header(owners);
        }
        _ => {}
    }
    if word == "else" && !owners.has_non_tentative() {
        return (false, true, None);
    }
    let in_bind_before_eq = matches!(owners.inner.last(), Some(InnerDoOwner::BindBeforeEq));
    match word {
        "handle" | "restart" => {
            owners.push_handle(Some(word_pos));
            (true, false, None)
        }
        "with" => match owners.resolve_with() {
            Some(h_pos) => (true, false, h_pos),
            None => {
                owners.unmatched_with_count += 1;
                owners.mark_saw_unmatched_with();
                (true, false, None)
            }
        },
        "if-let" | "when-match" => {
            owners.push_bind(Some(word_pos));
            (true, false, None)
        }
        "if" => {
            if !in_bind_before_eq {
                owners.mark_if_at(owners.inner.len());
                owners.push(InnerDoOwner::ExpectDo {
                    needs_expr: true,
                    has_expr: false,
                    prev_is_op: true,
                    bar_mode: BarBodyMode::Disallow { tentative: 0 },
                });
            } else if let Some(top_idx) = owners.inner.len().checked_sub(1) {
                owners.touch(top_idx);
            }
            (true, false, None)
        }
        "match" => {
            owners.push(InnerDoOwner::ExpectDo {
                needs_expr: true,
                has_expr: false,
                prev_is_op: true,
                bar_mode: BarBodyMode::Require {
                    prev_was_cond: false,
                    tentative_bar: 0,
                },
            });
            (true, false, None)
        }
        "when-pipe" | "some-pipe" => {
            owners.push(InnerDoOwner::ExpectDo {
                needs_expr: true,
                has_expr: false,
                prev_is_op: true,
                bar_mode: BarBodyMode::Optional {
                    prev_was_cond: false,
                    tentative_bar: 0,
                },
            });
            (true, false, None)
        }
        "handler" | "on-effect" | "on-raise" | "on-warn" | "on-restart" => {
            owners.push(InnerDoOwner::ExpectDo {
                needs_expr: false,
                has_expr: false,
                prev_is_op: false,
                bar_mode: BarBodyMode::Require {
                    prev_was_cond: false,
                    tentative_bar: 0,
                },
            });
            (true, false, None)
        }
        "module" => {
            owners.push(InnerDoOwner::ExpectDo {
                needs_expr: false,
                has_expr: false,
                prev_is_op: false,
                bar_mode: BarBodyMode::Disallow { tentative: 0 },
            });
            (true, false, None)
        }
        "grammar" => {
            owners.push(InnerDoOwner::GrammarHeader { seen_name: false });
            (false, false, None)
        }
        "actions" => {
            owners.push(InnerDoOwner::ActionsHeader(ActionsHdrPhase::ExpectName));
            (false, false, None)
        }
        "and" | "or" | "mod" | "rem" | "quote" | "comment" | "defer" | "raise" | "warn"
        | "where" => {
            owners.prev_was_cond = false;
            if let Some(InnerDoOwner::ExpectDo {
                ref mut prev_is_op,
                ref mut bar_mode,
                ..
            }) = owners.inner.last_mut()
            {
                *prev_is_op = true;
                bar_mode.clear_prev_was_cond();
            }
            (true, false, None)
        }
        _ => {
            owners.prev_was_cond = word == "cond";
            if let Some(InnerDoOwner::ExpectDo {
                ref mut has_expr,
                ref mut prev_is_op,
                ref mut bar_mode,
                ..
            }) = owners.inner.last_mut()
            {
                *has_expr = true;
                *prev_is_op = false;
                bar_mode.set_prev_was_cond(word == "cond");
            }
            (false, false, None)
        }
    }
}

/// Evaluates whether a non-exempt `do` in a `FollowingDoQuery` scan proves an
/// unowned `else if` header body exists (`ReturnTrue`), opens a nested block
/// (`SkipBlock`), or opens a speculative `grammar` block (`SkipGrammarReplay` /
/// `SkipGrammarTentative`).
pub(crate) fn follow_owners_on_do(
    owners: &mut FollowOwnerState,
    prev_is_op: bool,
    next_is_bar: bool,
) -> FollowDoAction {
    follow_owners_on_do_inner(owners, prev_is_op, next_is_bar, None)
}

pub(crate) fn follow_owners_on_do_with_info(
    owners: &mut FollowOwnerState,
    prev_is_op: bool,
    next_is_bar: bool,
    has_top_level_else: bool,
    can_be_arms: bool,
) -> FollowDoAction {
    follow_owners_on_do_inner(
        owners,
        prev_is_op,
        next_is_bar,
        Some((has_top_level_else, can_be_arms)),
    )
}

fn follow_owners_on_do_inner(
    owners: &mut FollowOwnerState,
    prev_is_op: bool,
    next_is_bar: bool,
    known_info: Option<(bool, bool)>,
) -> FollowDoAction {
    let was_cond = core::mem::take(&mut owners.prev_was_cond);
    if matches!(
        owners.inner.last(),
        Some(InnerDoOwner::ActionsHeader(
            ActionsHdrPhase::ExpectName
                | ActionsHdrPhase::ExpectFor
                | ActionsHdrPhase::ExpectTarget
        ))
    ) {
        cancel_speculative_header(owners);
    }
    if matches!(
        owners.inner.last(),
        Some(InnerDoOwner::ActionsHeader(ActionsHdrPhase::ReadyOrDot))
    ) {
        owners.pop();
        if !next_is_bar {
            return FollowDoAction::SkipBlock;
        }
        mark_expect_do_expr_complete(&mut owners.inner);
    }
    if matches!(owners.inner.last(), Some(InnerDoOwner::GrammarHeader { .. })) {
        owners.pop();
        if !next_is_bar {
            if !owners.has_non_tentative() {
                mark_expect_do_expr_complete(&mut owners.inner);
                return if owners.top_is_tentative_require() {
                    FollowDoAction::SkipGrammarReplay
                } else {
                    FollowDoAction::ReturnTrueIfIneligibleGrammar
                };
            }
            owners.touch(owners.unsat_indices.last().copied().unwrap_or(0));
            return if let Some(a) = mark_top_unsat_tentative_for_grammar(owners) {
                FollowDoAction::SkipGrammarTentative(a)
            } else {
                FollowDoAction::SkipGrammarReplay
            };
        }
        mark_expect_do_expr_complete(&mut owners.inner);
    }
    if matches!(
        owners.inner.last(),
        Some(InnerDoOwner::ExpectDo {
            needs_expr: false,
            ..
        })
    ) {
        owners.pop();
        return FollowDoAction::SkipBlock;
    }
    if prev_is_op {
        owners.mark_bar_do_at(owners.inner.len());
        return FollowDoAction::SkipBlock;
    }
    if next_is_bar {
        owners.mark_bar_do_at(owners.inner.len());
        if was_cond && try_cond_bar_over_tentative(owners) {
            return FollowDoAction::SkipBlock;
        }
    }
    let mut barless_arms = false;
    if !next_is_bar {
        match known_info {
            None => {
                if owners.needs_barless_arms_check() {
                    return FollowDoAction::WaitElseCheck;
                }
                if !owners.has_non_tentative() {
                    return FollowDoAction::ReturnTrue;
                }
                if owners.top_exposed_forbids_top_level_else() {
                    return FollowDoAction::WaitElseCheck;
                }
            }
            Some((has_else, can_be_arms)) => {
                barless_arms = !has_else && can_be_arms;
                if !owners.has_non_tentative() {
                    if barless_arms && owners.top_is_tentative_require() {
                        transfer_tentative_upward(owners, false, true);
                        return FollowDoAction::SkipBlock;
                    }
                    return FollowDoAction::ReturnTrue;
                }
                if has_else {
                    owners.finalize_trailing_forbid_else();
                    if !owners.has_non_tentative() {
                        return FollowDoAction::ReturnTrue;
                    }
                }
            }
        }
        owners.touch(owners.unsat_indices.last().copied().unwrap_or(0));
    }
    while matches!(
        owners.inner.last(),
        Some(InnerDoOwner::ExpectDo {
            needs_expr: true,
            has_expr: true,
            prev_is_op: false,
            bar_mode: BarBodyMode::Require {
                tentative_bar,
                ..
            },
        }) if *tentative_bar > 0 && !next_is_bar && !barless_arms && owners.has_exposed_non_bar()
    ) || matches!(
        owners.inner.last(),
        Some(InnerDoOwner::ExpectDo {
            needs_expr: true,
            has_expr: true,
            prev_is_op: false,
            bar_mode: BarBodyMode::Disallow { tentative },
        }) if *tentative > 0 && next_is_bar && owners.has_exposed_bar()
    ) {
        owners.pop();
        mark_expect_do_expr_complete(&mut owners.inner);
    }
    if next_is_bar {
        owners.mark_bar_do_at(owners.inner.len());
        if was_cond && try_cond_bar_over_tentative(owners) {
            return FollowDoAction::SkipBlock;
        }
    }
    if !owners.has_non_tentative() {
        if let Some(InnerDoOwner::ExpectDo { bar_mode, .. }) = owners.inner.last().copied() {
            if bar_mode.is_tentative() && bar_mode.accepts_bar(next_is_bar) {
                transfer_tentative_upward(owners, next_is_bar, false);
                return FollowDoAction::SkipBlock;
            }
        }
        if next_is_bar && !was_cond {
            owners.mark_clean_unhandled_bar_do();
        }
        return FollowDoAction::SkipBlock;
    }
    if let Some(InnerDoOwner::ExpectDo {
        needs_expr,
        has_expr,
        prev_is_op: inner_prev_op,
        bar_mode,
    }) = owners.inner.last().copied()
    {
        if !needs_expr {
            owners.pop();
        } else if has_expr && !inner_prev_op {
            match bar_mode {
                BarBodyMode::Disallow { tentative } => {
                    if !next_is_bar {
                        if tentative > 0 {
                            transfer_tentative_upward(owners, false, barless_arms);
                        } else {
                            owners.pop();
                        }
                    }
                }
                BarBodyMode::Require {
                    prev_was_cond,
                    tentative_bar,
                } => {
                    if prev_was_cond && next_is_bar && tentative_bar == 0 {
                        if let Some(InnerDoOwner::ExpectDo {
                            bar_mode: ref mut bm,
                            ..
                        }) = owners.inner.last_mut()
                        {
                            bm.set_tentative(1);
                        }
                        owners.unmark_top_unsat();
                    } else if tentative_bar > 0 {
                        transfer_tentative_upward(owners, next_is_bar, barless_arms);
                    } else if next_is_bar || barless_arms {
                        owners.pop();
                    }
                }
                BarBodyMode::Optional {
                    prev_was_cond,
                    tentative_bar,
                } => {
                    if prev_was_cond && next_is_bar && tentative_bar == 0 {
                        if let Some(InnerDoOwner::ExpectDo {
                            bar_mode: ref mut bm,
                            ..
                        }) = owners.inner.last_mut()
                        {
                            bm.set_tentative(1);
                        }
                        owners.unmark_top_unsat();
                    } else if tentative_bar > 0 {
                        transfer_tentative_upward(owners, next_is_bar, barless_arms);
                    } else {
                        owners.pop();
                    }
                }
            }
        }
    }
    FollowDoAction::SkipBlock
}

fn skip_tok_balanced_delim_inline(
    tokens: &[Spanned<Token>],
    open_idx: usize,
    index_base: usize,
    cache: &mut TokenLookaheadCache,
) -> usize {
    if let Some(&abs_end) = cache.delim_end.get(&(index_base + open_idx)) {
        if abs_end > index_base + open_idx {
            return abs_end - index_base;
        }
    }
    let Token::Open(ref first_delim) = tokens[open_idx].item else {
        return open_idx + 1;
    };
    let mut stack: Vec<(usize, Delim)> = vec![(open_idx, first_delim.clone())];
    let mut p = open_idx + 1;
    while p < tokens.len() && !stack.is_empty() {
        match &tokens[p].item {
            Token::Open(d) => {
                if let Some(&abs_end) = cache.delim_end.get(&(index_base + p)) {
                    if abs_end > index_base + p {
                        p = abs_end - index_base;
                        continue;
                    }
                }
                stack.push((p, d.clone()));
                p += 1;
            }
            Token::Close(c) => {
                let matches_top = match (stack.last().map(|(_, d)| d), c) {
                    (Some(Delim::Set), Delim::Curly) => true,
                    (Some(Delim::FnParen), Delim::Paren) => true,
                    (Some(d), c) => d == c,
                    _ => false,
                };
                p += 1;
                if matches_top {
                    let (o, _) = stack.pop().unwrap();
                    cache.delim_end.insert(index_base + o, index_base + p);
                }
            }
            _ => p += 1,
        }
    }
    for (o, _) in stack {
        cache
            .delim_end
            .insert(index_base + o, index_base + tokens.len());
    }
    p
}

#[inline]
fn finish_tok_follow_do(
    cache: &mut TokenLookaheadCache,
    start_key: usize,
    frame: &mut TokFollowFrame,
    res: bool,
    hit_do_pos: Option<usize>,
) -> TokStepAction {
    cache.following_do.insert(start_key, res);
    commit_clean_follow(
        &mut cache.follow_from_clean,
        &mut frame.owners,
        &mut frame.visited_clean,
        res,
        hit_do_pos,
    );
    commit_hard_false(
        &mut cache.follow_hard_false,
        &mut frame.owners,
        &mut frame.visited_suffix,
        res,
        frame.saw_soft_stop,
    );
    TokStepAction::Return(TokLookVal::Bool(res))
}

#[inline]
fn finish_tok_follow_do_block(
    cache: &mut TokenLookaheadCache,
    index_base: usize,
    start_key: usize,
    frame: &mut TokFollowFrame,
    do_pos: usize,
    next_is_bar: bool,
) -> Option<TokStepAction> {
    let abs_do_pos = index_base + do_pos;
    let after_do = do_pos + 1;
    let bar_pre_len = prepare_clean_bar_do(&mut frame.owners, &mut frame.visited_clean, next_is_bar);
    let action = follow_owners_on_do(&mut frame.owners, frame.prev_is_op, next_is_bar);
    finish_clean_bar_do(
        &mut cache.follow_from_clean,
        &mut frame.owners,
        &mut frame.visited_clean,
        bar_pre_len,
        abs_do_pos,
    );
    if action == FollowDoAction::ReturnTrue {
        return Some(finish_tok_follow_do(
            cache,
            start_key,
            frame,
            true,
            Some(abs_do_pos),
        ));
    }
    let grammar_action = WaitGrammarAction::from_follow_action(action);
    if let Some(&cached) = cache.do_block_end.get(&(index_base + after_do)) {
        let Some(info) = cached else {
            return Some(finish_tok_follow_do(cache, start_key, frame, false, None));
        };
        if apply_grammar_action_with_clean(
            &mut cache.follow_from_clean,
            &mut frame.owners,
            &mut frame.visited_clean,
            grammar_action,
            info,
            abs_do_pos,
        ) {
            return Some(finish_tok_follow_do(
                cache,
                start_key,
                frame,
                true,
                Some(abs_do_pos),
            ));
        }
        follow_owners_on_group_complete(&mut frame.owners);
        frame.prev = SkipPrev::Other;
        frame.prev_is_op = false;
        frame.after_sep = false;
        frame.after_op = false;
        frame.after_kw_cont = false;
        frame.pos = info.end - index_base;
        frame.phase = TokFollowPhase::ScanAfter;
        return None;
    }
    frame.phase = TokFollowPhase::WaitSkipDo {
        do_pos,
        grammar_action,
    };
    Some(TokStepAction::Push(new_tok_do_block_frame(after_do)))
}

fn step_tok_follow_do(
    tokens: &[Spanned<Token>],
    index_base: usize,
    cache: &mut TokenLookaheadCache,
    frame: &mut TokFollowFrame,
    mut resumed: Option<TokLookVal>,
) -> TokStepAction {
    let start_key = index_base + frame.after_do_idx;
    match frame.phase {
        TokFollowPhase::WaitBlockEnd => {
            let block_info = if let Some(TokLookVal::DoEnd(info)) = resumed.take() {
                info
            } else if let Some(&cached) = cache.do_block_end.get(&start_key) {
                cached.map(|info| DoBlockInfo {
                    end: info.end - index_base,
                    ..info
                })
            } else {
                return TokStepAction::Push(new_tok_do_block_frame(frame.after_do_idx));
            };
            let Some(info) = block_info else {
                return finish_tok_follow_do(cache, start_key, frame, false, None);
            };
            frame.pos = info.end;
            frame.phase = TokFollowPhase::ScanAfter;
        }
        TokFollowPhase::WaitDiscard => {
            let Some(TokLookVal::Discard(next_pos, _)) = resumed.take() else {
                unreachable!();
            };
            if next_pos <= frame.pos {
                return finish_tok_follow_do(cache, start_key, frame, false, None);
            }
            frame.pos = next_pos;
            frame.phase = TokFollowPhase::ScanAfter;
        }
        TokFollowPhase::WaitBar { do_pos } => {
            let Some(TokLookVal::Bool(next_is_bar)) = resumed.take() else {
                unreachable!();
            };
            if let Some(act) = finish_tok_follow_do_block(
                cache,
                index_base,
                start_key,
                frame,
                do_pos,
                next_is_bar,
            ) {
                return act;
            }
        }
        TokFollowPhase::WaitSkipDo {
            do_pos,
            grammar_action,
        } => {
            let Some(TokLookVal::DoEnd(info)) = resumed.take() else {
                unreachable!();
            };
            let Some(info) = info else {
                return finish_tok_follow_do(cache, start_key, frame, false, None);
            };
            let abs_do_pos = index_base + do_pos;
            if apply_grammar_action_with_clean(
                &mut cache.follow_from_clean,
                &mut frame.owners,
                &mut frame.visited_clean,
                grammar_action,
                info,
                abs_do_pos,
            ) {
                return finish_tok_follow_do(cache, start_key, frame, true, Some(abs_do_pos));
            }
            follow_owners_on_group_complete(&mut frame.owners);
            frame.prev = SkipPrev::Other;
            frame.prev_is_op = false;
            frame.after_sep = false;
            frame.after_op = false;
            frame.after_kw_cont = false;
            frame.pos = info.end;
            frame.phase = TokFollowPhase::ScanAfter;
        }
        TokFollowPhase::ScanAfter => {}
    }

    while frame.pos < tokens.len() {
        let pos = frame.pos;
        let next = tokens.get(pos + 1).map(|t| &t.item);
        match &tokens[pos].item {
            Token::Sep => {
                frame.after_sep = true;
                frame.pos += 1;
                continue;
            }
            Token::Discard => {
                if let Some(&(abs_end, _)) = cache.discard_end.get(&(index_base + pos)) {
                    if abs_end <= index_base + pos {
                        break;
                    }
                    frame.pos = abs_end - index_base;
                    continue;
                }
                frame.phase = TokFollowPhase::WaitDiscard;
                return TokStepAction::Push(new_tok_discard_frame(pos));
            }
            _ => {}
        }

        if frame.after_sep && !frame.after_op && !frame.after_kw_cont {
            let continues = match &tokens[pos].item {
                Token::Op(op, spacing) => {
                    let is_attached_unary =
                        matches!(op.as_str(), "-" | "+" | ".") && spacing.is_prefix();
                    !matches!(op.as_str(), "@" | "$" | "..$" | "$$" | ".." | "->")
                        && !is_attached_unary
                }
                Token::Iden(s) => {
                    matches!(s.as_str(), "and" | "or" | "mod" | "rem" | "with")
                        && !matches!(next, Some(Token::Op(op, _)) if op == "::" || op == "=")
                }
                _ => false,
            };
            if !continues {
                break;
            }
        }

        if !frame.prev_is_op
            && !frame.after_op
            && !frame.after_kw_cont
            && matches!(frame.prev, SkipPrev::Other | SkipPrev::Label)
        {
            let clean_key = index_base + pos;
            if check_and_record_hard_false(
                &cache.follow_hard_false,
                &mut frame.owners,
                &mut frame.visited_suffix,
                clean_key,
            ) {
                return finish_tok_follow_do(cache, start_key, frame, false, None);
            }
            match check_and_record_clean(
                &cache.follow_from_clean,
                &mut frame.owners,
                &mut frame.visited_clean,
                clean_key,
            ) {
                CleanProbeAction::Continue => {}
                CleanProbeAction::Return(cached, hit_do) => {
                    frame.saw_soft_stop = true;
                    return finish_tok_follow_do(cache, start_key, frame, cached, hit_do);
                }
                CleanProbeAction::JumpToDo(abs_do_pos) => {
                    frame.pos = abs_do_pos - index_base;
                    frame.prev = SkipPrev::Other;
                    frame.prev_is_op = false;
                    frame.after_sep = false;
                    frame.after_op = false;
                    frame.after_kw_cont = false;
                    continue;
                }
            }
        }

        match &tokens[pos].item {
            Token::Semi | Token::Close(_) => break,
            Token::Open(Delim::DoEnd) => {
                let after_do = pos + 1;
                let next_is_bar = if let Some(&cached) = cache.next_is_bar.get(&(index_base + after_do))
                {
                    cached
                } else {
                    frame.phase = TokFollowPhase::WaitBar { do_pos: pos };
                    return TokStepAction::Push(TokLookFrame::BarQuery {
                        start_idx: after_do,
                        pos: after_do,
                    });
                };
                if let Some(act) = finish_tok_follow_do_block(
                    cache,
                    index_base,
                    start_key,
                    frame,
                    pos,
                    next_is_bar,
                ) {
                    return act;
                }
                continue;
            }
            Token::Open(_) => {
                frame.pos = skip_tok_balanced_delim_inline(tokens, pos, index_base, cache);
                follow_owners_on_group_complete(&mut frame.owners);
                frame.prev = SkipPrev::Other;
                frame.prev_is_op = false;
                frame.after_sep = false;
                frame.after_op = false;
                frame.after_kw_cont = false;
                continue;
            }
            Token::Iden(s) if s == "do" || s == "end" => {
                let next_is_eq = matches!(next, Some(Token::Op(op, _)) if op == "=");
                let next_is_colon = matches!(next, Some(Token::Op(op, _)) if op == "::");
                let after_rule_kw = frame.prev == SkipPrev::RuleKw
                    && (matches!(next, Some(Token::Open(Delim::Curly)))
                        || matches!(
                            next,
                            Some(Token::Lit(Lit::Regex(rx))) if rx.grammar_origin().is_some()
                        ));
                let is_exempt = frame.prev == SkipPrev::Dot || after_rule_kw || next_is_eq;
                if !is_exempt {
                    if s == "end" {
                        break;
                    }
                    let after_do = pos + 1;
                    let next_is_bar =
                        if let Some(&cached) = cache.next_is_bar.get(&(index_base + after_do)) {
                            cached
                        } else {
                            frame.phase = TokFollowPhase::WaitBar { do_pos: pos };
                            return TokStepAction::Push(TokLookFrame::BarQuery {
                                start_idx: after_do,
                                pos: after_do,
                            });
                        };
                    if let Some(act) = finish_tok_follow_do_block(
                        cache,
                        index_base,
                        start_key,
                        frame,
                        pos,
                        next_is_bar,
                    ) {
                        return act;
                    }
                    continue;
                }
                follow_owners_on_atom(&mut frame.owners);
                let _ = next_is_colon;
                frame.prev = SkipPrev::Other;
                frame.prev_is_op = false;
                frame.after_sep = false;
                frame.after_op = false;
                frame.after_kw_cont = false;
                frame.pos += 1;
            }
            Token::Op(op, spacing) => {
                if !frame.owners.has_non_tentative() && op == "," {
                    frame.saw_soft_stop = true;
                    break;
                }
                let abs_pos = index_base + pos;
                if op != "."
                    && frame.prev != SkipPrev::Dot
                    && (frame.prev_is_op
                        || frame.after_op
                        || frame.after_kw_cont
                        || !matches!(frame.prev, SkipPrev::Other | SkipPrev::Label))
                    && check_and_record_hard_false(
                        &cache.follow_hard_false,
                        &mut frame.owners,
                        &mut frame.visited_suffix,
                        abs_pos,
                    )
                {
                    return finish_tok_follow_do(cache, start_key, frame, false, None);
                }
                if let Some((b_abs, had_unmatched_with)) =
                    follow_owners_on_op(&mut frame.owners, op, *spacing)
                {
                    cache
                        .bind_eq_end
                        .insert(b_abs, (abs_pos + 1, had_unmatched_with));
                }
                frame.prev = if op == "." {
                    SkipPrev::Dot
                } else {
                    SkipPrev::Other
                };
                frame.prev_is_op = true;
                frame.after_sep = false;
                frame.after_op = true;
                frame.after_kw_cont = false;
                frame.pos += 1;
            }
            Token::Iden(s) => {
                let next_is_field_op =
                    matches!(next, Some(Token::Op(op, _)) if op == "=" || op == "::");
                let prev_is_dot = frame.prev == SkipPrev::Dot;
                let abs_pos = index_base + pos;
                if !prev_is_dot && !next_is_field_op {
                    if s == "with"
                        && (frame.prev_is_op
                            || frame.after_op
                            || frame.after_kw_cont
                            || !matches!(frame.prev, SkipPrev::Other | SkipPrev::Label))
                        && check_and_record_hard_false(
                            &cache.follow_hard_false,
                            &mut frame.owners,
                            &mut frame.visited_suffix,
                            abs_pos,
                        )
                    {
                        return finish_tok_follow_do(cache, start_key, frame, false, None);
                    }
                    if matches!(s.as_str(), "handle" | "restart") {
                        if let Some(&after_with_abs) = cache.handle_with_end.get(&abs_pos) {
                            if after_with_abs > abs_pos {
                                follow_owners_on_handle_skip(&mut frame.owners);
                                frame.after_kw_cont = true;
                                frame.prev = SkipPrev::Other;
                                frame.prev_is_op = true;
                                frame.after_sep = false;
                                frame.after_op = false;
                                frame.pos = after_with_abs - index_base;
                                continue;
                            }
                        }
                    } else if matches!(s.as_str(), "if-let" | "when-match") {
                        if let Some(&(after_eq_abs, had_unmatched_with)) =
                            cache.bind_eq_end.get(&abs_pos)
                        {
                            if after_eq_abs > abs_pos
                                && (!had_unmatched_with
                                    || !frame.owners.has_handle_before_with())
                            {
                                if had_unmatched_with {
                                    frame.owners.record_unmatched_with_skip();
                                }
                                follow_owners_on_bind_skip(&mut frame.owners);
                                frame.after_kw_cont = false;
                                frame.prev = SkipPrev::Other;
                                frame.prev_is_op = true;
                                frame.after_sep = false;
                                frame.after_op = true;
                                frame.pos = after_eq_abs - index_base;
                                continue;
                            }
                        }
                    }
                }
                let (sets_op, stop, matched_handle) = follow_owners_on_word(
                    &mut frame.owners,
                    s,
                    prev_is_dot,
                    next_is_field_op,
                    abs_pos,
                );
                if let Some(h_abs) = matched_handle {
                    cache.handle_with_end.insert(h_abs, abs_pos + 1);
                }
                if stop {
                    frame.saw_soft_stop = true;
                    break;
                }
                frame.after_kw_cont = !prev_is_dot
                    && !next_is_field_op
                    && matches!(s.as_str(), "if" | "and" | "or" | "mod" | "rem" | "with");
                frame.prev = if !prev_is_dot && matches!(s.as_str(), "token" | "rule" | "regex") {
                    SkipPrev::RuleKw
                } else {
                    SkipPrev::Other
                };
                frame.prev_is_op = sets_op;
                frame.after_sep = false;
                frame.after_op = false;
                frame.pos += 1;
            }
            Token::Label(_) => {
                follow_owners_on_atom(&mut frame.owners);
                frame.prev = SkipPrev::Label;
                frame.prev_is_op = false;
                frame.after_sep = false;
                frame.after_op = false;
                frame.after_kw_cont = false;
                frame.pos += 1;
            }
            Token::Lit(_) | Token::Placeholder(_) => {
                follow_owners_on_group_complete(&mut frame.owners);
                frame.prev = SkipPrev::Other;
                frame.prev_is_op = false;
                frame.after_sep = false;
                frame.after_op = false;
                frame.after_kw_cont = false;
                frame.pos += 1;
            }
            Token::Sep | Token::Discard => unreachable!(),
        }
    }

    finish_tok_follow_do(cache, start_key, frame, false, None)
}

fn run_tok_lookahead(
    tokens: &[Spanned<Token>],
    index_base: usize,
    cache: &mut TokenLookaheadCache,
    initial: TokLookFrame,
) -> TokLookVal {
    let mut stack: Vec<TokLookFrame> = vec![initial];
    let mut resumed: Option<TokLookVal> = None;
    loop {
        let action = match stack.last_mut().unwrap() {
            TokLookFrame::GroupScan(frame) => {
                step_tok_group_scan(tokens, index_base, cache, frame, resumed.take())
            }
            TokLookFrame::BarQuery { start_idx, pos } => {
                let s = *start_idx;
                step_tok_bar_query(tokens, index_base, cache, s, pos, resumed.take())
            }
            TokLookFrame::FollowDo(frame) => {
                step_tok_follow_do(tokens, index_base, cache, frame, resumed.take())
            }
        };
        match action {
            TokStepAction::Push(child) => stack.push(child),
            TokStepAction::Return(val) => {
                stack.pop();
                if stack.is_empty() {
                    return val;
                }
                resumed = Some(val);
            }
        }
    }
}

/// Skips a complete `#_ <form>` discard sequence starting at `tokens[discard_idx]`
/// (mirroring `Reader::discard_one` and `SliceStmtChecker::discard_one`),
/// including chained `#_ #_ a b`, prefix operators, `@pub { ... }`, nominal
/// `Label { ... }`, balanced delimiters, `do ... end` (with `else if ... do`
/// chains and `{ do }` / `{ end }` record punning), nested `#_` discards, and
/// tight `.field` chains.
///
/// Returns `(next_idx, saw_sep)` where `next_idx` is the first token index
/// after the discarded form (leaving malformed boundary tokens such as `;`,
/// `)`, or `end` unconsumed) and `saw_sep` reports whether a `Token::Sep`
/// appeared between the outermost `#_` and its discarded form.
pub(crate) fn skip_discard_in_tokens_cached(
    tokens: &[Spanned<Token>],
    discard_idx: usize,
    cache: &mut TokenLookaheadCache,
) -> (usize, bool) {
    if !matches!(tokens.get(discard_idx).map(|t| &t.item), Some(Token::Discard)) {
        return (discard_idx, false);
    }
    if let Some(&(abs_end, saw_sep)) = cache.discard_end.get(&discard_idx) {
        return (abs_end, saw_sep);
    }
    match run_tok_lookahead(tokens, 0, cache, new_tok_discard_frame(discard_idx)) {
        TokLookVal::Discard(end_pos, saw_sep) => (end_pos, saw_sep),
        _ => unreachable!(),
    }
}

/// Like [`next_non_sep_is_bar_cached`], starting at `start` and offsetting
/// cache keys by `index_base` so advancing slice windows (such as `Reader`'s
/// `IntoIter::as_slice`) share one memoization table across the entire pass.
#[inline]
pub(crate) fn next_non_sep_is_bar_from_cached_with_base(
    toks: &[Spanned<Token>],
    start: usize,
    index_base: usize,
    cache: &mut TokenLookaheadCache,
) -> bool {
    if let Some(&cached) = cache.next_is_bar.get(&(index_base + start)) {
        return cached;
    }
    match run_tok_lookahead(
        toks,
        index_base,
        cache,
        TokLookFrame::BarQuery {
            start_idx: start,
            pos: start,
        },
    ) {
        TokLookVal::Bool(res) => res,
        _ => unreachable!(),
    }
}

/// Returns `true` when the first non-separator, non-discarded token strictly
/// after `toks[idx]` is a bare `|` operator (identifying `do | ... end` arms blocks),
/// memoizing `#_` spans and bar verdicts in `cache`.
#[inline]
pub(crate) fn next_non_sep_is_bar_cached(
    toks: &[Spanned<Token>],
    idx: usize,
    cache: &mut TokenLookaheadCache,
) -> bool {
    next_non_sep_is_bar_from_cached_with_base(toks, idx + 1, 0, cache)
}

/// Returns `(has_top_level_else, eligible_grammar, can_be_arms)` for the
/// `do ... end` block starting at `toks[after_do_idx..]`, memoizing via
/// `cache.do_block_end`.
#[inline]
pub(crate) fn tokens_do_block_info_cached(
    toks: &[Spanned<Token>],
    after_do_idx: usize,
    index_base: usize,
    cache: &mut TokenLookaheadCache,
) -> (bool, bool, bool) {
    if let Some(&cached) = cache.do_block_end.get(&(index_base + after_do_idx)) {
        return cached.map_or((false, true, false), |info| {
            (info.has_else, info.eligible_grammar, info.can_be_arms)
        });
    }
    match run_tok_lookahead(toks, index_base, cache, new_tok_do_block_frame(after_do_idx)) {
        TokLookVal::DoEnd(info) => info.map_or((false, true, false), |bi| {
            (bi.has_else, bi.eligible_grammar, bi.can_be_arms)
        }),
        _ => unreachable!(),
    }
}

/// Returns `true` when the `do ... end` block starting at `toks[after_do_idx..]`
/// is eligible as a `grammar` body (no top-level `else`, not starting with `|`,
/// and not a barless arrow-arms block), memoizing via `cache.do_block_end`.
#[inline]
#[cfg(test)]
pub(crate) fn tokens_do_block_eligible_grammar_cached(
    toks: &[Spanned<Token>],
    after_do_idx: usize,
    index_base: usize,
    cache: &mut TokenLookaheadCache,
) -> bool {
    tokens_do_block_info_cached(toks, after_do_idx, index_base, cache).1
}

/// Returns `true` when a later unowned non-`|` `do` follows on the same `else if`
/// header after the `do ... end` block starting at `toks[after_do_idx..]`.
#[inline]
pub(crate) fn tokens_do_has_following_do_cached(
    toks: &[Spanned<Token>],
    after_do_idx: usize,
    index_base: usize,
    cache: &mut TokenLookaheadCache,
) -> bool {
    if let Some(&cached) = cache.following_do.get(&(index_base + after_do_idx)) {
        return cached;
    }
    match run_tok_lookahead(toks, index_base, cache, new_tok_follow_frame(after_do_idx)) {
        TokLookVal::Bool(res) => res,
        _ => unreachable!(),
    }
}

#[inline]
const fn is_src_op_byte(b: u8) -> bool {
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

/// Advances past an identifier/label starting at `start` in `src[start..end]`,
/// matching `lex::take_ident_len_from`: `'-'` continues the word only when
/// immediately followed by an alphanumeric character (so `x->true` scans `x`
/// followed by `->`).
fn scan_src_word_end(src: &str, start: usize, end: usize) -> usize {
    let bytes = src.as_bytes();
    let Some(first) = src[start..end].chars().next() else {
        return start;
    };
    let mut pos = start + first.len_utf8();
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
                    } else if let Some(ch) = src[pos + 1..end].chars().next() {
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
            let ch = src[pos..end].chars().next().unwrap();
            if ch.is_alphanumeric() {
                pos += ch.len_utf8();
            } else {
                break;
            }
        }
    }
    pos
}

/// Scans a `:keyword` or qualified `:ns/name` / `:net.tls/verify` literal
/// starting at `src[start] == b':'`, returning its end byte offset. Leaves
/// `::`, `:=`, and bare `:` untouched (`None`).
fn scan_src_keyword_end(src: &str, start: usize, end: usize) -> Option<usize> {
    let bytes = src.as_bytes();
    if start + 1 >= end || bytes[start] != b':' {
        return None;
    }
    let next_c = src[start + 1..end].chars().next()?;
    if !(next_c.is_alphabetic() || next_c == '_') {
        return None;
    }
    let mut pos = scan_src_word_end(src, start + 1, end);
    let mut scan = pos;
    let mut found_slash = false;
    while scan < end {
        if bytes[scan] == b'/' {
            found_slash = true;
            break;
        }
        if bytes[scan] == b'.'
            && scan + 1 < end
            && src[scan + 1..end]
                .chars()
                .next()
                .is_some_and(|c| c.is_alphabetic() || c == '_')
        {
            scan = scan_src_word_end(src, scan + 1, end);
            continue;
        }
        break;
    }
    pos = scan;
    if found_slash {
        let after_slash = scan + 1;
        if after_slash < end
            && src[after_slash..end]
                .chars()
                .next()
                .is_some_and(|c| c.is_alphabetic() || c == '_')
        {
            pos = scan_src_word_end(src, after_slash, end);
        }
    }
    Some(pos)
}

fn skip_src_ws_and_comments(src: &str, mut pos: usize, end: usize) -> usize {
    let bytes = src.as_bytes();
    while pos < end {
        let b = bytes[pos];
        if matches!(b, b' ' | b'\t' | b'\n' | b'\r' | 0x0B | 0x0C) {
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
fn skip_src_string(src: &str, start: usize, end: usize) -> usize {
    match src.as_bytes().get(start) {
        Some(b'"') => crate::compiler::lex::scan_double_quoted_string_end(src, start, end)
            .unwrap_or(end),
        Some(b'\'') => crate::compiler::lex::scan_single_quoted_string_end(src, start, end)
            .unwrap_or(end),
        _ => end,
    }
}

fn skip_src_tight_fields(src: &str, mut pos: usize, end: usize) -> usize {
    let bytes = src.as_bytes();
    while pos + 1 < end && bytes[pos] == b'.' && bytes[pos + 1] != b'.' {
        let Some(c) = src[pos + 1..end].chars().next() else {
            break;
        };
        if !(c.is_alphabetic() || c == '_' || c.is_ascii_digit()) {
            break;
        }
        pos = scan_src_word_end(src, pos + 1, end);
    }
    pos
}

fn skip_src_balanced_delim(
    src: &str,
    open_pos: usize,
    end: usize,
    cache: &mut SrcLookaheadCache,
) -> usize {
    if let Some(&cached) = cache.delim_end.get(&open_pos) {
        return cached.min(end);
    }
    let bytes = src.as_bytes();
    let (mut pos, init_close) = if bytes[open_pos] == b'#' {
        (
            open_pos + 2,
            if bytes[open_pos + 1] == b'{' {
                b'}'
            } else {
                b')'
            },
        )
    } else {
        let close = match bytes[open_pos] {
            b'(' => b')',
            b'[' => b']',
            _ => b'}',
        };
        (open_pos + 1, close)
    };
    let mut stack: Vec<(usize, u8)> = vec![(open_pos, init_close)];
    while pos < end && !stack.is_empty() {
        let b = bytes[pos];
        if b == b';' && pos + 1 < end && bytes[pos + 1] == b';' {
            pos += 2;
            while pos < end && bytes[pos] != b'\n' {
                pos += 1;
            }
            continue;
        }
        if matches!(b, b'"' | b'\'') {
            pos = skip_src_string(src, pos, end);
            continue;
        }
        if b == b'/' {
            if let Some(rx_end) = crate::compiler::lex::scan_ad_hoc_regex_span(&src[..end], pos) {
                pos = rx_end.unwrap_or(end);
                continue;
            }
        }
        if b == b'#' && pos + 1 < end && matches!(bytes[pos + 1], b'{' | b'(') {
            if let Some(&cached) = cache.delim_end.get(&pos) {
                pos = cached.min(end);
                continue;
            }
            let close = if bytes[pos + 1] == b'{' { b'}' } else { b')' };
            stack.push((pos, close));
            pos += 2;
            continue;
        }
        if matches!(b, b'(' | b'[' | b'{') {
            if let Some(&cached) = cache.delim_end.get(&pos) {
                pos = cached.min(end);
                continue;
            }
            let close = match b {
                b'(' => b')',
                b'[' => b']',
                _ => b'}',
            };
            stack.push((pos, close));
            pos += 1;
        } else if matches!(b, b')' | b']' | b'}') {
            if stack.last().map(|&(_, c)| c) == Some(b) {
                let (o_pos, _) = stack.pop().unwrap();
                cache.delim_end.insert(o_pos, pos + 1);
            }
            pos += 1;
        } else {
            let ch = src[pos..end].chars().next().unwrap();
            pos += ch.len_utf8();
        }
    }
    for (o_pos, _) in stack {
        cache.delim_end.insert(o_pos, end);
    }
    pos
}

struct SrcDiscardFrame {
    start_pos: usize,
    base_depth: usize,
    saved_prev_is_dot: bool,
    saved_prev_is_rule_kw: bool,
    saw_sep: bool,
}

struct SrcDoFrame {
    after_do_pos: usize,
    tracker: DoEndElseTracker,
    grammar_track: GrammarBodyTrack,
    prev_continues_nl: bool,
    pending_nl: bool,
}

enum SrcScanMode {
    Discard {
        start_pos: usize,
        discard_stack: Vec<SrcDiscardFrame>,
    },
    DoBlock {
        after_do_pos: usize,
    },
}

enum PendingSrcSub {
    Bar { after_do_pos: usize },
    GrammarCheck { after_do_pos: usize, next_is_bar: bool },
    Follow { after_do_pos: usize, next_is_bar: bool },
}

struct SrcGroupScanFrame {
    mode: SrcScanMode,
    pos: usize,
    do_stack: Vec<SrcDoFrame>,
    prev_is_dot: bool,
    prev_is_rule_kw: bool,
    pending: Option<PendingSrcSub>,
}

#[derive(Clone, Copy)]
enum SrcFollowPhase {
    WaitBlockEnd,
    ScanAfter,
    WaitDiscard,
    WaitBar { do_pos: usize, after_do_pos: usize },
    WaitSkipDo {
        do_pos: usize,
        grammar_action: WaitGrammarAction,
    },
}

struct SrcFollowFrame {
    after_do_pos: usize,
    phase: SrcFollowPhase,
    pos: usize,
    owners: FollowOwnerState,
    prev_is_dot: bool,
    prev_is_rule_kw: bool,
    prev_is_op: bool,
    after_sep: bool,
    after_op: bool,
    after_kw_cont: bool,
    visited_clean: Vec<CleanCheckpoint>,
    visited_suffix: Vec<SuffixCheckpoint>,
    saw_soft_stop: bool,
}

enum SrcLookFrame {
    GroupScan(Box<SrcGroupScanFrame>),
    BarQuery { start_pos: usize, pos: usize },
    FollowDo(Box<SrcFollowFrame>),
}

enum SrcLookVal {
    Discard(usize, bool),
    Bool(bool),
    DoEnd(Option<DoBlockInfo>),
}

enum SrcStepAction {
    Push(SrcLookFrame),
    Return(SrcLookVal),
}

fn new_src_discard_frame(discard_pos: usize) -> SrcLookFrame {
    SrcLookFrame::GroupScan(Box::new(SrcGroupScanFrame {
        mode: SrcScanMode::Discard {
            start_pos: discard_pos,
            discard_stack: vec![SrcDiscardFrame {
                start_pos: discard_pos,
                base_depth: 0,
                saved_prev_is_dot: false,
                saved_prev_is_rule_kw: false,
                saw_sep: false,
            }],
        },
        pos: discard_pos + 2,
        do_stack: Vec::new(),
        prev_is_dot: false,
        prev_is_rule_kw: false,
        pending: None,
    }))
}

fn new_src_do_block_frame(after_do_pos: usize) -> SrcLookFrame {
    SrcLookFrame::GroupScan(Box::new(SrcGroupScanFrame {
        mode: SrcScanMode::DoBlock { after_do_pos },
        pos: after_do_pos,
        do_stack: vec![SrcDoFrame {
            after_do_pos,
            tracker: DoEndElseTracker::default(),
            grammar_track: GrammarBodyTrack::default(),
            prev_continues_nl: false,
            pending_nl: false,
        }],
        prev_is_dot: false,
        prev_is_rule_kw: false,
        pending: None,
    }))
}

fn new_src_follow_frame(after_do_pos: usize) -> SrcLookFrame {
    SrcLookFrame::FollowDo(Box::new(SrcFollowFrame {
        after_do_pos,
        phase: SrcFollowPhase::WaitBlockEnd,
        pos: after_do_pos,
        owners: FollowOwnerState::default(),
        prev_is_dot: false,
        prev_is_rule_kw: false,
        prev_is_op: false,
        after_sep: false,
        after_op: false,
        after_kw_cont: false,
        visited_clean: Vec::new(),
        visited_suffix: Vec::new(),
        saw_soft_stop: false,
    }))
}

fn pop_src_discard_frame(
    cache: &mut SrcLookaheadCache,
    frame: &mut SrcGroupScanFrame,
) -> Option<(usize, bool)> {
    let SrcScanMode::Discard {
        ref mut discard_stack,
        ..
    } = frame.mode
    else {
        return None;
    };
    let done = discard_stack.pop()?;
    cache
        .discard_end
        .insert(done.start_pos, (frame.pos, done.saw_sep));
    if let Some(parent) = discard_stack.last_mut() {
        if parent.base_depth == done.base_depth {
            parent.saw_sep |= done.saw_sep;
        } else if done.saw_sep {
            if let Some(top) = frame.do_stack.last_mut() {
                top.tracker.on_sep();
            }
        }
    }
    frame.prev_is_dot = done.saved_prev_is_dot;
    frame.prev_is_rule_kw = done.saved_prev_is_rule_kw;
    if discard_stack.is_empty() {
        Some((frame.pos, done.saw_sep))
    } else {
        None
    }
}

fn complete_one_src_discard(
    src: &str,
    end: usize,
    cache: &mut SrcLookaheadCache,
    frame: &mut SrcGroupScanFrame,
) -> Option<(usize, bool)> {
    frame.pos = skip_src_tight_fields(src, frame.pos, end);
    pop_src_discard_frame(cache, frame)
}

fn step_src_discard_base(
    src: &str,
    end: usize,
    cache: &mut SrcLookaheadCache,
    frame: &mut SrcGroupScanFrame,
) -> Option<(usize, bool)> {
    if !matches!(frame.mode, SrcScanMode::Discard { .. }) {
        return None;
    }
    let bytes = src.as_bytes();
    let ws_start = frame.pos;
    frame.pos = skip_src_ws_and_comments(src, frame.pos, end);
    if src[ws_start..frame.pos].contains('\n') {
        if let SrcScanMode::Discard { discard_stack, .. } = &mut frame.mode {
            if let Some(top) = discard_stack.last_mut() {
                top.saw_sep = true;
            }
        }
    }
    if frame.pos >= end {
        return None;
    }
    let cur_pos = frame.pos;
    if cur_pos + 2 <= end && bytes[cur_pos] == b'#' && bytes[cur_pos + 1] == b'_' {
        if let Some(&(cached_end, saw_sep)) = cache.discard_end.get(&cur_pos) {
            if cached_end > cur_pos {
                if saw_sep {
                    if let SrcScanMode::Discard { discard_stack, .. } = &mut frame.mode {
                        if let Some(top) = discard_stack.last_mut() {
                            top.saw_sep = true;
                        }
                    }
                }
                frame.pos = cached_end.min(end);
                return None;
            }
        }
        let base_depth = frame.do_stack.len();
        if let SrcScanMode::Discard { discard_stack, .. } = &mut frame.mode {
            let (saved_prev_is_dot, saved_prev_is_rule_kw) = discard_stack
                .last()
                .map_or((frame.prev_is_dot, frame.prev_is_rule_kw), |d| {
                    (d.saved_prev_is_dot, d.saved_prev_is_rule_kw)
                });
            discard_stack.push(SrcDiscardFrame {
                start_pos: cur_pos,
                base_depth,
                saved_prev_is_dot,
                saved_prev_is_rule_kw,
                saw_sep: false,
            });
        }
        frame.pos += 2;
        return None;
    }
    let b = bytes[cur_pos];
    if matches!(b, b')' | b']' | b'}' | b';') {
        return pop_src_discard_frame(cache, frame);
    }
    if matches!(b, b'-' | b'+')
        && cur_pos + 1 < end
        && !src[cur_pos + 1..end]
            .chars()
            .next()
            .is_some_and(char::is_whitespace)
        && !matches!(bytes[cur_pos + 1], b')' | b']' | b'}' | b';')
        && !is_src_op_byte(bytes[cur_pos + 1])
    {
        frame.pos += 1;
        return None;
    }
    if b == b'.'
        && cur_pos + 2 < end
        && bytes[cur_pos + 1] == b'.'
        && !src[cur_pos + 2..end]
            .chars()
            .next()
            .is_some_and(char::is_whitespace)
        && !matches!(bytes[cur_pos + 2], b')' | b']' | b'}' | b';')
        && !is_src_op_byte(bytes[cur_pos + 2])
    {
        frame.pos += 2;
        return None;
    }
    if b == b'.' && cur_pos + 1 < end && bytes[cur_pos + 1] != b'.' {
        let after = skip_src_tight_fields(src, cur_pos, end);
        if after > cur_pos {
            frame.pos = after;
            return complete_one_src_discard(src, end, cache, frame);
        }
    }
    if b == b'@' {
        frame.pos += 1;
        let mut p1 = frame.pos;
        while p1 < end {
            let Some(ch) = src[p1..end].chars().next() else {
                break;
            };
            if ch != '\n' && ch.is_whitespace() {
                p1 += ch.len_utf8();
            } else {
                break;
            }
        }
        if p1 + 3 <= end
            && &bytes[p1..p1 + 3] == b"pub"
            && scan_src_word_end(src, p1, end) == p1 + 3
        {
            frame.pos = p1 + 3;
            let p2 = skip_src_ws_and_comments(src, frame.pos, end);
            if src[frame.pos..p2].contains('\n') {
                if let SrcScanMode::Discard { discard_stack, .. } = &mut frame.mode {
                    if let Some(top) = discard_stack.last_mut() {
                        top.saw_sep = true;
                    }
                }
            }
            if p2 < end && bytes[p2] == b'{' {
                frame.pos = skip_src_balanced_delim(src, p2, end, cache);
                return complete_one_src_discard(src, end, cache, frame);
            }
        }
        return None;
    }
    if matches!(b, b'"' | b'\'') {
        frame.pos = skip_src_string(src, cur_pos, end);
        return complete_one_src_discard(src, end, cache, frame);
    }
    if b == b'/' {
        if let Some(rx_end) = crate::compiler::lex::scan_ad_hoc_regex_span(&src[cur_pos..end], 0) {
            frame.pos = rx_end.map_or(end, |rel| cur_pos + rel);
            return complete_one_src_discard(src, end, cache, frame);
        }
    }
    if matches!(b, b'(' | b'[' | b'{')
        || (b == b'#' && cur_pos + 1 < end && matches!(bytes[cur_pos + 1], b'{' | b'('))
    {
        frame.pos = skip_src_balanced_delim(src, cur_pos, end, cache);
        return complete_one_src_discard(src, end, cache, frame);
    }
    let tok_start = cur_pos;
    let first_ch = src[cur_pos..end].chars().next().unwrap();
    if first_ch.is_alphabetic() || first_ch == '_' {
        let is_label = first_ch.is_uppercase();
        frame.pos = scan_src_word_end(src, tok_start, end);
        let word = &src[tok_start..frame.pos];
        if word == "end" {
            frame.pos = tok_start;
            return pop_src_discard_frame(cache, frame);
        }
        if word == "do" {
            if let Some(&cached) = cache.do_block_end.get(&frame.pos) {
                frame.pos = cached.map_or(end, |info| info.end.min(end));
                return complete_one_src_discard(src, end, cache, frame);
            }
            let after_do_pos = frame.pos;
            frame.do_stack.push(SrcDoFrame {
                after_do_pos,
                tracker: DoEndElseTracker::default(),
                grammar_track: GrammarBodyTrack::default(),
                prev_continues_nl: false,
                pending_nl: false,
            });
            frame.prev_is_dot = false;
            frame.prev_is_rule_kw = false;
            return None;
        }
        if is_label {
            let mut p2 = frame.pos;
            while p2 < end && matches!(bytes[p2], b' ' | b'\t' | b'\r') {
                p2 += 1;
            }
            if p2 < end && bytes[p2] == b'{' {
                frame.pos = skip_src_balanced_delim(src, p2, end, cache);
            }
        }
        return complete_one_src_discard(src, end, cache, frame);
    }
    if first_ch.is_ascii_digit() {
        while frame.pos < end {
            let ch = src[frame.pos..end].chars().next().unwrap();
            if ch.is_alphanumeric() || ch == '_' || ch == '.' {
                frame.pos += ch.len_utf8();
            } else {
                break;
            }
        }
        return complete_one_src_discard(src, end, cache, frame);
    }
    if let Some(kw_end) = scan_src_keyword_end(src, cur_pos, end) {
        frame.pos = kw_end;
        return complete_one_src_discard(src, end, cache, frame);
    }
    if b == b'%' {
        frame.pos += 1;
        while frame.pos < end && bytes[frame.pos].is_ascii_digit() {
            frame.pos += 1;
        }
        return complete_one_src_discard(src, end, cache, frame);
    }
    if b == b',' {
        frame.pos += 1;
        return complete_one_src_discard(src, end, cache, frame);
    }
    if is_src_op_byte(b) {
        while frame.pos < end && is_src_op_byte(bytes[frame.pos]) && bytes[frame.pos] != b',' {
            frame.pos += 1;
        }
        return complete_one_src_discard(src, end, cache, frame);
    }
    frame.pos += first_ch.len_utf8();
    complete_one_src_discard(src, end, cache, frame)
}

fn finish_src_do_pop(
    src: &str,
    end: usize,
    cache: &mut SrcLookaheadCache,
    frame: &mut SrcGroupScanFrame,
    popped: SrcDoFrame,
) -> Option<SrcLookVal> {
    let info = popped.grammar_track.into_info(frame.pos);
    cache.do_block_end.insert(popped.after_do_pos, Some(info));
    if matches!(frame.mode, SrcScanMode::DoBlock { .. }) && frame.do_stack.is_empty() {
        return Some(SrcLookVal::DoEnd(Some(info)));
    }
    let at_discard_base = match &frame.mode {
        SrcScanMode::Discard { discard_stack, .. } => discard_stack
            .last()
            .is_some_and(|d| d.base_depth == frame.do_stack.len()),
        SrcScanMode::DoBlock { .. } => false,
    };
    if at_discard_base {
        if let Some((end_pos, saw_sep)) = complete_one_src_discard(src, end, cache, frame) {
            return Some(SrcLookVal::Discard(end_pos, saw_sep));
        }
        return None;
    }
    if let Some(top) = frame.do_stack.last_mut() {
        top.tracker.on_nested_group_complete();
        top.grammar_track.on_other_token();
        top.prev_continues_nl = false;
        top.pending_nl = false;
    }
    frame.prev_is_dot = false;
    frame.prev_is_rule_kw = false;
    None
}

#[inline]
fn src_is_after_rule_kw(src: &str, end: usize, prev_is_rule_kw: bool, p_next: usize) -> bool {
    if !prev_is_rule_kw || p_next >= end {
        return false;
    }
    let b = src.as_bytes()[p_next];
    b == b'{'
        || b == b'('
        || src[p_next..end].starts_with(":sym")
        || (b == b'/' && crate::compiler::lex::scan_ad_hoc_regex_span(&src[..end], p_next).is_some())
}

fn apply_src_do_decision(
    src: &str,
    end: usize,
    cache: &mut SrcLookaheadCache,
    frame: &mut SrcGroupScanFrame,
    after_do_pos: usize,
    next_is_bar: bool,
    has_following_do: bool,
) -> Option<SrcLookVal> {
    let is_chain = frame
        .do_stack
        .last_mut()
        .is_some_and(|f| f.tracker.on_do_with_lookahead(next_is_bar, has_following_do));
    if is_chain {
        if let Some(&cached) = cache.do_block_end.get(&after_do_pos) {
            match cached {
                Some(info) => {
                    frame.pos = info.end.min(end);
                    if let Some(mut popped) = frame.do_stack.pop() {
                        popped.grammar_track.has_top_level_else |= info.has_else;
                        if let Some(val) = finish_src_do_pop(src, end, cache, frame, popped) {
                            return Some(val);
                        }
                    }
                    return None;
                }
                None => {
                    frame.pos = end;
                    return None;
                }
            }
        }
        if let Some(top) = frame.do_stack.last_mut() {
            top.prev_continues_nl = false;
            top.pending_nl = false;
        }
        frame.prev_is_dot = false;
        frame.prev_is_rule_kw = false;
        frame.pos = after_do_pos;
        return None;
    }
    if let Some(top) = frame.do_stack.last_mut() {
        if top.pending_nl {
            top.grammar_track.on_stmt_sep();
            top.pending_nl = false;
        }
    }
    if let Some(&cached) = cache.do_block_end.get(&after_do_pos) {
        match cached {
            Some(info) => {
                frame.pos = info.end.min(end);
                if let Some(top) = frame.do_stack.last_mut() {
                    top.tracker.on_nested_group_complete();
                    top.grammar_track.on_other_token();
                    top.prev_continues_nl = false;
                    top.pending_nl = false;
                }
                frame.prev_is_dot = false;
                frame.prev_is_rule_kw = false;
                return None;
            }
            None => {
                frame.pos = end;
                return None;
            }
        }
    }
    frame.do_stack.push(SrcDoFrame {
        after_do_pos,
        tracker: DoEndElseTracker::default(),
        grammar_track: GrammarBodyTrack::default(),
        prev_continues_nl: false,
        pending_nl: false,
    });
    frame.prev_is_dot = false;
    frame.prev_is_rule_kw = false;
    frame.pos = after_do_pos;
    None
}

fn step_src_do_after_grammar(
    src: &str,
    end: usize,
    cache: &mut SrcLookaheadCache,
    frame: &mut SrcGroupScanFrame,
    after_do_pos: usize,
    next_is_bar: bool,
) -> Option<SrcStepAction> {
    let needs_follow = frame
        .do_stack
        .last()
        .is_some_and(|f| f.tracker.needs_following_do_lookahead(next_is_bar));
    let has_follow = if needs_follow {
        if let Some(&cached) = cache.following_do.get(&after_do_pos) {
            cached
        } else {
            frame.pending = Some(PendingSrcSub::Follow {
                after_do_pos,
                next_is_bar,
            });
            return Some(SrcStepAction::Push(new_src_follow_frame(after_do_pos)));
        }
    } else {
        false
    };
    apply_src_do_decision(
        src,
        end,
        cache,
        frame,
        after_do_pos,
        next_is_bar,
        has_follow,
    )
    .map(SrcStepAction::Return)
}

fn step_src_do_after_bar(
    src: &str,
    end: usize,
    cache: &mut SrcLookaheadCache,
    frame: &mut SrcGroupScanFrame,
    after_do_pos: usize,
    next_is_bar: bool,
) -> Option<SrcStepAction> {
    let needs_info = frame
        .do_stack
        .last()
        .is_some_and(|f| f.tracker.needs_block_info_check(next_is_bar));
    if needs_info {
        if let Some(&cached) = cache.do_block_end.get(&after_do_pos) {
            let (has_else, elig, can_be_arms) = cached.map_or((false, true, false), |info| {
                (info.has_else, info.eligible_grammar, info.can_be_arms)
            });
            if let Some(top) = frame.do_stack.last_mut() {
                top.tracker.apply_block_info_check(has_else, elig, can_be_arms);
            }
        } else {
            frame.pending = Some(PendingSrcSub::GrammarCheck {
                after_do_pos,
                next_is_bar,
            });
            return Some(SrcStepAction::Push(new_src_do_block_frame(after_do_pos)));
        }
    }
    step_src_do_after_grammar(src, end, cache, frame, after_do_pos, next_is_bar)
}

fn step_src_group_scan(
    src: &str,
    end: usize,
    cache: &mut SrcLookaheadCache,
    frame: &mut SrcGroupScanFrame,
    mut resumed: Option<SrcLookVal>,
) -> SrcStepAction {
    if let Some(pending) = frame.pending.take() {
        let val = resumed.take().expect("resumed value for src sub-query");
        let pending_act = match pending {
            PendingSrcSub::Bar { after_do_pos } => {
                let SrcLookVal::Bool(next_is_bar) = val else {
                    unreachable!();
                };
                step_src_do_after_bar(src, end, cache, frame, after_do_pos, next_is_bar)
            }
            PendingSrcSub::GrammarCheck {
                after_do_pos,
                next_is_bar,
            } => {
                let SrcLookVal::DoEnd(info) = val else {
                    unreachable!();
                };
                let (has_else, elig, can_be_arms) = info.map_or((false, true, false), |bi| {
                    (bi.has_else, bi.eligible_grammar, bi.can_be_arms)
                });
                if let Some(top) = frame.do_stack.last_mut() {
                    top.tracker
                        .apply_block_info_check(has_else, elig, can_be_arms);
                }
                step_src_do_after_grammar(src, end, cache, frame, after_do_pos, next_is_bar)
            }
            PendingSrcSub::Follow {
                after_do_pos,
                next_is_bar,
            } => {
                let SrcLookVal::Bool(has_follow) = val else {
                    unreachable!();
                };
                apply_src_do_decision(
                    src,
                    end,
                    cache,
                    frame,
                    after_do_pos,
                    next_is_bar,
                    has_follow,
                )
                .map(SrcStepAction::Return)
            }
        };
        if let Some(act) = pending_act {
            return act;
        }
    } else if let Some(SrcLookVal::Discard(next_pos, saw_sep)) = resumed.take() {
        if saw_sep {
            if let Some(top) = frame.do_stack.last_mut() {
                top.tracker.on_sep();
            }
        }
        frame.pos = next_pos.min(end);
    }

    let bytes = src.as_bytes();
    while frame.pos < end {
        let at_discard_base = match &frame.mode {
            SrcScanMode::Discard { discard_stack, .. } => discard_stack
                .last()
                .is_some_and(|d| d.base_depth == frame.do_stack.len()),
            SrcScanMode::DoBlock { .. } => false,
        };
        if at_discard_base {
            if let Some((end_pos, saw_sep)) = step_src_discard_base(src, end, cache, frame) {
                return SrcStepAction::Return(SrcLookVal::Discard(end_pos, saw_sep));
            }
            continue;
        }

        let b = bytes[frame.pos];
        if b == b'\n' {
            if let Some(top) = frame.do_stack.last_mut() {
                top.tracker.on_sep();
                if !top.prev_continues_nl {
                    top.pending_nl = true;
                }
            }
            frame.pos += 1;
            continue;
        }
        if matches!(b, b' ' | b'\t' | b'\r' | 0x0B | 0x0C) {
            frame.pos += 1;
            continue;
        }
        if b == b';' {
            if frame.pos + 1 < end && bytes[frame.pos + 1] == b';' {
                frame.pos += 2;
                while frame.pos < end && bytes[frame.pos] != b'\n' {
                    frame.pos += 1;
                }
            } else {
                if let Some(top) = frame.do_stack.last_mut() {
                    top.tracker.on_semi();
                    top.grammar_track.on_stmt_sep();
                    top.prev_continues_nl = false;
                    top.pending_nl = false;
                }
                frame.prev_is_dot = false;
                frame.prev_is_rule_kw = false;
                frame.pos += 1;
            }
            continue;
        }
        if b == b'#' && frame.pos + 1 < end && bytes[frame.pos + 1] == b'_' {
            if let Some(&(cached_end, saw_sep)) = cache.discard_end.get(&frame.pos) {
                if cached_end > frame.pos {
                    if saw_sep {
                        if let Some(top) = frame.do_stack.last_mut() {
                            top.tracker.on_sep();
                        }
                    }
                    frame.pos = cached_end.min(end);
                    continue;
                }
            }
            let d_pos = frame.pos;
            match &mut frame.mode {
                SrcScanMode::Discard { discard_stack, .. } => {
                    discard_stack.push(SrcDiscardFrame {
                        start_pos: d_pos,
                        base_depth: frame.do_stack.len(),
                        saved_prev_is_dot: frame.prev_is_dot,
                        saved_prev_is_rule_kw: frame.prev_is_rule_kw,
                        saw_sep: false,
                    });
                    frame.pos += 2;
                    continue;
                }
                SrcScanMode::DoBlock { .. } => {
                    return SrcStepAction::Push(new_src_discard_frame(d_pos));
                }
            }
        }
        if matches!(b, b'"' | b'\'') {
            frame.pos = skip_src_string(src, frame.pos, end);
            if let Some(top) = frame.do_stack.last_mut() {
                if top.pending_nl {
                    top.grammar_track.on_stmt_sep();
                    top.pending_nl = false;
                }
                top.prev_continues_nl = false;
                top.grammar_track.on_other_token();
                top.tracker.on_nested_group_complete();
            }
            frame.prev_is_dot = false;
            frame.prev_is_rule_kw = false;
            continue;
        }
        if b == b'/' {
            if let Some(rx_end) = crate::compiler::lex::scan_ad_hoc_regex_span(&src[..end], frame.pos) {
                frame.pos = rx_end.unwrap_or(end);
                if let Some(top) = frame.do_stack.last_mut() {
                    if top.pending_nl {
                        top.grammar_track.on_stmt_sep();
                        top.pending_nl = false;
                    }
                    top.prev_continues_nl = false;
                    top.grammar_track.on_other_token();
                    top.tracker.on_nested_group_complete();
                }
                frame.prev_is_dot = false;
                frame.prev_is_rule_kw = false;
                continue;
            }
        }
        if matches!(b, b'(' | b'[' | b'{')
            || (b == b'#' && frame.pos + 1 < end && matches!(bytes[frame.pos + 1], b'{' | b'('))
        {
            frame.pos = skip_src_balanced_delim(src, frame.pos, end, cache);
            if let Some(top) = frame.do_stack.last_mut() {
                if top.pending_nl {
                    top.grammar_track.on_stmt_sep();
                    top.pending_nl = false;
                }
                top.prev_continues_nl = false;
                top.grammar_track.on_other_token();
                top.tracker.on_nested_group_complete();
            }
            frame.prev_is_dot = false;
            frame.prev_is_rule_kw = false;
            continue;
        }
        let ch = src[frame.pos..end].chars().next().unwrap();
        if ch.is_alphabetic() || ch == '_' {
            let w_start = frame.pos;
            frame.pos = scan_src_word_end(src, w_start, end);
            let word = &src[w_start..frame.pos];
            let mut p_next = frame.pos;
            while p_next < end && matches!(bytes[p_next], b' ' | b'\t' | b'\r') {
                p_next += 1;
            }
            let next_is_eq = p_next < end
                && bytes[p_next] == b'='
                && (p_next + 1 >= end || !matches!(bytes[p_next + 1], b'=' | b'>'));
            let next_is_colon = p_next + 1 < end
                && bytes[p_next] == b':'
                && bytes[p_next + 1] == b':'
                && (p_next + 2 >= end || bytes[p_next + 2] != b':');
            let next_is_field_op = next_is_eq || next_is_colon;
            let after_rule_kw = src_is_after_rule_kw(src, end, frame.prev_is_rule_kw, p_next);
            if word == "do" && !frame.prev_is_dot && !next_is_eq && !after_rule_kw {
                let after_do_pos = frame.pos;
                let needs_bar = frame
                    .do_stack
                    .last()
                    .is_some_and(|f| f.tracker.needs_do_bar_lookahead());
                let next_is_bar = if needs_bar {
                    if let Some(&cached) = cache.next_is_bar.get(&after_do_pos) {
                        cached
                    } else {
                        frame.pending = Some(PendingSrcSub::Bar { after_do_pos });
                        return SrcStepAction::Push(SrcLookFrame::BarQuery {
                            start_pos: after_do_pos,
                            pos: after_do_pos,
                        });
                    }
                } else {
                    false
                };
                if let Some(act) =
                    step_src_do_after_bar(src, end, cache, frame, after_do_pos, next_is_bar)
                {
                    return act;
                }
                continue;
            } else if word == "end" && !frame.prev_is_dot && !next_is_eq && !after_rule_kw {
                if let Some(popped) = frame.do_stack.pop() {
                    if let Some(done) = finish_src_do_pop(src, end, cache, frame, popped) {
                        return SrcStepAction::Return(done);
                    }
                }
                continue;
            } else if let Some(top) = frame.do_stack.last_mut() {
                let is_cont_kw = !frame.prev_is_dot
                    && !next_is_field_op
                    && matches!(word, "and" | "or" | "mod" | "rem" | "with");
                if top.pending_nl {
                    if !is_cont_kw {
                        top.grammar_track.on_stmt_sep();
                    }
                    top.pending_nl = false;
                }
                if word == "else" && !frame.prev_is_dot && !next_is_field_op {
                    top.grammar_track.on_else();
                } else {
                    top.grammar_track.on_other_token();
                }
                top.prev_continues_nl = !frame.prev_is_dot
                    && !next_is_field_op
                    && matches!(word, "if" | "and" | "or" | "mod" | "rem" | "with");
                top.tracker.on_word(word, frame.prev_is_dot, next_is_field_op);
            }
            frame.prev_is_rule_kw =
                !frame.prev_is_dot && matches!(word, "token" | "rule" | "regex");
            frame.prev_is_dot = false;
            continue;
        }
        if let Some(kw_end) = scan_src_keyword_end(src, frame.pos, end) {
            let is_rule_mod = frame.prev_is_rule_kw
                && !src[frame.pos..kw_end].contains('/')
                && !src[frame.pos..kw_end].starts_with(":sym");
            frame.pos = kw_end;
            if let Some(top) = frame.do_stack.last_mut() {
                if top.pending_nl {
                    top.grammar_track.on_stmt_sep();
                    top.pending_nl = false;
                }
                top.prev_continues_nl = false;
                top.grammar_track.on_other_token();
                top.tracker.on_nested_group_complete();
            }
            frame.prev_is_dot = false;
            frame.prev_is_rule_kw = is_rule_mod;
            continue;
        }
        if is_src_op_byte(b) {
            let op_start = frame.pos;
            if b == b',' {
                frame.pos += 1;
            } else {
                while frame.pos < end && is_src_op_byte(bytes[frame.pos]) && bytes[frame.pos] != b','
                {
                    frame.pos += 1;
                }
            }
            let op = &src[op_start..frame.pos];
            let space_after = frame.pos >= end
                || matches!(
                    bytes[frame.pos],
                    b' ' | b'\t' | b'\n' | b'\r' | b')' | b']' | b'}' | b';'
                );
            let is_attached_unary = matches!(op, "-" | "+" | ".") && !space_after;
            let is_cont_op =
                !matches!(op, "@" | "$" | "..$" | "$$" | ".." | "->") && !is_attached_unary;
            if let Some(top) = frame.do_stack.last_mut() {
                if top.pending_nl {
                    if !is_cont_op {
                        top.grammar_track.on_stmt_sep();
                    }
                    top.pending_nl = false;
                }
                top.grammar_track.on_op(op);
                top.prev_continues_nl = true;
                top.tracker
                    .on_op_with_spacing(op, src_op_spacing(src, 0, op_start, frame.pos, end));
            }
            frame.prev_is_dot = op == ".";
            frame.prev_is_rule_kw = false;
            continue;
        }
        if let Some(top) = frame.do_stack.last_mut() {
            if top.pending_nl {
                top.grammar_track.on_stmt_sep();
                top.pending_nl = false;
            }
            top.prev_continues_nl = false;
            top.grammar_track.on_other_token();
            top.tracker.on_nested_group_complete();
        }
        frame.prev_is_dot = false;
        frame.prev_is_rule_kw = false;
        frame.pos += ch.len_utf8();
    }

    for f in frame.do_stack.drain(..) {
        cache.do_block_end.insert(f.after_do_pos, None);
    }
    match &mut frame.mode {
        SrcScanMode::Discard {
            start_pos,
            discard_stack,
        } => {
            let mut final_saw_sep = false;
            while let Some(done) = discard_stack.pop() {
                cache
                    .discard_end
                    .insert(done.start_pos, (frame.pos, done.saw_sep));
                if let Some(parent) = discard_stack.last_mut() {
                    if parent.base_depth == done.base_depth {
                        parent.saw_sep |= done.saw_sep;
                    }
                } else {
                    final_saw_sep = done.saw_sep;
                }
            }
            cache
                .discard_end
                .entry(*start_pos)
                .or_insert((frame.pos, final_saw_sep));
            SrcStepAction::Return(SrcLookVal::Discard(frame.pos, final_saw_sep))
        }
        SrcScanMode::DoBlock { after_do_pos } => {
            cache.do_block_end.insert(*after_do_pos, None);
            SrcStepAction::Return(SrcLookVal::DoEnd(None))
        }
    }
}

fn step_src_bar_query(
    src: &str,
    end: usize,
    cache: &mut SrcLookaheadCache,
    start_pos: usize,
    pos: &mut usize,
    resumed: Option<SrcLookVal>,
) -> SrcStepAction {
    if let Some(SrcLookVal::Discard(next_pos, _)) = resumed {
        if next_pos <= *pos {
            cache.next_is_bar.insert(start_pos, false);
            return SrcStepAction::Return(SrcLookVal::Bool(false));
        }
        *pos = next_pos.min(end);
    }
    let bytes = src.as_bytes();
    loop {
        *pos = skip_src_ws_and_comments(src, *pos, end);
        if *pos >= end {
            cache.next_is_bar.insert(start_pos, false);
            return SrcStepAction::Return(SrcLookVal::Bool(false));
        }
        if *pos + 2 <= end && bytes[*pos] == b'#' && bytes[*pos + 1] == b'_' {
            if let Some(&(cached_end, _)) = cache.discard_end.get(pos) {
                if cached_end <= *pos {
                    cache.next_is_bar.insert(start_pos, false);
                    return SrcStepAction::Return(SrcLookVal::Bool(false));
                }
                *pos = cached_end.min(end);
                continue;
            }
            return SrcStepAction::Push(new_src_discard_frame(*pos));
        }
        let res = bytes[*pos] == b'|'
            && (*pos + 1 >= end || bytes[*pos + 1] == b',' || !is_src_op_byte(bytes[*pos + 1]));
        cache.next_is_bar.insert(start_pos, res);
        return SrcStepAction::Return(SrcLookVal::Bool(res));
    }
}

#[inline]
fn finish_src_follow_do(
    cache: &mut SrcLookaheadCache,
    start_key: usize,
    frame: &mut SrcFollowFrame,
    res: bool,
    hit_do_pos: Option<usize>,
) -> SrcStepAction {
    cache.following_do.insert(start_key, res);
    commit_clean_follow(
        &mut cache.follow_from_clean,
        &mut frame.owners,
        &mut frame.visited_clean,
        res,
        hit_do_pos,
    );
    commit_hard_false(
        &mut cache.follow_hard_false,
        &mut frame.owners,
        &mut frame.visited_suffix,
        res,
        frame.saw_soft_stop,
    );
    SrcStepAction::Return(SrcLookVal::Bool(res))
}

#[inline]
fn finish_src_follow_do_block(
    end: usize,
    cache: &mut SrcLookaheadCache,
    start_key: usize,
    frame: &mut SrcFollowFrame,
    do_pos: usize,
    after_do_pos: usize,
    next_is_bar: bool,
) -> Option<SrcStepAction> {
    let bar_pre_len = prepare_clean_bar_do(&mut frame.owners, &mut frame.visited_clean, next_is_bar);
    let action = follow_owners_on_do(&mut frame.owners, frame.prev_is_op, next_is_bar);
    finish_clean_bar_do(
        &mut cache.follow_from_clean,
        &mut frame.owners,
        &mut frame.visited_clean,
        bar_pre_len,
        do_pos,
    );
    if action == FollowDoAction::ReturnTrue {
        return Some(finish_src_follow_do(
            cache,
            start_key,
            frame,
            true,
            Some(do_pos),
        ));
    }
    let grammar_action = WaitGrammarAction::from_follow_action(action);
    if let Some(&cached) = cache.do_block_end.get(&after_do_pos) {
        let Some(info) = cached else {
            return Some(finish_src_follow_do(cache, start_key, frame, false, None));
        };
        if apply_grammar_action_with_clean(
            &mut cache.follow_from_clean,
            &mut frame.owners,
            &mut frame.visited_clean,
            grammar_action,
            info,
            do_pos,
        ) {
            return Some(finish_src_follow_do(
                cache,
                start_key,
                frame,
                true,
                Some(do_pos),
            ));
        }
        follow_owners_on_group_complete(&mut frame.owners);
        frame.prev_is_dot = false;
        frame.prev_is_rule_kw = false;
        frame.prev_is_op = false;
        frame.after_sep = false;
        frame.after_op = false;
        frame.after_kw_cont = false;
        frame.pos = info.end.min(end);
        frame.phase = SrcFollowPhase::ScanAfter;
        return None;
    }
    frame.phase = SrcFollowPhase::WaitSkipDo {
        do_pos,
        grammar_action,
    };
    Some(SrcStepAction::Push(new_src_do_block_frame(after_do_pos)))
}

#[inline]
fn probe_src_follow_caches(
    cache: &mut SrcLookaheadCache,
    start_key: usize,
    frame: &mut SrcFollowFrame,
    key: usize,
) -> Option<Result<SrcStepAction, usize>> {
    if check_and_record_hard_false(
        &cache.follow_hard_false,
        &mut frame.owners,
        &mut frame.visited_suffix,
        key,
    ) {
        return Some(Ok(finish_src_follow_do(cache, start_key, frame, false, None)));
    }
    match check_and_record_clean(
        &cache.follow_from_clean,
        &mut frame.owners,
        &mut frame.visited_clean,
        key,
    ) {
        CleanProbeAction::Continue => None,
        CleanProbeAction::Return(cached, hit_do) => {
            frame.saw_soft_stop = true;
            Some(Ok(finish_src_follow_do(
                cache, start_key, frame, cached, hit_do,
            )))
        }
        CleanProbeAction::JumpToDo(do_pos) => Some(Err(do_pos)),
    }
}

fn step_src_follow_do(
    src: &str,
    end: usize,
    cache: &mut SrcLookaheadCache,
    frame: &mut SrcFollowFrame,
    mut resumed: Option<SrcLookVal>,
) -> SrcStepAction {
    let start_key = frame.after_do_pos;
    match frame.phase {
        SrcFollowPhase::WaitBlockEnd => {
            let block_info = if let Some(SrcLookVal::DoEnd(info)) = resumed.take() {
                info
            } else if let Some(&cached) = cache.do_block_end.get(&start_key) {
                cached
            } else {
                return SrcStepAction::Push(new_src_do_block_frame(start_key));
            };
            let Some(info) = block_info else {
                return finish_src_follow_do(cache, start_key, frame, false, None);
            };
            frame.pos = info.end.min(end);
            frame.phase = SrcFollowPhase::ScanAfter;
        }
        SrcFollowPhase::WaitDiscard => {
            let Some(SrcLookVal::Discard(next_pos, _)) = resumed.take() else {
                unreachable!();
            };
            if next_pos <= frame.pos {
                return finish_src_follow_do(cache, start_key, frame, false, None);
            }
            frame.pos = next_pos.min(end);
            frame.phase = SrcFollowPhase::ScanAfter;
        }
        SrcFollowPhase::WaitBar {
            do_pos,
            after_do_pos,
        } => {
            let Some(SrcLookVal::Bool(next_is_bar)) = resumed.take() else {
                unreachable!();
            };
            if let Some(act) = finish_src_follow_do_block(
                end,
                cache,
                start_key,
                frame,
                do_pos,
                after_do_pos,
                next_is_bar,
            ) {
                return act;
            }
        }
        SrcFollowPhase::WaitSkipDo {
            do_pos,
            grammar_action,
        } => {
            let Some(SrcLookVal::DoEnd(info)) = resumed.take() else {
                unreachable!();
            };
            let Some(info) = info else {
                return finish_src_follow_do(cache, start_key, frame, false, None);
            };
            if apply_grammar_action_with_clean(
                &mut cache.follow_from_clean,
                &mut frame.owners,
                &mut frame.visited_clean,
                grammar_action,
                info,
                do_pos,
            ) {
                return finish_src_follow_do(cache, start_key, frame, true, Some(do_pos));
            }
            follow_owners_on_group_complete(&mut frame.owners);
            frame.prev_is_dot = false;
            frame.prev_is_rule_kw = false;
            frame.prev_is_op = false;
            frame.after_sep = false;
            frame.after_op = false;
            frame.after_kw_cont = false;
            frame.pos = info.end.min(end);
            frame.phase = SrcFollowPhase::ScanAfter;
        }
        SrcFollowPhase::ScanAfter => {}
    }

    let bytes = src.as_bytes();
    while frame.pos < end {
        let b = bytes[frame.pos];
        if b == b'\n' {
            frame.after_sep = true;
            frame.pos += 1;
            continue;
        }
        if matches!(b, b' ' | b'\t' | b'\r' | 0x0B | 0x0C) {
            frame.pos += 1;
            continue;
        }
        if b == b';' {
            if frame.pos + 1 < end && bytes[frame.pos + 1] == b';' {
                frame.pos += 2;
                while frame.pos < end && bytes[frame.pos] != b'\n' {
                    frame.pos += 1;
                }
                continue;
            }
            break;
        }
        if b == b'#' && frame.pos + 1 < end && bytes[frame.pos + 1] == b'_' {
            if let Some(&(cached_end, _)) = cache.discard_end.get(&frame.pos) {
                if cached_end <= frame.pos {
                    break;
                }
                frame.pos = cached_end.min(end);
                continue;
            }
            let d_pos = frame.pos;
            frame.phase = SrcFollowPhase::WaitDiscard;
            return SrcStepAction::Push(new_src_discard_frame(d_pos));
        }
        if !frame.after_sep
            && !frame.after_op
            && !frame.after_kw_cont
            && !frame.prev_is_op
            && !frame.prev_is_dot
            && !frame.prev_is_rule_kw
        {
            if let Some(hit) = probe_src_follow_caches(cache, start_key, frame, frame.pos) {
                match hit {
                    Ok(act) => return act,
                    Err(do_pos) => {
                        frame.pos = do_pos;
                        frame.prev_is_dot = false;
                        frame.prev_is_rule_kw = false;
                        frame.prev_is_op = false;
                        frame.after_sep = false;
                        frame.after_op = false;
                        frame.after_kw_cont = false;
                        continue;
                    }
                }
            }
        }
        if matches!(b, b')' | b']' | b'}') {
            break;
        }
        if matches!(b, b'"' | b'\'') {
            if frame.after_sep && !frame.after_op && !frame.after_kw_cont {
                break;
            }
            frame.pos = skip_src_string(src, frame.pos, end);
            follow_owners_on_group_complete(&mut frame.owners);
            frame.prev_is_dot = false;
            frame.prev_is_rule_kw = false;
            frame.prev_is_op = false;
            frame.after_sep = false;
            frame.after_op = false;
            frame.after_kw_cont = false;
            continue;
        }
        if b == b'/' {
            if let Some(rx_end) = crate::compiler::lex::scan_ad_hoc_regex_span(&src[..end], frame.pos) {
                if frame.after_sep && !frame.after_op && !frame.after_kw_cont {
                    break;
                }
                frame.pos = rx_end.unwrap_or(end);
                follow_owners_on_group_complete(&mut frame.owners);
                frame.prev_is_dot = false;
                frame.prev_is_rule_kw = false;
                frame.prev_is_op = false;
                frame.after_sep = false;
                frame.after_op = false;
                frame.after_kw_cont = false;
                continue;
            }
        }
        if matches!(b, b'(' | b'[' | b'{')
            || (b == b'#' && frame.pos + 1 < end && matches!(bytes[frame.pos + 1], b'{' | b'('))
        {
            if frame.after_sep && !frame.after_op && !frame.after_kw_cont {
                break;
            }
            frame.pos = skip_src_balanced_delim(src, frame.pos, end, cache);
            follow_owners_on_group_complete(&mut frame.owners);
            frame.prev_is_dot = false;
            frame.prev_is_rule_kw = false;
            frame.prev_is_op = false;
            frame.after_sep = false;
            frame.after_op = false;
            frame.after_kw_cont = false;
            continue;
        }
        let ch = src[frame.pos..end].chars().next().unwrap();
        if ch.is_alphabetic() || ch == '_' {
            let w_start = frame.pos;
            let w_end = scan_src_word_end(src, w_start, end);
            let word = &src[w_start..w_end];
            let mut p_next = w_end;
            while p_next < end && matches!(bytes[p_next], b' ' | b'\t' | b'\r') {
                p_next += 1;
            }
            let next_is_eq = p_next < end
                && bytes[p_next] == b'='
                && (p_next + 1 >= end || !matches!(bytes[p_next + 1], b'=' | b'>'));
            let next_is_colon = p_next + 1 < end
                && bytes[p_next] == b':'
                && bytes[p_next + 1] == b':'
                && (p_next + 2 >= end || bytes[p_next + 2] != b':');
            let next_is_field_op = next_is_eq || next_is_colon;
            let after_rule_kw = src_is_after_rule_kw(src, end, frame.prev_is_rule_kw, p_next);
            if frame.after_sep
                && !frame.after_op
                && !frame.after_kw_cont
                && !(matches!(word, "and" | "or" | "mod" | "rem" | "with") && !next_is_field_op)
            {
                break;
            }
            if frame.after_sep
                && !frame.after_op
                && !frame.after_kw_cont
                && !frame.prev_is_op
                && !frame.prev_is_dot
                && !frame.prev_is_rule_kw
            {
                if let Some(hit) = probe_src_follow_caches(cache, start_key, frame, w_start) {
                    match hit {
                        Ok(act) => return act,
                        Err(do_pos) => {
                            frame.pos = do_pos;
                            frame.prev_is_dot = false;
                            frame.prev_is_rule_kw = false;
                            frame.prev_is_op = false;
                            frame.after_sep = false;
                            frame.after_op = false;
                            frame.after_kw_cont = false;
                            continue;
                        }
                    }
                }
            }
            frame.pos = w_end;
            if word == "do" && !frame.prev_is_dot && !next_is_eq && !after_rule_kw {
                let after_do_pos = w_end;
                let next_is_bar = if let Some(&cached) = cache.next_is_bar.get(&after_do_pos) {
                    cached
                } else {
                    frame.phase = SrcFollowPhase::WaitBar {
                        do_pos: w_start,
                        after_do_pos,
                    };
                    return SrcStepAction::Push(SrcLookFrame::BarQuery {
                        start_pos: after_do_pos,
                        pos: after_do_pos,
                    });
                };
                if let Some(act) = finish_src_follow_do_block(
                    end,
                    cache,
                    start_key,
                    frame,
                    w_start,
                    after_do_pos,
                    next_is_bar,
                ) {
                    return act;
                }
                continue;
            }
            if word == "end" && !frame.prev_is_dot && !next_is_eq && !after_rule_kw {
                break;
            }
            if !frame.prev_is_dot && !next_is_field_op {
                if word == "with"
                    && (frame.prev_is_op
                        || frame.after_op
                        || frame.after_kw_cont
                        || frame.prev_is_rule_kw)
                    && check_and_record_hard_false(
                        &cache.follow_hard_false,
                        &mut frame.owners,
                        &mut frame.visited_suffix,
                        w_start,
                    )
                {
                    return finish_src_follow_do(cache, start_key, frame, false, None);
                }
                if matches!(word, "handle" | "restart") {
                    if let Some(&after_with) = cache.handle_with_end.get(&w_start) {
                        if after_with > w_start {
                            follow_owners_on_handle_skip(&mut frame.owners);
                            frame.after_kw_cont = true;
                            frame.prev_is_dot = false;
                            frame.prev_is_rule_kw = false;
                            frame.prev_is_op = true;
                            frame.after_sep = false;
                            frame.after_op = false;
                            frame.pos = after_with.min(end);
                            continue;
                        }
                    }
                } else if matches!(word, "if-let" | "when-match") {
                    if let Some(&(after_eq, had_unmatched_with)) = cache.bind_eq_end.get(&w_start) {
                        if after_eq > w_start
                            && (!had_unmatched_with || !frame.owners.has_handle_before_with())
                        {
                            if had_unmatched_with {
                                frame.owners.record_unmatched_with_skip();
                            }
                            follow_owners_on_bind_skip(&mut frame.owners);
                            frame.after_kw_cont = false;
                            frame.prev_is_dot = false;
                            frame.prev_is_rule_kw = false;
                            frame.prev_is_op = true;
                            frame.after_sep = false;
                            frame.after_op = true;
                            frame.pos = after_eq.min(end);
                            continue;
                        }
                    }
                }
            }
            let (sets_op, stop, matched_handle) = follow_owners_on_word(
                &mut frame.owners,
                word,
                frame.prev_is_dot,
                next_is_field_op,
                w_start,
            );
            if let Some(h_pos) = matched_handle {
                cache.handle_with_end.insert(h_pos, w_end);
            }
            if stop {
                frame.saw_soft_stop = true;
                break;
            }
            frame.after_kw_cont = !frame.prev_is_dot
                && !next_is_field_op
                && matches!(word, "if" | "and" | "or" | "mod" | "rem" | "with");
            frame.prev_is_rule_kw =
                !frame.prev_is_dot && matches!(word, "token" | "rule" | "regex");
            frame.prev_is_dot = false;
            frame.prev_is_op = sets_op;
            frame.after_sep = false;
            frame.after_op = false;
            continue;
        }
        if let Some(kw_end) = scan_src_keyword_end(src, frame.pos, end) {
            if frame.after_sep && !frame.after_op && !frame.after_kw_cont {
                break;
            }
            let is_rule_mod = frame.prev_is_rule_kw
                && !src[frame.pos..kw_end].contains('/')
                && !src[frame.pos..kw_end].starts_with(":sym");
            frame.pos = kw_end;
            follow_owners_on_group_complete(&mut frame.owners);
            frame.prev_is_dot = false;
            frame.prev_is_rule_kw = is_rule_mod;
            frame.prev_is_op = false;
            frame.after_sep = false;
            frame.after_op = false;
            frame.after_kw_cont = false;
            continue;
        }
        if is_src_op_byte(b) {
            let op_start = frame.pos;
            let mut op_end = frame.pos;
            if b == b',' {
                op_end += 1;
            } else {
                while op_end < end && is_src_op_byte(bytes[op_end]) && bytes[op_end] != b',' {
                    op_end += 1;
                }
            }
            let op = &src[op_start..op_end];
            if frame.after_sep && !frame.after_op && !frame.after_kw_cont {
                let space_after = op_end >= end
                    || matches!(
                        bytes[op_end],
                        b' ' | b'\t' | b'\n' | b'\r' | b')' | b']' | b'}' | b';'
                    );
                let is_attached_unary = matches!(op, "-" | "+" | ".") && !space_after;
                if matches!(op, "@" | "$" | "..$" | "$$" | ".." | "->") || is_attached_unary {
                    break;
                }
                if !frame.prev_is_op && !frame.prev_is_dot && !frame.prev_is_rule_kw {
                    if let Some(hit) = probe_src_follow_caches(cache, start_key, frame, op_start) {
                        match hit {
                            Ok(act) => return act,
                            Err(do_pos) => {
                                frame.pos = do_pos;
                                frame.prev_is_dot = false;
                                frame.prev_is_rule_kw = false;
                                frame.prev_is_op = false;
                                frame.after_sep = false;
                                frame.after_op = false;
                                frame.after_kw_cont = false;
                                continue;
                            }
                        }
                    }
                }
            }
            if !frame.owners.has_non_tentative() && op == "," {
                frame.saw_soft_stop = true;
                break;
            }
            if op != "."
                && !frame.prev_is_dot
                && (frame.prev_is_op
                    || frame.after_op
                    || frame.after_kw_cont
                    || frame.prev_is_rule_kw)
                && check_and_record_hard_false(
                    &cache.follow_hard_false,
                    &mut frame.owners,
                    &mut frame.visited_suffix,
                    op_start,
                )
            {
                return finish_src_follow_do(cache, start_key, frame, false, None);
            }
            frame.pos = op_end;
            let op_sp = src_op_spacing(src, 0, op_start, op_end, end);
            if let Some((b_pos, had_unmatched_with)) =
                follow_owners_on_op(&mut frame.owners, op, op_sp)
            {
                cache.bind_eq_end.insert(b_pos, (op_end, had_unmatched_with));
            }
            frame.prev_is_dot = op == ".";
            frame.prev_is_rule_kw = false;
            frame.prev_is_op = true;
            frame.after_sep = false;
            frame.after_op = true;
            frame.after_kw_cont = false;
            continue;
        }
        if frame.after_sep && !frame.after_op && !frame.after_kw_cont {
            break;
        }
        follow_owners_on_group_complete(&mut frame.owners);
        frame.prev_is_dot = false;
        frame.prev_is_rule_kw = false;
        frame.prev_is_op = false;
        frame.after_sep = false;
        frame.after_op = false;
        frame.after_kw_cont = false;
        frame.pos += ch.len_utf8();
    }

    finish_src_follow_do(cache, start_key, frame, false, None)
}

fn run_src_lookahead(
    src: &str,
    end: usize,
    cache: &mut SrcLookaheadCache,
    initial: SrcLookFrame,
) -> SrcLookVal {
    let mut stack: Vec<SrcLookFrame> = vec![initial];
    let mut resumed: Option<SrcLookVal> = None;
    loop {
        let action = match stack.last_mut().unwrap() {
            SrcLookFrame::GroupScan(frame) => {
                step_src_group_scan(src, end, cache, frame, resumed.take())
            }
            SrcLookFrame::BarQuery { start_pos, pos } => {
                let s = *start_pos;
                step_src_bar_query(src, end, cache, s, pos, resumed.take())
            }
            SrcLookFrame::FollowDo(frame) => {
                step_src_follow_do(src, end, cache, frame, resumed.take())
            }
        };
        match action {
            SrcStepAction::Push(child) => stack.push(child),
            SrcStepAction::Return(val) => {
                stack.pop();
                if stack.is_empty() {
                    return val;
                }
                resumed = Some(val);
            }
        }
    }
}

/// Returns `true` when the first non-whitespace, non-comment, non-`#_`-discarded
/// token in `src[start..end]` is a bare `|` operator, memoizing `#_` spans and
/// bar verdicts in `cache`.
pub(crate) fn src_next_non_discard_is_bar_cached(
    src: &str,
    start: usize,
    end: usize,
    cache: &mut SrcLookaheadCache,
) -> bool {
    if let Some(&cached) = cache.next_is_bar.get(&start) {
        return cached;
    }
    match run_src_lookahead(
        src,
        end,
        cache,
        SrcLookFrame::BarQuery {
            start_pos: start,
            pos: start,
        },
    ) {
        SrcLookVal::Bool(res) => res,
        _ => unreachable!(),
    }
}

/// Returns `(has_top_level_else, eligible_grammar, can_be_arms)` for the
/// `do ... end` block starting at `src[after_do_pos..end]`, memoizing via
/// `cache.do_block_end`.
pub(crate) fn src_do_block_info_cached(
    src: &str,
    after_do_pos: usize,
    end: usize,
    cache: &mut SrcLookaheadCache,
) -> (bool, bool, bool) {
    if let Some(&cached) = cache.do_block_end.get(&after_do_pos) {
        return cached.map_or((false, true, false), |info| {
            (info.has_else, info.eligible_grammar, info.can_be_arms)
        });
    }
    match run_src_lookahead(src, end, cache, new_src_do_block_frame(after_do_pos)) {
        SrcLookVal::DoEnd(info) => info.map_or((false, true, false), |bi| {
            (bi.has_else, bi.eligible_grammar, bi.can_be_arms)
        }),
        _ => unreachable!(),
    }
}

/// Returns `true` when the `do ... end` block starting at `src[after_do_pos..end]`
/// is eligible as a `grammar` body (no top-level `else`, not starting with `|`,
/// and not a barless arrow-arms block), memoizing via `cache.do_block_end`.
#[cfg(test)]
pub(crate) fn src_do_block_eligible_grammar_cached(
    src: &str,
    after_do_pos: usize,
    end: usize,
    cache: &mut SrcLookaheadCache,
) -> bool {
    src_do_block_info_cached(src, after_do_pos, end, cache).1
}

/// Returns `true` when a later unowned non-`|` `do` follows on the same `else if`
/// header after the `do ... end` block starting at `src[after_do_pos..end]`.
pub(crate) fn src_do_has_following_do_cached(
    src: &str,
    after_do_pos: usize,
    end: usize,
    cache: &mut SrcLookaheadCache,
) -> bool {
    if let Some(&cached) = cache.following_do.get(&after_do_pos) {
        return cached;
    }
    match run_src_lookahead(src, end, cache, new_src_follow_frame(after_do_pos)) {
        SrcLookVal::Bool(res) => res,
        _ => unreachable!(),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResOp {
    Assign,
    MutAssign,
    Lambda,
    Equal,
    NotEqual,
    Less,
    Greater,
    LessEqual,
    GreaterEqual,
    Pow,
    Compose,
    OptCompose,
    Field,
    Is,
    Pair,
    Add,
    Sub,
    Concat,
    SeqConcat,
    Mul,
    Div,
    SmartMatch,
}

impl ResOp {
    pub fn try_new(name: &str) -> Option<ResOp> {
        use ResOp::*;
        Some(match name {
            "=" => Assign,
            ":=" => MutAssign,
            "->" => Lambda,
            "==" => Equal,
            "!=" => NotEqual,
            "<" => Less,
            ">" => Greater,
            "<=" => LessEqual,
            ">=" => GreaterEqual,
            "**" => Pow,
            "|>" => Compose,
            "|?>" => OptCompose,
            "." => Field,
            "::" => Is,
            "," => Pair,
            "+" => Add,
            "-" => Sub,
            "~" => Concat,
            "++" => SeqConcat,
            "*" => Mul,
            "/" => Div,
            "~~" => SmartMatch,
            _ => {
                return None;
            }
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
enum ElseChainState {
    #[default]
    None,
    /// Immediately after `else` on the same line (no newline separator yet).
    AfterElse,
    /// Inside same-line `else if-let` or `else when-match` before the top-level `=`.
    BindBeforeEq,
    /// Scanning `<cond>` of `else if` or `<expr>` after `=` of `else if-let` / `else when-match`.
    ReadingCond { has_tok: bool, prev_is_op: bool },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum BarBodyMode {
    /// Body block must not begin with `|` (`if`, `if-let`, `when-match`, `module`).
    Disallow { tentative: u32 },
    /// Body block begins with `|` (`match`, `with`, `handler`).
    Require {
        prev_was_cond: bool,
        tentative_bar: u32,
    },
    /// Body block may begin with `|` or a plain expression (`when-pipe`, `some-pipe`).
    Optional {
        prev_was_cond: bool,
        tentative_bar: u32,
    },
}

impl BarBodyMode {
    #[inline]
    fn clear_prev_was_cond(&mut self) {
        match self {
            BarBodyMode::Require { prev_was_cond, .. }
            | BarBodyMode::Optional { prev_was_cond, .. } => *prev_was_cond = false,
            BarBodyMode::Disallow { .. } => {}
        }
    }

    #[inline]
    fn set_prev_was_cond(&mut self, val: bool) {
        match self {
            BarBodyMode::Require { prev_was_cond, .. }
            | BarBodyMode::Optional { prev_was_cond, .. } => *prev_was_cond = val,
            BarBodyMode::Disallow { .. } => {}
        }
    }

    #[inline]
    fn tentative_count(&self) -> u32 {
        match *self {
            BarBodyMode::Disallow { tentative } => tentative,
            BarBodyMode::Require { tentative_bar, .. }
            | BarBodyMode::Optional { tentative_bar, .. } => tentative_bar,
        }
    }

    #[inline]
    fn is_tentative(&self) -> bool {
        self.tentative_count() > 0
    }

    #[inline]
    fn accepts_bar(&self, next_is_bar: bool) -> bool {
        match self {
            BarBodyMode::Disallow { .. } => !next_is_bar,
            BarBodyMode::Require { .. } => next_is_bar,
            BarBodyMode::Optional { .. } => true,
        }
    }

    #[inline]
    fn set_tentative(&mut self, count: u32) {
        match self {
            BarBodyMode::Disallow { tentative } => *tentative = count,
            BarBodyMode::Require {
                prev_was_cond,
                tentative_bar,
            }
            | BarBodyMode::Optional {
                prev_was_cond,
                tentative_bar,
            } => {
                *prev_was_cond = false;
                *tentative_bar = count;
            }
        }
    }

    /// Decrements the tentative upgrade count; returns `true` if tentative
    /// upgrades still remain, or `false` when the frame should now be popped.
    #[inline]
    fn dec_tentative(&mut self) -> bool {
        match self {
            BarBodyMode::Disallow { tentative } => {
                if *tentative > 1 {
                    *tentative -= 1;
                    true
                } else {
                    *tentative = 0;
                    false
                }
            }
            BarBodyMode::Require { tentative_bar, .. }
            | BarBodyMode::Optional { tentative_bar, .. } => {
                if *tentative_bar > 1 {
                    *tentative_bar -= 1;
                    true
                } else {
                    *tentative_bar = 0;
                    false
                }
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ActionsHdrPhase {
    ExpectName,
    ExpectFor,
    ExpectTarget,
    ReadyOrDot,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum InnerDoOwner {
    /// `handle` or `restart` waiting for its matching `with`.
    HandleBeforeWith,
    /// Nested `if-let` or `when-match` waiting for its `=`.
    BindBeforeEq,
    /// Speculative `grammar [Name] do ... end` header.
    GrammarHeader { seen_name: bool },
    /// Speculative `actions Name for Target[.Seg]* do ... end` header.
    ActionsHeader(ActionsHdrPhase),
    /// Construct expecting a single `do ... end` block (after an expression
    /// when `needs_expr` is `true`).
    ExpectDo {
        needs_expr: bool,
        has_expr: bool,
        prev_is_op: bool,
        bar_mode: BarBodyMode,
    },
}

impl InnerDoOwner {
    #[inline]
    fn is_non_tentative(&self) -> bool {
        match self {
            InnerDoOwner::HandleBeforeWith | InnerDoOwner::BindBeforeEq => true,
            InnerDoOwner::GrammarHeader { .. } => false,
            InnerDoOwner::ActionsHeader(phase) => *phase == ActionsHdrPhase::ReadyOrDot,
            InnerDoOwner::ExpectDo { bar_mode, .. } => !bar_mode.is_tentative(),
        }
    }
}

/// Tracks same-line `else if ... do` / `else if-let ... do` / `else when-match ... do`
/// headers within a single `Delim::DoEnd` frame so chained `do` openers share
/// the enclosing `end` identically across the lexer, reader, formatter, REPL
/// balancer, and LSP scanners.
#[derive(Debug, Clone, Default)]
pub struct DoEndElseTracker {
    state: ElseChainState,
    owners: FollowOwnerState,
    pending_barless_arms: bool,
}

impl DoEndElseTracker {
    #[inline]
    fn mark_expr_complete(&mut self) {
        mark_expect_do_expr_complete(&mut self.owners.inner);
        match self.state {
            ElseChainState::AfterElse => self.state = ElseChainState::None,
            ElseChainState::ReadingCond {
                ref mut has_tok,
                ref mut prev_is_op,
            } => {
                *has_tok = true;
                *prev_is_op = false;
            }
            ElseChainState::None | ElseChainState::BindBeforeEq => {}
        }
    }

    #[inline]
    fn cancel_top_speculative_header(&mut self) -> bool {
        let canceled = cancel_speculative_header(&mut self.owners);
        if canceled {
            self.mark_expr_complete();
        }
        canceled
    }

    #[inline]
    pub(crate) fn is_active(&self) -> bool {
        self.state != ElseChainState::None
    }

    #[inline]
    pub fn is_after_else(&self) -> bool {
        self.state == ElseChainState::AfterElse
    }

    /// Returns `true` only when `on_do_with_lookahead` depends on whether the
    /// opened `do` block begins with `|`, avoiding unnecessary lookahead scans
    /// outside active `else if` / `else if-let` / `else when-match` headers.
    #[inline]
    pub(crate) fn needs_do_bar_lookahead(&self) -> bool {
        match self.owners.inner.last() {
            Some(&InnerDoOwner::GrammarHeader { .. } | &InnerDoOwner::ActionsHeader(_)) => true,
            Some(&InnerDoOwner::ExpectDo {
                needs_expr: true,
                has_expr: true,
                prev_is_op: false,
                bar_mode,
            }) => match bar_mode {
                BarBodyMode::Disallow { .. } => true,
                BarBodyMode::Require {
                    prev_was_cond,
                    tentative_bar,
                }
                | BarBodyMode::Optional {
                    prev_was_cond,
                    tentative_bar,
                } => prev_was_cond || tentative_bar > 0,
            },
            Some(_) => false,
            None => matches!(
                self.state,
                ElseChainState::ReadingCond {
                    has_tok: true,
                    prev_is_op: false,
                }
            ),
        }
    }

    /// Returns `true` when the incoming non-`|` `do` must check whether its
    /// `do ... end` block is an eligible `grammar` body (no top-level `else`
    /// and not a barless arrow-arms block) before treating a top `GrammarHeader`
    /// as a grammar expression.
    #[inline]
    pub(crate) fn needs_grammar_body_check(&self, next_is_bar: bool) -> bool {
        !next_is_bar
            && matches!(
                self.owners.inner.last(),
                Some(InnerDoOwner::GrammarHeader { .. })
            )
            && (self.owners.has_non_tentative()
                || matches!(
                    self.state,
                    ElseChainState::ReadingCond {
                        has_tok: true,
                        prev_is_op: false,
                    }
                ))
    }

    /// Returns `true` when the highest non-`Require` tentative owner beneath any
    /// trailing tentative `Require` frames is `Optional` (`when-pipe`/`some-pipe`),
    /// which cannot own a `do ... else ... end` block.
    #[inline]
    pub(crate) fn top_exposed_forbids_top_level_else(&self, next_is_bar: bool) -> bool {
        if next_is_bar
            || !matches!(
                self.state,
                ElseChainState::ReadingCond {
                    has_tok: true,
                    prev_is_op: false,
                }
            )
        {
            return false;
        }
        self.owners.top_exposed_forbids_top_level_else()
    }

    /// Returns `true` when the incoming non-`|` `do` requires cached block metadata
    /// (`has_top_level_else`, `eligible_grammar`, `can_be_arms`) before deciding
    /// whether it belongs to an inner owner or the enclosing `else if` header.
    #[inline]
    pub(crate) fn needs_block_info_check(&self, next_is_bar: bool) -> bool {
        self.needs_grammar_body_check(next_is_bar)
            || self.top_exposed_forbids_top_level_else(next_is_bar)
            || (!next_is_bar && self.owners.needs_barless_arms_check())
    }

    /// Applies cached `(has_top_level_else, eligible_grammar, can_be_arms)`
    /// metadata for a non-`|` `do` block: records whether the block can serve
    /// as barless match arms, cancels a speculative `ActionsHeader` or an
    /// ineligible `GrammarHeader`, then finalizes trailing tentative
    /// `Require`/`Optional` owners that cannot own a `do ... else ... end`
    /// block while leaving any enclosing `Disallow` owner intact.
    #[inline]
    pub(crate) fn apply_block_info_check(
        &mut self,
        has_top_level_else: bool,
        eligible_grammar: bool,
        can_be_arms: bool,
    ) {
        self.pending_barless_arms = !has_top_level_else && can_be_arms;
        if matches!(
            self.owners.inner.last(),
            Some(InnerDoOwner::ActionsHeader(
                ActionsHdrPhase::ExpectName
                    | ActionsHdrPhase::ExpectFor
                    | ActionsHdrPhase::ExpectTarget
            ))
        ) {
            self.cancel_top_speculative_header();
        } else if matches!(
            self.owners.inner.last(),
            Some(InnerDoOwner::GrammarHeader { .. })
        ) && !eligible_grammar
        {
            self.cancel_ineligible_grammar_header();
        }
        if has_top_level_else && self.top_exposed_forbids_top_level_else(false) {
            while matches!(
                self.owners.inner.last(),
                Some(InnerDoOwner::ExpectDo {
                    bar_mode: BarBodyMode::Require { tentative_bar, .. }
                        | BarBodyMode::Optional { tentative_bar, .. },
                    ..
                }) if *tentative_bar > 0
            ) {
                self.owners.pop();
                self.mark_expr_complete();
            }
        }
    }

    /// Cancels a top speculative `GrammarHeader` when its `do ... end` block is
    /// not an eligible grammar body, treating `grammar` as an ordinary expression
    /// atom so the enclosing owner (or `else if` header) resolves directly.
    #[inline]
    pub(crate) fn cancel_ineligible_grammar_header(&mut self) {
        if matches!(
            self.owners.inner.last(),
            Some(InnerDoOwner::GrammarHeader { .. })
        ) {
            self.owners.pop();
            self.mark_expr_complete();
        }
    }

    /// Returns `true` in O(1) when the incoming non-`|` `do` requires a
    /// following-`do` lookahead because the top owner is a speculative
    /// `grammar` header or every remaining inner owner is a tentative
    /// `some-pipe`/`when-pipe`/`match`/`if` frame (`!owners.has_non_tentative()`).
    #[inline]
    pub(crate) fn needs_following_do_lookahead(&self, next_is_bar: bool) -> bool {
        if next_is_bar {
            return false;
        }
        if !matches!(
            self.state,
            ElseChainState::ReadingCond {
                has_tok: true,
                prev_is_op: false,
            }
        ) {
            return false;
        }
        match self.owners.inner.last() {
            Some(&InnerDoOwner::GrammarHeader { .. }) => !self.owners.has_non_tentative(),
            Some(&InnerDoOwner::ActionsHeader(
                ActionsHdrPhase::ExpectName
                | ActionsHdrPhase::ExpectFor
                | ActionsHdrPhase::ExpectTarget,
            )) => !self.owners.has_non_tentative() && self.owners.inner.len() > 1,
            Some(&InnerDoOwner::ExpectDo {
                needs_expr: true,
                has_expr: true,
                prev_is_op: false,
                bar_mode,
            }) if bar_mode.is_tentative() => !self.owners.has_non_tentative(),
            _ => false,
        }
    }

    #[inline]
    pub fn on_sep(&mut self) {
        self.pending_barless_arms = false;
        if self.state == ElseChainState::AfterElse {
            self.state = ElseChainState::None;
        }
    }

    /// Resets `else` / `else if` header tracking at a hard `;` statement boundary.
    #[inline]
    pub fn on_semi(&mut self) {
        self.state = ElseChainState::None;
        self.owners.clear();
        self.pending_barless_arms = false;
    }

    #[inline]
    pub fn on_nested_group_complete(&mut self) {
        self.pending_barless_arms = false;
        self.cancel_top_speculative_header();
        self.mark_expr_complete();
    }

    /// Handles a `do` opener directly inside this `Delim::DoEnd` frame using
    /// `next_is_bar` and (when `needs_following_do_lookahead(next_is_bar)` is
    /// `true`) `has_following_do`.
    ///
    /// Returns `true` when this `do` belongs to a same-line `else if` /
    /// `else if-let` / `else when-match` chain (sharing the enclosing `end`),
    /// or `false` when it opens a normal nested `do ... end` block.
    pub fn on_do_with_lookahead(&mut self, next_is_bar: bool, has_following_do: bool) -> bool {
        let barless_arms = !next_is_bar && core::mem::take(&mut self.pending_barless_arms);
        let was_cond = core::mem::take(&mut self.owners.prev_was_cond);
        if matches!(
            self.owners.inner.last(),
            Some(InnerDoOwner::ActionsHeader(
                ActionsHdrPhase::ExpectName
                    | ActionsHdrPhase::ExpectFor
                    | ActionsHdrPhase::ExpectTarget
            ))
        ) {
            self.cancel_top_speculative_header();
        }
        if matches!(
            self.owners.inner.last(),
            Some(InnerDoOwner::ActionsHeader(ActionsHdrPhase::ReadyOrDot))
        ) {
            self.owners.pop();
            if !next_is_bar {
                return false;
            }
            self.mark_expr_complete();
        }
        if matches!(
            self.owners.inner.last(),
            Some(InnerDoOwner::GrammarHeader { .. })
        ) {
            self.owners.pop();
            if !next_is_bar {
                if self.owners.has_non_tentative() {
                    let _ = mark_top_unsat_tentative_for_grammar(&mut self.owners);
                    return false;
                }
                if has_following_do {
                    return false;
                }
            }
            self.mark_expr_complete();
        }
        if !next_is_bar
            && !self.owners.has_non_tentative()
            && !self.owners.inner.is_empty()
            && matches!(
                self.state,
                ElseChainState::ReadingCond {
                    has_tok: true,
                    prev_is_op: false,
                }
            )
        {
            if let Some(InnerDoOwner::ExpectDo {
                needs_expr: true,
                has_expr: true,
                prev_is_op: false,
                bar_mode,
            }) = self.owners.inner.last().copied()
            {
                if bar_mode.is_tentative() {
                    while matches!(
                        self.owners.inner.last(),
                        Some(InnerDoOwner::ExpectDo {
                            needs_expr: true,
                            has_expr: true,
                            prev_is_op: false,
                            bar_mode: BarBodyMode::Require {
                                tentative_bar,
                                ..
                            },
                        }) if *tentative_bar > 0 && !barless_arms
                    ) {
                        self.owners.pop();
                        self.mark_expr_complete();
                    }
                    if self.owners.inner.is_empty() {
                        self.state = ElseChainState::None;
                        return true;
                    }
                    if has_following_do {
                        if let Some(InnerDoOwner::ExpectDo {
                            bar_mode: exposed_mode,
                            ..
                        }) = self.owners.inner.last().copied()
                        {
                            if exposed_mode.is_tentative()
                                && (exposed_mode.accepts_bar(false)
                                    || (barless_arms
                                        && matches!(exposed_mode, BarBodyMode::Require { .. })))
                            {
                                transfer_tentative_upward(&mut self.owners, false, barless_arms);
                                self.mark_expr_complete();
                            } else {
                                self.owners.pop();
                                self.mark_expr_complete();
                            }
                        }
                        return false;
                    }
                    self.owners.clear();
                    self.state = ElseChainState::None;
                    return true;
                }
            }
        }
        if next_is_bar && was_cond && try_cond_bar_over_tentative(&mut self.owners) {
            return false;
        }
        while matches!(
            self.owners.inner.last(),
            Some(InnerDoOwner::ExpectDo {
                needs_expr: true,
                has_expr: true,
                prev_is_op: false,
                bar_mode: BarBodyMode::Require {
                    tentative_bar,
                    ..
                },
            }) if *tentative_bar > 0 && !next_is_bar && !barless_arms && self.owners.has_non_tentative() && self.owners.has_exposed_non_bar()
        ) || matches!(
            self.owners.inner.last(),
            Some(InnerDoOwner::ExpectDo {
                needs_expr: true,
                has_expr: true,
                prev_is_op: false,
                bar_mode: BarBodyMode::Disallow { tentative },
            }) if *tentative > 0 && next_is_bar && self.owners.has_exposed_bar()
        ) {
            self.owners.pop();
            self.mark_expr_complete();
        }
        match self.owners.inner.last().copied() {
            Some(InnerDoOwner::ExpectDo {
                needs_expr,
                has_expr,
                prev_is_op,
                bar_mode,
            }) => {
                if !needs_expr {
                    self.owners.pop();
                } else if has_expr && !prev_is_op {
                    match bar_mode {
                        BarBodyMode::Disallow { tentative } => {
                            if !next_is_bar {
                                if tentative > 0 {
                                    transfer_tentative_upward(&mut self.owners, false, barless_arms);
                                } else {
                                    self.owners.pop();
                                }
                            }
                        }
                        BarBodyMode::Require {
                            prev_was_cond,
                            tentative_bar,
                        } => {
                            if prev_was_cond && next_is_bar && tentative_bar == 0 {
                                if let Some(InnerDoOwner::ExpectDo {
                                    bar_mode: ref mut bm,
                                    ..
                                }) = self.owners.inner.last_mut()
                                {
                                    bm.set_tentative(1);
                                }
                                self.owners.unmark_top_unsat();
                            } else if tentative_bar > 0 {
                                transfer_tentative_upward(
                                    &mut self.owners,
                                    next_is_bar,
                                    barless_arms,
                                );
                            } else if next_is_bar || barless_arms {
                                self.owners.pop();
                            }
                        }
                        BarBodyMode::Optional {
                            prev_was_cond,
                            tentative_bar,
                        } => {
                            if prev_was_cond && next_is_bar && tentative_bar == 0 {
                                if let Some(InnerDoOwner::ExpectDo {
                                    bar_mode: ref mut bm,
                                    ..
                                }) = self.owners.inner.last_mut()
                                {
                                    bm.set_tentative(1);
                                }
                                self.owners.unmark_top_unsat();
                            } else if tentative_bar > 0 {
                                transfer_tentative_upward(
                                    &mut self.owners,
                                    next_is_bar,
                                    barless_arms,
                                );
                            } else {
                                self.owners.pop();
                            }
                        }
                    }
                }
                return false;
            }
            Some(_) => return false,
            None => {}
        }
        match self.state {
            ElseChainState::ReadingCond {
                has_tok: true,
                prev_is_op: false,
            } => {
                if next_is_bar {
                    return false;
                }
                self.state = ElseChainState::None;
                true
            }
            ElseChainState::AfterElse => {
                self.state = ElseChainState::None;
                false
            }
            ElseChainState::None
            | ElseChainState::BindBeforeEq
            | ElseChainState::ReadingCond { .. } => false,
        }
    }

    /// Resolves a `do` opener directly against a token stream using `cache`,
    /// running bar-block, grammar-eligibility, and following-`do` lookahead
    /// only when required.
    #[inline]
    pub(crate) fn resolve_do_in_tokens(
        &mut self,
        toks: &[Spanned<Token>],
        after_do_idx: usize,
        index_base: usize,
        cache: &mut TokenLookaheadCache,
    ) -> bool {
        let next_is_bar = if self.needs_do_bar_lookahead() {
            next_non_sep_is_bar_from_cached_with_base(toks, after_do_idx, index_base, cache)
        } else {
            false
        };
        if self.needs_block_info_check(next_is_bar) {
            let (has_else, elig, can_be_arms) =
                tokens_do_block_info_cached(toks, after_do_idx, index_base, cache);
            self.apply_block_info_check(has_else, elig, can_be_arms);
        }
        let has_follow = if self.needs_following_do_lookahead(next_is_bar) {
            tokens_do_has_following_do_cached(toks, after_do_idx, index_base, cache)
        } else {
            false
        };
        self.on_do_with_lookahead(next_is_bar, has_follow)
    }

    /// Resolves a `do` opener directly against raw source `src[..end]` using
    /// `cache`, running bar-block, grammar-eligibility, and following-`do`
    /// lookahead only when required.
    #[inline]
    pub(crate) fn resolve_do_in_src(
        &mut self,
        src: &str,
        after_do_pos: usize,
        end: usize,
        cache: &mut SrcLookaheadCache,
    ) -> bool {
        let next_is_bar = if self.needs_do_bar_lookahead() {
            src_next_non_discard_is_bar_cached(src, after_do_pos, end, cache)
        } else {
            false
        };
        if self.needs_block_info_check(next_is_bar) {
            let (has_else, elig, can_be_arms) =
                src_do_block_info_cached(src, after_do_pos, end, cache);
            self.apply_block_info_check(has_else, elig, can_be_arms);
        }
        let has_follow = if self.needs_following_do_lookahead(next_is_bar) {
            src_do_has_following_do_cached(src, after_do_pos, end, cache)
        } else {
            false
        };
        self.on_do_with_lookahead(next_is_bar, has_follow)
    }

    pub fn on_word(&mut self, word: &str, prev_is_dot: bool, next_is_field_op: bool) {
        self.pending_barless_arms = false;
        if prev_is_dot || next_is_field_op {
            self.on_atom();
            return;
        }
        self.owners.prev_was_cond = false;

        if self.state == ElseChainState::AfterElse {
            match word {
                "if" => {
                    self.state = ElseChainState::ReadingCond {
                        has_tok: false,
                        prev_is_op: true,
                    };
                    self.owners.clear();
                }
                "if-let" | "when-match" => {
                    self.state = ElseChainState::BindBeforeEq;
                    self.owners.clear();
                }
                "else" => {
                    self.state = ElseChainState::AfterElse;
                }
                _ => {
                    self.state = ElseChainState::None;
                }
            }
            return;
        }

        if self.state == ElseChainState::None {
            if word == "else" {
                self.state = ElseChainState::AfterElse;
            }
            return;
        }

        match self.owners.inner.last_mut() {
            Some(InnerDoOwner::ActionsHeader(phase)) => match *phase {
                ActionsHdrPhase::ExpectName if !is_header_cancel_kw(word) => {
                    *phase = ActionsHdrPhase::ExpectFor;
                    if let ElseChainState::ReadingCond {
                        ref mut has_tok,
                        ref mut prev_is_op,
                    } = self.state
                    {
                        *has_tok = true;
                        *prev_is_op = false;
                    }
                    return;
                }
                ActionsHdrPhase::ExpectFor if word == "for" => {
                    *phase = ActionsHdrPhase::ExpectTarget;
                    if let ElseChainState::ReadingCond {
                        ref mut has_tok,
                        ref mut prev_is_op,
                    } = self.state
                    {
                        *has_tok = true;
                        *prev_is_op = false;
                    }
                    return;
                }
                ActionsHdrPhase::ExpectTarget if !is_header_cancel_kw(word) => {
                    *phase = ActionsHdrPhase::ReadyOrDot;
                    self.owners.mark_top_unsat();
                    if let ElseChainState::ReadingCond {
                        ref mut has_tok,
                        ref mut prev_is_op,
                    } = self.state
                    {
                        *has_tok = true;
                        *prev_is_op = false;
                    }
                    return;
                }
                _ => {
                    self.cancel_top_speculative_header();
                }
            },
            Some(InnerDoOwner::GrammarHeader { seen_name }) => {
                if !*seen_name && !is_header_cancel_kw(word) {
                    *seen_name = true;
                    if let ElseChainState::ReadingCond {
                        ref mut has_tok,
                        ref mut prev_is_op,
                    } = self.state
                    {
                        *has_tok = true;
                        *prev_is_op = false;
                    }
                    return;
                }
                self.cancel_top_speculative_header();
            }
            _ => {}
        }

        if word == "else" && !self.owners.has_non_tentative() {
            self.owners.clear();
            self.state = ElseChainState::AfterElse;
            return;
        }

        let in_bind_before_eq = matches!(self.owners.inner.last(), Some(InnerDoOwner::BindBeforeEq))
            || (self.owners.inner.is_empty() && self.state == ElseChainState::BindBeforeEq);

        let mut sets_prev_op = false;
        match word {
            "handle" | "restart" => {
                self.owners.push_handle(None);
                sets_prev_op = true;
            }
            "with" => {
                let _ = self.owners.resolve_with();
                sets_prev_op = true;
            }
            "if-let" | "when-match" => {
                self.owners.push(InnerDoOwner::BindBeforeEq);
                sets_prev_op = true;
            }
            "if" => {
                if !in_bind_before_eq {
                    self.owners.push(InnerDoOwner::ExpectDo {
                        needs_expr: true,
                        has_expr: false,
                        prev_is_op: true,
                        bar_mode: BarBodyMode::Disallow { tentative: 0 },
                    });
                }
                sets_prev_op = true;
            }
            "match" => {
                self.owners.push(InnerDoOwner::ExpectDo {
                    needs_expr: true,
                    has_expr: false,
                    prev_is_op: true,
                    bar_mode: BarBodyMode::Require {
                        prev_was_cond: false,
                        tentative_bar: 0,
                    },
                });
                sets_prev_op = true;
            }
            "when-pipe" | "some-pipe" => {
                self.owners.push(InnerDoOwner::ExpectDo {
                    needs_expr: true,
                    has_expr: false,
                    prev_is_op: true,
                    bar_mode: BarBodyMode::Optional {
                        prev_was_cond: false,
                        tentative_bar: 0,
                    },
                });
                sets_prev_op = true;
            }
            "handler" | "on-effect" | "on-raise" | "on-warn" | "on-restart" => {
                self.owners.push(InnerDoOwner::ExpectDo {
                    needs_expr: false,
                    has_expr: false,
                    prev_is_op: false,
                    bar_mode: BarBodyMode::Require {
                        prev_was_cond: false,
                        tentative_bar: 0,
                    },
                });
                sets_prev_op = true;
            }
            "module" => {
                self.owners.push(InnerDoOwner::ExpectDo {
                    needs_expr: false,
                    has_expr: false,
                    prev_is_op: false,
                    bar_mode: BarBodyMode::Disallow { tentative: 0 },
                });
                sets_prev_op = true;
            }
            "grammar" => {
                self.owners
                    .push(InnerDoOwner::GrammarHeader { seen_name: false });
            }
            "actions" => {
                self.owners
                    .push(InnerDoOwner::ActionsHeader(ActionsHdrPhase::ExpectName));
            }
            "and" | "or" | "mod" | "rem" | "quote" | "comment" | "defer" | "raise" | "warn"
            | "where" => {
                self.owners.prev_was_cond = false;
                if let Some(InnerDoOwner::ExpectDo {
                    ref mut prev_is_op,
                    ref mut bar_mode,
                    ..
                }) = self.owners.inner.last_mut()
                {
                    *prev_is_op = true;
                    bar_mode.clear_prev_was_cond();
                }
                sets_prev_op = true;
            }
            _ => {
                self.owners.prev_was_cond = word == "cond";
                if let Some(InnerDoOwner::ExpectDo {
                    ref mut has_expr,
                    ref mut prev_is_op,
                    ref mut bar_mode,
                    ..
                }) = self.owners.inner.last_mut()
                {
                    *has_expr = true;
                    *prev_is_op = false;
                    bar_mode.set_prev_was_cond(word == "cond");
                }
            }
        }

        if let ElseChainState::ReadingCond {
            ref mut has_tok,
            ref mut prev_is_op,
        } = self.state
        {
            *has_tok = true;
            *prev_is_op = sets_prev_op;
        }
    }

    pub fn on_op(&mut self, op: &str) {
        self.on_op_with_spacing(op, OpSpacing::Synthetic);
    }

    pub fn on_op_with_spacing(&mut self, op: &str, spacing: OpSpacing) {
        self.pending_barless_arms = false;
        self.owners.prev_was_cond = false;
        if self.state == ElseChainState::AfterElse {
            self.state = ElseChainState::None;
            return;
        }
        if self.state == ElseChainState::None {
            return;
        }
        if op == "." && (spacing.is_tight() || spacing.is_synthetic()) {
            if let Some(InnerDoOwner::ActionsHeader(phase @ ActionsHdrPhase::ReadyOrDot)) =
                self.owners.inner.last_mut()
            {
                *phase = ActionsHdrPhase::ExpectTarget;
                self.owners.unmark_top_unsat();
                return;
            }
        }
        self.cancel_top_speculative_header();
        if op == "=" {
            if self.owners.resolve_bind_eq().is_some() {
            } else if self.owners.inner.is_empty() && self.state == ElseChainState::BindBeforeEq {
                self.state = ElseChainState::ReadingCond {
                    has_tok: false,
                    prev_is_op: true,
                };
                return;
            } else if let Some(InnerDoOwner::ExpectDo {
                ref mut prev_is_op,
                ref mut bar_mode,
                ..
            }) = self.owners.inner.last_mut()
            {
                *prev_is_op = true;
                bar_mode.clear_prev_was_cond();
            }
        } else if let Some(InnerDoOwner::ExpectDo {
            ref mut prev_is_op,
            ref mut bar_mode,
            ..
        }) = self.owners.inner.last_mut()
        {
            *prev_is_op = true;
            bar_mode.clear_prev_was_cond();
        }
        if let ElseChainState::ReadingCond {
            ref mut prev_is_op, ..
        } = self.state
        {
            *prev_is_op = true;
        }
    }

    #[inline]
    pub fn on_atom(&mut self) {
        self.pending_barless_arms = false;
        self.owners.prev_was_cond = false;
        match self.owners.inner.last_mut() {
            Some(InnerDoOwner::GrammarHeader { seen_name }) if !*seen_name => {
                *seen_name = true;
                if let ElseChainState::ReadingCond {
                    ref mut has_tok,
                    ref mut prev_is_op,
                } = self.state
                {
                    *has_tok = true;
                    *prev_is_op = false;
                }
                return;
            }
            Some(InnerDoOwner::ActionsHeader(phase)) => match *phase {
                ActionsHdrPhase::ExpectName => {
                    *phase = ActionsHdrPhase::ExpectFor;
                    if let ElseChainState::ReadingCond {
                        ref mut has_tok,
                        ref mut prev_is_op,
                    } = self.state
                    {
                        *has_tok = true;
                        *prev_is_op = false;
                    }
                    return;
                }
                ActionsHdrPhase::ExpectTarget => {
                    *phase = ActionsHdrPhase::ReadyOrDot;
                    self.owners.mark_top_unsat();
                    if let ElseChainState::ReadingCond {
                        ref mut has_tok,
                        ref mut prev_is_op,
                    } = self.state
                    {
                        *has_tok = true;
                        *prev_is_op = false;
                    }
                    return;
                }
                ActionsHdrPhase::ExpectFor | ActionsHdrPhase::ReadyOrDot => {
                    self.cancel_top_speculative_header();
                }
            },
            Some(InnerDoOwner::GrammarHeader { .. }) => {
                self.cancel_top_speculative_header();
            }
            _ => {}
        }
        self.mark_expr_complete();
    }

    pub fn on_token(&mut self, tok: &Token, prev_is_dot: bool, next_is_field_op: bool) {
        match tok {
            Token::Sep => self.on_sep(),
            Token::Semi => self.on_semi(),
            Token::Iden(s) => self.on_word(s, prev_is_dot, next_is_field_op),
            Token::Op(op, spacing) => self.on_op_with_spacing(op, *spacing),
            Token::Label(_) => self.on_atom(),
            Token::Lit(_) | Token::Placeholder(_) => self.on_nested_group_complete(),
            Token::Open(_) | Token::Close(_) | Token::Discard => {}
        }
    }
}

#[cfg(test)]
mod r8_grammar_parity_tests {
    use super::*;
    use crate::{common::Source, compiler::lex::Lexer};

    #[test]
    fn r8_token_and_src_grammar_body_eligibility_parity() {
        let cases: &[(&str, bool)] = &[
            // R8-A-HIGH-2: multiline `|` continues statement so whole line has `->`.
            ("do\n    1\n    | 2 -> true\nend", false),
            // R8-B-HIGH-1a: `->` and binary `+` continue across newline.
            ("do\n    x ->\n        x + 1\nend", false),
            ("do\n    x -> x\n        + 1\nend", false),
            // R8-B-HIGH-1b: unspaced `x->true` must not absorb `-` into `x`.
            ("do x->true end", false),
            // R8-B-HIGH-1c: `:ok` starts a new non-arrow line, so block IS eligible.
            ("do\n    x -> x\n    :ok\nend", true),
            // Token::Discard containing a newline must not split the statement.
            ("do\n    x -> x #_\n 1\nend", false),
        ];
        for &(src, expected) in cases {
            let mut src_cache = SrcLookaheadCache::default();
            let src_elig = src_do_block_eligible_grammar_cached(src, 2, src.len(), &mut src_cache);
            assert_eq!(src_elig, expected, "src eligibility mismatch for:\n{src}");

            let toks = Lexer::lex(Source::source(src)).expect("case should lex");
            let mut tok_cache = TokenLookaheadCache::default();
            let tok_elig = tokens_do_block_eligible_grammar_cached(&toks.item, 1, 0, &mut tok_cache);
            assert_eq!(tok_elig, expected, "token eligibility mismatch for:\n{src}");
        }
    }

    #[test]
    fn r9_a_med1_r9_b_low1_and_buried_bind_before_eq_unit_parity() {
        // R9-A-MED-1 (part 2): `prev_is_dot` persists across `\n` in `step_src_group_scan`,
        // so `a.\n    else` and `a.\n    end` stay field projections.
        let dot_cases: &[(&str, bool)] = &[
            ("do\n    a.\n    else\nend", true),
            ("do\n    a.\n    end\nend", true),
            // R9-B-LOW-1: slashless dotted keywords (`:net.tls`, `:net.end`) scan as one atom.
            ("do\n    x -> x\n    :net.tls\nend", true),
            ("do\n    x -> x\n    :net.end\nend", true),
        ];
        for &(src, expected) in dot_cases {
            let mut src_cache = SrcLookaheadCache::default();
            let src_elig = src_do_block_eligible_grammar_cached(src, 2, src.len(), &mut src_cache);
            assert_eq!(src_elig, expected, "src eligibility mismatch for:\n{src}");

            let toks = Lexer::lex(Source::source(src)).expect("case should lex");
            let mut tok_cache = TokenLookaheadCache::default();
            let tok_elig = tokens_do_block_eligible_grammar_cached(&toks.item, 1, 0, &mut tok_cache);
            assert_eq!(tok_elig, expected, "token eligibility mismatch for:\n{src}");
        }
        assert_eq!(scan_src_keyword_end(":net.tls + 1", 0, 12), Some(8));
        assert_eq!(scan_src_keyword_end(":net.tls/verify + 1", 0, 19), Some(15));
        assert_eq!(scan_src_keyword_end(":net.end + 1", 0, 12), Some(8));
        // R10-B-LOW-1: trailing `/` after dotted keyword still consumes `.end`.
        assert_eq!(scan_src_keyword_end(":net.end/", 0, 9), Some(8));
        assert_eq!(scan_src_keyword_end(":net.end/2", 0, 10), Some(8));

        // R10-B-HIGH-3 / R10-A-MED-1 & R10-B-LOW-2: `#_\n` discard separator
        // parity across `SrcLookaheadCache` and `TokenLookaheadCache`.
        let r10_parity_cases: &[(&str, bool)] = &[
            ("do\n    if false do\n        1\n    else #_\n        x\n        if true do\n            3\n        end\n    end\nend", true),
            ("do\n    if false do\n        1\n    else #_\n        foo\n        if true do\n            2\n        else\n            3\n        end\n    end\nend", true),
            ("do\n    Rec #_\n    x { do }\nend", true),
        ];
        for &(src, expected) in r10_parity_cases {
            let mut src_cache = SrcLookaheadCache::default();
            let src_elig = src_do_block_eligible_grammar_cached(src, 2, src.len(), &mut src_cache);
            assert_eq!(src_elig, expected, "R10 src eligibility mismatch for:\n{src}");

            let toks = Lexer::lex(Source::source(src)).expect("R10 case should lex");
            let mut tok_cache = TokenLookaheadCache::default();
            let tok_elig = tokens_do_block_eligible_grammar_cached(&toks.item, 1, 0, &mut tok_cache);
            assert_eq!(tok_elig, expected, "R10 token eligibility mismatch for:\n{src}");
        }

        // R9-A-HIGH-1 / R9-B-HIGH-1: buried `BindBeforeEq` must not hit a hard-false
        // suffix recorded when `=` appeared in the suffix.
        let src = "if x do 1 else if grammar do 1 end + if-let a + match cond do | 1 -> 2 end + if x do 1 else if grammar do 1 end do | 1 -> 2 end + if d + if e = 1 do 2 end do 3 end";
        let toks = Lexer::lex(Source::source(src)).expect("buried BindBeforeEq repro should lex");
        let g1_do = src.find("grammar do 1 end").unwrap() + "grammar do".len();
        let g2_do = src.rfind("grammar do 1 end").unwrap() + "grammar do".len();
        let mut src_cache = SrcLookaheadCache::default();
        assert!(
            !src_do_has_following_do_cached(src, g2_do, src.len(), &mut src_cache),
            "inner else-if grammar has no following do"
        );
        assert!(
            src_do_has_following_do_cached(src, g1_do, src.len(), &mut src_cache),
            "outer else-if grammar with buried BindBeforeEq must still find trailing do 3 end"
        );

        let mut g_do_indices = Vec::new();
        for i in 1..toks.item.len() {
            if matches!(&toks.item[i - 1].item, Token::Iden(w) if w == "grammar")
                && (matches!(&toks.item[i].item, Token::Open(Delim::DoEnd))
                    || matches!(&toks.item[i].item, Token::Iden(w) if w == "do"))
            {
                g_do_indices.push(i + 1);
            }
        }
        assert_eq!(g_do_indices.len(), 2, "expected 2 grammar do blocks");
        let mut tok_cache = TokenLookaheadCache::default();
        assert!(
            !tokens_do_has_following_do_cached(&toks.item, g_do_indices[1], 0, &mut tok_cache),
            "token scan: inner else-if grammar has no following do"
        );
        assert!(
            tokens_do_has_following_do_cached(&toks.item, g_do_indices[0], 0, &mut tok_cache),
            "token scan: outer else-if grammar with buried BindBeforeEq must still find trailing do 3 end"
        );

        // R14-A-LOW-1: non-newline Unicode whitespace (`\u{00A0}`, `\x0C`) between
        // `@` and `pub` in `#_ @<ws>pub { do }` must discard the brace block in
        // `step_src_discard_base` just like `lex.rs` and `TokenLookaheadCache`.
        for ws in ["\u{00A0}", "\x0C"] {
            let s = format!("#_ @{ws}pub {{ do }} |");
            let mut sc = SrcLookaheadCache::default();
            assert!(
                src_next_non_discard_is_bar_cached(&s, 0, s.len(), &mut sc),
                "R14-A-LOW-1: src discard must skip `@{ws:?}pub {{ do }}` and see `|`"
            );
        }
    }

    #[test]
    fn wave13b15_audit_r16_tracker_remediation_tests() {
        use crate::compiler::lex::Lexer;
        use crate::compiler::read::Reader;

        let check_src_and_tok_follow = |src: &str, expected: bool, label: &str| {
            let g_do = src.find("grammar do 1 end").unwrap() + "grammar do".len();
            let mut sc = SrcLookaheadCache::default();
            assert_eq!(
                src_do_has_following_do_cached(src, g_do, src.len(), &mut sc),
                expected,
                "{label}: SrcLookahead mismatch on {src:?}"
            );
            let toks = Lexer::lex(Source::named(src, "<r16_tok>")).expect("lex");
            let first_g_do_after = (1..toks.item.len())
                .find(|&i| {
                    matches!(&toks.item[i - 1].item, Token::Iden(w) if w == "grammar")
                        && matches!(
                            &toks.item[i].item,
                            Token::Open(Delim::DoEnd) | Token::Iden(_)
                        )
                })
                .map(|i| i + 1)
                .unwrap();
            let mut tc = TokenLookaheadCache::default();
            assert_eq!(
                tokens_do_has_following_do_cached(&toks.item, first_g_do_after, 0, &mut tc),
                expected,
                "{label}: TokenLookahead mismatch on {src:?}"
            );
        };

        // 1. R16-B-HIGH-2 Repro 1 & 2: ineligible `grammar` under `module` and `match`
        //    must replay `follow_owners_on_do` so `module`/`match` pop and trailing `do 3 else 4 end`
        //    is recognized as a following `do`.
        check_src_and_tok_follow(
            "if false do 0 else if grammar do 1 end + module grammar do x -> 2 end do 3 else 4 end",
            true,
            "R16-B-HIGH-2 Repro 1 (module grammar)",
        );
        check_src_and_tok_follow(
            "if false do 0 else if grammar do 1 end + match grammar do y -> 2 end do 3 else 4 end",
            true,
            "R16-B-HIGH-2 Repro 2 (match grammar)",
        );

        // 2. R16-A-HIGH-4 Repro 1 & 2: ineligible `grammar` under `[if@0 (unsat), if@1 (tent 1)]`
        //    and `[if@0 (unsat), when-pipe@1 (tent 1)]` must undo only `if@0`'s speculative tentative
        //    mark and replay `follow_owners_on_do` (preserving `if@1`/`when-pipe@1` to transfer to `if@0`).
        check_src_and_tok_follow(
            "if false do 0 else if grammar do 1 end + if if grammar do 2 end + grammar do 3 else 4 end",
            false,
            "R16-A-HIGH-4 Repro 1 (no outer do)",
        );
        check_src_and_tok_follow(
            "if false do 0 else if grammar do 1 end + if if grammar do 2 end + grammar do 3 else 4 end do 5 end",
            true,
            "R16-A-HIGH-4 Repro 1 (with outer do 5 end)",
        );
        check_src_and_tok_follow(
            "if false do 0 else if grammar do 1 end + if when-pipe cond do | _ -> 2 end + grammar do 3 else 4 end",
            false,
            "R16-A-HIGH-4 Repro 2 (no outer do)",
        );
        check_src_and_tok_follow(
            "if false do 0 else if grammar do 1 end + if when-pipe cond do | _ -> 2 end + grammar do 3 else 4 end do 5 end",
            true,
            "R16-A-HIGH-4 Repro 2 (with outer do 5 end)",
        );

        // 3. R16-A-HIGH-5: `top_exposed_forbids_top_level_else` across `+ match cond do ... end`
        //    and after cancelled speculative `ActionsHeader` / ineligible `GrammarHeader`.
        let r16_h5_cases = [
            "if false do 0 else if when-pipe cond do | _ -> 1 end + match cond do | _ -> 2 end do 42 else if true do 99 else 7 end",
            "if false do 0 else if when-pipe cond do | _ -> 1 end + match cond do | _ -> 2 end + actions do 42 else if true do 99 else 7 end",
            "if false do 0 else if when-pipe cond do | _ -> 1 end + match cond do | _ -> 2 end + grammar do 42 else if true do 99 else 7 end",
        ];
        for src in r16_h5_cases {
            assert!(src.len() < 135, "concise reproducer: {src:?}");
            let lexed = Lexer::lex(Source::named(src, "<r16_h5>"))
                .unwrap_or_else(|e| panic!("R16-A-HIGH-5 lex failed on {src:?}: {e}"));
            let tree = Reader::read(lexed)
                .unwrap_or_else(|e| panic!("R16-A-HIGH-5 read failed on {src:?}: {e}"));
            let TokenTree::Block(lines) = &tree.item else {
                panic!("expected root Block");
            };
            assert_eq!(
                lines[0].item.len(),
                3,
                "R16-A-HIGH-5 must keep the entire if/else-if chain in one top-level 3-token `if cond Block` form: {src:?}"
            );
        }
    }

    #[test]
    fn wave13b15_audit_r17_tracker_remediation_tests() {
        use crate::compiler::{lex::Lexer, read::Reader};

        // R17-B-HIGH-4: `DoEndElseTracker::top_exposed_forbids_top_level_else` must not bail
        // on `owners.has_non_tentative()` when a tentative `Optional`/`Require` frame sits
        // above an unsatisfied `if`.
        let src = "if false do 0 else if if when-pipe cond do | _ -> 1 end do 42 else 7 end do 99 end + f do 100 end";
        let lexed = Lexer::lex(Source::named(src, "<r17_b_h4>"))
            .unwrap_or_else(|e| panic!("R17-B-HIGH-4 lex failed: {e}"));
        let tree = Reader::read(lexed)
            .unwrap_or_else(|e| panic!("R17-B-HIGH-4 read failed: {e}"));
        let TokenTree::Block(lines) = &tree.item else {
            panic!("expected root Block");
        };
        // Top-level tokens must be: `if`, `false`, `Block(0 else if ... do 99)`, `+`, `f`, `Block(100)`.
        assert_eq!(
            lines[0].item.len(),
            6,
            "R17-B-HIGH-4 must keep `+ f do 100 end` outside the outer `if ... end`: {:?}",
            lines[0].item
        );
        assert!(matches!(&lines[0].item[2].item, TokenTree::Block(_)));
        assert!(matches!(&lines[0].item[3].item, TokenTree::Op(op, _) if op == "+"));
        assert!(matches!(&lines[0].item[4].item, TokenTree::Iden(s) if s == "f"));
        assert!(matches!(&lines[0].item[5].item, TokenTree::Block(_)));

        // Also check when a tentative `Require` sits above tentative `Optional` above unsat `if`.
        let src2 = "if false do 0 else if if when-pipe cond do | _ -> 1 end + match cond do | _ -> 2 end do 42 else 7 end do 99 end + f do 100 end";
        let lexed2 = Lexer::lex(Source::named(src2, "<r17_b_h4_2>"))
            .unwrap_or_else(|e| panic!("R17-B-HIGH-4 nested lex failed: {e}"));
        let tree2 = Reader::read(lexed2)
            .unwrap_or_else(|e| panic!("R17-B-HIGH-4 nested read failed: {e}"));
        let TokenTree::Block(lines2) = &tree2.item else {
            panic!("expected root Block");
        };
        assert_eq!(
            lines2[0].item.len(),
            6,
            "R17-B-HIGH-4 nested Require+Optional above unsat if must keep `+ f do 100 end` outside outer `if`: {:?}",
            lines2[0].item
        );
    }

    #[test]
    fn wave13b15_audit_r18_tracker_remediation_tests() {
        use crate::compiler::{lex::Lexer, read::Reader};

        let check_src_and_tok_follow = |src: &str, expected: bool, label: &str| {
            let g_do = src.find("grammar do 1 end").unwrap() + "grammar do".len();
            let mut sc = SrcLookaheadCache::default();
            assert_eq!(
                src_do_has_following_do_cached(src, g_do, src.len(), &mut sc),
                expected,
                "{label}: SrcLookahead mismatch on {src:?}"
            );
            let toks = Lexer::lex(Source::named(src, "<r18_tok>")).expect("lex");
            let first_g_do_after = (1..toks.item.len())
                .find(|&i| {
                    matches!(&toks.item[i - 1].item, Token::Iden(w) if w == "grammar")
                        && matches!(
                            &toks.item[i].item,
                            Token::Open(Delim::DoEnd) | Token::Iden(_)
                        )
                })
                .map(|i| i + 1)
                .unwrap();
            let mut tc = TokenLookaheadCache::default();
            assert_eq!(
                tokens_do_has_following_do_cached(&toks.item, first_g_do_after, 0, &mut tc),
                expected,
                "{label}: TokenLookahead mismatch on {src:?}"
            );
        };

        // 1. R18-B-HIGH-1 / R18-A-MED-1: all 3 `FollowingDoQuery` `has_top_level_else` reproducers.
        let r18_b1_cases = [
            "if false do 0 else if grammar do 1 end + if when-pipe cond do | _ -> 1 end do 42 else 7 end do 99 end",
            "if false do 0 else if grammar do 1 end + match if when-pipe cond do | _ -> 2 end do 3 else 4 end do x -> 5 end do 99 end",
            "if false do 0 else if grammar do 1 end + match if when-pipe cond do | _ -> 2 end + grammar do 3 else 4 end do x -> 5 end do 99 end",
        ];
        for (idx, src) in r18_b1_cases.iter().enumerate() {
            check_src_and_tok_follow(src, true, &format!("R18-B-HIGH-1 case {idx}"));
            let lexed = Lexer::lex(Source::named(src, "<r18_b1>"))
                .unwrap_or_else(|e| panic!("R18-B-HIGH-1 lex failed on {src:?}: {e}"));
            let tree = Reader::read(lexed)
                .unwrap_or_else(|e| panic!("R18-B-HIGH-1 read failed on {src:?}: {e}"));
            let TokenTree::Block(lines) = &tree.item else {
                panic!("expected root Block");
            };
            assert_eq!(
                lines[0].item.len(),
                3,
                "R18-B-HIGH-1 case {idx} must absorb `else if ... do 99` into single outer `if` block: {:?}",
                lines[0].item
            );
        }

        // 2. R18-A-HIGH-6: O(N) perf for `DoEndElseTracker::top_exposed_forbids_top_level_else`
        //    on the exact 19.7 KB reproducer across Lexer, Reader, and SrcLookahead.
        {
            let dos = format!(
                "if false do 0 else if handle {}{}with|_->0 end",
                "match cond do|end ".repeat(550),
                "do end ".repeat(1400)
            );
            assert!(dos.len() < 20_000, "R18-A-HIGH-6 payload < 20 KB ({} bytes)", dos.len());
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let lexed = Lexer::lex(Source::named(&dos, "<r18_h6>")).expect("R18-A-HIGH-6 lex");
            let _tree = Reader::read(lexed).expect("R18-A-HIGH-6 read");
            let mut sc = SrcLookaheadCache::default();
            let first_do = dos.find("do 0").unwrap() + 2;
            let _ = src_do_block_info_cached(&dos, first_do, dos.len(), &mut sc);
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(250),
                "R18-A-HIGH-6 lex+read+src took {:?}",
                t0.elapsed()
            );
        }

        // 3. R18-A-LOW-1: spaced `.` in `actions A for B . C` must NOT be treated as an
        //    `actions` header dot in `DoEndElseTracker` or `FollowingDoQuery`, whereas
        //    tight `actions A for B.C` MUST remain a valid `actions` header.
        {
            let spaced = "if false do 0 else if actions A for B . C do 1 end do 2 end";
            let lexed_s = Lexer::lex(Source::named(spaced, "<r18_l1_spaced>")).expect("lex spaced");
            let tree_s = Reader::read(lexed_s).expect("read spaced");
            let TokenTree::Block(lines_s) = &tree_s.item else {
                panic!("expected root Block");
            };
            // `do 1 end` closes the outer `else if`, leaving `do 2 end` outside.
            assert_eq!(
                lines_s[0].item.len(),
                4,
                "R18-A-LOW-1 spaced dot must cancel ActionsHeader so `do 1 end` closes outer `if` and `do 2 end` trails: {:?}",
                lines_s[0].item
            );

            let tight = "if false do 0 else if actions A for B.C do 1 end do 2 end";
            let lexed_t = Lexer::lex(Source::named(tight, "<r18_l1_tight>")).expect("lex tight");
            let tree_t = Reader::read(lexed_t).expect("read tight");
            let TokenTree::Block(lines_t) = &tree_t.item else {
                panic!("expected root Block");
            };
            assert_eq!(
                lines_t[0].item.len(),
                3,
                "R18-A-LOW-1 tight dot must keep ActionsHeader so `do 1 end` belongs to `actions` and `do 2 end` closes outer `if`: {:?}",
                lines_t[0].item
            );

            // Also verify `FollowingDoQuery` parity on spaced vs tight `.` in `actions`.
            check_src_and_tok_follow(
                "if false do 0 else if grammar do 1 end + actions A for B . C do 2 end",
                true,
                "R18-A-LOW-1 follow spaced dot cancels actions header",
            );
            check_src_and_tok_follow(
                "if false do 0 else if grammar do 1 end + actions A for B.C do 2 end",
                false,
                "R18-A-LOW-1 follow tight dot owns do 2 end",
            );
        }
    }

    #[test]
    fn wave13b15_audit_r19_tracker_remediation_tests() {
        use crate::compiler::lex::Lexer;
        use crate::compiler::read::Reader;

        // 1. R19-B-LOW-1: `0x0B` vertical tab in `src_op_spacing` matches `lex.rs::is_ascii_ws`.
        {
            let vt_src = "if false do 0 else if actions A for B\x0b.C do 1 end do 2 end";
            let dot_pos = vt_src.find('.').unwrap();
            let sp = src_op_spacing(vt_src, 0, dot_pos, dot_pos + 1, vt_src.len());
            assert!(
                !sp.is_tight(),
                "R19-B-LOW-1: vertical tab 0x0B before `.` must not be tight spacing"
            );
            let vt_after = "B.\x0bC";
            let sp_after = src_op_spacing(vt_after, 0, 1, 2, vt_after.len());
            assert!(
                !sp_after.is_tight(),
                "R19-B-LOW-1: vertical tab 0x0B after `.` must not be tight spacing"
            );

            let lexed = Lexer::lex(Source::named(vt_src, "<r19_b_l1>")).expect("lex vt");
            let tree = Reader::read(lexed).expect("read vt");
            let TokenTree::Block(lines) = &tree.item else {
                panic!("expected root Block");
            };
            // `0x0B` breaks tight `.`, canceling ActionsHeader so `do 1 end` closes outer `if`
            // and `do 2 end` trails as a separate expression token.
            assert_eq!(
                lines[0].item.len(),
                4,
                "R19-B-LOW-1: 0x0B before `.` must cancel ActionsHeader across Lexer/Reader: {:?}",
                lines[0].item
            );

            let vt_follow = "if false do 0 else if grammar do 1 end + actions A for B\x0b.C do 2 end";
            let first_g_do = vt_follow.find("do 1").unwrap() + 2;
            let mut sc = SrcLookaheadCache::default();
            assert!(
                src_do_has_following_do_cached(vt_follow, first_g_do, vt_follow.len(), &mut sc),
                "R19-B-LOW-1: SrcLookahead must treat 0x0B before `.` as non-tight"
            );
            let toks = Lexer::lex(Source::named(vt_follow, "<r19_b_l1_f>")).expect("lex");
            let first_g_do_after = toks
                .item
                .iter()
                .enumerate()
                .find(|(i, t)| {
                    matches!(&t.item, Token::Iden(w) if w == "do")
                        && *i > 0
                        && matches!(&toks.item[i - 1].item, Token::Iden(w) if w == "grammar")
                })
                .map(|(i, _)| i + 1)
                .unwrap();
            let mut tc = TokenLookaheadCache::default();
            assert!(
                tokens_do_has_following_do_cached(&toks.item, first_g_do_after, 0, &mut tc),
                "R19-B-LOW-1: TokenLookahead must match SrcLookahead on 0x0B before `.`"
            );
        }

        // 2. R19-A-LOW-1: `actions A for G do | _ -> 1 end` is not an `actions` header.
        {
            let bar_act = "if false do 0 else if actions A for G do | _ -> 1 end do 2 end";
            let lexed = Lexer::lex(Source::named(bar_act, "<r19_a_l1>")).expect("lex");
            let tree = Reader::read(lexed).expect("read");
            let TokenTree::Block(lines) = &tree.item else {
                panic!("expected root Block");
            };
            assert_eq!(
                lines[0].item.len(),
                3,
                "R19-A-LOW-1: `do | _ -> 1 end` must not satisfy ActionsHeader; `do 2 end` closes outer `if`: {:?}",
                lines[0].item
            );
        }
    }

    #[test]
    fn wave13b15_audit_r20_tracker_remediation_tests() {
        use crate::compiler::{lex::Lexer, read::Reader};

        // 1. `can_be_arms` parity across `SrcLookaheadCache` and `TokenLookaheadCache`.
        let arms_cases: &[(&str, bool, bool, bool)] = &[
            // (src, expected_has_else, expected_elig_grammar, expected_can_be_arms)
            ("do end", false, true, false),
            ("do 1 end", false, true, false),
            ("do (_ -> 42) end", false, true, false),
            ("do true end", false, true, false),
            ("do 1 -> 10\n  _ -> 20\nend", false, false, true),
            ("do 1 -> 10\n  20\nend", false, true, false),
            ("do 1 -> 10\n  else 20\nend", true, false, false),
            ("do 1 -> 10\n  | 2 -> 20\nend", false, false, true),
            ("do 1\n  | 2 -> 20\nend", false, false, true),
            ("do 1; | 2 -> 20 end", false, true, false),
            ("do 1\n  2 -> 20\nend", false, true, false),
            ("do a.else -> 1 end", false, false, true),
        ];
        for &(src, exp_else, exp_elig, exp_arms) in arms_cases {
            let mut sc = SrcLookaheadCache::default();
            let got_src = src_do_block_info_cached(src, 2, src.len(), &mut sc);
            assert_eq!(
                got_src,
                (exp_else, exp_elig, exp_arms),
                "R20 SrcLookahead block info mismatch on {src:?}"
            );
            let toks = Lexer::lex(Source::named(src, "<r20_arms>")).expect("lex");
            let mut tc = TokenLookaheadCache::default();
            let got_tok = tokens_do_block_info_cached(&toks.item, 1, 0, &mut tc);
            assert_eq!(
                got_tok,
                (exp_else, exp_elig, exp_arms),
                "R20 TokenLookahead block info mismatch on {src:?}"
            );
        }

        // 2. R20-A-HIGH-5 & R20-B-HIGH-2: all 4 `tent_bar_adj` reproducers across
        //    Lexer, Reader, SrcLookahead, TokenLookahead, and session::is_balanced_input.
        let repro_5a = "if false do 0 else if match cond do | 1 -> true end do (_ -> 42) end do 0 end";
        let repro_5a_alt = "if false do 0 else if match cond do | 1 -> true end do 1 end do 2 end";
        let repro_5b =
            "if false do 0 else if if match cond do | 1 -> true end do true end do 42 end + do 0 end";
        let repro_a =
            "if false do 0 else if grammar do 1 end + match cond do | true -> 1 end do\n  1 -> 10\n  _ -> 20\nend";
        let repro_a_follow =
            "if false do 0 else if grammar do 1 end + match cond do | true -> 1 end do\n  1 -> 10\n  _ -> 20\nend do 99 end";
        let repro_b = "if false do 0 else if match match cond do | true -> 1 end + match cond do | true -> 2 end do | _ -> 3 end + cond do | true -> 4 end do a -> a end do b -> b == 3 end do 42 end";
        let repro_b_no4 = "if false do 0 else if match match cond do | true -> 1 | else -> 0 end + match cond do | true -> 2 | else -> 0 end do | _ -> 3 end do a -> a end do b -> b == 4 end do 42 else 0 end";

        for (label, src, expected_top_len) in [
            ("R20-A-HIGH-5 Repro 5A", repro_5a, 4usize),
            ("R20-A-HIGH-5 Repro 5A alt", repro_5a_alt, 4usize),
            ("R20-A-HIGH-5 Repro 5B", repro_5b, 5usize),
            ("R20-B-HIGH-2 Repro A", repro_a, 8usize),
            ("R20-B-HIGH-2 Repro A + follow", repro_a_follow, 3usize),
            ("R20-B-HIGH-2 Repro B", repro_b, 3usize),
            ("R20-B-HIGH-2 Repro B no-cond4", repro_b_no4, 3usize),
        ] {
            let lexed = Lexer::lex(Source::named(src, "<r20_trk>"))
                .unwrap_or_else(|e| panic!("{label} lex failed: {e}"));
            let tree = Reader::read(lexed)
                .unwrap_or_else(|e| panic!("{label} read failed: {e}"));
            let TokenTree::Block(lines) = &tree.item else {
                panic!("expected root Block");
            };
            assert_eq!(
                lines[0].item.len(),
                expected_top_len,
                "{label}: top-level token tree len mismatch: {:?}",
                lines[0].item
            );
            assert!(
                crate::session::is_balanced_input(src),
                "{label}: session::is_balanced_input must report balanced"
            );
        }

        // Direct `SrcLookahead` & `TokenLookahead` checks on Repro A (both without and with trailing `do 99 end`).
        for (label, src, expected) in [
            ("R20 Repro A follow=false", repro_a, false),
            ("R20 Repro A follow=true", repro_a_follow, true),
        ] {
            let g_do = src.find("grammar do 1 end").unwrap() + "grammar do".len();
            let mut sc = SrcLookaheadCache::default();
            assert_eq!(
                src_do_has_following_do_cached(src, g_do, src.len(), &mut sc),
                expected,
                "{label}: SrcLookahead mismatch"
            );
            let toks = Lexer::lex(Source::named(src, "<r20_repro_a>")).expect("lex");
            let first_g_do_after = (1..toks.item.len())
                .find(|&i| {
                    matches!(&toks.item[i - 1].item, Token::Iden(w) if w == "grammar")
                        && matches!(
                            &toks.item[i].item,
                            Token::Open(Delim::DoEnd) | Token::Iden(_)
                        )
                })
                .map(|i| i + 1)
                .unwrap();
            let mut tc = TokenLookaheadCache::default();
            assert_eq!(
                tokens_do_has_following_do_cached(&toks.item, first_g_do_after, 0, &mut tc),
                expected,
                "{label}: TokenLookahead mismatch"
            );
        }

        // End-to-end VM evaluation of valid KK programs for Repro 5A, 5B, A, and B.
        for (label, src, expected_int) in [
            (
                "R20 Repro 5A VM",
                "cond = 1\nif false do (_ -> 0) else if match cond do | 1 -> true | _ -> false end do (_ -> 42) else (_ -> 0) end do 0 end",
                42i64,
            ),
            (
                "R20 Repro 5B VM",
                "cond = 1\nif false do 0 else if if match cond do | 1 -> true | _ -> false end do true else false end do 42 else 0 end + do 0 end",
                42i64,
            ),
            (
                "R20 Repro A VM",
                "grammar = true\ncond = true\nif false do 0 else if grammar do 1 else 2 end + match cond do | true -> 1 | else -> 0 end do\n  1 -> 10\n  _ -> 20\nend",
                11i64,
            ),
            (
                "R20 Repro B VM",
                "if false do 0 else if match match cond do | true -> 1 | else -> 0 end + match cond do | true -> 2 | else -> 0 end do | _ -> 3 end do a -> a end do b -> b == 4 end do 42 else 0 end",
                42i64,
            ),
        ] {
            let closure = crate::compile_with_prelude(Source::source(src))
                .unwrap_or_else(|e| panic!("{label} compile failed: {e}"));
            let val = crate::run(closure)
                .unwrap_or_else(|e| panic!("{label} eval failed: {e:?}"));
            assert_eq!(val, crate::Data::Integer(expected_int), "{label} eval mismatch");
        }
    }

    #[test]
    fn wave13b15_audit_r21_remediation_tests() {
        use crate::compiler::{lex::Lexer, read::Reader};

        // 1. R21-B-HIGH-1 & R21-B-HIGH-2: barless arms after intervening tokens/discards and
        //    nested `match if ... do _ -> true end` across VM eval, Lexer, Reader, Lookahead, REPL.
        let vm_cases: &[(&str, &str, i64)] = &[
            (
                "R21-B-HIGH-1 match + 1",
                "match cond do | true -> 1 | else -> 0 end + 1 do 2 -> 42; _ -> 0 end",
                42,
            ),
            (
                "R21-B-HIGH-1 if match + 1",
                "if match cond do | true -> 1 | else -> 0 end + 1 do 2 -> true; _ -> false end do 42 else 0 end",
                42,
            ),
            (
                "R21-B-HIGH-1 when-pipe match + 1",
                "when-pipe match cond do | true -> 1 | else -> 0 end + 1 do 2 -> 41; _ -> 0 end do | true -> (x -> x + 1) end",
                42,
            ),
            (
                "R21-B-HIGH-1 else-if match + 1",
                "if false do 0 else if match cond do | true -> 1 | else -> 0 end + 1 do 2 -> true; _ -> false end do 42 else 0 end",
                42,
            ),
            (
                "R21-B-HIGH-1 else-if #_ newline discard",
                "if false do 0 else if match cond do | true -> 1 | else -> 0 end #_\n note do 1 -> true; _ -> false end do 42 else 0 end",
                42,
            ),
            (
                "R21-B-HIGH-2 match if match",
                "cond = true\nif false do 0 else if match if match cond do | true -> true end do a -> a end do _ -> true end do 42 else 0 end",
                42,
            ),
            (
                "R21-B-HIGH-2 match if grammar",
                "grammar = true\nif false do 0 else if match if grammar do 1 end do _ -> true end do 42 else 0 end",
                42,
            ),
        ];
        for &(label, src, expected_int) in vm_cases {
            assert!(
                crate::session::is_balanced_input(src),
                "{label}: session::is_balanced_input must report balanced"
            );
            let closure = crate::compile_with_prelude(Source::source(src))
                .unwrap_or_else(|e| panic!("{label} compile failed: {e}"));
            let val = crate::run(closure)
                .unwrap_or_else(|e| panic!("{label} eval failed: {e:?}"));
            assert_eq!(val, crate::Data::Integer(expected_int), "{label} eval mismatch");
        }
        {
            let wp_src = "when-pipe match cond do | true -> 1 | else -> 0 end + 1 do 2 -> true; _ -> false end do | true -> (x -> x) end";
            assert!(crate::session::is_balanced_input(wp_src));
            let closure = crate::compile_with_prelude(Source::source(wp_src))
                .unwrap_or_else(|e| panic!("R21-B-HIGH-1 exact when-pipe compile failed: {e}"));
            let val = crate::run(closure)
                .unwrap_or_else(|e| panic!("R21-B-HIGH-1 exact when-pipe eval failed: {e:?}"));
            assert_eq!(val, crate::Data::Boolean(true));
        }

        // Lookahead `false` checks for grammar + match cond + intervening tokens / `#_\n` discard.
        let follow_false_cases = [
            (
                "R21-B-HIGH-1 grammar + match + 1",
                "if false do 0 else if grammar do 1 end + match cond do | true -> 1 | else -> 0 end + 1 do 2 -> true; _ -> false end",
            ),
            (
                "R21-B-HIGH-1 grammar + match #_\\n note",
                "if false do 0 else if grammar do 1 end + match cond do | true -> 1 | else -> 0 end #_\n note do 1 -> true; _ -> false end",
            ),
            (
                "R21-B-HIGH-1 grammar before barless arms",
                "if false do 0 else if grammar do 1 end + match cond do | true -> 1 end + grammar do 2 -> true; _ -> false end",
            ),
        ];
        for (label, src) in follow_false_cases {
            let g_do = src.find("grammar do 1 end").unwrap() + "grammar do".len();
            let mut sc = SrcLookaheadCache::default();
            assert!(
                !src_do_has_following_do_cached(src, g_do, src.len(), &mut sc),
                "{label}: SrcLookahead must return false"
            );
            let toks = Lexer::lex(Source::named(src, "<r21_ff>")).expect("lex");
            let first_g_do_after = (1..toks.item.len())
                .find(|&i| {
                    matches!(&toks.item[i - 1].item, Token::Iden(w) if w == "grammar")
                        && matches!(
                            &toks.item[i].item,
                            Token::Open(Delim::DoEnd) | Token::Iden(_)
                        )
                })
                .map(|i| i + 1)
                .unwrap();
            let mut tc = TokenLookaheadCache::default();
            assert!(
                !tokens_do_has_following_do_cached(&toks.item, first_g_do_after, 0, &mut tc),
                "{label}: TokenLookahead must return false"
            );
            let tree = Reader::read(toks).expect("read");
            let TokenTree::Block(lines) = &tree.item else {
                panic!("expected root Block");
            };
            assert!(
                lines[0].item.len() >= 8,
                "{label}: grammar do 1 end must be absorbed into outer if: {:?}",
                lines[0].item
            );
            assert!(
                crate::session::is_balanced_input(src),
                "{label}: session::is_balanced_input must report balanced"
            );
        }

        // 2. R21-A-HIGH-1: exact 185-byte cache-poisoning reproducer across SrcLookahead and
        //    TokenLookahead (cached vs fresh uncached at every `do` position).
        {
            let poison_src = "if true do 1 else if if true do 1 else if grammar do token t = \"t\" end match a match a cond do | 1 end match a cond do | 1 end do | 1 end grammar do token t = \"t\" end do | 1 end do x -> 1 end";
            let mut src_do_afters = Vec::new();
            let mut scan = 0usize;
            while let Some(rel) = poison_src[scan..].find("do ") {
                let pos = scan + rel;
                let before_ok = pos == 0
                    || !poison_src.as_bytes()[pos - 1].is_ascii_alphanumeric();
                if before_ok {
                    src_do_afters.push(pos + 2);
                }
                scan = pos + 2;
            }
            let mut sc = SrcLookaheadCache::default();
            for &after_do in src_do_afters.iter().rev() {
                let cached = src_do_has_following_do_cached(
                    poison_src,
                    after_do,
                    poison_src.len(),
                    &mut sc,
                );
                let mut fresh = SrcLookaheadCache::default();
                let uncached = src_do_has_following_do_cached(
                    poison_src,
                    after_do,
                    poison_src.len(),
                    &mut fresh,
                );
                assert_eq!(
                    cached, uncached,
                    "R21-A-HIGH-1 SrcLookahead poisoning at offset {after_do}"
                );
            }
            let toks = Lexer::lex(Source::named(poison_src, "<r21_poison>")).expect("lex");
            let tok_do_afters: Vec<usize> = toks
                .item
                .iter()
                .enumerate()
                .filter_map(|(i, t)| {
                    matches!(&t.item, Token::Open(Delim::DoEnd))
                        .then_some(i + 1)
                        .or_else(|| {
                            matches!(&t.item, Token::Iden(w) if w == "do").then_some(i + 1)
                        })
                })
                .collect();
            let mut tc = TokenLookaheadCache::default();
            for &after_do in tok_do_afters.iter().rev() {
                let cached = tokens_do_has_following_do_cached(&toks.item, after_do, 0, &mut tc);
                let mut fresh = TokenLookaheadCache::default();
                let uncached =
                    tokens_do_has_following_do_cached(&toks.item, after_do, 0, &mut fresh);
                assert_eq!(
                    cached, uncached,
                    "R21-A-HIGH-1 TokenLookahead poisoning at idx {after_do}"
                );
            }
            let _ = Reader::read(toks).expect("R21-A-HIGH-1 Reader must succeed");
            assert!(crate::session::is_balanced_input(poison_src));
        }

        // 3. R21-A-HIGH-2: < 20 KB O(N) CPU DoS regressions (do 0 end, do a -> 1 end, EOF,
        //    and multi-`do b -> 1 end` chain) across Lexer, Reader, and session balancer.
        {
            let unit = "match a match a cond do | 1 end match a cond do | 1 end do | 1 end do a -> 1 end ";
            let dos_cases: &[(&str, String)] = &[
                (
                    "R21-A-HIGH-2 do 0 end (M=240)",
                    format!("if true do 1 else if {}do 0 end end", unit.repeat(240)),
                ),
                (
                    "R21-A-HIGH-2 do a -> 1 end (M=240)",
                    format!("if true do 1 else if {}do a -> 1 end end", unit.repeat(240)),
                ),
                (
                    "R21-A-HIGH-2 EOF (M=240)",
                    format!("if true do 1 else if {}", unit.repeat(240)),
                ),
                (
                    "R21-A-HIGH-2 TrueAtDo chain (M=120)",
                    format!(
                        "if true do 1 else if {}{}end",
                        unit.repeat(120),
                        "do b -> 1 end ".repeat(120)
                    ),
                ),
            ];
            for (label, payload) in dos_cases {
                assert!(
                    payload.len() < 20_000,
                    "{label} payload must be < 20 KB ({} bytes)",
                    payload.len()
                );
                #[cfg(feature = "std")]
                let t0 = std::time::Instant::now();
                let lexed = Lexer::lex(Source::named(payload, "<r21_dos>")).expect("lex");
                let _ = Reader::read(lexed);
                let _ = crate::session::is_balanced_input(payload);
                #[cfg(feature = "std")]
                assert!(
                    t0.elapsed() < std::time::Duration::from_millis(150),
                    "{label} took {:?}",
                    t0.elapsed()
                );
            }
        }

        // 4. 10,000-trial adversarial fuzzer verifying SrcLookahead and TokenLookahead
        //    cached-vs-uncached soundness and cross-engine parity.
        {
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
            let mut rng: u64 = 0x21A1_B2C3_D4E5_F607;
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

                let toks = match Lexer::lex(Source::named(&src, "<r21_fuzz>")) {
                    Ok(t) => t,
                    Err(_) => continue,
                };
                let mut do_pairs: Vec<(usize, usize)> = Vec::new();
                for (i, t) in toks.item.iter().enumerate() {
                    let is_do = match &t.item {
                        Token::Open(Delim::DoEnd) => true,
                        Token::Iden(w) if w == "do" => {
                            !(i > 0
                                && matches!(&toks.item[i - 1].item, Token::Op(op, _) if op == "."))
                                && !toks.item.get(i + 1).is_some_and(
                                    |nx| matches!(&nx.item, Token::Op(op, _) if op == "="),
                                )
                        }
                        _ => false,
                    };
                    if is_do {
                        do_pairs.push((i + 1, t.span.end()));
                    }
                }
                if do_pairs.is_empty() {
                    continue;
                }
                let mut sc = SrcLookaheadCache::default();
                let mut tc = TokenLookaheadCache::default();
                // Query in reverse AND forward order to exercise cache reads/writes heavily.
                for &(tok_after, src_after) in do_pairs.iter().rev().chain(do_pairs.iter()) {
                    let s_cached =
                        src_do_has_following_do_cached(&src, src_after, src.len(), &mut sc);
                    let mut s_fresh = SrcLookaheadCache::default();
                    let s_uncached =
                        src_do_has_following_do_cached(&src, src_after, src.len(), &mut s_fresh);
                    assert_eq!(
                        s_cached, s_uncached,
                        "R21 10k SrcLookahead cache mismatch trial={trial} off={src_after} src={src:?}"
                    );
                    let t_cached =
                        tokens_do_has_following_do_cached(&toks.item, tok_after, 0, &mut tc);
                    let mut t_fresh = TokenLookaheadCache::default();
                    let t_uncached =
                        tokens_do_has_following_do_cached(&toks.item, tok_after, 0, &mut t_fresh);
                    assert_eq!(
                        t_cached, t_uncached,
                        "R21 10k TokenLookahead cache mismatch trial={trial} idx={tok_after} src={src:?}"
                    );
                    assert_eq!(
                        s_uncached, t_uncached,
                        "R21 10k Src vs Token lookahead mismatch trial={trial} src={src:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn wave13b15_audit_r22_remediation_tests() {
        use crate::compiler::{lex::Lexer, read::Reader};

        let check_src_tok_parity = |src: &str, label: &str| {
            let toks = Lexer::lex(Source::named(src, "<r22_parity>"))
                .unwrap_or_else(|e| panic!("{label}: lex failed: {e:?}"));
            let mut do_pairs: Vec<(usize, usize)> = Vec::new();
            for (i, t) in toks.item.iter().enumerate() {
                let is_do = match &t.item {
                    Token::Open(Delim::DoEnd) => true,
                    Token::Iden(w) if w == "do" => {
                        !(i > 0 && matches!(&toks.item[i - 1].item, Token::Op(op, _) if op == "."))
                            && !toks
                                .item
                                .get(i + 1)
                                .is_some_and(|nx| matches!(&nx.item, Token::Op(op, _) if op == "="))
                    }
                    _ => false,
                };
                if is_do {
                    do_pairs.push((i + 1, t.span.end()));
                }
            }
            let mut sc = SrcLookaheadCache::default();
            let mut tc = TokenLookaheadCache::default();
            for &(tok_after, src_after) in do_pairs.iter().rev().chain(do_pairs.iter()) {
                let s_cached = src_do_has_following_do_cached(src, src_after, src.len(), &mut sc);
                let mut s_fresh = SrcLookaheadCache::default();
                let s_uncached =
                    src_do_has_following_do_cached(src, src_after, src.len(), &mut s_fresh);
                assert_eq!(
                    s_cached, s_uncached,
                    "{label}: SrcLookahead cache mismatch off={src_after}"
                );
                let t_cached = tokens_do_has_following_do_cached(&toks.item, tok_after, 0, &mut tc);
                let mut t_fresh = TokenLookaheadCache::default();
                let t_uncached =
                    tokens_do_has_following_do_cached(&toks.item, tok_after, 0, &mut t_fresh);
                assert_eq!(
                    t_cached, t_uncached,
                    "{label}: TokenLookahead cache mismatch idx={tok_after}"
                );
                assert_eq!(
                    s_uncached, t_uncached,
                    "{label}: Src vs Token lookahead mismatch"
                );
            }
            let _ = Reader::read(toks).unwrap_or_else(|e| panic!("{label}: read failed: {e:?}"));
            assert!(
                crate::session::is_balanced_input(src),
                "{label}: input must be balanced"
            );
        };

        // 1. R22-B-HIGH-2: unsatisfied `Require` (`match`) must not be popped by
        //    non-arms `do 1 end` across Lexer, Reader, SrcLookahead, and TokenLookahead.
        {
            let src = "x = v -> v + 1; if false do 0 else if match x do 1 end do y -> true end do 42 end";
            check_src_tok_parity(src, "R22-B-HIGH-2");
        }

        // 2. R22-B-HIGH-3: Panel B Cases A, B, and C mixed-kind tentative shielding.
        {
            let case_a = "if match a + if grammar do token x { \"x\" } end + if grammar do token y { \"y\" } end do z -> z end do 3 end do | _ -> true end do 5 end";
            let case_b = "if false do 0 else if if match a + match cond do | _ -> 1 end + match cond do | _ -> 2 end do | _ -> 3 end do y -> y end do | _ -> 4 end do 5 end do 6 end";
            let case_c = "if false do 0 else if when-pipe if grammar do token x { \"x\" } end + if grammar do token y { \"y\" } end do 1 end do | _ -> 2 end do 3 end";
            check_src_tok_parity(case_a, "R22-B-HIGH-3 Case A");
            check_src_tok_parity(case_b, "R22-B-HIGH-3 Case B");
            check_src_tok_parity(case_c, "R22-B-HIGH-3 Case C");
        }

        // 3. R22-B-LOW-1: `GrammarBodyTrack::can_be_arms` parity on mixed-arm block
        //    with trailing top-level `else`.
        {
            for (src, expected) in [
                ("do a -> 1; | b -> 2; else 3 end", false),
                ("do | b -> 2; else 3 end", true),
                ("do a -> 1; | b -> 2 end", true),
                ("do a -> 1; x.else -> 2 end", true),
            ] {
                let toks = Lexer::lex(Source::named(src, "<r22_arms>")).expect("lex");
                let mut tc = TokenLookaheadCache::default();
                let mut sc = SrcLookaheadCache::default();
                let t_info = tokens_do_block_info_cached(&toks.item, 1, 0, &mut tc);
                let s_info = src_do_block_info_cached(src, toks.item[0].span.end(), src.len(), &mut sc);
                assert_eq!(t_info.2, expected, "R22-B-LOW-1 TokenLookahead can_be_arms on {src:?}");
                assert_eq!(s_info.2, expected, "R22-B-LOW-1 SrcLookahead can_be_arms on {src:?}");
            }
        }

        // 4. R22-A-HIGH-1: < 19 KB O(N) CPU DoS via bar-headed `do | _ -> 1 end` and
        //    `do a -> b end` clean-checkpoint wipeout across Lexer, Reader, and session.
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
            for (label, payload) in [
                ("R22-A-HIGH-1 bar-headed", bar_dos),
                ("R22-A-HIGH-1 barless-arms", barless_dos),
            ] {
                assert!(
                    payload.len() < 19_000,
                    "{label} payload must be < 19 KB ({} bytes)",
                    payload.len()
                );
                #[cfg(feature = "std")]
                let t0 = std::time::Instant::now();
                let lexed = Lexer::lex(Source::named(&payload, "<r22_dos>")).expect("lex");
                let _ = Reader::read(lexed);
                let _ = crate::session::is_balanced_input(&payload);
                #[cfg(feature = "std")]
                assert!(
                    t0.elapsed() < std::time::Duration::from_millis(100),
                    "{label} took {:?}",
                    t0.elapsed()
                );
            }
        }

        // 5. 10,000-trial adversarial fuzzer verifying SrcLookahead and TokenLookahead
        //    cached-vs-uncached soundness and cross-engine parity with R22 grammar/bar shapes.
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
            let mut rng: u64 = 0x22A1_B2C3_D4E5_F607;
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

                let toks = match Lexer::lex(Source::named(&src, "<r22_fuzz>")) {
                    Ok(t) => t,
                    Err(_) => continue,
                };
                let mut do_pairs: Vec<(usize, usize)> = Vec::new();
                for (i, t) in toks.item.iter().enumerate() {
                    let is_do = match &t.item {
                        Token::Open(Delim::DoEnd) => true,
                        Token::Iden(w) if w == "do" => {
                            !(i > 0
                                && matches!(&toks.item[i - 1].item, Token::Op(op, _) if op == "."))
                                && !toks.item.get(i + 1).is_some_and(
                                    |nx| matches!(&nx.item, Token::Op(op, _) if op == "="),
                                )
                        }
                        _ => false,
                    };
                    if is_do {
                        do_pairs.push((i + 1, t.span.end()));
                    }
                }
                if do_pairs.is_empty() {
                    continue;
                }
                let mut sc = SrcLookaheadCache::default();
                let mut tc = TokenLookaheadCache::default();
                for &(tok_after, src_after) in do_pairs.iter().rev().chain(do_pairs.iter()) {
                    let s_cached =
                        src_do_has_following_do_cached(&src, src_after, src.len(), &mut sc);
                    let mut s_fresh = SrcLookaheadCache::default();
                    let s_uncached =
                        src_do_has_following_do_cached(&src, src_after, src.len(), &mut s_fresh);
                    assert_eq!(
                        s_cached, s_uncached,
                        "R22 10k SrcLookahead cache mismatch trial={trial} off={src_after} src={src:?}"
                    );
                    let t_cached =
                        tokens_do_has_following_do_cached(&toks.item, tok_after, 0, &mut tc);
                    let mut t_fresh = TokenLookaheadCache::default();
                    let t_uncached =
                        tokens_do_has_following_do_cached(&toks.item, tok_after, 0, &mut t_fresh);
                    assert_eq!(
                        t_cached, t_uncached,
                        "R22 10k TokenLookahead cache mismatch trial={trial} idx={tok_after} src={src:?}"
                    );
                    assert_eq!(
                        s_uncached, t_uncached,
                        "R22 10k Src vs Token lookahead mismatch trial={trial} src={src:?}"
                    );
                }
            }
        }
    }
}
