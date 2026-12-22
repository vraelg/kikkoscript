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
    Curly,
    /// Clojure-style auto-namespaced map literal (`#:ns{ :k v, :_/opt-out v }`).
    NsCurly(String),
    Set,
    Square,
    DoEnd,
}

impl Display for Delim {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Delim::Paren => f.write_str("parenthesis"),
            Delim::Curly => f.write_str("curly brackets"),
            Delim::NsCurly(ns) => write!(f, "namespaced map literal (`#:{} {{ ... }}`)", ns),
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

    #[inline]
    pub const fn to_tag(self) -> i64 {
        match self {
            Self::Spaced => 0,
            Self::Tight => 1,
            Self::Prefix => 2,
            Self::Postfix => 3,
            Self::Synthetic => 4,
        }
    }

    #[inline]
    pub const fn from_tag(tag: i64) -> Option<Self> {
        match tag {
            0 => Some(Self::Spaced),
            1 => Some(Self::Tight),
            2 => Some(Self::Prefix),
            3 => Some(Self::Postfix),
            4 => Some(Self::Synthetic),
            _ => None,
        }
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
    /// Clojure-style structural discard prefix (`#_`), consumed by [`Reader`](crate::compiler::read::Reader).
    Discard,

    // Leafs
    Iden(String),
    Label(String),
    Op(String, OpSpacing),
    Lit(Lit),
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
    /// Clojure-style auto-namespaced map literal (`#:ns{ :k v, :_/opt-out v }`).
    NsBrace(String, Vec<Spanned<TokenTrees>>),
    Set(TokenTrees),
    List(TokenTrees),
    Form(TokenTrees),

    // Leafs
    Iden(String),
    Label(String),
    Op(String, OpSpacing),
    Lit(Lit),
}

/// Owned decomposition of [`TokenTree`] so callers can move variants out by
/// value while [`TokenTree`] implements iterative [`Drop`].
#[derive(Debug)]
pub enum TokenTreeParts {
    Block(Vec<Spanned<TokenTrees>>),
    Brace(Vec<Spanned<TokenTrees>>),
    NsBrace(String, Vec<Spanned<TokenTrees>>),
    Set(TokenTrees),
    List(TokenTrees),
    Form(TokenTrees),
    Iden(String),
    Label(String),
    Op(String, OpSpacing),
    Lit(Lit),
}

impl TokenTree {
    /// Moves the inner payload out of an owned [`TokenTree`], leaving behind an
    /// empty leaf/container so dropping `self` is O(1).
    #[inline]
    pub fn into_parts(mut self) -> TokenTreeParts {
        match &mut self {
            TokenTree::Block(lines) => TokenTreeParts::Block(core::mem::take(lines)),
            TokenTree::Brace(lines) => TokenTreeParts::Brace(core::mem::take(lines)),
            TokenTree::NsBrace(ns, lines) => {
                TokenTreeParts::NsBrace(core::mem::take(ns), core::mem::take(lines))
            }
            TokenTree::Set(toks) => TokenTreeParts::Set(core::mem::take(toks)),
            TokenTree::List(toks) => TokenTreeParts::List(core::mem::take(toks)),
            TokenTree::Form(toks) => TokenTreeParts::Form(core::mem::take(toks)),
            TokenTree::Iden(s) => TokenTreeParts::Iden(core::mem::take(s)),
            TokenTree::Label(s) => TokenTreeParts::Label(core::mem::take(s)),
            TokenTree::Op(s, sp) => TokenTreeParts::Op(core::mem::take(s), *sp),
            TokenTree::Lit(l) => TokenTreeParts::Lit(core::mem::replace(l, Lit::Unit)),
        }
    }

    #[inline]
    fn is_drop_leaf(&self) -> bool {
        matches!(
            self,
            TokenTree::Iden(_) | TokenTree::Label(_) | TokenTree::Op(_, _) | TokenTree::Lit(_)
        )
    }

    fn drain_children(&mut self, stack: &mut Vec<TokenTree>) {
        match self {
            TokenTree::Block(lines) | TokenTree::Brace(lines) | TokenTree::NsBrace(_, lines) => {
                for line in core::mem::take(lines) {
                    for tok in line.item {
                        if !tok.item.is_drop_leaf() {
                            stack.push(tok.item);
                        }
                    }
                }
            }
            TokenTree::Set(toks) | TokenTree::List(toks) | TokenTree::Form(toks) => {
                for tok in core::mem::take(toks) {
                    if !tok.item.is_drop_leaf() {
                        stack.push(tok.item);
                    }
                }
            }
            TokenTree::Iden(_) | TokenTree::Label(_) | TokenTree::Op(_, _) | TokenTree::Lit(_) => {}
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
    /// nested token trees never overflow 2 MiB debug thread stacks (`R19-A-H1`).
    fn clone(&self) -> Self {
        match self {
            TokenTree::Iden(s) => return TokenTree::Iden(s.clone()),
            TokenTree::Label(s) => return TokenTree::Label(s.clone()),
            TokenTree::Op(s, sp) => return TokenTree::Op(s.clone(), *sp),
            TokenTree::Lit(l) => return TokenTree::Lit(l.clone()),
            _ => {}
        }

        enum LinesKind {
            Block,
            Brace,
            NsBrace(String),
        }
        enum FlatKind {
            Set,
            List,
            Form,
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
                    TokenTree::NsBrace(ns, lines) => {
                        if lines.is_empty() {
                            ready = Some(TokenTree::NsBrace(ns.clone(), Vec::new()));
                        } else {
                            let first_cap = lines[0].item.len();
                            stack.push(CloneFrame::Lines {
                                kind: LinesKind::NsBrace(ns.clone()),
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
                            LinesKind::NsBrace(ns) => TokenTree::NsBrace(ns, out_lines),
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
            NsBrace(ns, _) => write!(f, "namespaced map literal (`#:{} {{ ... }}`)", ns),
            Set(_) => f.write_str("set literal (`#{ ... }`)"),
            List(_) => f.write_str("tokens grouped by square brackets"),
            Form(_) => f.write_str("a group of tokens"),
            Iden(i) => write!(f, "identifier `{}`", i),
            Label(i) => write!(f, "type identifier `{}`", i),
            Op(o, _) => write!(f, "operator `{}`", o),
            Lit(l) => write!(f, "literal `{}`", l),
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
            "mod" => Mod,
            "use" => Use,
            _ => {
                return None;
            }
        })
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
    Rem,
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
            "%" => Rem,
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
enum InnerDoOwner {
    /// `handle` or `restart` waiting for its matching `with`.
    HandleBeforeWith,
    /// Nested `if-let` or `when-match` waiting for its `=`.
    BindBeforeEq,
    /// Nested `match` waiting for its arms `do ... end` block (either point-free
    /// `match do | ... end` when `!has_expr`, or `match <scrutinee> do ... end`).
    Match {
        has_expr: bool,
        prev_is_op: bool,
    },
    /// Construct expecting a single `do ... end` block (after an expression
    /// when `needs_expr` is `true`).
    ExpectDo {
        needs_expr: bool,
        has_expr: bool,
        prev_is_op: bool,
    },
}

/// Tracks same-line `else if ... do` / `else if-let ... do` / `else when-match ... do`
/// headers within a single `Delim::DoEnd` frame so chained `do` openers share
/// the enclosing `end` identically across the lexer, reader, formatter, REPL
/// balancer, and LSP scanners.
#[derive(Debug, Clone, Default)]
pub struct DoEndElseTracker {
    state: ElseChainState,
    inner: Vec<InnerDoOwner>,
    handle_before_with_count: usize,
    /// Whether the first non-`Sep` token seen inside this `Delim::DoEnd` frame
    /// was the arm delimiter `|` (unambiguously marking a `do | ... end` arms block).
    first_tok_is_bar: Option<bool>,
}

impl DoEndElseTracker {
    #[inline]
    pub fn is_after_else(&self) -> bool {
        self.state == ElseChainState::AfterElse
    }

    #[inline]
    pub fn started_with_bar(&self) -> bool {
        self.first_tok_is_bar == Some(true)
    }

    #[inline]
    pub fn on_sep(&mut self) {
        if self.state == ElseChainState::AfterElse {
            self.state = ElseChainState::None;
        }
    }

    #[inline]
    pub fn on_nested_group_complete(&mut self) {
        self.first_tok_is_bar.get_or_insert(false);
        if let Some(
            InnerDoOwner::Match {
                ref mut has_expr,
                ref mut prev_is_op,
            }
            | InnerDoOwner::ExpectDo {
                ref mut has_expr,
                ref mut prev_is_op,
                ..
            },
        ) = self.inner.last_mut()
        {
            *has_expr = true;
            *prev_is_op = false;
        }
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

    /// Records completion of a nested `Delim::DoEnd` block inside this frame.
    ///
    /// When the nested block started with `|` (`do | ... end`) and a nested
    /// `match` has not yet seen a scrutinee (`!has_expr`), that block was the
    /// point-free `match do | ... end` arms block, so the inner `Match` owner
    /// is popped before updating the enclosing condition/owner state.
    #[inline]
    pub fn on_nested_do_end_complete(&mut self, started_with_bar: bool) {
        self.first_tok_is_bar.get_or_insert(false);
        if started_with_bar
            && matches!(
                self.inner.last(),
                Some(InnerDoOwner::Match { has_expr: false, .. })
            )
        {
            self.inner.pop();
        }
        self.on_nested_group_complete();
    }

    /// Handles a `do` opener directly inside this `Delim::DoEnd` frame.
    ///
    /// Returns `true` when this `do` belongs to a same-line `else if` /
    /// `else if-let` / `else when-match` chain (sharing the enclosing `end`),
    /// or `false` when it opens a normal nested `do ... end` block.
    pub fn on_do(&mut self) -> bool {
        self.first_tok_is_bar.get_or_insert(false);
        match self.inner.last() {
            Some(&InnerDoOwner::Match {
                has_expr,
                prev_is_op,
            }) => {
                if has_expr && !prev_is_op {
                    self.inner.pop();
                }
                return false;
            }
            Some(&InnerDoOwner::ExpectDo {
                needs_expr,
                has_expr,
                prev_is_op,
            }) => {
                if !needs_expr || (has_expr && !prev_is_op) {
                    self.inner.pop();
                }
                return false;
            }
            Some(InnerDoOwner::HandleBeforeWith | InnerDoOwner::BindBeforeEq) => {
                return false;
            }
            None => {}
        }
        match self.state {
            ElseChainState::ReadingCond {
                has_tok: true,
                prev_is_op: false,
            } => {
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

    pub fn on_word(&mut self, word: &str, prev_is_dot: bool, next_is_field_op: bool) {
        self.first_tok_is_bar.get_or_insert(false);
        if prev_is_dot || next_is_field_op {
            self.on_atom();
            return;
        }

        if self.state == ElseChainState::AfterElse {
            match word {
                "if" => {
                    self.state = ElseChainState::ReadingCond {
                        has_tok: false,
                        prev_is_op: true,
                    };
                    self.inner.clear();
                    self.handle_before_with_count = 0;
                }
                "if-let" | "when-match" => {
                    self.state = ElseChainState::BindBeforeEq;
                    self.inner.clear();
                    self.handle_before_with_count = 0;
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

        if word == "else" && self.inner.is_empty() {
            self.state = ElseChainState::AfterElse;
            return;
        }

        let in_bind_before_eq = matches!(self.inner.last(), Some(InnerDoOwner::BindBeforeEq))
            || (self.inner.is_empty() && self.state == ElseChainState::BindBeforeEq);

        let mut sets_prev_op = false;
        match word {
            "handle" | "restart" => {
                self.inner.push(InnerDoOwner::HandleBeforeWith);
                self.handle_before_with_count += 1;
                sets_prev_op = true;
            }
            "with" => {
                if self.handle_before_with_count > 0 {
                    if let Some(pos) = self
                        .inner
                        .iter()
                        .rposition(|o| matches!(o, InnerDoOwner::HandleBeforeWith))
                    {
                        self.inner.truncate(pos + 1);
                        *self.inner.last_mut().unwrap() = InnerDoOwner::ExpectDo {
                            needs_expr: false,
                            has_expr: false,
                            prev_is_op: false,
                        };
                        self.handle_before_with_count -= 1;
                    }
                }
                sets_prev_op = true;
            }
            "if-let" | "when-match" => {
                self.inner.push(InnerDoOwner::BindBeforeEq);
                sets_prev_op = true;
            }
            "if" => {
                if !in_bind_before_eq {
                    self.inner.push(InnerDoOwner::ExpectDo {
                        needs_expr: true,
                        has_expr: false,
                        prev_is_op: true,
                    });
                }
                sets_prev_op = true;
            }
            "match" => {
                self.inner.push(InnerDoOwner::Match {
                    has_expr: false,
                    prev_is_op: true,
                });
                sets_prev_op = true;
            }
            "when-pipe" | "some-pipe" => {
                self.inner.push(InnerDoOwner::ExpectDo {
                    needs_expr: true,
                    has_expr: false,
                    prev_is_op: true,
                });
                sets_prev_op = true;
            }
            "handler" | "mod" => {
                self.inner.push(InnerDoOwner::ExpectDo {
                    needs_expr: false,
                    has_expr: false,
                    prev_is_op: false,
                });
                sets_prev_op = true;
            }
            "and" | "or" | "quote" | "comment" | "defer" | "raise" | "warn" | "where" => {
                if let Some(
                    InnerDoOwner::Match {
                        ref mut prev_is_op, ..
                    }
                    | InnerDoOwner::ExpectDo {
                        ref mut prev_is_op, ..
                    },
                ) = self.inner.last_mut()
                {
                    *prev_is_op = true;
                }
                sets_prev_op = true;
            }
            _ => {
                if let Some(
                    InnerDoOwner::Match {
                        ref mut has_expr,
                        ref mut prev_is_op,
                    }
                    | InnerDoOwner::ExpectDo {
                        ref mut has_expr,
                        ref mut prev_is_op,
                        ..
                    },
                ) = self.inner.last_mut()
                {
                    *has_expr = true;
                    *prev_is_op = false;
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
        self.first_tok_is_bar.get_or_insert(op == "|");
        if self.state == ElseChainState::AfterElse {
            self.state = ElseChainState::None;
            return;
        }
        if self.state == ElseChainState::None {
            return;
        }
        if op == "=" {
            if matches!(self.inner.last(), Some(InnerDoOwner::BindBeforeEq)) {
                *self.inner.last_mut().unwrap() = InnerDoOwner::ExpectDo {
                    needs_expr: true,
                    has_expr: false,
                    prev_is_op: true,
                };
            } else if self.inner.is_empty() && self.state == ElseChainState::BindBeforeEq {
                self.state = ElseChainState::ReadingCond {
                    has_tok: false,
                    prev_is_op: true,
                };
                return;
            } else if let Some(
                InnerDoOwner::Match {
                    ref mut prev_is_op, ..
                }
                | InnerDoOwner::ExpectDo {
                    ref mut prev_is_op, ..
                },
            ) = self.inner.last_mut()
            {
                *prev_is_op = true;
            }
        } else if let Some(
            InnerDoOwner::Match {
                ref mut prev_is_op, ..
            }
            | InnerDoOwner::ExpectDo {
                ref mut prev_is_op, ..
            },
        ) = self.inner.last_mut()
        {
            *prev_is_op = true;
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
        self.first_tok_is_bar.get_or_insert(false);
        if let Some(
            InnerDoOwner::Match {
                ref mut has_expr,
                ref mut prev_is_op,
            }
            | InnerDoOwner::ExpectDo {
                ref mut has_expr,
                ref mut prev_is_op,
                ..
            },
        ) = self.inner.last_mut()
        {
            *has_expr = true;
            *prev_is_op = false;
        }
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

    pub fn on_token(&mut self, tok: &Token, prev_is_dot: bool, next_is_field_op: bool) {
        match tok {
            Token::Sep => self.on_sep(),
            Token::Iden(s) => self.on_word(s, prev_is_dot, next_is_field_op),
            Token::Op(op, _) => self.on_op(op),
            Token::Label(_) | Token::Lit(_) => self.on_atom(),
            Token::Open(_) | Token::Close(_) | Token::Discard => {}
        }
    }
}
