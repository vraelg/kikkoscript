use crate::{
    common::{Span, Spanned},
    compat::*,
    compiler::syntax::{Note, Syntax},
    construct::token::{
        Delim, DoEndElseTracker, OpSpacing, Token, TokenLookaheadCache, TokenTree, TokenTrees,
        Tokens,
    },
};

/// Result of checking whether a token prefix inside a `grammar` or `actions`
/// body ends at a clean statement boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum StmtStartCheck {
    /// Clean statement start (empty, only completed `#_` discards, or after a
    /// statement-splitting newline). `clean_advance` is the prefix token count
    /// safely closed and skippable on future checks.
    AtStart { clean_advance: usize },
    /// Prefix ended inside an incomplete `#_` discard awaiting more tokens.
    PendingDiscard,
    /// Prefix has surviving tokens on the current logical line (valid and
    /// recoverable on the next top-level statement-splitting newline).
    NonEmpty,
    /// Prefix contains an unclosed or malformed delimiter/discard structure.
    Malformed,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DelimKind {
    Paren,
    FnParen,
    Curly,
    Set,
    Square,
    DoEnd,
}

impl DelimKind {
    #[inline]
    fn from_delim(d: &Delim) -> Self {
        match d {
            Delim::Paren => Self::Paren,
            Delim::FnParen => Self::FnParen,
            Delim::Curly => Self::Curly,
            Delim::Set => Self::Set,
            Delim::Square => Self::Square,
            Delim::DoEnd => Self::DoEnd,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PrevKind {
    None,
    Dot,
    Label,
    RuleKw,
    Comma,
    Other,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DiscardOutcome {
    Completed {
        saw_sep: bool,
        discarded_bare_comma: bool,
    },
    Pending,
    Malformed,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum GroupOutcome {
    Ok,
    PendingEof,
    Malformed,
}

/// Zero-allocation, zero-clone borrowed scanner mirroring [`Reader`] for
/// [`Reader::check_stmt_start`].
struct SliceStmtChecker<'a> {
    tokens: &'a [Spanned<Token>],
    pos: usize,
    opening: Vec<(DelimKind, bool, bool)>,
    lookahead_cache: TokenLookaheadCache,
}

impl<'a> SliceStmtChecker<'a> {
    const MAX_NESTING_DEPTH: usize = 128;

    #[inline]
    fn next_token(&mut self) -> Option<&'a Token> {
        let tok = self.tokens.get(self.pos)?;
        self.pos += 1;
        Some(&tok.item)
    }

    #[inline]
    fn peek_token(&self) -> Option<&'a Token> {
        self.tokens.get(self.pos).map(|t| &t.item)
    }

    #[inline]
    fn peek_token_at(&self, offset: usize) -> Option<&'a Token> {
        self.tokens.get(self.pos + offset).map(|t| &t.item)
    }

    #[inline]
    fn peek_non_sep_token(&self) -> Option<&'a Token> {
        self.tokens[self.pos..]
            .iter()
            .find(|t| !matches!(t.item, Token::Sep))
            .map(|t| &t.item)
    }

    fn is_do_opener(&self, prev: PrevKind) -> bool {
        if prev == PrevKind::Dot {
            return false;
        }
        if prev == PrevKind::RuleKw
            && (matches!(self.peek_token(), Some(Token::Open(Delim::Curly)))
                || matches!(
                    self.peek_token(),
                    Some(Token::Lit(crate::common::Lit::Regex(rx))) if rx.grammar_origin().is_some()
                ))
        {
            return false;
        }
        let (in_curly, in_nominal_curly) = match self.opening.last() {
            Some(&(DelimKind::Curly, is_nom, _)) => (true, is_nom),
            _ => (false, false),
        };
        let after_comma = prev == PrevKind::Comma;
        let at_entry_start = prev == PrevKind::None || after_comma;
        let before_comma = matches!(self.peek_token(), Some(Token::Op(op, _)) if op == ",");
        if matches!(self.peek_token(), Some(Token::Op(op, _)) if op == "=")
            || (in_curly
                && (matches!(self.peek_token(), Some(Token::Op(op, _)) if op == "::")
                    || (at_entry_start && before_comma)
                    || ((in_nominal_curly || after_comma)
                        && at_entry_start
                        && (matches!(self.peek_token(), Some(Token::Close(Delim::Curly)))
                            || (matches!(self.peek_token(), Some(Token::Sep))
                                && matches!(
                                    self.peek_non_sep_token(),
                                    Some(Token::Close(Delim::Curly))
                                ))))))
        {
            return false;
        }
        true
    }

    fn is_end_closer_at(&self, prev: PrevKind, lookahead_offset: usize) -> bool {
        if prev == PrevKind::Dot {
            return false;
        }
        let next = self.peek_token_at(lookahead_offset);
        if prev == PrevKind::RuleKw
            && (matches!(next, Some(Token::Open(Delim::Curly)))
                || matches!(
                    next,
                    Some(Token::Lit(crate::common::Lit::Regex(rx))) if rx.grammar_origin().is_some()
                ))
        {
            return false;
        }
        let (in_curly, in_nominal_curly) = match self.opening.last() {
            Some(&(DelimKind::Curly, is_nom, _)) => (true, is_nom),
            _ => (false, false),
        };
        let after_comma = prev == PrevKind::Comma;
        let at_entry_start = prev == PrevKind::None || after_comma;
        let before_comma = matches!(next, Some(Token::Op(op, _)) if op == ",");
        if matches!(next, Some(Token::Op(op, _)) if op == "=")
            || (in_curly
                && (matches!(next, Some(Token::Op(op, _)) if op == "::")
                    || (at_entry_start && before_comma)
                    || ((in_nominal_curly || after_comma)
                        && at_entry_start
                        && matches!(next, Some(Token::Close(Delim::Curly)) | Some(Token::Sep)))))
        {
            return false;
        }
        true
    }

    fn discard_tight_field_chain(&mut self) -> DiscardOutcome {
        while matches!(
            self.peek_token(),
            Some(Token::Op(o, sp)) if o == "." && sp.is_tight()
        ) {
            self.pos += 1;
            let Some(field_tok) = self.next_token() else {
                return DiscardOutcome::Pending;
            };
            if !matches!(field_tok, Token::Iden(_) | Token::Label(_))
                && !matches!(field_tok, Token::Lit(crate::common::Lit::Integer(n)) if *n >= 0)
            {
                return DiscardOutcome::Malformed;
            }
        }
        DiscardOutcome::Completed {
            saw_sep: false,
            discarded_bare_comma: false,
        }
    }

    fn discard_one(&mut self) -> DiscardOutcome {
        let mut remaining_discards = 1usize;
        let mut saw_sep = false;
        let mut discarded_bare_comma = false;
        while remaining_discards > 0 {
            while matches!(self.peek_token(), Some(Token::Sep)) {
                saw_sep = true;
                self.pos += 1;
            }
            let Some(tok) = self.next_token() else {
                return DiscardOutcome::Pending;
            };
            match tok {
                Token::Discard => {
                    remaining_discards += 1;
                }
                Token::Close(_) | Token::Semi => return DiscardOutcome::Malformed,
                Token::Iden(s) if s == "end" => return DiscardOutcome::Malformed,
                Token::Open(delim) => {
                    match self.enter_group(DelimKind::from_delim(delim), false, true) {
                        GroupOutcome::Ok => {}
                        GroupOutcome::PendingEof => return DiscardOutcome::Pending,
                        GroupOutcome::Malformed => return DiscardOutcome::Malformed,
                    }
                    match self.discard_tight_field_chain() {
                        DiscardOutcome::Completed { .. } => {}
                        other => return other,
                    }
                    discarded_bare_comma = false;
                    remaining_discards -= 1;
                }
                Token::Iden(s) if s == "do" => {
                    match self.enter_group(DelimKind::DoEnd, false, true) {
                        GroupOutcome::Ok => {}
                        GroupOutcome::PendingEof => return DiscardOutcome::Pending,
                        GroupOutcome::Malformed => return DiscardOutcome::Malformed,
                    }
                    match self.discard_tight_field_chain() {
                        DiscardOutcome::Completed { .. } => {}
                        other => return other,
                    }
                    discarded_bare_comma = false;
                    remaining_discards -= 1;
                }
                Token::Op(op, spacing)
                    if (matches!(op.as_str(), "-" | "+" | "." | "..") && spacing.is_prefix())
                        || op == "@" =>
                {
                    if op == "." {
                        let Some(field_tok) = self.next_token() else {
                            return DiscardOutcome::Pending;
                        };
                        if !matches!(field_tok, Token::Iden(_) | Token::Label(_))
                            && !matches!(field_tok, Token::Lit(crate::common::Lit::Integer(n)) if *n >= 0)
                        {
                            return DiscardOutcome::Malformed;
                        }
                        match self.discard_tight_field_chain() {
                            DiscardOutcome::Completed { .. } => {}
                            other => return other,
                        }
                        discarded_bare_comma = false;
                        remaining_discards -= 1;
                    } else if op == "@"
                        && matches!(self.peek_token(), Some(Token::Iden(s)) if s == "pub")
                    {
                        self.pos += 1;
                        if matches!(self.peek_token(), Some(Token::Open(Delim::Curly))) {
                            self.pos += 1;
                            match self.enter_group(DelimKind::Curly, false, true) {
                                GroupOutcome::Ok => {}
                                GroupOutcome::PendingEof => return DiscardOutcome::Pending,
                                GroupOutcome::Malformed => return DiscardOutcome::Malformed,
                            }
                            discarded_bare_comma = false;
                            remaining_discards -= 1;
                        }
                    }
                }
                Token::Label(_) if matches!(self.peek_token(), Some(Token::Open(Delim::Curly))) => {
                    self.pos += 1;
                    match self.enter_group(DelimKind::Curly, true, true) {
                        GroupOutcome::Ok => {}
                        GroupOutcome::PendingEof => return DiscardOutcome::Pending,
                        GroupOutcome::Malformed => return DiscardOutcome::Malformed,
                    }
                    match self.discard_tight_field_chain() {
                        DiscardOutcome::Completed { .. } => {}
                        other => return other,
                    }
                    discarded_bare_comma = false;
                    remaining_discards -= 1;
                }
                _ => {
                    discarded_bare_comma = matches!(tok, Token::Op(op, _) if op == ",");
                    match self.discard_tight_field_chain() {
                        DiscardOutcome::Completed { .. } => {}
                        other => return other,
                    }
                    remaining_discards -= 1;
                }
            }
        }
        DiscardOutcome::Completed {
            saw_sep,
            discarded_bare_comma,
        }
    }

    fn exit_group(&mut self, closing: DelimKind) -> bool {
        let Some((opening, _, _)) = self.opening.pop() else {
            return false;
        };
        opening == closing
            || (opening == DelimKind::Set && closing == DelimKind::Curly)
            || (opening == DelimKind::FnParen && closing == DelimKind::Paren)
    }

    fn enter_group(
        &mut self,
        delim: DelimKind,
        is_nominal_curly: bool,
        consumes_end: bool,
    ) -> GroupOutcome {
        if self.opening.len() >= Self::MAX_NESTING_DEPTH {
            return GroupOutcome::Malformed;
        }
        self.opening.push((delim, is_nominal_curly, consumes_end));
        match delim {
            DelimKind::DoEnd => self.skip_block(false),
            DelimKind::Curly => self.skip_block(true),
            DelimKind::Paren | DelimKind::FnParen => self.skip_form(),
            DelimKind::Square | DelimKind::Set => self.skip_list(),
        }
    }

    fn skip_form(&mut self) -> GroupOutcome {
        let mut prev = PrevKind::None;
        loop {
            let Some(tok) = self.next_token() else {
                return GroupOutcome::PendingEof;
            };
            match tok {
                Token::Open(delim) => {
                    let is_nom = *delim == Delim::Curly && prev == PrevKind::Label;
                    match self.enter_group(DelimKind::from_delim(delim), is_nom, true) {
                        GroupOutcome::Ok => prev = PrevKind::Other,
                        other => return other,
                    }
                }
                Token::Close(delim) => {
                    return if self.exit_group(DelimKind::from_delim(delim)) {
                        GroupOutcome::Ok
                    } else {
                        GroupOutcome::Malformed
                    };
                }
                Token::Iden(s) if s == "do" && self.is_do_opener(prev) => {
                    match self.enter_group(DelimKind::DoEnd, false, true) {
                        GroupOutcome::Ok => prev = PrevKind::Other,
                        other => return other,
                    }
                }
                Token::Iden(s) if s == "end" && self.is_end_closer_at(prev, 0) => {
                    return if self.exit_group(DelimKind::DoEnd) {
                        GroupOutcome::Ok
                    } else {
                        GroupOutcome::Malformed
                    };
                }
                Token::Sep => {}
                Token::Semi => return GroupOutcome::Malformed,
                Token::Discard => match self.discard_one() {
                    DiscardOutcome::Completed { .. } => {}
                    DiscardOutcome::Pending => return GroupOutcome::PendingEof,
                    DiscardOutcome::Malformed => return GroupOutcome::Malformed,
                },
                Token::Label(_) => prev = PrevKind::Label,
                Token::Iden(s) if matches!(s.as_str(), "token" | "rule" | "regex") => {
                    prev = PrevKind::RuleKw;
                }
                Token::Op(op, _) if op == "." => prev = PrevKind::Dot,
                Token::Op(op, _) if op == "," => prev = PrevKind::Comma,
                _ => prev = PrevKind::Other,
            }
        }
    }

    fn skip_list(&mut self) -> GroupOutcome {
        let mut has_tokens = false;
        let mut prev = PrevKind::None;
        let mut after_sep = false;
        loop {
            let Some(tok) = self.next_token() else {
                return GroupOutcome::PendingEof;
            };
            match tok {
                Token::Close(delim) => {
                    return if self.exit_group(DelimKind::from_delim(delim)) {
                        GroupOutcome::Ok
                    } else {
                        GroupOutcome::Malformed
                    };
                }
                Token::Iden(s) if s == "end" && self.is_end_closer_at(prev, 0) => {
                    return if self.exit_group(DelimKind::DoEnd) {
                        GroupOutcome::Ok
                    } else {
                        GroupOutcome::Malformed
                    };
                }
                Token::Sep => {
                    after_sep = true;
                }
                Token::Semi => return GroupOutcome::Malformed,
                Token::Discard => {
                    let at_elem_start = !has_tokens || prev == PrevKind::Comma;
                    let discarded_bare_comma = match self.discard_one() {
                        DiscardOutcome::Completed {
                            discarded_bare_comma,
                            ..
                        } => discarded_bare_comma,
                        DiscardOutcome::Pending => return GroupOutcome::PendingEof,
                        DiscardOutcome::Malformed => return GroupOutcome::Malformed,
                    };
                    if at_elem_start
                        && !discarded_bare_comma
                        && matches!(self.peek_non_sep_token(), Some(Token::Op(op, _)) if op == ",")
                    {
                        while matches!(self.peek_token(), Some(Token::Sep)) {
                            self.pos += 1;
                        }
                        self.pos += 1;
                    }
                }
                Token::Op(op, _) => {
                    has_tokens = true;
                    prev = match op.as_str() {
                        "." => PrevKind::Dot,
                        "," => PrevKind::Comma,
                        _ => PrevKind::Other,
                    };
                    after_sep = false;
                }
                other => {
                    let next_prev = match other {
                        Token::Open(delim) => {
                            let is_nom = !after_sep
                                && *delim == Delim::Curly
                                && prev == PrevKind::Label;
                            match self.enter_group(DelimKind::from_delim(delim), is_nom, true) {
                                GroupOutcome::Ok => PrevKind::Other,
                                err => return err,
                            }
                        }
                        Token::Iden(s) if s == "do" && self.is_do_opener(prev) => {
                            match self.enter_group(DelimKind::DoEnd, false, true) {
                                GroupOutcome::Ok => PrevKind::Other,
                                err => return err,
                            }
                        }
                        Token::Label(_) => PrevKind::Label,
                        Token::Iden(s) if matches!(s.as_str(), "token" | "rule" | "regex") => {
                            PrevKind::RuleKw
                        }
                        _ => PrevKind::Other,
                    };
                    after_sep = false;
                    has_tokens = true;
                    prev = next_prev;
                }
            }
        }
    }

    fn skip_block(&mut self, is_brace: bool) -> GroupOutcome {
        let mut prev = PrevKind::None;
        let mut after_sep = false;
        let in_do_end = !is_brace
            && self
                .opening
                .last()
                .is_some_and(|&(d, _, _)| d == DelimKind::DoEnd);
        let mut else_tracker = DoEndElseTracker::default();

        loop {
            if in_do_end && self.opening.last().is_some_and(|&(_, _, c)| !c) {
                if let Some(Token::Iden(s)) = self.peek_token() {
                    if s == "end" && self.is_end_closer_at(prev, 1) {
                        return if self.exit_group(DelimKind::DoEnd) {
                            GroupOutcome::Ok
                        } else {
                            GroupOutcome::Malformed
                        };
                    }
                }
            }

            let Some(tok) = self.next_token() else {
                return GroupOutcome::PendingEof;
            };
            match tok {
                Token::Open(delim) => {
                    let is_nom = !after_sep && *delim == Delim::Curly && prev == PrevKind::Label;
                    match self.enter_group(DelimKind::from_delim(delim), is_nom, true) {
                        GroupOutcome::Ok => {}
                        other => return other,
                    }
                    if in_do_end {
                        else_tracker.on_nested_group_complete();
                    }
                    after_sep = false;
                    prev = PrevKind::Other;
                }
                Token::Close(delim) => {
                    return if self.exit_group(DelimKind::from_delim(delim)) {
                        GroupOutcome::Ok
                    } else {
                        GroupOutcome::Malformed
                    };
                }
                Token::Iden(s) if s == "do" && self.is_do_opener(prev) => {
                    let is_chain = in_do_end
                        && else_tracker.resolve_do_in_tokens(
                            self.tokens,
                            self.pos,
                            0,
                            &mut self.lookahead_cache,
                        );
                    match self.enter_group(DelimKind::DoEnd, false, !is_chain) {
                        GroupOutcome::Ok => {}
                        other => return other,
                    }
                    if in_do_end && !is_chain {
                        else_tracker.on_nested_group_complete();
                    }
                    after_sep = false;
                    prev = PrevKind::Other;
                }
                Token::Iden(s) if s == "end" && self.is_end_closer_at(prev, 0) => {
                    return if self.exit_group(DelimKind::DoEnd) {
                        GroupOutcome::Ok
                    } else {
                        GroupOutcome::Malformed
                    };
                }
                Token::Sep => {
                    after_sep = true;
                    if in_do_end {
                        else_tracker.on_sep();
                    }
                }
                Token::Semi => {
                    if is_brace {
                        return GroupOutcome::Malformed;
                    }
                    after_sep = false;
                    prev = PrevKind::None;
                    if in_do_end {
                        else_tracker.on_semi();
                    }
                }
                Token::Discard => match self.discard_one() {
                    DiscardOutcome::Completed { saw_sep, .. } => {
                        if in_do_end && saw_sep {
                            else_tracker.on_sep();
                        }
                    }
                    DiscardOutcome::Pending => return GroupOutcome::PendingEof,
                    DiscardOutcome::Malformed => return GroupOutcome::Malformed,
                },
                Token::Op(op, spacing) => {
                    // `Reader::block` splits a new line for prefix/spread operators
                    // (`@`, `$`, `..$`, `$$`, `..`, `->`, and attached prefix `-`/`+`/`.`),
                    // leaving the operator itself as the last token on the new line.
                    if in_do_end {
                        else_tracker.on_op_with_spacing(op, *spacing);
                    }
                    prev = match op.as_str() {
                        "." => PrevKind::Dot,
                        "," => PrevKind::Comma,
                        _ => PrevKind::Other,
                    };
                    after_sep = false;
                }
                other => {
                    if in_do_end {
                        let prev_is_dot = prev == PrevKind::Dot;
                        let next_is_field_op = matches!(
                            self.peek_token(),
                            Some(Token::Op(op, _)) if op == "=" || op == "::"
                        );
                        else_tracker.on_token(other, prev_is_dot, next_is_field_op);
                    }
                    after_sep = false;
                    prev = match other {
                        Token::Label(_) => PrevKind::Label,
                        Token::Iden(s) if matches!(s.as_str(), "token" | "rule" | "regex") => {
                            PrevKind::RuleKw
                        }
                        _ => PrevKind::Other,
                    };
                }
            }
        }
    }
}

#[derive(Debug)]
pub struct Reader {
    root_span: Span,
    total_tokens: usize,
    tokens: alloc::vec::IntoIter<Spanned<Token>>,
    // stack of nested groupings
    opening: Vec<Spanned<Delim>>,
    // parallel stack marking whether an open `Delim::Curly` directly followed a
    // `Label` (nominal record `Span { ... }`), enabling single-field `end`/`do`
    // punning while preserving mismatched-delimiter errors on bare `do { end }`.
    nominal_curly: Vec<bool>,
    // parallel stack marking whether an open `Delim::DoEnd` consumes its closing
    // `end` token (`true` for ordinary `do ... end`, `false` for same-line
    // `else if ... do` / `else if-let ... do` / `else when-match ... do` chains
    // that share the enclosing `Delim::DoEnd`'s single `end`).
    consumes_end: Vec<bool>,
    lookahead_cache: TokenLookaheadCache,
}

impl Reader {
    pub fn read(tokens: Spanned<Tokens>) -> Result<Spanned<TokenTree>, Syntax> {
        let total_tokens = tokens.item.len();
        let mut reader = Reader {
            root_span: tokens.span,
            total_tokens,
            tokens: tokens.item.into_iter(),
            opening: vec![],
            nominal_curly: vec![],
            consumes_end: vec![],
            lookahead_cache: TokenLookaheadCache::default(),
        };

        let result = reader.block(false)?;

        if let Some(still_opened) = reader.opening.last() {
            Err(Syntax::error(
                &format!("Unclosed opening {}", still_opened.item),
                &still_opened.span,
            ))
        } else {
            Ok(result)
        }
    }

    /// Reads a single balanced `#{ ... }` token slice (starting with
    /// `Token::Open(Delim::Set)` and ending with its matching
    /// `Token::Close(Delim::Curly)`) into its `TokenTree::Set` items using the
    /// exact same `#_` discard, `do`/`end`, nominal record, and
    /// `MAX_NESTING_DEPTH` rules as [`Reader::read`].
    pub(crate) fn read_set_slice(
        tokens: &[Spanned<Token>],
        set_span: Span,
    ) -> Result<TokenTrees, Syntax> {
        let tree = Self::read(Spanned::new(tokens.to_vec(), set_span.clone()))?;
        if let crate::construct::token::TokenTreeParts::Block(mut lines) = tree.item.into_parts() {
            if lines.len() == 1 && lines[0].item.len() == 1 {
                if let crate::construct::token::TokenTreeParts::Set(items) =
                    lines.pop().unwrap().item.pop().unwrap().item.into_parts()
                {
                    return Ok(items);
                }
            }
        }
        Err(Syntax::error(
            "Malformed `flags #{...}` set literal inside `grammar`",
            &set_span,
        ))
    }

    /// Checks whether a token prefix inside a `grammar` or `actions` body ends
    /// at a clean statement start (empty, only completed `#_` discards, or
    /// after a statement-splitting newline), borrowing `tokens` by slice index
    /// with zero `Vec` or `String` clones.
    pub(crate) fn check_stmt_start(tokens: &[Spanned<Token>]) -> StmtStartCheck {
        let total = tokens.len();
        if total == 0 {
            return StmtStartCheck::AtStart { clean_advance: 0 };
        }
        let mut checker = SliceStmtChecker {
            tokens,
            pos: 0,
            opening: Vec::new(),
            lookahead_cache: TokenLookaheadCache::default(),
        };

        let mut line_has_tokens = false;
        let mut prev = PrevKind::None;
        let mut after_sep = false;
        let mut after_op = false;
        let mut after_kw_cont = false;

        while let Some(token) = checker.next_token() {
            match token {
                Token::Open(delim) => {
                    let is_nom = !after_sep && *delim == Delim::Curly && prev == PrevKind::Label;
                    match checker.enter_group(DelimKind::from_delim(delim), is_nom, true) {
                        GroupOutcome::Ok => {}
                        GroupOutcome::PendingEof | GroupOutcome::Malformed => {
                            return StmtStartCheck::Malformed;
                        }
                    }
                    after_sep = false;
                    after_op = false;
                    after_kw_cont = false;
                    line_has_tokens = true;
                    prev = PrevKind::Other;
                }
                Token::Close(_) => return StmtStartCheck::Malformed,
                Token::Iden(s) if s == "do" && checker.is_do_opener(prev) => {
                    match checker.enter_group(DelimKind::DoEnd, false, true) {
                        GroupOutcome::Ok => {}
                        GroupOutcome::PendingEof | GroupOutcome::Malformed => {
                            return StmtStartCheck::Malformed;
                        }
                    }
                    after_sep = false;
                    after_op = false;
                    after_kw_cont = false;
                    line_has_tokens = true;
                    prev = PrevKind::Other;
                }
                Token::Iden(s) if s == "end" && checker.is_end_closer_at(prev, 0) => {
                    return StmtStartCheck::Malformed;
                }
                Token::Sep => {
                    after_sep = true;
                }
                Token::Semi => {
                    line_has_tokens = false;
                    after_sep = false;
                    after_op = false;
                    after_kw_cont = false;
                    prev = PrevKind::None;
                }
                Token::Discard => match checker.discard_one() {
                    DiscardOutcome::Completed { .. } => {}
                    DiscardOutcome::Pending => return StmtStartCheck::PendingDiscard,
                    DiscardOutcome::Malformed => return StmtStartCheck::Malformed,
                },
                Token::Op(op, _spacing) => {
                    // `Reader::block` splits a new line for prefix/spread operators
                    // (`@`, `$`, `..$`, `$$`, `..`, `->`, and attached prefix `-`/`+`/`.`),
                    // leaving `line_has_tokens = true`, `after_op = true`, and `prev` at `op`.
                    line_has_tokens = true;
                    prev = match op.as_str() {
                        "." => PrevKind::Dot,
                        "," => PrevKind::Comma,
                        _ => PrevKind::Other,
                    };
                    after_sep = false;
                    after_op = true;
                    after_kw_cont = false;
                }
                other => {
                    let prev_was_dot = prev == PrevKind::Dot;
                    let ends_with_cont_kw = !prev_was_dot
                        && matches!(
                            other,
                            Token::Iden(s)
                                if matches!(s.as_str(), "if" | "and" | "or" | "mod" | "rem" | "with")
                        )
                        && !matches!(
                            checker.peek_token(),
                            Some(Token::Op(op, _)) if op == "::" || op == "="
                        );
                    after_sep = false;
                    after_op = false;
                    after_kw_cont = ends_with_cont_kw;
                    line_has_tokens = true;
                    prev = match other {
                        Token::Label(_) => PrevKind::Label,
                        Token::Iden(s) if matches!(s.as_str(), "token" | "rule" | "regex") => {
                            PrevKind::RuleKw
                        }
                        _ => PrevKind::Other,
                    };
                }
            }
        }

        if !checker.opening.is_empty() {
            return StmtStartCheck::Malformed;
        }
        if !line_has_tokens || (after_sep && !after_op && !after_kw_cont) {
            StmtStartCheck::AtStart {
                clean_advance: total,
            }
        } else {
            StmtStartCheck::NonEmpty
        }
    }

    fn next_token(&mut self) -> Option<Spanned<Token>> {
        self.tokens.next()
    }

    fn peek_token(&self) -> Option<&Token> {
        self.tokens.as_slice().first().map(|t| &t.item)
    }

    fn peek_token_at(&self, offset: usize) -> Option<&Token> {
        self.tokens.as_slice().get(offset).map(|t| &t.item)
    }

    fn peek_non_sep_token(&self) -> Option<&Token> {
        self.tokens
            .as_slice()
            .iter()
            .find(|t| !matches!(t.item, Token::Sep))
            .map(|t| &t.item)
    }

    fn trivial(token: Token) -> Option<TokenTree> {
        match token {
            Token::Iden(iden) => Some(TokenTree::Iden(iden)),
            Token::Label(label) => Some(TokenTree::Label(label)),
            Token::Op(op, spacing) => Some(TokenTree::Op(op, spacing)),
            Token::Lit(lit) => Some(TokenTree::Lit(lit)),
            Token::Placeholder(p) => Some(TokenTree::Placeholder(p)),
            _ => None,
        }
    }

    /// Consumes a chained tight `.field` / `.Type` suffix sequence (e.g.
    /// `user.profile.name` or `-cfg.offset`) following a discarded atom, rejecting
    /// malformed tokens like `.(` cleanly without swallowing unrelated delimiters.
    fn discard_tight_field_chain(&mut self) -> Result<(), Syntax> {
        while matches!(
            self.peek_token(),
            Some(Token::Op(o, sp)) if o == "." && sp.is_tight()
        ) {
            let Some(dot_tok) = self.next_token() else {
                break;
            };
            let Some(field_tok) = self.next_token() else {
                return Err(Syntax::error(
                    "Expected a field name after `.` in `#_` discarded form",
                    &dot_tok.span,
                ));
            };
            if !matches!(field_tok.item, Token::Iden(_) | Token::Label(_))
                && !matches!(field_tok.item, Token::Lit(crate::common::Lit::Integer(n)) if n >= 0)
            {
                return Err(Syntax::error(
                    "Expected a field name after `.` in `#_` discarded form",
                    &field_tok.span,
                ));
            }
        }
        Ok(())
    }

    /// Consumes and discards one balanced structural form following `#_`,
    /// supporting stacked `#_#_` discards, balanced groups (`(...)`, `#(...)`,
    /// `[...]`, `{...}`, `#{...}`, `do ... end`), attached prefix unary
    /// operators (`-5`, `+3`, `.a.b`, `-a.b`), `..spread`, chained tight field
    /// accesses (`user.name`), `@pub { ... }`, and same-line nominal records
    /// (`Name { ... }`). Returns `(saw_sep, discarded_bare_comma)`.
    fn discard_one(&mut self, discard_span: &Span) -> Result<(bool, bool), Syntax> {
        let mut remaining_discards = 1usize;
        let mut last_discard_span = discard_span.clone();
        let mut saw_sep = false;
        let mut discarded_bare_comma = false;
        while remaining_discards > 0 {
            while matches!(self.peek_token(), Some(Token::Sep)) {
                saw_sep = true;
                self.next_token();
            }
            let Some(tok) = self.next_token() else {
                return Err(Syntax::error(
                    "Expected a form to discard after `#_`",
                    &last_discard_span,
                ));
            };
            let span = tok.span;
            match tok.item {
                Token::Discard => {
                    remaining_discards += 1;
                    last_discard_span = span;
                }
                Token::Close(delim) => {
                    return Err(Syntax::error(
                        &format!(
                            "Expected a form to discard after `#_`, found closing {}",
                            delim
                        ),
                        &span,
                    ));
                }
                Token::Semi => {
                    return Err(Syntax::error(
                        "Expected a form to discard after `#_`, found `;` (semicolons separate statements in blocks; use `;;` for comments)",
                        &span,
                    ));
                }
                Token::Iden(ref s) if s == "end" => {
                    return Err(Syntax::error(
                        "Expected a form to discard after `#_`, found `end`",
                        &span,
                    ));
                }
                Token::Open(delim) => {
                    let _ = self.enter_group(Spanned::new(delim, span))?;
                    self.discard_tight_field_chain()?;
                    discarded_bare_comma = false;
                    remaining_discards -= 1;
                }
                Token::Iden(ref s) if s == "do" => {
                    let _ = self.enter_group(Spanned::new(Delim::DoEnd, span))?;
                    self.discard_tight_field_chain()?;
                    discarded_bare_comma = false;
                    remaining_discards -= 1;
                }
                Token::Op(ref op, spacing)
                    if (matches!(op.as_str(), "-" | "+" | "." | "..") && spacing.is_prefix())
                        || op == "@" =>
                {
                    if op == "." {
                        let Some(field_tok) = self.next_token() else {
                            return Err(Syntax::error(
                                "Expected a field name after `#_.`",
                                &span,
                            ));
                        };
                        if !matches!(field_tok.item, Token::Iden(_) | Token::Label(_))
                && !matches!(field_tok.item, Token::Lit(crate::common::Lit::Integer(n)) if n >= 0)
            {
                            return Err(Syntax::error(
                                "Expected a field name after `#_.`",
                                &field_tok.span,
                            ));
                        }
                        self.discard_tight_field_chain()?;
                        discarded_bare_comma = false;
                        remaining_discards -= 1;
                    } else if op == "@"
                        && matches!(self.peek_token(), Some(Token::Iden(s)) if s == "pub")
                    {
                        let _ = self.next_token();
                        if matches!(self.peek_token(), Some(Token::Open(Delim::Curly))) {
                            if let Some(brace) = self.next_token() {
                                if let Token::Open(delim) = brace.item {
                                    let _ = self.enter_group(Spanned::new(delim, brace.span))?;
                                }
                            }
                            discarded_bare_comma = false;
                            remaining_discards -= 1;
                        }
                    }
                    // For prefix `-`, `+`, `..`, continue loop without decrementing so
                    // the immediately following operand (plus any tight `.field` chain)
                    // is discarded as part of this form.
                }
                Token::Label(_) if matches!(self.peek_token(), Some(Token::Open(Delim::Curly))) => {
                    if let Some(brace) = self.next_token() {
                        if let Token::Open(delim) = brace.item {
                            let _ = self.enter_group_with(Spanned::new(delim, brace.span), true, true)?;
                        }
                    }
                    self.discard_tight_field_chain()?;
                    discarded_bare_comma = false;
                    remaining_discards -= 1;
                }
                _ => {
                    discarded_bare_comma = matches!(&tok.item, Token::Op(op, _) if op == ",");
                    self.discard_tight_field_chain()?;
                    remaining_discards -= 1;
                }
            }
        }
        Ok((saw_sep, discarded_bare_comma))
    }

    /// Returns `true` when `Token::Iden("do")` opens a `do ... end` code block
    /// rather than acting as a field name (`.do`, `{ do = ... }`, `record { do :: ... }`,
    /// or grammar rule name `token do { ... }`).
    fn is_do_opener(&mut self, prev: Option<&TokenTree>) -> bool {
        if let Some(TokenTree::Op(op, _)) = prev {
            if op == "." {
                return false;
            }
        }
        if let Some(TokenTree::Iden(s)) = prev {
            if matches!(s.as_str(), "token" | "rule" | "regex")
                && (matches!(self.peek_token(), Some(Token::Open(Delim::Curly)))
                    || matches!(
                        self.peek_token(),
                        Some(Token::Lit(crate::common::Lit::Regex(rx))) if rx.grammar_origin().is_some()
                    ))
            {
                return false;
            }
        }
        let in_curly = self.opening.last().map(|d| &d.item) == Some(&Delim::Curly);
        let in_nominal_curly = in_curly && self.nominal_curly.last().copied().unwrap_or(false);
        let after_comma = matches!(prev, Some(TokenTree::Op(op, _)) if op == ",");
        let at_entry_start = prev.is_none() || after_comma;
        let before_comma = matches!(self.peek_token(), Some(Token::Op(op, _)) if op == ",");
        if matches!(self.peek_token(), Some(Token::Op(op, _)) if op == "=")
            || (in_curly
                && (matches!(self.peek_token(), Some(Token::Op(op, _)) if op == "::")
                    || (at_entry_start && before_comma)
                    || ((in_nominal_curly || after_comma)
                        && at_entry_start
                        && (matches!(self.peek_token(), Some(Token::Close(Delim::Curly)))
                            || (matches!(self.peek_token(), Some(Token::Sep))
                                && matches!(
                                    self.peek_non_sep_token(),
                                    Some(Token::Close(Delim::Curly))
                                ))))))
        {
            return false;
        }
        true
    }

    /// Returns `true` when `Token::Iden("end")` closes a `do ... end` code block
    /// rather than acting as a field or action rule name (`.end`, `info.end`,
    /// `Span-Node { end = ... }`, `Span-Node { start, end }`,
    /// `record Span-Node = { end :: Int }`, `actions A for G do end = ... end`,
    /// or grammar rule `token end { ... }`).
    fn is_end_closer(&mut self, prev: Option<&TokenTree>) -> bool {
        self.is_end_closer_at(prev, 0)
    }

    fn is_end_closer_at(&self, prev: Option<&TokenTree>, lookahead_offset: usize) -> bool {
        if let Some(TokenTree::Op(op, _)) = prev {
            if op == "." {
                return false;
            }
        }
        let next = self.peek_token_at(lookahead_offset);
        if let Some(TokenTree::Iden(s)) = prev {
            if matches!(s.as_str(), "token" | "rule" | "regex")
                && (matches!(next, Some(Token::Open(Delim::Curly)))
                    || matches!(
                        next,
                        Some(Token::Lit(crate::common::Lit::Regex(rx))) if rx.grammar_origin().is_some()
                    ))
            {
                return false;
            }
        }
        let in_curly = self.opening.last().map(|d| &d.item) == Some(&Delim::Curly);
        let in_nominal_curly = in_curly && self.nominal_curly.last().copied().unwrap_or(false);
        let after_comma = matches!(prev, Some(TokenTree::Op(op, _)) if op == ",");
        let at_entry_start = prev.is_none() || after_comma;
        let before_comma = matches!(next, Some(Token::Op(op, _)) if op == ",");
        if matches!(next, Some(Token::Op(op, _)) if op == "=")
            || (in_curly
                && (matches!(next, Some(Token::Op(op, _)) if op == "::")
                    || (at_entry_start && before_comma)
                    || ((in_nominal_curly || after_comma)
                        && at_entry_start
                        && matches!(next, Some(Token::Close(Delim::Curly)) | Some(Token::Sep)))))
        {
            return false;
        }
        true
    }

    fn form(&mut self) -> Result<Spanned<TokenTrees>, Syntax> {
        let mut tokens: TokenTrees = vec![];

        let entire_span = loop {
            let token = match self.next_token() {
                Some(t) => t,
                None => {
                    return Err(Syntax::error(
                        "Unexpected end of source while parsing form",
                        &Spanned::build(&tokens).unwrap_or_else(|| self.root_span.clone()),
                    ));
                }
            };

            let span = token.span;
            let prev = tokens.last().map(|t| &t.item);
            let item = match token.item {
                Token::Open(delim) => {
                    let is_nom = delim == Delim::Curly && matches!(prev, Some(TokenTree::Label(_)));
                    self.enter_group_with(Spanned::new(delim, span.clone()), is_nom, true)?
                }
                Token::Close(delim) => {
                    let span = self.exit_group(Spanned::new(delim, span))?;
                    break span;
                }
                Token::Iden(ref s) if s == "do" && self.is_do_opener(prev) => {
                    self.enter_group(Spanned::new(Delim::DoEnd, span.clone()))?
                }
                Token::Iden(ref s) if s == "end" && self.is_end_closer(prev) => {
                    let span = self.exit_group(Spanned::new(Delim::DoEnd, span))?;
                    break span;
                }
                Token::Sep => continue,
                Token::Semi => {
                    return Err(Syntax::error(
                        "Unexpected `;` inside parentheses (`;` separates statements in code blocks; use `;;` for comments)",
                        &span,
                    ));
                }
                Token::Discard => {
                    let _ = self.discard_one(&span)?;
                    continue;
                }

                other => Spanned::new(Self::trivial(other).unwrap(), span),
            };

            tokens.push(item);
        };

        Ok(Spanned::new(tokens, entire_span))
    }

    /// Reads `[ ... ]` list contents, inserting synthetic `,` separators across
    /// statement-splitting newlines so multi-line lists do not require commas
    /// while preserving multi-line binary operators (`1 +\n 2`, `1\n+ 2`) and
    /// `if`/`and`/`or`/`with` continuations.
    fn list(&mut self) -> Result<Spanned<TokenTrees>, Syntax> {
        let mut tokens: TokenTrees = vec![];
        let mut after_sep = false;
        let mut after_op = false;
        let mut after_kw_cont = false;
        let mut sep_span: Option<Span> = None;

        let entire_span = loop {
            let token = match self.next_token() {
                Some(t) => t,
                None => {
                    return Err(Syntax::error(
                        "Unexpected end of source while parsing list",
                        &Spanned::build(&tokens).unwrap_or_else(|| self.root_span.clone()),
                    ));
                }
            };

            let span = token.span;
            let prev = tokens.last().map(|t| &t.item);
            match token.item {
                Token::Close(delim) => {
                    let span = self.exit_group(Spanned::new(delim, span))?;
                    break span;
                }
                Token::Iden(ref s) if s == "end" && self.is_end_closer(prev) => {
                    let span = self.exit_group(Spanned::new(Delim::DoEnd, span))?;
                    break span;
                }
                Token::Sep => {
                    after_sep = true;
                    sep_span = Some(span);
                    continue;
                }
                Token::Semi => {
                    return Err(Syntax::error(
                        "Unexpected `;` inside list or set literal (use `,` or newlines between items; `;` separates statements in code blocks and `;;` is for comments)",
                        &span,
                    ));
                }
                Token::Discard => {
                    let at_elem_start = tokens.is_empty()
                        || matches!(
                            tokens.last().map(|t| &t.item),
                            Some(TokenTree::Op(op, _)) if op == ","
                        );
                    let (_, discarded_bare_comma) = self.discard_one(&span)?;
                    if at_elem_start
                        && !discarded_bare_comma
                        && matches!(self.peek_non_sep_token(), Some(Token::Op(op, _)) if op == ",")
                    {
                        while matches!(self.peek_token(), Some(Token::Sep)) {
                            let _ = self.next_token();
                        }
                        let _ = self.next_token();
                    }
                    continue;
                }
                Token::Op(op, spacing) => {
                    let is_attached_unary =
                        matches!(op.as_str(), "-" | "+" | ".") && spacing.is_prefix();
                    let starts_new_elem = matches!(op.as_str(), "$" | "..$" | "$$" | ".." | "->")
                        || is_attached_unary;
                    if after_sep
                        && !after_op
                        && !after_kw_cont
                        && !tokens.is_empty()
                        && starts_new_elem
                    {
                        let comma_sp = sep_span.take().unwrap_or_else(|| span.clone());
                        tokens.push(Spanned::new(
                            TokenTree::Op(",".to_string(), OpSpacing::Synthetic),
                            comma_sp,
                        ));
                    }
                    tokens.push(Spanned::new(TokenTree::Op(op, spacing), span));
                    after_sep = false;
                    after_op = true;
                    after_kw_cont = false;
                    continue;
                }
                other => {
                    let item = match other {
                        Token::Open(delim) => {
                            let is_nom = !after_sep
                                && delim == Delim::Curly
                                && matches!(prev, Some(TokenTree::Label(_)));
                            self.enter_group_with(Spanned::new(delim, span.clone()), is_nom, true)?
                        }
                        Token::Iden(ref s) if s == "do" && self.is_do_opener(prev) => {
                            self.enter_group(Spanned::new(Delim::DoEnd, span.clone()))?
                        }
                        leaf => Spanned::new(Self::trivial(leaf).unwrap(), span),
                    };

                    let is_cont_head_kw = matches!(
                        &item.item,
                        TokenTree::Iden(s) if matches!(s.as_str(), "and" | "or" | "mod" | "rem" | "with")
                    );
                    if after_sep
                        && !after_op
                        && !after_kw_cont
                        && !is_cont_head_kw
                        && !tokens.is_empty()
                    {
                        let comma_sp = sep_span.take().unwrap_or_else(|| item.span.clone());
                        tokens.push(Spanned::new(
                            TokenTree::Op(",".to_string(), OpSpacing::Synthetic),
                            comma_sp,
                        ));
                    }

                    let prev_was_dot = tokens
                        .last()
                        .is_some_and(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "."));
                    let ends_with_cont_kw = !prev_was_dot
                        && matches!(
                            &item.item,
                            TokenTree::Iden(s)
                                if matches!(s.as_str(), "if" | "and" | "or" | "mod" | "rem" | "with")
                        );
                    after_sep = false;
                    after_op = false;
                    after_kw_cont = ends_with_cont_kw;
                    tokens.push(item);
                }
            }
        };

        Ok(Spanned::new(tokens, entire_span))
    }

    /// Reads either a code block (`is_brace == false`, top-level or `do ... end`)
    /// producing `TokenTree::Block(lines)` or curly data braces (`is_brace == true`,
    /// `{ ... }`) producing `TokenTree::Brace(lines)`.
    fn block(&mut self, is_brace: bool) -> Result<Spanned<TokenTree>, Syntax> {
        let mut lines: Vec<Spanned<TokenTrees>> = vec![];
        let mut line: TokenTrees = vec![];
        let mut after_sep = false;
        let mut after_op = false;
        let mut after_kw_cont = false;
        let in_do_end = !is_brace && self.opening.last().is_some_and(|d| d.item == Delim::DoEnd);
        let mut else_tracker = DoEndElseTracker::default();

        let entire_span = loop {
            if in_do_end && self.consumes_end.last() == Some(&false) {
                let prev = line.last().map(|t| &t.item);
                if let Some(peek_end) = self.tokens.as_slice().first() {
                    if matches!(&peek_end.item, Token::Iden(s) if s == "end")
                        && self.is_end_closer_at(prev, 1)
                    {
                        let end_span = peek_end.span.clone();
                        let span = self.exit_group(Spanned::new(Delim::DoEnd, end_span))?;
                        break span;
                    }
                }
            }

            let token = match self.next_token() {
                Some(t) => t,
                None => break self.root_span.clone(),
            };

            let span = token.span;
            let prev = line.last().map(|t| &t.item);
            let item = match token.item {
                Token::Open(delim) => {
                    let is_nom = !after_sep
                        && delim == Delim::Curly
                        && matches!(prev, Some(TokenTree::Label(_)));
                    let tree =
                        self.enter_group_with(Spanned::new(delim, span.clone()), is_nom, true)?;
                    if in_do_end {
                        else_tracker.on_nested_group_complete();
                    }
                    tree
                }
                Token::Close(delim) => {
                    let span = self.exit_group(Spanned::new(delim, span))?;
                    break span;
                }
                Token::Iden(ref s) if s == "do" && self.is_do_opener(prev) => {
                    let is_chain = if in_do_end && else_tracker.is_active() {
                        let slice = self.tokens.as_slice();
                        let index_base = self.total_tokens - slice.len();
                        else_tracker.resolve_do_in_tokens(
                            slice,
                            0,
                            index_base,
                            &mut self.lookahead_cache,
                        )
                    } else {
                        false
                    };
                    let tree = self.enter_group_with(
                        Spanned::new(Delim::DoEnd, span.clone()),
                        false,
                        !is_chain,
                    )?;
                    if in_do_end && !is_chain {
                        else_tracker.on_nested_group_complete();
                    }
                    tree
                }
                Token::Iden(ref s) if s == "end" && self.is_end_closer(prev) => {
                    let span = self.exit_group(Spanned::new(Delim::DoEnd, span))?;
                    break span;
                }
                Token::Sep => {
                    after_sep = true;
                    if in_do_end {
                        else_tracker.on_sep();
                    }
                    continue;
                }
                Token::Semi => {
                    if is_brace {
                        return Err(Syntax::error(
                            "Unexpected `;` inside `{ ... }` (use `,` or newlines between entries; `;` separates statements in code blocks and `;;` is for comments)",
                            &span,
                        ));
                    }
                    if !line.is_empty() {
                        let line_span = Spanned::build(&line).unwrap();
                        lines.push(Spanned::new(line, line_span));
                        line = vec![];
                    }
                    after_sep = false;
                    after_op = false;
                    after_kw_cont = false;
                    if in_do_end {
                        else_tracker.on_semi();
                    }
                    continue;
                }
                Token::Discard => {
                    let (saw_sep, _) = self.discard_one(&span)?;
                    if in_do_end && saw_sep {
                        else_tracker.on_sep();
                    }
                    continue;
                }

                Token::Op(op, spacing) => {
                    if in_do_end {
                        else_tracker.on_op_with_spacing(&op, spacing);
                    }
                    // Prefix directive (`@pub`), quasiquote operators (`$`, `..$`, `$$`),
                    // leading field-accessor sections (`.field`), spread (`..`),
                    // parameterless thunk (`->`), and attached unary `+`/`-`
                    // (`-5`, `+3`, `-x`, `-(...)` with no space after operator) begin a new
                    // statement/entry line rather than continuing a binary op.
                    let is_attached_unary =
                        matches!(op.as_str(), "-" | "+" | ".") && spacing.is_prefix();
                    if after_sep
                        && !after_op
                        && !after_kw_cont
                        && !line.is_empty()
                        && (matches!(op.as_str(), "@" | "$" | "..$" | "$$" | ".." | "->")
                            || is_attached_unary)
                    {
                        let line_span = Spanned::build(&line).unwrap();
                        lines.push(Spanned::new(line, line_span));
                        line = vec![];
                    }
                    let is_comma = op == ",";
                    let spanned = Spanned::new(TokenTree::Op(op, spacing), span);
                    line.push(spanned);
                    after_sep = false;
                    // Inside `{ ... }` braces, a trailing comma at end-of-line
                    // terminates the entry rather than joining the next line.
                    after_op = !(is_brace && is_comma);
                    after_kw_cont = false;
                    continue;
                }

                other => {
                    if in_do_end {
                        let prev_is_dot = matches!(prev, Some(TokenTree::Op(op, _)) if op == ".");
                        let next_is_field_op = matches!(
                            self.peek_token(),
                            Some(Token::Op(op, _)) if op == "=" || op == "::"
                        );
                        else_tracker.on_token(&other, prev_is_dot, next_is_field_op);
                    }
                    Spanned::new(Self::trivial(other).unwrap(), span)
                }
            };

            let is_cont_head_kw = matches!(
                &item.item,
                TokenTree::Iden(s) if matches!(s.as_str(), "and" | "or" | "mod" | "rem" | "with")
            ) && !matches!(self.peek_token(), Some(Token::Op(op, _)) if op == "::" || op == "=");

            if after_sep && !after_op && !after_kw_cont && !is_cont_head_kw && !line.is_empty() {
                let line_span = Spanned::build(&line).unwrap();
                let spanned_line = Spanned::new(line, line_span);
                lines.push(spanned_line);
                line = vec![];
            }

            let prev_was_dot = line
                .last()
                .is_some_and(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "."));
            let ends_with_cont_kw = !prev_was_dot
                && matches!(
                    &item.item,
                    TokenTree::Iden(s)
                        if matches!(s.as_str(), "if" | "and" | "or" | "mod" | "rem" | "with")
                )
                && !matches!(self.peek_token(), Some(Token::Op(op, _)) if op == "::" || op == "=");

            after_sep = false;
            after_op = false;
            after_kw_cont = ends_with_cont_kw;
            line.push(item);
        };

        if !line.is_empty() {
            let line_span = Spanned::build(&line).unwrap();
            let spanned_line = Spanned::new(line, line_span);
            lines.push(spanned_line);
        }

        let node = if is_brace {
            TokenTree::Brace(lines)
        } else {
            TokenTree::Block(lines)
        };
        Ok(Spanned::new(node, entire_span))
    }

    fn enter_group(&mut self, delim: Spanned<Delim>) -> Result<Spanned<TokenTree>, Syntax> {
        self.enter_group_with(delim, false, true)
    }

    fn enter_group_with(
        &mut self,
        delim: Spanned<Delim>,
        is_nominal_curly: bool,
        consumes_end: bool,
    ) -> Result<Spanned<TokenTree>, Syntax> {
        const MAX_NESTING_DEPTH: usize = 128;
        if self.opening.len() >= MAX_NESTING_DEPTH {
            return Err(Syntax::error(
                &format!(
                    "Maximum delimiter nesting depth ({}) exceeded",
                    MAX_NESTING_DEPTH
                ),
                &delim.span,
            ));
        }
        self.opening.push(delim.clone());
        self.nominal_curly.push(is_nominal_curly);
        self.consumes_end.push(consumes_end);

        let tree = match delim.item {
            Delim::DoEnd => self.block(false)?,
            Delim::Curly => self.block(true)?,
            Delim::Set => self.list()?.map(TokenTree::Set),
            Delim::Paren => self.form()?.map(TokenTree::Form),
            Delim::FnParen => self.form()?.map(TokenTree::FnForm),
            Delim::Square => self.list()?.map(TokenTree::List),
        };

        Ok(tree)
    }

    fn exit_group(&mut self, closing_delim: Spanned<Delim>) -> Result<Span, Syntax> {
        let opening_delim = self.opening.pop().ok_or_else(|| {
            Syntax::error(
                &format!("Unexpected closing {}", closing_delim.item),
                &closing_delim.span,
            )
        })?;
        self.nominal_curly.pop();
        self.consumes_end.pop();

        if opening_delim.item == closing_delim.item
            || (opening_delim.item == Delim::Set && closing_delim.item == Delim::Curly)
            || (opening_delim.item == Delim::FnParen && closing_delim.item == Delim::Paren)
        {
            return Ok(Span::combine(&opening_delim.span, &closing_delim.span));
        }

        let error = Syntax::error(
            &format!(
                "Mismatched opening {} and closing {}",
                opening_delim.item, closing_delim.item,
            ),
            &Span::combine(&opening_delim.span, &closing_delim.span),
        )
        .add_note(Note::new(opening_delim.span))
        .add_note(Note::new(closing_delim.span));

        Err(error)
    }
}

#[cfg(test)]
mod test {
    #[cfg(feature = "std")]
    use core::fmt::Write;

    #[cfg(feature = "std")]
    use proptest::prelude::*;

    use super::*;
    use crate::{common::Source, compiler::lex::Lexer};

    #[cfg(feature = "std")]
    fn generate_minimal_source(tokens: &[Token]) -> String {
        let mut buffer = String::new();
        let mut depth: isize = 0;
        for token in tokens {
            let new = match token {
                Token::Open(_) => {
                    depth += 1;
                    "{"
                }
                Token::Close(_) => {
                    depth -= 1;
                    "}"
                }
                Token::Sep => "\n",
                Token::Semi => {
                    if depth == 0 {
                        " ; "
                    } else {
                        "\n"
                    }
                }
                Token::Discard => " #_ 0 ",
                Token::Iden(_) => " x ",
                Token::Label(_) => " X ",
                Token::Op(_, _) => " + ",
                Token::Lit(_) => " 2 ",
                Token::Placeholder(_) => " % ",
            };
            buffer.write_str(new).unwrap();
        }
        buffer
    }

    #[cfg(feature = "std")]
    fn check_if_balanced(tokens: &[Token]) -> bool {
        let mut delims = 0;

        for token in tokens {
            match token {
                Token::Open(_) => delims += 1,
                Token::Close(_) => delims -= 1,
                _ => continue,
            };

            if delims < 0 {
                return false;
            }
        }

        delims == 0
    }

    #[cfg(feature = "std")]
    proptest! {
        #[test]
        fn check_balance(tokens: Vec<Token>) {
            let balanced = check_if_balanced(&tokens);
            let source = generate_minimal_source(&tokens);
            let tokens = Lexer::lex(Source::source(&source)).unwrap();
            let token_tree = Reader::read(tokens);

            if balanced {
                prop_assert!(token_tree.is_ok())
            } else {
                prop_assert!(token_tree.is_err())
            }
        }

        #[test]
        fn multiline_ops(splits: Vec<bool>) {
            let mut buffer = "2".to_string();
            for (index, split) in splits.iter().enumerate() {
                let sep = if *split { '\n' } else { ' ' };
                let token = if index % 2 == 0 { '+' } else { '2' };
                buffer.write_char(sep).unwrap();
                buffer.write_char(token).unwrap();
            }
            if splits.len() % 2 == 1 {
                buffer.push_str(" 2");
            }

            let tokens = Lexer::lex(Source::source(&buffer)).unwrap();
            let token_tree = Reader::read(tokens);
            prop_assert!(token_tree.is_ok());
            if let TokenTree::Block(ref block) = token_tree.unwrap().item {
                prop_assert_eq!(block.len(), 1);
            }
        }
    }

    #[test]
    fn double_open() {
        let tokens = Lexer::lex(Source::source("{{")).unwrap();
        let token_tree = Reader::read(tokens);
        assert!(token_tree.is_err());
    }

    #[test]
    fn form_with_group() {
        let source = Source::source("print (1 + 2)");
        let tokens = Lexer::lex(source).unwrap();
        let token_tree = Reader::read(tokens);
        assert!(token_tree.is_ok())
    }

    #[test]
    fn list() {
        let source = Source::source("[a, b, c]");
        let tokens = Lexer::lex(source).unwrap();
        let token_tree = Reader::read(tokens);
        assert!(token_tree.is_ok())
    }

    #[test]
    fn unbalanced_delims() {
        let source = Source::source("([)]");
        let tokens = Lexer::lex(source).unwrap();
        let token_tree = Reader::read(tokens);
        assert!(token_tree.is_err());
    }

    #[test]
    fn balanced_delims() {
        let source = Source::source("[(),[],{()[]}]{([][]){}}");
        let tokens = Lexer::lex(source).unwrap();
        let token_tree = Reader::read(tokens);
        assert!(token_tree.is_ok())
    }

    #[test]
    fn do_end_and_end_field_disambiguation() {
        let src = Source::source(
            "record Span = { start :: Int, end :: Int }\nf = s -> do\n  s.end - s.start\nend\n",
        );
        let tokens = Lexer::lex(src).unwrap();
        let tree = Reader::read(tokens).unwrap();
        assert!(matches!(tree.item, TokenTree::Block(ref lines) if lines.len() == 2));

        // Mismatched `do { end }` must fail.
        let bad = Lexer::lex(Source::source("do\n  {\n  end\n}")).unwrap();
        assert!(Reader::read(bad).is_err());
    }

    #[test]
    fn multiline_operators() {
        let source = Source::source("1 ++\n2 --\n 3");
        let tokens = Lexer::lex(source).unwrap();
        let token_tree = Reader::read(tokens);
        assert!(token_tree.is_ok())
    }

    #[test]
    fn unclosed_opening_paren() {
        let source = Source::source("(");
        let tokens = Lexer::lex(source).unwrap();
        let token_tree = Reader::read(tokens);
        assert!(token_tree.is_err());
    }

    #[test]
    fn unclosed_closing_paren() {
        let source = Source::source(")");
        let tokens = Lexer::lex(source).unwrap();
        let token_tree = Reader::read(tokens);
        assert!(token_tree.is_err());
    }

    #[test]
    fn multiline_block() {
        let tokens = Lexer::lex(Source::source("2\n+ 2")).unwrap();
        let token_tree = Reader::read(tokens);
        assert!(token_tree.is_ok());
        if let TokenTree::Block(ref block) = token_tree.unwrap().item {
            assert_eq!(block.len(), 1);
        }
        // Attached prefix `+2` / `-2` on a new line begins a distinct statement.
        let unary_tokens = Lexer::lex(Source::source("2\n+2\n-3")).unwrap();
        let unary_tree = Reader::read(unary_tokens).unwrap();
        if let TokenTree::Block(ref block) = unary_tree.item {
            assert_eq!(block.len(), 3);
        }
    }

    #[test]
    fn multiline_form() {
        let source = Source::source("(\n2 \n+ 2\n)");
        let tokens = Lexer::lex(source).unwrap();
        let token_tree = Reader::read(tokens);
        assert!(token_tree.is_ok());
    }

    #[test]
    fn newline_separated_label_and_curly_not_nominal() {
        // Same-line nominal record punning succeeds.
        let same_line_do = Lexer::lex(Source::source("Rec { do }")).unwrap();
        assert!(Reader::read(same_line_do).is_ok());
        let same_line_end = Lexer::lex(Source::source("Rec { end }")).unwrap();
        assert!(Reader::read(same_line_end).is_ok());

        // Inside `(...)`, newlines are ignored so `(Rec\n{ do })` stays nominal.
        let paren_nom = Lexer::lex(Source::source("(Rec\n{ do })")).unwrap();
        assert!(Reader::read(paren_nom).is_ok());

        // Discarding a same-line nominal record with `do`/`end` punning succeeds.
        let discard_nom = Lexer::lex(Source::source("#_ Rec { do }\n#_ Rec { end }\n42")).unwrap();
        assert!(Reader::read(discard_nom).is_ok());

        // Across a line break in blocks or lists, a preceding `Label` does not
        // turn `{ ... }` on the next line into a nominal record constructor.
        for bad in [
            "x = None\n{ do }",
            "x = None\n{ end }",
            "Rec\n{ do }",
            "do\n    x = None\n    { end }\nend",
            "[None\n{ do }]",
        ] {
            let tokens = Lexer::lex(Source::source(bad)).unwrap();
            assert!(
                Reader::read(tokens).is_err(),
                "expected newline-separated label + curly not to be nominal for: {}",
                bad
            );
        }
    }

    #[test]
    fn stacked_discard_bare_comma_only_tracks_final_form() {
        // [B2-L1] `#_ #_ , 1, 2` discards `,` then `1`, so the trailing `,` after `1`
        // IS swallowed and the list reads cleanly as `[2]`.
        for ok_src in ["[#_ #_ , 1, 2]", "[#_ #_ , (1), 2]", "[#_ #_ , -1, 2]"] {
            let tokens = Lexer::lex(Source::source(ok_src)).unwrap();
            let tree = Reader::read(tokens).unwrap();
            let TokenTree::Block(ref lines) = tree.item else {
                panic!("expected top-level block for {ok_src}");
            };
            let TokenTree::List(items) = &lines[0].item[0].item else {
                panic!("expected list tree for {ok_src}");
            };
            assert_eq!(
                items.len(),
                1,
                "expected single surviving element `[2]` for {ok_src}, got {:?}",
                items
            );
            assert_eq!(items[0].item, TokenTree::Lit(crate::common::Lit::Integer(2)));
        }

        // `[#_ #_ 1 , , 2]` discards `1` then `,`, so the second `,` MUST NOT be swallowed.
        let bad_list = Lexer::lex(Source::source("[#_ #_ 1 , , 2]")).unwrap();
        let bad_tree = Reader::read(bad_list).unwrap();
        let TokenTree::Block(ref lines) = bad_tree.item else {
            panic!("expected top-level block");
        };
        let TokenTree::List(items) = &lines[0].item[0].item else {
            panic!("expected list tree");
        };
        assert!(
            matches!(&items[0].item, TokenTree::Op(op, _) if op == ","),
            "expected surviving leading comma for `[#_ #_ 1 , , 2]`, got {:?}",
            items
        );
    }

    #[test]
    fn discard_swallows_comma_across_newlines_and_comments() {
        // [A3-L2 / B3-L1] `[#_ 1\n, 2]` and `[1, #_ 2 ;; disabled\n, 3]` swallow the
        // following `,` across intervening `Token::Sep` tokens in both `Reader::list`
        // and `SliceStmtChecker::skip_list`.
        let list_a = Reader::read(Lexer::lex(Source::source("[#_ 1\n, 2]")).unwrap()).unwrap();
        let TokenTree::Block(ref lines_a) = list_a.item else {
            panic!("expected top-level block");
        };
        let TokenTree::List(ref items_a) = lines_a[0].item[0].item else {
            panic!("expected list tree");
        };
        assert_eq!(items_a.len(), 1);
        assert_eq!(items_a[0].item, TokenTree::Lit(crate::common::Lit::Integer(2)));

        let list_b =
            Reader::read(Lexer::lex(Source::source("[1, #_ 2 ;; disabled\n, 3]")).unwrap()).unwrap();
        let TokenTree::Block(ref lines_b) = list_b.item else {
            panic!("expected top-level block");
        };
        let TokenTree::List(ref items_b) = lines_b[0].item[0].item else {
            panic!("expected list tree");
        };
        assert_eq!(items_b.len(), 3);
        assert_eq!(items_b[0].item, TokenTree::Lit(crate::common::Lit::Integer(1)));
        assert!(matches!(&items_b[1].item, TokenTree::Op(op, _) if op == ","));
        assert_eq!(items_b[2].item, TokenTree::Lit(crate::common::Lit::Integer(3)));

        // `SliceStmtChecker::skip_list` matches `Reader::list` inside `check_stmt_start`.
        let stmt_toks = Lexer::lex(Source::source("#_ [#_ 1\n, 2] ")).unwrap().item;
        assert_eq!(
            Reader::check_stmt_start(&stmt_toks),
            StmtStartCheck::AtStart {
                clean_advance: stmt_toks.len()
            }
        );

        // Discarding a bare comma before `\n,` MUST still preserve the second `,`.
        let bad_nl = Reader::read(Lexer::lex(Source::source("[#_ ,\n, 2]")).unwrap()).unwrap();
        let TokenTree::Block(ref bad_lines) = bad_nl.item else {
            panic!("expected top-level block");
        };
        let TokenTree::List(ref bad_items) = bad_lines[0].item[0].item else {
            panic!("expected list tree");
        };
        assert!(
            matches!(&bad_items[0].item, TokenTree::Op(op, _) if op == ","),
            "expected surviving leading comma for `[#_ ,\\n, 2]`, got {:?}",
            bad_items
        );
    }

    #[test]
    fn wave13b15_semicolon_statement_separator_and_rejections() {
        // Hard statement boundary: `1 + ; 2` must split into 2 lines (never join across `;`).
        let split_op = Reader::read(Lexer::lex(Source::source("1 + ; 2")).unwrap()).unwrap();
        let TokenTree::Block(ref lines) = split_op.item else {
            panic!("expected block");
        };
        assert_eq!(lines.len(), 2);
        assert_eq!(lines[0].item.len(), 2);
        assert_eq!(lines[1].item.len(), 1);

        // Consecutive/trailing semicolons emit no empty lines.
        for (src, expected_lines) in [
            ("x = 1;", 1),
            ("x = 1; ; y = 2", 2),
            ("x = 1; y = 2; x + y", 3),
            ("x = 1; -y", 2),
            ("x = 1;-y", 2),
        ] {
            let tree = Reader::read(Lexer::lex(Source::source(src)).unwrap()).unwrap();
            let TokenTree::Block(ref blines) = tree.item else {
                panic!("expected block for `{src}`");
            };
            assert_eq!(blines.len(), expected_lines, "line count mismatch for `{src}`");
        }

        // `do x = 1; end` emits 1 line inside `Block`.
        let do_semi = Reader::read(Lexer::lex(Source::source("do x = 1; end")).unwrap()).unwrap();
        let TokenTree::Block(ref outer) = do_semi.item else {
            panic!("expected outer block");
        };
        let TokenTree::Block(ref inner) = outer[0].item[0].item else {
            panic!("expected inner do..end block");
        };
        assert_eq!(inner.len(), 1);

        // `;` inside `{ ... }`, `(...)`, `#(...)`, `[...]`, `#{...}`, and `#_;` must be rejected.
        for invalid in [
            "{ a = 1; b = 2 }",
            "(1; 2)",
            "#(%; 1)",
            "[1; 2]",
            "#{1; 2}",
            "#_;",
            "#_ ; 1",
        ] {
            let toks = Lexer::lex(Source::source(invalid)).unwrap();
            assert!(
                Reader::read(toks).is_err(),
                "expected Reader error on semicolon in `{invalid}`"
            );
        }

        // `check_stmt_start` resets cleanly on `Token::Semi` even after an operator.
        let semi_after_op = Lexer::lex(Source::source("1 + ;")).unwrap().item;
        assert_eq!(
            Reader::check_stmt_start(&semi_after_op),
            StmtStartCheck::AtStart {
                clean_advance: semi_after_op.len()
            }
        );
    }
}
