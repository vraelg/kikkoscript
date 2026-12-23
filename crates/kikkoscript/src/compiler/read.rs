use crate::{
    common::{Span, Spanned},
    compat::*,
    compiler::syntax::{Note, Syntax},
    construct::token::{Delim, DoEndElseTracker, OpSpacing, Token, TokenTree, TokenTrees, Tokens},
};

#[derive(Debug)]
pub struct Reader {
    root_span: Span,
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
}

impl Reader {
    pub fn read(tokens: Spanned<Tokens>) -> Result<Spanned<TokenTree>, Syntax> {
        let mut reader = Reader {
            root_span: tokens.span,
            tokens: tokens.item.into_iter(),
            opening: vec![],
            nominal_curly: vec![],
            consumes_end: vec![],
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
    /// supporting stacked `#_#_` discards, balanced groups (`(...)`, `[...]`,
    /// `{...}`, `#{...}`, `#:ns{...}`, `do ... end`), attached prefix unary
    /// operators (`-5`, `+3`, `.a.b`, `-a.b`), `..spread`, chained tight field
    /// accesses (`user.name`), `@pub { ... }`, and same-line nominal records
    /// (`Name { ... }`).
    fn discard_one(&mut self, discard_span: &Span) -> Result<bool, Syntax> {
        let mut remaining_discards = 1usize;
        let mut last_discard_span = discard_span.clone();
        let mut saw_sep = false;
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
                Token::Iden(ref s) if s == "end" => {
                    return Err(Syntax::error(
                        "Expected a form to discard after `#_`, found `end`",
                        &span,
                    ));
                }
                Token::Open(delim) => {
                    let _ = self.enter_group(Spanned::new(delim, span))?;
                    self.discard_tight_field_chain()?;
                    remaining_discards -= 1;
                }
                Token::Iden(ref s) if s == "do" => {
                    let _ = self.enter_group(Spanned::new(Delim::DoEnd, span))?;
                    self.discard_tight_field_chain()?;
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
                    remaining_discards -= 1;
                }
                _ => {
                    self.discard_tight_field_chain()?;
                    remaining_discards -= 1;
                }
            }
        }
        Ok(saw_sep)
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
                && matches!(
                    self.peek_token(),
                    Some(Token::Open(Delim::Curly))
                        | Some(Token::Lit(crate::common::Lit::Regex(_)))
                )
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
                && matches!(
                    next,
                    Some(Token::Open(Delim::Curly))
                        | Some(Token::Lit(crate::common::Lit::Regex(_)))
                )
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
                Token::Discard => {
                    let _ = self.discard_one(&span)?;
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
                        TokenTree::Iden(s) if matches!(s.as_str(), "and" | "or" | "with")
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
                                if matches!(s.as_str(), "if" | "and" | "or" | "with")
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
                    let is_do = delim == Delim::DoEnd;
                    let is_nom = !after_sep
                        && delim == Delim::Curly
                        && matches!(prev, Some(TokenTree::Label(_)));
                    let tree =
                        self.enter_group_with(Spanned::new(delim, span.clone()), is_nom, true)?;
                    if in_do_end {
                        if is_do {
                            let started_with_bar = matches!(
                                &tree.item,
                                TokenTree::Block(lines)
                                    if lines
                                        .iter()
                                        .find_map(|l| l.item.first())
                                        .is_some_and(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "|"))
                            );
                            else_tracker.on_nested_do_end_complete(started_with_bar);
                        } else {
                            else_tracker.on_nested_group_complete();
                        }
                    }
                    tree
                }
                Token::Close(delim) => {
                    let span = self.exit_group(Spanned::new(delim, span))?;
                    break span;
                }
                Token::Iden(ref s) if s == "do" && self.is_do_opener(prev) => {
                    let is_chain = in_do_end && else_tracker.on_do();
                    let tree = self.enter_group_with(
                        Spanned::new(Delim::DoEnd, span.clone()),
                        false,
                        !is_chain,
                    )?;
                    if in_do_end && !is_chain {
                        let started_with_bar = matches!(
                            &tree.item,
                            TokenTree::Block(lines)
                                if lines
                                    .iter()
                                    .find_map(|l| l.item.first())
                                    .is_some_and(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "|"))
                        );
                        else_tracker.on_nested_do_end_complete(started_with_bar);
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
                Token::Discard => {
                    let saw_sep = self.discard_one(&span)?;
                    if in_do_end && saw_sep {
                        else_tracker.on_sep();
                    }
                    continue;
                }

                Token::Op(op, spacing) => {
                    if in_do_end {
                        else_tracker.on_op(&op);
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
                TokenTree::Iden(s) if matches!(s.as_str(), "and" | "or" | "with")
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
                    TokenTree::Iden(s) if matches!(s.as_str(), "if" | "and" | "or" | "with")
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
            Delim::NsCurly(ns) => {
                let inner = self.block(true)?;
                let lines = match inner.item.into_parts() {
                    crate::construct::token::TokenTreeParts::Brace(lines) => lines,
                    _ => unreachable!(),
                };
                Spanned::new(TokenTree::NsBrace(ns, lines), inner.span)
            }
            Delim::Set => self.list()?.map(TokenTree::Set),
            Delim::Paren => self.form()?.map(TokenTree::Form),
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
            || (matches!(opening_delim.item, Delim::Set | Delim::NsCurly(_))
                && closing_delim.item == Delim::Curly)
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
        for token in tokens {
            let new = match token {
                Token::Open(_) => "{",
                Token::Close(_) => "}",
                Token::Sep => "\n",
                Token::Discard => " #_ 0 ",
                Token::Iden(_) => " x ",
                Token::Label(_) => " X ",
                Token::Op(_, _) => " + ",
                Token::Lit(_) => " 2 ",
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
}
