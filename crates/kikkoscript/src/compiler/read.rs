use crate::{
    common::span::{Span, Spanned},
    compat::*,
    compiler::syntax::{Note, Syntax},
    construct::token::{Delim, Token, TokenTree, TokenTrees, Tokens},
};

pub struct Reader {
    tokens: Spanned<Tokens>,
    index: usize,
    // stack of nested groupings
    opening: Vec<Spanned<Delim>>,
}

impl Reader {
    pub fn read(tokens: Spanned<Tokens>) -> Result<Spanned<TokenTree>, Syntax> {
        let mut reader = Reader {
            tokens,
            index: 0,
            opening: vec![],
        };

        let result = reader.block(false)?;

        if !reader.opening.is_empty() {
            let still_opened = reader.opening.last().unwrap();
            Err(Syntax::error(
                &format!("Unclosed opening {}", still_opened.item),
                &still_opened.span,
            ))
        } else {
            Ok(result)
        }
    }

    fn next_token(&mut self) -> Option<Spanned<Token>> {
        if self.index < self.tokens.item.len() {
            let token = &self.tokens.item[self.index];
            self.index += 1;
            Some(token.clone())
        } else {
            None
        }
    }

    fn peek_token(&self) -> Option<&Token> {
        self.tokens.item.get(self.index).map(|t| &t.item)
    }

    fn trivial(token: Token) -> Option<TokenTree> {
        let token = match token {
            Token::Iden(iden) => TokenTree::Iden(iden),
            Token::Label(label) => TokenTree::Label(label),
            Token::Op(op) => TokenTree::Op(op),
            Token::Lit(lit) => TokenTree::Lit(lit),
            _ => panic!(),
        };

        Some(token)
    }

    /// Returns `true` when `Token::Iden("do")` opens a `do ... end` code block
    /// rather than acting as a field name (`.do`, `{ do = ... }`, `record { do :: ... }`,
    /// or grammar rule name `token do { ... }`).
    fn is_do_opener(&self, prev: Option<&TokenTree>) -> bool {
        if let Some(TokenTree::Op(op)) = prev {
            if op == "." {
                return false;
            }
        }
        if let Some(TokenTree::Iden(s)) = prev {
            if matches!(s.as_str(), "token" | "rule" | "regex")
                && matches!(
                    self.peek_token(),
                    Some(Token::Open(Delim::Curly))
                        | Some(Token::Lit(crate::common::lit::Lit::Regex(_)))
                )
            {
                return false;
            }
        }
        if self.opening.last().map(|d| &d.item) == Some(&Delim::Curly)
            && matches!(self.peek_token(), Some(Token::Op(op)) if op == "=" || op == "::")
        {
            return false;
        }
        true
    }

    /// Returns `true` when `Token::Iden("end")` closes a `do ... end` code block
    /// rather than acting as a field name (`.end`, `info.end`, `Span-Node { end = ... }`,
    /// `record Span-Node = { end :: Int }`, or grammar rule name `token end { ... }`).
    fn is_end_closer(&self, prev: Option<&TokenTree>) -> bool {
        if let Some(TokenTree::Op(op)) = prev {
            if op == "." {
                return false;
            }
        }
        if let Some(TokenTree::Iden(s)) = prev {
            if matches!(s.as_str(), "token" | "rule" | "regex")
                && matches!(
                    self.peek_token(),
                    Some(Token::Open(Delim::Curly))
                        | Some(Token::Lit(crate::common::lit::Lit::Regex(_)))
                )
            {
                return false;
            }
        }
        if self.opening.last().map(|d| &d.item) == Some(&Delim::Curly)
            && matches!(self.peek_token(), Some(Token::Op(op)) if op == "=" || op == "::")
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
                        &Spanned::build(&tokens).unwrap_or_else(|| self.tokens.span.clone()),
                    ));
                }
            };

            let span = token.span;
            let prev = tokens.last().map(|t| &t.item);
            let item = match token.item {
                Token::Open(delim) => self.enter_group(Spanned::new(delim, span.clone()))?,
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

                other => Spanned::new(Self::trivial(other).unwrap(), span),
            };

            tokens.push(item);
        };

        Ok(Spanned::new(tokens, entire_span))
    }

    /// Reads `[ ... ]` list contents, inserting synthetic `,` separators across
    /// statement-splitting newlines so multi-line lists do not require commas
    /// while preserving multi-line binary operators (`1 +\n 2`, `1\n+ 2`) and
    /// `if`/`then`/`else`/`and`/`or`/`with` continuations.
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
                        &Spanned::build(&tokens).unwrap_or_else(|| self.tokens.span.clone()),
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
                Token::Op(op) => {
                    let is_attached_unary_minus = op == "-"
                        && span
                            .source()
                            .contents
                            .get(span.end()..)
                            .and_then(|rest| rest.chars().next())
                            .is_some_and(|c| !c.is_whitespace() && c != ';');
                    let starts_new_elem = matches!(op.as_str(), "$" | "..$" | "$$" | "." | ".." | "->")
                        || is_attached_unary_minus;
                    if after_sep
                        && !after_op
                        && !after_kw_cont
                        && !tokens.is_empty()
                        && starts_new_elem
                    {
                        let comma_sp = sep_span.take().unwrap_or_else(|| span.clone());
                        tokens.push(Spanned::new(TokenTree::Op(",".to_string()), comma_sp));
                    }
                    tokens.push(Spanned::new(TokenTree::Op(op), span));
                    after_sep = false;
                    after_op = true;
                    after_kw_cont = false;
                    continue;
                }
                other => {
                    let item = match other {
                        Token::Open(delim) => {
                            self.enter_group(Spanned::new(delim, span.clone()))?
                        }
                        Token::Iden(ref s) if s == "do" && self.is_do_opener(prev) => {
                            self.enter_group(Spanned::new(Delim::DoEnd, span.clone()))?
                        }
                        leaf => Spanned::new(Self::trivial(leaf).unwrap(), span),
                    };

                    let is_cont_head_kw = matches!(
                        &item.item,
                        TokenTree::Iden(s)
                            if matches!(s.as_str(), "then" | "else" | "and" | "or" | "with")
                    );
                    if after_sep
                        && !after_op
                        && !after_kw_cont
                        && !is_cont_head_kw
                        && !tokens.is_empty()
                    {
                        let comma_sp = sep_span.take().unwrap_or_else(|| item.span.clone());
                        tokens.push(Spanned::new(TokenTree::Op(",".to_string()), comma_sp));
                    }

                    let prev_was_dot = tokens
                        .last()
                        .is_some_and(|t| matches!(&t.item, TokenTree::Op(op) if op == "."));
                    let ends_with_cont_kw = !prev_was_dot
                        && matches!(
                            &item.item,
                            TokenTree::Iden(s)
                                if matches!(s.as_str(), "if" | "then" | "else" | "and" | "or" | "with")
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
        let mut in_eff_angle = false;

        let entire_span = loop {
            let token = match self.next_token() {
                Some(t) => t,
                None => break self.tokens.span.clone(),
            };

            let span = token.span;
            let prev = line.last().map(|t| &t.item);
            let item = match token.item {
                Token::Open(delim) => self.enter_group(Spanned::new(delim, span.clone()))?,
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
                Token::Sep => {
                    after_sep = true;
                    continue;
                }

                Token::Op(op) => {
                    // Prefix quasiquote operators (`$`, `..$`, `$$`), leading
                    // field-accessor sections (`.field`), spread (`..`),
                    // parameterless thunk (`->`), and attached unary negation
                    // (`-5`, `-x`, `-(...)` with no space after `-`) begin a new
                    // statement/entry line rather than continuing a binary op.
                    let is_attached_unary_minus = op == "-"
                        && span
                            .source()
                            .contents
                            .get(span.end()..)
                            .and_then(|rest| rest.chars().next())
                            .is_some_and(|c| !c.is_whitespace() && c != ';');
                    if after_sep
                        && !after_op
                        && !after_kw_cont
                        && !line.is_empty()
                        && (matches!(op.as_str(), "$" | "..$" | "$$" | "." | ".." | "->")
                            || is_attached_unary_minus)
                    {
                        let line_span = Spanned::build(&line).unwrap();
                        lines.push(Spanned::new(line, line_span));
                        line = vec![];
                        in_eff_angle = false;
                    }
                    let prev_is_div = line
                        .last()
                        .is_some_and(|t| matches!(&t.item, TokenTree::Op(p) if p == "/"));
                    let closes_eff_row = if prev_is_div && op == "<>" {
                        true
                    } else if prev_is_div && op == "<" {
                        in_eff_angle = true;
                        false
                    } else if in_eff_angle && op == ">" {
                        in_eff_angle = false;
                        true
                    } else {
                        false
                    };
                    let is_comma = op == ",";
                    let spanned = Spanned::new(TokenTree::Op(op), span);
                    line.push(spanned);
                    after_sep = false;
                    // Inside `{ ... }` braces, a trailing comma at end-of-line
                    // terminates the entry rather than joining the next line.
                    after_op = if is_brace && is_comma {
                        false
                    } else {
                        !closes_eff_row
                    };
                    after_kw_cont = false;
                    continue;
                }

                other => Spanned::new(Self::trivial(other).unwrap(), span),
            };

            let is_cont_head_kw = matches!(
                &item.item,
                TokenTree::Iden(s) if matches!(s.as_str(), "then" | "else" | "and" | "or" | "with")
            ) && !matches!(self.peek_token(), Some(Token::Op(op)) if op == "::" || op == "=");

            if after_sep && !after_op && !after_kw_cont && !is_cont_head_kw && !line.is_empty() {
                let line_span = Spanned::build(&line).unwrap();
                let spanned_line = Spanned::new(line, line_span);
                lines.push(spanned_line);
                line = vec![];
            }

            let prev_was_dot = line
                .last()
                .is_some_and(|t| matches!(&t.item, TokenTree::Op(op) if op == "."));
            let ends_with_cont_kw = !prev_was_dot
                && matches!(
                    &item.item,
                    TokenTree::Iden(s)
                        if matches!(s.as_str(), "if" | "then" | "else" | "and" | "or" | "with")
                )
                && !matches!(self.peek_token(), Some(Token::Op(op)) if op == "::" || op == "=");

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

        let tree = match delim.item {
            Delim::DoEnd => self.block(false)?,
            Delim::Curly => self.block(true)?,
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

        if opening_delim.item == closing_delim.item {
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
    use std::fmt::Write;

    use proptest::prelude::*;

    use super::*;
    use crate::{common::source::Source, compiler::lex::Lexer};

    fn generate_minimal_source(tokens: &[Token]) -> String {
        let mut buffer = String::new();
        for token in tokens {
            let new = match token {
                Token::Open(_) => "{",
                Token::Close(_) => "}",
                Token::Sep => "\n",
                Token::Iden(_) => " x ",
                Token::Label(_) => " X ",
                Token::Op(_) => " + ",
                Token::Lit(_) => " 2 ",
            };
            buffer.write_str(new).unwrap();
        }
        buffer
    }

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
                buffer.write_char('2').unwrap();
            }

            let tokens = Lexer::lex(Source::source(&buffer)).unwrap();
            let token_tree = Reader::read(tokens);
            prop_assert!(token_tree.is_ok());
            if let TokenTree::Block(block) = token_tree.unwrap().item {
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
        assert!(matches!(tree.item, TokenTree::Block(lines) if lines.len() == 2));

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
        let tokens = Lexer::lex(Source::source("2\n+2")).unwrap();
        let token_tree = Reader::read(tokens);
        assert!(token_tree.is_ok());
        if let TokenTree::Block(block) = token_tree.unwrap().item {
            assert_eq!(block.len(), 1);
        }
    }

    #[test]
    fn multiline_form() {
        let source = Source::source("(\n2 \n+ 2\n)");
        let tokens = Lexer::lex(source).unwrap();
        let token_tree = Reader::read(tokens);
        assert!(token_tree.is_ok());
    }
}
