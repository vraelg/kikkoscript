use crate::{
    common::{
        lit::Lit,
        span::{Span, Spanned},
    },
    compat::*,
    compiler::syntax::Syntax,
    construct::{
        symbol::SharedSymbol,
        token::{ResIden, ResOp, TokenTree},
        tree::{
            Base, BinOp, HandleArm, HandleCapabilities, Lambda, MatchArm, Pattern, ProtocolDecl,
            ProtocolMethodSig, RestartArm, Sugar, TypeDecl, TypeDeclBody, TypeExpr, UnaryOp,
            UseImport, UseItems, VariantDef, AST,
        },
    },
};

// TODO: Document how parser advances
// perhaps move tree idx into struct itself

/// We're using a Pratt parser, so this little enum
/// defines different precedence levels.
/// Each successive level is higher, so, for example,
/// multiplication is higher than addition: `* > +`.
#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Prec {
    /// No precedence.
    None = 0,
    /// `=`
    Assign,
    /// `,`
    Pair,
    /// `|>`
    Compose,
    /// `->`
    Lambda,
    /// Boolean logic.
    Logic,
    /// `+`, `-`
    AddSub,
    /// `*`, `/`, etc.
    MulDiv,
    /// `**`
    Pow,
    /// `:`
    Is,
    /// Implicit function call operator.
    Call,
    /// `.`
    Field,
    /// Highest precedence.
    End,
}

impl Prec {
    /// Increments precedence level to cause the
    /// parser to associate infix operators to the left.
    /// For example, `Prec::AddSub.left()` makes `a + b + c`
    /// parse as `(a + b) + c`.
    /// By default, the parser associates right.
    ///
    /// Panics if you try to associate left on `Prec::End`,
    /// as this is the highest precedence.
    pub fn left(&self) -> Prec {
        match self {
            Prec::None => Prec::Assign,
            Prec::Assign => Prec::Pair,
            Prec::Pair => Prec::Compose,
            Prec::Compose => Prec::Lambda,
            Prec::Lambda => Prec::Logic,
            Prec::Logic => Prec::AddSub,
            Prec::AddSub => Prec::MulDiv,
            Prec::MulDiv => Prec::Pow,
            Prec::Pow => Prec::Is,
            Prec::Is => Prec::Call,
            Prec::Call => Prec::Field,
            Prec::Field => Prec::End,
            Prec::End => panic!("Can not associate further left"),
        }
    }
}

const MAX_PARSE_DEPTH: usize = 128;

#[derive(Debug)]
pub struct Parser {
    /// Symbols with the same name are interned.
    /// We don't do this during lexing so that token-based
    /// macros can work with strings.
    symbols: HashMap<String, SharedSymbol>,
    /// Current expression recursion depth (guards against flat unary/right-assoc stack overflow).
    depth: usize,
}

impl Parser {
    fn symbol_name(&self, sym: SharedSymbol) -> Option<&str> {
        self.symbols
            .iter()
            .find_map(|(name, &id)| (id == sym).then_some(name.as_str()))
    }

    fn ast_to_pattern(
        &self,
        ast: Spanned<AST>,
    ) -> Result<Spanned<Pattern<SharedSymbol>>, Syntax> {
        Pattern::try_from_spanned_with(ast, &|sym| self.symbol_name(sym))
            .map_err(|(msg, sp)| Syntax::error(&msg, &sp))
    }

    /// Parses a token tree into a syntax tree.
    /// Top-level `TokenTree::Block` is always parsed as a module/program block
    /// rather than a record literal.
    /// Also returns the symbol interning table.
    pub fn parse(
        token_tree: Spanned<TokenTree>,
    ) -> Result<(Spanned<AST>, HashMap<String, SharedSymbol>), Syntax> {
        let mut symbols = HashMap::new();
        let ast = Parser::parse_with_symbols(token_tree, &mut symbols)?;
        Ok((ast, symbols))
    }

    /// Parses a token tree using a shared symbol interning table so multiple
    /// source files in a [`Module`](crate::common::Module) tree share unified
    /// [`SharedSymbol`] identities.
    pub fn parse_with_symbols(
        token_tree: Spanned<TokenTree>,
        symbols: &mut HashMap<String, SharedSymbol>,
    ) -> Result<Spanned<AST>, Syntax> {
        let mut parser = Parser {
            symbols: core::mem::take(symbols),
            depth: 0,
        };

        let result = match &token_tree.item {
            TokenTree::Block(lines) => parser.parse_block(lines, &token_tree.span),
            _ => parser.rule_prefix(&token_tree),
        };

        *symbols = parser.symbols;
        result
    }

    fn parse_block(
        &mut self,
        lines: &[Spanned<Vec<Spanned<TokenTree>>>],
        span: &Span,
    ) -> Result<Spanned<AST>, Syntax> {
        let mut expressions = Vec::with_capacity(lines.len());
        for line in lines {
            expressions.push(self.expr(&line.item, &mut 0, Prec::None)?);
        }
        Ok(Spanned::new(AST::Base(Base::Block(expressions)), span.clone()))
    }

    /// Checks whether an explicit `{ ... }` block consists solely of
    /// `field: value` entries (separated by commas and/or newlines) and parses
    /// it as a structural [`Base::Record`] if so.
    fn try_parse_record(
        &mut self,
        lines: &[Spanned<Vec<Spanned<TokenTree>>>],
        span: &Span,
    ) -> Result<Option<Spanned<AST>>, Syntax> {
        if lines.is_empty() {
            return Ok(None);
        }

        let mut entries: Vec<&[Spanned<TokenTree>]> = Vec::new();
        for line in lines {
            let tokens = &line.item;
            let mut start = 0;
            for (idx, tok) in tokens.iter().enumerate() {
                if matches!(&tok.item, TokenTree::Op(op) if op == ",") {
                    if idx > start {
                        entries.push(&tokens[start..idx]);
                    }
                    start = idx + 1;
                }
            }
            if start < tokens.len() {
                entries.push(&tokens[start..]);
            }
        }

        if entries.is_empty() {
            return Ok(None);
        }

        let is_explicit_field = |entry: &[Spanned<TokenTree>]| {
            entry.len() >= 3
                && matches!(entry[0].item, TokenTree::Iden(_) | TokenTree::Label(_))
                && matches!(&entry[1].item, TokenTree::Op(op) if op == ":")
                && !entry[2..]
                    .iter()
                    .any(|t| matches!(&t.item, TokenTree::Op(op) if op == "=" || op == ":="))
        };
        let is_punned_field = |entry: &[Spanned<TokenTree>]| {
            entry.len() == 1
                && matches!(
                    &entry[0].item,
                    TokenTree::Iden(s) if s != "_" && ResIden::try_new(s).is_none()
                )
        };
        let is_record_field = |entry: &[Spanned<TokenTree>]| {
            is_explicit_field(entry) || is_punned_field(entry)
        };

        // Functional record update: `{ ..base, k1: v1, k2, ... }`
        if entries.len() >= 2
            && entries[0].len() >= 2
            && matches!(&entries[0][0].item, TokenTree::Op(op) if op == "..")
            && entries[1..].iter().all(|e| is_record_field(e))
        {
            let base = self.expr(&entries[0][1..], &mut 0, Prec::None)?;
            let mut fields = Vec::with_capacity(entries.len() - 1);
            for entry in &entries[1..] {
                if entry.len() == 1 {
                    let key = match &entry[0].item {
                        TokenTree::Iden(s) => s.clone(),
                        _ => unreachable!(),
                    };
                    let sym = self.intern_symbol(&key);
                    fields.push((key, Spanned::new(AST::Base(Base::Symbol(sym)), entry[0].span.clone())));
                } else {
                    let key = match &entry[0].item {
                        TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                        _ => unreachable!(),
                    };
                    let val = self.expr(&entry[2..], &mut 0, Prec::None)?;
                    fields.push((key, val));
                }
            }
            return Ok(Some(Spanned::new(
                AST::Base(Base::RecordUpdate(Box::new(base), fields)),
                span.clone(),
            )));
        }

        let is_open_tail = entries.len() >= 2
            && entries.last().is_some_and(|last| {
                last.len() == 1 && matches!(&last[0].item, TokenTree::Op(op) if op == "..")
            });
        let field_entries = if is_open_tail {
            &entries[..entries.len() - 1]
        } else {
            &entries[..]
        };

        if !field_entries.iter().all(|e| is_record_field(e)) {
            return Ok(None);
        }
        // Without a trailing `..`, require at least one explicit `k: v` entry here
        // so expression blocks like `{ x }` stay blocks (all-punned record patterns
        // `{ target, amount }` are resolved unambiguously in `Pattern::try_from_spanned_with`).
        if !is_open_tail && !field_entries.iter().any(|e| is_explicit_field(e)) {
            return Ok(None);
        }

        let mut fields = Vec::with_capacity(field_entries.len());
        for entry in field_entries {
            if entry.len() == 1 {
                let key = match &entry[0].item {
                    TokenTree::Iden(s) => s.clone(),
                    _ => unreachable!(),
                };
                let sym = self.intern_symbol(&key);
                fields.push((key, Spanned::new(AST::Base(Base::Symbol(sym)), entry[0].span.clone())));
            } else {
                let key = match &entry[0].item {
                    TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                    _ => unreachable!(),
                };
                let val = self.expr(&entry[2..], &mut 0, Prec::None)?;
                fields.push((key, val));
            }
        }

        let node = if is_open_tail {
            AST::Sugar(Sugar::OpenRecord(fields))
        } else {
            AST::Base(Base::Record(fields))
        };
        Ok(Some(Spanned::new(node, span.clone())))
    }

    fn parse_list(
        &mut self,
        trees: &[Spanned<TokenTree>],
        span: &Span,
    ) -> Result<Spanned<AST>, Syntax> {
        if trees.is_empty() {
            return Ok(Spanned::new(AST::Base(Base::List(vec![])), span.clone()));
        }

        let mut slices: Vec<&[Spanned<TokenTree>]> = Vec::new();
        let mut start = 0;
        for (idx, tok) in trees.iter().enumerate() {
            if matches!(&tok.item, TokenTree::Op(op) if op == ",") {
                if idx > start {
                    slices.push(&trees[start..idx]);
                }
                start = idx + 1;
            }
        }
        if start < trees.len() {
            slices.push(&trees[start..]);
        }

        let mut items = Vec::with_capacity(slices.len());
        for slice in slices {
            if let Some(first) = slice.first() {
                if matches!(&first.item, TokenTree::Op(op) if op == "..") {
                    if slice.len() < 2 {
                        return Err(Syntax::error(
                            "Expected a pattern after `..`",
                            &first.span,
                        ));
                    }
                    let inner = self.expr(&slice[1..], &mut 0, Prec::None)?;
                    let combined = Span::combine(&first.span, &inner.span);
                    items.push(Spanned::new(
                        AST::Sugar(Sugar::Spread(Box::new(inner))),
                        combined,
                    ));
                    continue;
                }
            }
            items.push(self.expr(slice, &mut 0, Prec::None)?);
        }

        Ok(Spanned::new(AST::Base(Base::List(items)), span.clone()))
    }

    // TODO: rename to `walk` or something?
    /// Entry point to parse a token tree into an AST
    fn rule_prefix(&mut self, token_tree: &Spanned<TokenTree>) -> Result<Spanned<AST>, Syntax> {
        let result = match &token_tree.item {
            TokenTree::Lit(_) => self.literal(token_tree)?,
            TokenTree::Op(name) => {
                return Err(Syntax::error(
                    &format!("Unexpected operator `{}`", name),
                    &token_tree.span,
                ));
            }
            TokenTree::Label(_) => self.label(token_tree)?,
            TokenTree::Iden(_) => self.symbol(token_tree)?,
            TokenTree::Form(trees) => {
                if trees.is_empty() {
                    Spanned::new(AST::Base(Base::Lit(Lit::Unit)), token_tree.span.clone())
                } else {
                    let inner = self.expr(trees, &mut 0, Prec::None)?;
                    if matches!(inner.item, AST::Base(Base::Tuple(_))) {
                        Spanned::new(
                            AST::Sugar(Sugar::Group(Box::new(inner))),
                            token_tree.span.clone(),
                        )
                    } else {
                        inner
                    }
                }
            }
            TokenTree::Block(lines) => {
                if let Some(record) = self.try_parse_record(lines, &token_tree.span)? {
                    record
                } else {
                    self.parse_block(lines, &token_tree.span)?
                }
            }
            TokenTree::List(trees) => self.parse_list(trees, &token_tree.span)?,
        };
        Ok(result)
    }

    // TODO: replace hacky trees/trees_idx
    fn expr(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
        prec: Prec,
    ) -> Result<Spanned<AST>, Syntax> {
        if *trees_idx >= trees.len() {
            let span = trees
                .last()
                .map(|t| t.span.clone())
                .unwrap_or_else(|| Span::point(&crate::common::source::Source::source(""), 0));
            return Err(Syntax::error("Expected an expression", &span));
        }
        if self.depth >= MAX_PARSE_DEPTH {
            return Err(Syntax::error(
                &format!(
                    "Maximum expression nesting depth ({}) exceeded",
                    MAX_PARSE_DEPTH
                ),
                &trees[*trees_idx].span,
            ));
        }
        self.depth += 1;
        let res = self.expr_inner(trees, trees_idx, prec);
        self.depth -= 1;
        res
    }

    fn expr_inner(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
        prec: Prec,
    ) -> Result<Spanned<AST>, Syntax> {

        let mut left = if let TokenTree::Op(name) = &trees[*trees_idx].item {
            if let ResOp::Sub = Parser::to_op(name, &trees[*trees_idx].span)? {
                let op_span = trees[*trees_idx].span.clone();
                *trees_idx += 1;
                let operand = self.expr(trees, trees_idx, Prec::Pow)?;
                let span = Span::combine(&op_span, &operand.span);
                Spanned::new(AST::Base(Base::unary_op(UnaryOp::Neg, operand)), span)
            } else {
                return Err(Syntax::error(
                    &format!("Unexpected operator `{}`", name),
                    &trees[*trees_idx].span,
                ));
            }
        } else if let TokenTree::Iden(iden) = &trees[*trees_idx].item {
            match ResIden::try_new(iden) {
                Some(ResIden::Type) => self.parse_type_decl(trees, trees_idx)?,
                Some(ResIden::Protocol) => self.parse_protocol(trees, trees_idx)?,
                Some(ResIden::Extend) => self.parse_extend(trees, trees_idx)?,
                Some(ResIden::Effect) => self.parse_effect(trees, trees_idx)?,
                Some(ResIden::Handle) => self.parse_handle(trees, trees_idx)?,
                Some(ResIden::Raise) => self.parse_raise(trees, trees_idx, false)?,
                Some(ResIden::Warn) => self.parse_raise(trees, trees_idx, true)?,
                Some(ResIden::Restart) => self.parse_restart(trees, trees_idx)?,
                Some(ResIden::Defer) => self.parse_defer(trees, trees_idx)?,
                Some(ResIden::Mut) => self.parse_mut(trees, trees_idx)?,
                Some(ResIden::If) => self.parse_if(trees, trees_idx)?,
                Some(ResIden::Match) => self.parse_match(trees, trees_idx)?,
                Some(ResIden::Mod) => self.parse_mod(trees, trees_idx)?,
                Some(ResIden::Use) => self.parse_use(trees, trees_idx)?,
                Some(ResIden::Macro) => {
                    return Err(Syntax::error(
                        "Unexpected `macro` keyword; declare macros at statement level as `macro name = args -> body`",
                        &trees[*trees_idx].span,
                    ))
                }
                _ => {
                    let prefix = self.rule_prefix(&trees[*trees_idx])?;
                    *trees_idx += 1;
                    prefix
                }
            }
        } else {
            let prefix = self.rule_prefix(&trees[*trees_idx])?;
            *trees_idx += 1;
            prefix
        };

        while *trees_idx < trees.len() {
            if self.prec(&trees[*trees_idx])? < prec {
                break;
            }
            left = self.rule_infix(left, trees, trees_idx)?;
        }

        Ok(left)
    }

    /// Looks at the current token and parses an infix
    /// expression like an operator. Because an operator
    /// can be used to split an expression across multiple
    /// lines, this function ignores separator tokens
    /// around the operator.
    fn rule_infix(
        &mut self,
        left: Spanned<AST>,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        use ResOp::*;
        let tree: &Spanned<TokenTree> = &trees[*trees_idx];
        match &tree.item {
            TokenTree::Op(name) => match Parser::to_op(name, &tree.span)? {
                // Pattern-based
                Assign => self.assign(left, trees, trees_idx),
                MutAssign => self.mut_assign(left, trees, trees_idx),
                Lambda => self.lambda(left, trees, trees_idx),

                // Simple binops
                Compose => self.binop(left, trees, trees_idx, true, Compose, |l, r| {
                    AST::Sugar(Sugar::comp(l, r))
                }),
                Is => self.binop(left, trees, trees_idx, true, Is, |l, r| {
                    AST::Sugar(Sugar::is(l, r))
                }),
                Field => {
                    let dot_span = tree.span.clone();
                    *trees_idx += 1;
                    if *trees_idx >= trees.len() {
                        return Err(Syntax::error("Expected a field name after `.`", &dot_span));
                    }
                    let field_tok = &trees[*trees_idx];
                    let field_name = match &field_tok.item {
                        TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                        other => {
                            return Err(Syntax::error(
                                &format!("Expected a field identifier after `.`, found {}", other),
                                &field_tok.span,
                            ))
                        }
                    };
                    let span = Span::combine(&left.span, &field_tok.span);
                    *trees_idx += 1;
                    Ok(Spanned::new(
                        AST::Base(Base::field(left, field_name)),
                        span,
                    ))
                }

                // Tuples
                Pair => {
                    // no expressions left to build
                    // handle the trailing comma
                    if trees.len() == *trees_idx + 1 {
                        *trees_idx += 1;
                        return Ok(left);
                    }

                    self.binop(left, trees, trees_idx, true, Pair, |l, r| {
                        let mut tuple = match l.item {
                            AST::Base(Base::Tuple(t)) => t,
                            _ => vec![l],
                        };
                        tuple.push(r);
                        AST::Base(Base::Tuple(tuple))
                    })
                }

                // Builtins
                Add => self.binop(left, trees, trees_idx, true, Add, |l, r| {
                    AST::Base(Base::binop(BinOp::Add, l, r))
                }),
                Sub => self.binop(left, trees, trees_idx, true, Sub, |l, r| {
                    AST::Base(Base::binop(BinOp::Sub, l, r))
                }),
                Mul => self.binop(left, trees, trees_idx, true, Mul, |l, r| {
                    AST::Base(Base::binop(BinOp::Mul, l, r))
                }),
                Div => self.binop(left, trees, trees_idx, true, Div, |l, r| {
                    AST::Base(Base::binop(BinOp::Div, l, r))
                }),
                Rem => self.binop(left, trees, trees_idx, true, Rem, |l, r| {
                    AST::Base(Base::binop(BinOp::Rem, l, r))
                }),
                Pow => self.binop(left, trees, trees_idx, false, Pow, |l, r| {
                    AST::Base(Base::binop(BinOp::Pow, l, r))
                }),
                Equal => self.binop(left, trees, trees_idx, true, Equal, |l, r| {
                    AST::Base(Base::binop(BinOp::Equal, l, r))
                }),
                NotEqual => self.binop(left, trees, trees_idx, true, NotEqual, |l, r| {
                    AST::Base(Base::binop(BinOp::NotEqual, l, r))
                }),
                Less => self.binop(left, trees, trees_idx, true, Less, |l, r| {
                    AST::Base(Base::binop(BinOp::Less, l, r))
                }),
                Greater => self.binop(left, trees, trees_idx, true, Greater, |l, r| {
                    AST::Base(Base::binop(BinOp::Greater, l, r))
                }),
                LessEqual => self.binop(left, trees, trees_idx, true, LessEqual, |l, r| {
                    AST::Base(Base::binop(BinOp::LessEqual, l, r))
                }),
                GreaterEqual => self.binop(left, trees, trees_idx, true, GreaterEqual, |l, r| {
                    AST::Base(Base::binop(BinOp::GreaterEqual, l, r))
                }),
            },

            _ => self.call(left, trees, trees_idx),
        }
    }

    /// Finds the corresponding [`ResOp`] for a string.
    /// Raises a syntax error if the operator string is
    /// invalid.
    fn to_op(name: &str, span: &Span) -> Result<ResOp, Syntax> {
        ResOp::try_new(name)
            .ok_or_else(|| Syntax::error(&format!("Invalid operator `{}`", name), span))
    }

    fn op_prec(op: ResOp) -> Prec {
        match op {
            ResOp::Assign | ResOp::MutAssign => Prec::Assign,
            ResOp::Lambda => Prec::Lambda,
            ResOp::Pair => Prec::Pair,
            ResOp::Field => Prec::Field,
            ResOp::Compose => Prec::Compose,
            ResOp::Is => Prec::Is,

            ResOp::Add | ResOp::Sub => Prec::AddSub,
            ResOp::Mul | ResOp::Div | ResOp::Rem => Prec::MulDiv,

            ResOp::Equal
            | ResOp::NotEqual
            | ResOp::Less
            | ResOp::Greater
            | ResOp::LessEqual
            | ResOp::GreaterEqual => Prec::Logic,
            ResOp::Pow => Prec::Pow,
        }
    }

    /// Returns the precedence of the current non-sep token
    /// being parsed.
    fn prec(&mut self, tree: &Spanned<TokenTree>) -> Result<Prec, Syntax> {
        let result = match &tree.item {
            // Prefix
            TokenTree::Label(_)
            | TokenTree::Iden(_)
            | TokenTree::Lit(_)
            | TokenTree::Block(_)
            | TokenTree::List(_)
            | TokenTree::Form(_) => Prec::Call,

            // Infix ops
            TokenTree::Op(name) => Parser::op_prec(Parser::to_op(name, &tree.span)?),
        };

        Ok(result)
    }

    /// Parses an `effect Label` declaration.
    /// Parses `type Name [a b ...] = | Ctor1 Payload | Ctor2` (closed ADT)
    /// or `type Name [a ...] = TypeExpr` (transparent type alias).
    fn parse_type_decl(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1;
        if *trees_idx >= trees.len() {
            return Err(Syntax::error(
                "Expected a capitalized type name after `type`",
                &kw_span,
            ));
        }

        let name = match &trees[*trees_idx].item {
            TokenTree::Label(label) => label.clone(),
            other => {
                return Err(Syntax::error(
                    &format!("Expected a capitalized type name after `type`, found {}", other),
                    &trees[*trees_idx].span,
                ))
            }
        };
        *trees_idx += 1;

        let mut params = Vec::new();
        let mut seen_params = HashSet::new();
        while *trees_idx < trees.len() {
            match &trees[*trees_idx].item {
                TokenTree::Op(op) if op == "=" => {
                    *trees_idx += 1;
                    break;
                }
                TokenTree::Iden(param_name) => {
                    if !seen_params.insert(param_name.clone()) {
                        return Err(Syntax::error(
                            &format!(
                                "Duplicate type parameter `{}` in `type {}`",
                                param_name, name
                            ),
                            &trees[*trees_idx].span,
                        ));
                    }
                    params.push(self.intern_symbol(param_name));
                    *trees_idx += 1;
                }
                other => {
                    return Err(Syntax::error(
                        &format!(
                            "Expected a lowercase type parameter or `=` in `type {}`, found {}",
                            name, other
                        ),
                        &trees[*trees_idx].span,
                    ))
                }
            }
        }

        if *trees_idx >= trees.len() {
            return Err(Syntax::error(
                &format!("Expected type definition after `=` in `type {}`", name),
                &trees[trees.len() - 1].span,
            ));
        }

        let rhs = &trees[*trees_idx..];
        let end_span = rhs.last().unwrap().span.clone();
        *trees_idx = trees.len();

        let is_braced_adt = rhs.len() == 1
            && matches!(&rhs[0].item, TokenTree::Block(lines) if lines
                .iter()
                .find(|l| !l.item.is_empty())
                .and_then(|l| l.item.first())
                .is_some_and(|t| matches!(&t.item, TokenTree::Op(op) if op == "|")));

        let body = if is_braced_adt {
            let lines = match &rhs[0].item {
                TokenTree::Block(lines) => lines,
                _ => unreachable!(),
            };
            let mut variants = Vec::new();
            let mut seen_ctors = HashSet::new();
            for line in lines {
                self.parse_variant_line(&line.item, &name, &mut seen_ctors, &mut variants)?;
            }
            if variants.is_empty() {
                return Err(Syntax::error(
                    &format!("`type {}` must declare at least one constructor", name),
                    &rhs[0].span,
                ));
            }
            TypeDeclBody::Adt(variants)
        } else if matches!(&rhs[0].item, TokenTree::Op(op) if op == "|") {
            let mut variants = Vec::new();
            let mut seen_ctors = HashSet::new();
            self.parse_variant_line(rhs, &name, &mut seen_ctors, &mut variants)?;
            if variants.is_empty() {
                return Err(Syntax::error(
                    &format!("`type {}` must declare at least one constructor", name),
                    &rhs[0].span,
                ));
            }
            TypeDeclBody::Adt(variants)
        } else {
            let mut rhs_idx = 0;
            let rhs_ast = self.expr(rhs, &mut rhs_idx, Prec::None)?;
            if rhs_idx < rhs.len() {
                return Err(Syntax::error(
                    "Unexpected trailing tokens in `type` alias definition",
                    &rhs[rhs_idx].span,
                ));
            }
            let ty_expr = TypeExpr::try_from_ast(rhs_ast)
                .map_err(|(msg, sp)| Syntax::error(&msg, &sp))?;
            TypeDeclBody::Alias(ty_expr)
        };

        Ok(Spanned::new(
            AST::Base(Base::TypeDecl(TypeDecl { name, params, body })),
            Span::combine(&kw_span, &end_span),
        ))
    }

    /// Parses `protocol Name = { method: Type, ... }` (with optional `=`).
    fn parse_protocol(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1;
        if *trees_idx >= trees.len() {
            return Err(Syntax::error(
                "Expected a capitalized protocol name after `protocol`",
                &kw_span,
            ));
        }

        let name_tok = &trees[*trees_idx];
        let name = match &name_tok.item {
            TokenTree::Label(label) => label.clone(),
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected a capitalized protocol name after `protocol`, found {}",
                        other
                    ),
                    &name_tok.span,
                ))
            }
        };
        let proto_sym = Spanned::new(self.intern_symbol(&name), name_tok.span.clone());
        *trees_idx += 1;

        // Accept optional `=` (`protocol Describe = { ... }` or `protocol Describe { ... }`).
        if *trees_idx < trees.len()
            && matches!(&trees[*trees_idx].item, TokenTree::Op(op) if op == "=")
        {
            *trees_idx += 1;
        }

        if *trees_idx >= trees.len() {
            return Err(Syntax::error(
                &format!("Expected `{{ method: Type, ... }}` body for `protocol {}`", name),
                &kw_span,
            ));
        }

        let block_tok = &trees[*trees_idx];
        let block_span = block_tok.span.clone();
        let lines = match &block_tok.item {
            TokenTree::Block(lines) => lines,
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected `{{ ... }}` method signature block for `protocol {}`, found {}",
                        name, other
                    ),
                    &block_span,
                ))
            }
        };
        *trees_idx += 1;

        let mut methods = Vec::new();
        let mut seen = HashSet::new();

        for line in lines {
            let tokens = &line.item;
            let mut slice_start = 0;
            let mut slices: Vec<&[Spanned<TokenTree>]> = Vec::new();
            for (idx, tok) in tokens.iter().enumerate() {
                if matches!(&tok.item, TokenTree::Op(op) if op == ",") {
                    if idx > slice_start {
                        slices.push(&tokens[slice_start..idx]);
                    }
                    slice_start = idx + 1;
                }
            }
            if slice_start < tokens.len() {
                slices.push(&tokens[slice_start..]);
            }

            for entry in slices {
                if entry.is_empty() {
                    continue;
                }
                let method_name = match &entry[0].item {
                    TokenTree::Iden(s) if ResIden::try_new(s).is_none() => s.clone(),
                    other => {
                        return Err(Syntax::error(
                            &format!(
                                "Expected a lowercase method name in `protocol {}`, found {}",
                                name, other
                            ),
                            &entry[0].span,
                        ))
                    }
                };
                if !seen.insert(method_name.clone()) {
                    return Err(Syntax::error(
                        &format!(
                            "Duplicate method `{}` in `protocol {}`",
                            method_name, name
                        ),
                        &entry[0].span,
                    ));
                }
                if entry.len() < 3 || !matches!(&entry[1].item, TokenTree::Op(op) if op == ":") {
                    return Err(Syntax::error(
                        &format!(
                            "Expected `method: Type` signature for `{}` in `protocol {}`",
                            method_name, name
                        ),
                        &entry[0].span,
                    ));
                }
                let ty_tokens = &entry[2..];
                let mut ty_idx = 0;
                let ty_ast = self.expr(ty_tokens, &mut ty_idx, Prec::None)?;
                if ty_idx < ty_tokens.len() {
                    return Err(Syntax::error(
                        &format!(
                            "Unexpected trailing tokens in type signature of `{}.{}`",
                            name, method_name
                        ),
                        &ty_tokens[ty_idx].span,
                    ));
                }
                let ty_expr = TypeExpr::try_from_ast(ty_ast)
                    .map_err(|(msg, sp)| Syntax::error(&msg, &sp))?;
                let method_sym = Spanned::new(self.intern_symbol(&method_name), entry[0].span.clone());
                methods.push(ProtocolMethodSig {
                    name: method_name,
                    sym: method_sym,
                    ty: ty_expr,
                });
            }
        }

        if methods.is_empty() {
            return Err(Syntax::error(
                &format!("`protocol {}` must declare at least one method", name),
                &block_span,
            ));
        }

        Ok(Spanned::new(
            AST::Base(Base::Protocol(ProtocolDecl {
                name,
                sym: proto_sym,
                methods,
            })),
            Span::combine(&kw_span, &block_span),
        ))
    }

    /// Parses `extend Target with Proto { method = fn, ... }`.
    fn parse_extend(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1;
        if *trees_idx >= trees.len() {
            return Err(Syntax::error(
                "Expected a target type or label name after `extend`",
                &kw_span,
            ));
        }

        let target_tok = &trees[*trees_idx];
        let target_span = target_tok.span.clone();
        let target = match &target_tok.item {
            TokenTree::Label(label) => label.clone(),
            TokenTree::Lit(Lit::Unit) => "Unit".to_string(),
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected a capitalized type or label name after `extend` (e.g. `Int`, `String`, `Tree`, `Db-Pool`, `Any`), found {}",
                        other
                    ),
                    &target_span,
                ))
            }
        };
        *trees_idx += 1;

        if *trees_idx >= trees.len()
            || !matches!(&trees[*trees_idx].item, TokenTree::Iden(s) if s == "with")
        {
            let err_span = trees
                .get(*trees_idx)
                .map(|t| t.span.clone())
                .unwrap_or_else(|| target_span.clone());
            return Err(Syntax::error(
                &format!("Expected `with <Protocol>` after `extend {}`", target),
                &err_span,
            ));
        }
        *trees_idx += 1;

        let proto_start = *trees_idx;
        let mut block_idx = proto_start;
        while block_idx < trees.len() && !matches!(trees[block_idx].item, TokenTree::Block(_)) {
            block_idx += 1;
        }
        if block_idx == proto_start || block_idx >= trees.len() {
            let err_span = trees
                .get(proto_start)
                .map(|t| t.span.clone())
                .unwrap_or_else(|| target_span.clone());
            return Err(Syntax::error(
                &format!(
                    "Expected `<Protocol> {{ method = fn, ... }}` after `extend {} with`",
                    target
                ),
                &err_span,
            ));
        }

        let mut p_idx = 0;
        let proto_slice = &trees[proto_start..block_idx];
        let protocol = self.expr(proto_slice, &mut p_idx, Prec::None)?;
        if p_idx < proto_slice.len() {
            return Err(Syntax::error(
                "Unexpected tokens between protocol name and `{ ... }` in `extend`",
                &proto_slice[p_idx].span,
            ));
        }

        let block_tok = &trees[block_idx];
        let block_span = block_tok.span.clone();
        let lines = match &block_tok.item {
            TokenTree::Block(lines) => lines,
            _ => unreachable!(),
        };
        *trees_idx = block_idx + 1;

        let mut methods = Vec::new();
        let mut seen = HashSet::new();

        for line in lines {
            let tokens = &line.item;
            let mut slice_start = 0;
            let mut slices: Vec<&[Spanned<TokenTree>]> = Vec::new();
            for (idx, tok) in tokens.iter().enumerate() {
                if matches!(&tok.item, TokenTree::Op(op) if op == ",") {
                    if idx > slice_start {
                        slices.push(&tokens[slice_start..idx]);
                    }
                    slice_start = idx + 1;
                }
            }
            if slice_start < tokens.len() {
                slices.push(&tokens[slice_start..]);
            }

            for entry in slices {
                if entry.is_empty() {
                    continue;
                }
                let method_name = match &entry[0].item {
                    TokenTree::Iden(s) if ResIden::try_new(s).is_none() => s.clone(),
                    other => {
                        return Err(Syntax::error(
                            &format!(
                                "Expected a method name `name = fn` inside `extend {}`, found {}",
                                target, other
                            ),
                            &entry[0].span,
                        ))
                    }
                };
                if !seen.insert(method_name.clone()) {
                    return Err(Syntax::error(
                        &format!(
                            "Duplicate method `{}` inside `extend {}`",
                            method_name, target
                        ),
                        &entry[0].span,
                    ));
                }
                if entry.len() < 3 || !matches!(&entry[1].item, TokenTree::Op(op) if op == "=") {
                    return Err(Syntax::error(
                        &format!(
                            "Expected `{} = <function>` inside `extend {}`",
                            method_name, target
                        ),
                        &entry[0].span,
                    ));
                }
                let impl_tokens = &entry[2..];
                let mut impl_idx = 0;
                let impl_ast = self.expr(impl_tokens, &mut impl_idx, Prec::None)?;
                if impl_idx < impl_tokens.len() {
                    return Err(Syntax::error(
                        &format!(
                            "Unexpected trailing tokens in implementation of `{}` inside `extend {}`",
                            method_name, target
                        ),
                        &impl_tokens[impl_idx].span,
                    ));
                }
                methods.push((method_name, impl_ast));
            }
        }

        Ok(Spanned::new(
            AST::Base(Base::Extend {
                target,
                target_span,
                protocol: Box::new(protocol),
                methods,
            }),
            Span::combine(&kw_span, &block_span),
        ))
    }

    fn parse_variant_line(
        &mut self,
        tokens: &[Spanned<TokenTree>],
        type_name: &str,
        seen_ctors: &mut HashSet<String>,
        out: &mut Vec<VariantDef>,
    ) -> Result<(), Syntax> {
        let mut slice_start = 0;
        let mut slices: Vec<&[Spanned<TokenTree>]> = Vec::new();
        for (idx, tok) in tokens.iter().enumerate() {
            if matches!(&tok.item, TokenTree::Op(op) if op == "|") {
                if idx > slice_start {
                    slices.push(&tokens[slice_start..idx]);
                }
                slice_start = idx + 1;
            }
        }
        if slice_start < tokens.len() {
            slices.push(&tokens[slice_start..]);
        }

        for slice in slices {
            if slice.is_empty() {
                continue;
            }
            let ctor_span = Spanned::build(slice).unwrap();
            let ctor_name = match &slice[0].item {
                TokenTree::Label(label) => label.clone(),
                other => {
                    return Err(Syntax::error(
                        &format!(
                            "Expected a capitalized constructor name after `|` in `type {}`, found {}",
                            type_name, other
                        ),
                        &slice[0].span,
                    ))
                }
            };
            if !seen_ctors.insert(ctor_name.clone()) {
                return Err(Syntax::error(
                    &format!(
                        "Duplicate constructor `{}` in `type {}`",
                        ctor_name, type_name
                    ),
                    &slice[0].span,
                ));
            }
            let payload = if slice.len() == 1 {
                None
            } else {
                let mut payload_idx = 0;
                let payload_ast = self.expr(&slice[1..], &mut payload_idx, Prec::None)?;
                if payload_idx < slice.len() - 1 {
                    return Err(Syntax::error(
                        "Unexpected trailing tokens in variant constructor payload type",
                        &slice[1 + payload_idx].span,
                    ));
                }
                let ty_expr = TypeExpr::try_from_ast(payload_ast)
                    .map_err(|(msg, sp)| Syntax::error(&msg, &sp))?;
                Some(ty_expr)
            };
            out.push(VariantDef {
                name: ctor_name,
                payload,
                span: ctor_span,
            });
        }
        Ok(())
    }

    fn parse_effect(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1;
        if *trees_idx >= trees.len() {
            return Err(Syntax::error(
                "Expected an effect label after `effect`",
                &kw_span,
            ));
        }
        let target = &trees[*trees_idx];
        match &target.item {
            TokenTree::Label(label_name) => {
                let name = label_name.clone();
                let label_span = target.span.clone();
                let sym = self.intern_symbol(&name);
                *trees_idx += 1;
                Ok(Spanned::new(
                    AST::Base(Base::Effect(sym, name)),
                    Span::combine(&kw_span, &label_span),
                ))
            }
            other => Err(Syntax::error(
                &format!("Expected a capitalized effect label, found {}", other),
                &target.span,
            )),
        }
    }

    /// Parses `if <cond> { <then> } [else { <otherwise> } | else if ...]`.
    fn parse_if(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1; // consume `if`

        let cond_start = *trees_idx;
        let mut cond_end = cond_start;
        while cond_end < trees.len() {
            if matches!(trees[cond_end].item, TokenTree::Block(_)) {
                break;
            }
            cond_end += 1;
        }
        if cond_end == cond_start {
            return Err(Syntax::error("Expected a condition after `if`", &kw_span));
        }
        if cond_end >= trees.len() {
            return Err(Syntax::error(
                "Expected a `{ ... }` block after `if` condition",
                &trees[cond_end - 1].span,
            ));
        }

        let cond = self.expr(&trees[cond_start..cond_end], &mut 0, Prec::None)?;
        *trees_idx = cond_end;

        let then_branch = self.rule_prefix(&trees[*trees_idx])?;
        *trees_idx += 1;

        let (else_branch, end_span) = if *trees_idx < trees.len()
            && matches!(&trees[*trees_idx].item, TokenTree::Iden(s) if s == "else")
        {
            let else_kw_span = trees[*trees_idx].span.clone();
            *trees_idx += 1; // consume `else`
            if *trees_idx >= trees.len() {
                return Err(Syntax::error(
                    "Expected `if` or `{ ... }` block after `else`",
                    &else_kw_span,
                ));
            }
            let branch = match &trees[*trees_idx].item {
                TokenTree::Iden(s) if s == "if" => self.parse_if(trees, trees_idx)?,
                TokenTree::Block(_) => {
                    let b = self.rule_prefix(&trees[*trees_idx])?;
                    *trees_idx += 1;
                    b
                }
                other => {
                    return Err(Syntax::error(
                        &format!("Expected `if` or block after `else`, found {}", other),
                        &trees[*trees_idx].span,
                    ))
                }
            };
            let span = branch.span.clone();
            (branch, span)
        } else {
            let span = then_branch.span.clone();
            (
                Spanned::new(AST::Base(Base::Lit(Lit::Unit)), span.clone()),
                span,
            )
        };

        Ok(Spanned::new(
            AST::Base(Base::if_expr(cond, then_branch, else_branch)),
            Span::combine(&kw_span, &end_span),
        ))
    }

    /// Parses `match <scrutinee> { [|] <pattern> -> <body> ... }`.
    ///
    /// Accepts newline-separated arms, `|`-prefixed ML-style arms, and optional
    /// trailing/inline commas between arms.
    fn parse_match(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1; // consume `match`

        let scrut_start = *trees_idx;
        let mut scrut_end = scrut_start;
        while scrut_end < trees.len() {
            if matches!(trees[scrut_end].item, TokenTree::Block(_)) {
                break;
            }
            scrut_end += 1;
        }
        if scrut_end == scrut_start {
            return Err(Syntax::error(
                "Expected a value to match on after `match`",
                &kw_span,
            ));
        }
        if scrut_end >= trees.len() {
            return Err(Syntax::error(
                "Expected a `{ ... }` block of match arms",
                &trees[scrut_end - 1].span,
            ));
        }

        let scrutinee = self.expr(&trees[scrut_start..scrut_end], &mut 0, Prec::None)?;
        let block_tree = &trees[scrut_end];
        let block_span = block_tree.span.clone();
        let lines = match &block_tree.item {
            TokenTree::Block(lines) => lines,
            _ => unreachable!(),
        };
        *trees_idx = scrut_end + 1;

        let mut arms = Vec::new();
        for line in lines {
            // Split each line on top-level `|` delimiters so both
            // newline-separated arms and `| pat -> body` arms work seamlessly.
            let mut slice_start = 0;
            let tokens = &line.item;
            let mut arm_slices: Vec<&[Spanned<TokenTree>]> = Vec::new();
            for (idx, tok) in tokens.iter().enumerate() {
                if matches!(&tok.item, TokenTree::Op(op) if op == "|") {
                    if idx > slice_start {
                        arm_slices.push(&tokens[slice_start..idx]);
                    }
                    slice_start = idx + 1;
                }
            }
            if slice_start < tokens.len() {
                arm_slices.push(&tokens[slice_start..]);
            }

            for mut slice in arm_slices {
                if let Some(last) = slice.last() {
                    if matches!(&last.item, TokenTree::Op(op) if op == ",") {
                        slice = &slice[..slice.len() - 1];
                    }
                }
                if slice.is_empty() {
                    continue;
                }

                // Check for a `match` guard (`| pat if cond -> body`): a top-level
                // `if` keyword appearing strictly before the first top-level `->`.
                let arrow_pos = slice
                    .iter()
                    .position(|t| matches!(&t.item, TokenTree::Op(op) if op == "->"));
                let if_pos = arrow_pos.and_then(|arrow| {
                    slice[..arrow]
                        .iter()
                        .position(|t| matches!(&t.item, TokenTree::Iden(s) if s == "if"))
                });
                if let (Some(if_idx), Some(arrow_idx)) = (if_pos, arrow_pos) {
                    if if_idx == 0 {
                        return Err(Syntax::error(
                            "Expected a pattern before `if` guard in `match` arm",
                            &slice[0].span,
                        ));
                    }
                    if if_idx + 1 >= arrow_idx {
                        return Err(Syntax::error(
                            "Expected a boolean guard expression between `if` and `->`",
                            &slice[if_idx].span,
                        ));
                    }
                    if arrow_idx + 1 >= slice.len() {
                        return Err(Syntax::error(
                            "Expected an arm body expression after `->`",
                            &slice[arrow_idx].span,
                        ));
                    }
                    let pat_ast = self.expr(&slice[..if_idx], &mut 0, Prec::None)?;
                    let pattern = self.ast_to_pattern(pat_ast)?;
                    let guard = self.expr(&slice[if_idx + 1..arrow_idx], &mut 0, Prec::None)?;
                    let body = self.expr(&slice[arrow_idx + 1..], &mut 0, Prec::None)?;
                    arms.push(MatchArm {
                        pattern,
                        guard: Some(guard),
                        body,
                    });
                    continue;
                }

                let arm_ast = self.expr(slice, &mut 0, Prec::None)?;
                let arm_span = arm_ast.span.clone();
                match arm_ast.item {
                    AST::Lambda(Lambda { arg, body }) => {
                        arms.push(MatchArm {
                            pattern: arg,
                            guard: None,
                            body: *body,
                        });
                    }
                    AST::Base(Base::Tuple(elems))
                        if !elems.is_empty()
                            && elems.iter().all(|e| matches!(e.item, AST::Lambda(_))) =>
                    {
                        for elem in elems {
                            if let AST::Lambda(Lambda { arg, body }) = elem.item {
                                arms.push(MatchArm {
                                    pattern: arg,
                                    guard: None,
                                    body: *body,
                                });
                            }
                        }
                    }
                    _ => {
                        return Err(Syntax::error(
                            "Expected a `pattern -> body` arm inside `match`",
                            &arm_span,
                        ))
                    }
                }
            }
        }

        if arms.is_empty() {
            return Err(Syntax::error(
                "`match` expression must contain at least one arm",
                &block_span,
            ));
        }

        Ok(Spanned::new(
            AST::Base(Base::match_expr(scrutinee, arms)),
            Span::combine(&kw_span, &block_span),
        ))
    }

    /// Parses `handle <expr> { | <EffectExpr> <pattern> -> <body> }`.
    fn parse_handle(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1;

        let body_start = *trees_idx;
        if body_start >= trees.len() {
            return Err(Syntax::error(
                "Expected an expression and `{ ... }` handler block after `handle`",
                &kw_span,
            ));
        }

        let (body, arms_block_idx) = if matches!(trees[body_start].item, TokenTree::Block(_))
            && trees
                .get(body_start + 1)
                .is_some_and(|next| matches!(next.item, TokenTree::Block(_)))
        {
            let lines = match &trees[body_start].item {
                TokenTree::Block(lines) => lines,
                _ => unreachable!(),
            };
            let body = self.parse_block(lines, &trees[body_start].span)?;
            (body, body_start + 1)
        } else {
            let mut idx = body_start + 1;
            while idx < trees.len() && !matches!(trees[idx].item, TokenTree::Block(_)) {
                idx += 1;
            }
            if idx >= trees.len() {
                return Err(Syntax::error(
                    "Expected a `{ ... }` handler block after `handle` expression",
                    &trees[trees.len() - 1].span,
                ));
            }
            let body = self.expr(&trees[body_start..idx], &mut 0, Prec::None)?;
            (body, idx)
        };

        let block_tree = &trees[arms_block_idx];
        let block_span = block_tree.span.clone();
        let lines = match &block_tree.item {
            TokenTree::Block(lines) => lines,
            _ => unreachable!(),
        };
        *trees_idx = arms_block_idx + 1;

        let mut arms = Vec::new();
        for line in lines {
            let tokens = &line.item;
            let mut slice_start = 0;
            let mut arm_slices: Vec<&[Spanned<TokenTree>]> = Vec::new();
            for (idx, tok) in tokens.iter().enumerate() {
                if matches!(&tok.item, TokenTree::Op(op) if op == "|") {
                    if idx > slice_start {
                        arm_slices.push(&tokens[slice_start..idx]);
                    }
                    slice_start = idx + 1;
                }
            }
            if slice_start < tokens.len() {
                arm_slices.push(&tokens[slice_start..]);
            }

            for mut slice in arm_slices {
                if let Some(last) = slice.last() {
                    if matches!(&last.item, TokenTree::Op(op) if op == ",") {
                        slice = &slice[..slice.len() - 1];
                    }
                }
                if slice.is_empty() {
                    continue;
                }

                let arrow_idx = slice
                    .iter()
                    .position(|t| matches!(&t.item, TokenTree::Op(op) if op == "->"))
                    .ok_or_else(|| {
                        let span = Spanned::build(slice).unwrap_or_else(|| block_span.clone());
                        Syntax::error(
                            "Expected `Effect pattern -> body` inside `handle` arm",
                            &span,
                        )
                    })?;

                let lhs = &slice[..arrow_idx];
                let rhs = &slice[arrow_idx + 1..];
                if lhs.is_empty() || rhs.is_empty() {
                    let span = Spanned::build(slice).unwrap_or_else(|| block_span.clone());
                    return Err(Syntax::error(
                        "Expected `Effect pattern -> body` inside `handle` arm",
                        &span,
                    ));
                }

                // Parse effect path: `Ask`, `m1.Read`, `outer.inner.Ask`
                let mut eff = match &lhs[0].item {
                    TokenTree::Label(_) | TokenTree::Iden(_) => self.rule_prefix(&lhs[0])?,
                    other => {
                        return Err(Syntax::error(
                            &format!(
                                "Expected an effect name or module path in `handle` arm, found {}",
                                other
                            ),
                            &lhs[0].span,
                        ))
                    }
                };
                let mut pat_start = 1;
                while pat_start + 1 < lhs.len()
                    && matches!(&lhs[pat_start].item, TokenTree::Op(op) if op == ".")
                {
                    let field_tok = &lhs[pat_start + 1];
                    let field_name = match &field_tok.item {
                        TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                        other => {
                            return Err(Syntax::error(
                                &format!(
                                    "Expected a field name after `.` in `handle` arm, found {}",
                                    other
                                ),
                                &field_tok.span,
                            ))
                        }
                    };
                    let combined = Span::combine(&eff.span, &field_tok.span);
                    eff = Spanned::new(AST::Base(Base::field(eff, field_name)), combined);
                    pat_start += 2;
                }

                let pattern = if pat_start >= lhs.len() {
                    Spanned::new(Pattern::Wildcard, eff.span.clone())
                } else {
                    let pat_ast = self.expr(&lhs[pat_start..], &mut 0, Prec::None)?;
                    self.ast_to_pattern(pat_ast)?
                };

                let arm_body = self.expr(rhs, &mut 0, Prec::None)?;
                arms.push(HandleArm {
                    effect: eff,
                    pattern,
                    body: arm_body,
                });
            }
        }

        if arms.is_empty() {
            return Err(Syntax::error(
                "`handle` block must contain at least one handler arm",
                &block_span,
            ));
        }

        let caps = HandleCapabilities {
            resume: self.intern_symbol("resume"),
            invoke_restart: self.intern_symbol("invoke-restart"),
            has_restart: self.intern_symbol("has-restart"),
            available_restarts: self.intern_symbol("available-restarts"),
            decline: self.intern_symbol("decline"),
        };
        Ok(Spanned::new(
            AST::Base(Base::Handle {
                body: Box::new(body),
                arms,
                caps,
            }),
            Span::combine(&kw_span, &block_span),
        ))
    }

    /// Parses `raise <expr>` or `warn <expr>` condition signaling expressions.
    fn parse_raise(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
        is_warning: bool,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1;
        if *trees_idx >= trees.len() {
            let kw = if is_warning { "warn" } else { "raise" };
            return Err(Syntax::error(
                &format!("Expected a condition expression after `{}`", kw),
                &kw_span,
            ));
        }
        let expr = self.expr(trees, trees_idx, Prec::Lambda)?;
        let span = Span::combine(&kw_span, &expr.span);
        let node = if is_warning {
            AST::Base(Base::Warn(Box::new(expr)))
        } else {
            AST::Base(Base::Raise(Box::new(expr)))
        };
        Ok(Spanned::new(node, span))
    }

    /// Parses `defer <cleanup-expr>`.
    fn parse_defer(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1;
        if *trees_idx >= trees.len() {
            return Err(Syntax::error(
                "Expected a cleanup expression after `defer` (e.g. `defer (Close h)` or `defer { ... }`)",
                &kw_span,
            ));
        }
        let expr = self.expr(trees, trees_idx, Prec::None)?;
        let span = Span::combine(&kw_span, &expr.span);
        Ok(Spanned::new(AST::Base(Base::Defer(Box::new(expr))), span))
    }

    /// Parses `restart <body> { | <restart-name> <pattern> -> <recovery> }`.
    fn parse_restart(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1;

        let body_start = *trees_idx;
        if body_start >= trees.len() {
            return Err(Syntax::error(
                "Expected an expression and `{ ... }` restart block after `restart`",
                &kw_span,
            ));
        }

        let (body, arms_block_idx) = if matches!(trees[body_start].item, TokenTree::Block(_))
            && trees
                .get(body_start + 1)
                .is_some_and(|next| matches!(next.item, TokenTree::Block(_)))
        {
            let lines = match &trees[body_start].item {
                TokenTree::Block(lines) => lines,
                _ => unreachable!(),
            };
            let body = self.parse_block(lines, &trees[body_start].span)?;
            (body, body_start + 1)
        } else {
            let mut idx = body_start + 1;
            while idx < trees.len() && !matches!(trees[idx].item, TokenTree::Block(_)) {
                idx += 1;
            }
            if idx >= trees.len() {
                return Err(Syntax::error(
                    "Expected a `{ ... }` restart block after `restart` expression",
                    &trees[trees.len() - 1].span,
                ));
            }
            let body = self.expr(&trees[body_start..idx], &mut 0, Prec::None)?;
            (body, idx)
        };

        let block_tree = &trees[arms_block_idx];
        let block_span = block_tree.span.clone();
        let lines = match &block_tree.item {
            TokenTree::Block(lines) => lines,
            _ => unreachable!(),
        };
        *trees_idx = arms_block_idx + 1;

        let mut arms = Vec::new();
        for line in lines {
            let tokens = &line.item;
            let mut slice_start = 0;
            let mut arm_slices: Vec<&[Spanned<TokenTree>]> = Vec::new();
            for (idx, tok) in tokens.iter().enumerate() {
                if matches!(&tok.item, TokenTree::Op(op) if op == "|") {
                    if idx > slice_start {
                        arm_slices.push(&tokens[slice_start..idx]);
                    }
                    slice_start = idx + 1;
                }
            }
            if slice_start < tokens.len() {
                arm_slices.push(&tokens[slice_start..]);
            }

            for mut slice in arm_slices {
                if let Some(last) = slice.last() {
                    if matches!(&last.item, TokenTree::Op(op) if op == ",") {
                        slice = &slice[..slice.len() - 1];
                    }
                }
                if slice.is_empty() {
                    continue;
                }

                let arrow_idx = slice
                    .iter()
                    .position(|t| matches!(&t.item, TokenTree::Op(op) if op == "->"))
                    .ok_or_else(|| {
                        let span = Spanned::build(slice).unwrap_or_else(|| block_span.clone());
                        Syntax::error(
                            "Expected `restart-name pattern -> body` inside `restart` arm",
                            &span,
                        )
                    })?;

                let lhs = &slice[..arrow_idx];
                let rhs = &slice[arrow_idx + 1..];
                if lhs.is_empty() || rhs.is_empty() {
                    let span = Spanned::build(slice).unwrap_or_else(|| block_span.clone());
                    return Err(Syntax::error(
                        "Expected `restart-name pattern -> body` inside `restart` arm",
                        &span,
                    ));
                }

                let name = match &lhs[0].item {
                    TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                    other => {
                        return Err(Syntax::error(
                            &format!(
                                "Expected a restart name identifier in `restart` arm, found {}",
                                other
                            ),
                            &lhs[0].span,
                        ))
                    }
                };

                let pattern = if lhs.len() == 1 {
                    Spanned::new(Pattern::Wildcard, lhs[0].span.clone())
                } else {
                    let pat_ast = self.expr(&lhs[1..], &mut 0, Prec::None)?;
                    self.ast_to_pattern(pat_ast)?
                };

                let arm_body = self.expr(rhs, &mut 0, Prec::None)?;
                arms.push(RestartArm {
                    name,
                    pattern,
                    body: arm_body,
                });
            }
        }

        if arms.is_empty() {
            return Err(Syntax::error(
                "`restart` block must contain at least one recovery arm",
                &block_span,
            ));
        }

        Ok(Spanned::new(
            AST::Base(Base::Restart {
                body: Box::new(body),
                arms,
            }),
            Span::combine(&kw_span, &block_span),
        ))
    }

    /// Parses `mod { ... }` module definitions.
    fn parse_mod(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1;
        if *trees_idx >= trees.len() {
            return Err(Syntax::error("Expected `{ ... }` block after `mod`", &kw_span));
        }
        let block_tok = &trees[*trees_idx];
        let lines = match &block_tok.item {
            TokenTree::Block(lines) => lines,
            other => {
                return Err(Syntax::error(
                    &format!("Expected `{{ ... }}` block after `mod`, found {}", other),
                    &block_tok.span,
                ))
            }
        };
        let block_span = block_tok.span.clone();
        *trees_idx += 1;
        let block = self.parse_block(lines, &block_span)?;
        Ok(Spanned::new(
            AST::Base(Base::module(block)),
            Span::combine(&kw_span, &block_span),
        ))
    }

    /// Parses `use` module/record imports:
    /// - `use math.square`
    /// - `use outer.inner.{pi, square: sq}`
    /// - `use math.{..}`
    fn parse_use(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1;

        if *trees_idx >= trees.len() {
            return Err(Syntax::error(
                "Expected a module path after `use` (e.g. `use math.{pi, square}`)",
                &kw_span,
            ));
        }

        let root_tok = &trees[*trees_idx];
        let root_name = match &root_tok.item {
            TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
            other => {
                return Err(Syntax::error(
                    &format!("Expected a module identifier after `use`, found {}", other),
                    &root_tok.span,
                ))
            }
        };
        let root_sym = self.intern_symbol(&root_name);
        let root = Spanned::new(root_sym, root_tok.span.clone());
        let mut last_span = root_tok.span.clone();
        *trees_idx += 1;

        let mut path: Vec<Spanned<String>> = Vec::new();
        let mut block_items: Option<UseItems<SharedSymbol>> = None;

        while *trees_idx < trees.len() {
            if !matches!(&trees[*trees_idx].item, TokenTree::Op(op) if op == ".") {
                break;
            }
            let dot_span = trees[*trees_idx].span.clone();
            *trees_idx += 1;

            if *trees_idx >= trees.len() {
                return Err(Syntax::error(
                    "Expected a field name or `{ ... }` import list after `.`",
                    &dot_span,
                ));
            }

            let next_tok = &trees[*trees_idx];
            match &next_tok.item {
                TokenTree::Iden(s) | TokenTree::Label(s) => {
                    path.push(Spanned::new(s.clone(), next_tok.span.clone()));
                    last_span = next_tok.span.clone();
                    *trees_idx += 1;
                }
                TokenTree::Block(lines) => {
                    block_items = Some(self.parse_use_block(lines, &next_tok.span)?);
                    last_span = next_tok.span.clone();
                    *trees_idx += 1;
                    break;
                }
                other => {
                    return Err(Syntax::error(
                        &format!(
                            "Expected a module segment or `{{ ... }}` after `.`, found {}",
                            other
                        ),
                        &next_tok.span,
                    ))
                }
            }
        }

        let items = if let Some(items) = block_items {
            items
        } else if let Some(leaf) = path.pop() {
            let local_sym = self.intern_symbol(&leaf.item);
            UseItems::Named(vec![(leaf.item, Spanned::new(local_sym, leaf.span))])
        } else {
            return Err(Syntax::error(
                "Expected `.item` or `.{ ... }` in `use` import (e.g. `use math.{..}`)",
                &Span::combine(&kw_span, &last_span),
            ));
        };

        Ok(Spanned::new(
            AST::Base(Base::Use(UseImport {
                root_name,
                root,
                path,
                items,
            })),
            Span::combine(&kw_span, &last_span),
        ))
    }

    fn parse_use_block(
        &mut self,
        lines: &[Spanned<Vec<Spanned<TokenTree>>>],
        block_span: &Span,
    ) -> Result<UseItems<SharedSymbol>, Syntax> {
        let mut entries: Vec<&[Spanned<TokenTree>]> = Vec::new();
        for line in lines {
            let tokens = &line.item;
            let mut start = 0;
            for (idx, tok) in tokens.iter().enumerate() {
                if matches!(&tok.item, TokenTree::Op(op) if op == ",") {
                    if idx > start {
                        entries.push(&tokens[start..idx]);
                    }
                    start = idx + 1;
                }
            }
            if start < tokens.len() {
                entries.push(&tokens[start..]);
            }
        }

        if entries.is_empty() {
            return Err(Syntax::error(
                "Import list `{}` cannot be empty; specify names or `{..}`",
                block_span,
            ));
        }

        if entries.len() == 1
            && entries[0].len() == 1
            && matches!(&entries[0][0].item, TokenTree::Op(op) if op == "..")
        {
            return Ok(UseItems::Wildcard);
        }

        let mut named = Vec::with_capacity(entries.len());
        for entry in entries {
            match entry {
                [tok] => {
                    let name = match &tok.item {
                        TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                        other => {
                            return Err(Syntax::error(
                                &format!("Expected an import name, found {}", other),
                                &tok.span,
                            ))
                        }
                    };
                    let sym = self.intern_symbol(&name);
                    named.push((name, Spanned::new(sym, tok.span.clone())));
                }
                [src_tok, colon_tok, alias_tok]
                    if matches!(&colon_tok.item, TokenTree::Op(op) if op == ":") =>
                {
                    let src_name = match &src_tok.item {
                        TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                        other => {
                            return Err(Syntax::error(
                                &format!("Expected an imported field name, found {}", other),
                                &src_tok.span,
                            ))
                        }
                    };
                    let alias_name = match &alias_tok.item {
                        TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                        other => {
                            return Err(Syntax::error(
                                &format!("Expected an alias identifier after `:`, found {}", other),
                                &alias_tok.span,
                            ))
                        }
                    };
                    let alias_sym = self.intern_symbol(&alias_name);
                    named.push((src_name, Spanned::new(alias_sym, alias_tok.span.clone())));
                }
                _ => {
                    let span = Spanned::build(entry).unwrap_or_else(|| block_span.clone());
                    return Err(Syntax::error(
                        "Invalid import entry; expected `name`, `name: alias`, or `..`",
                        &span,
                    ));
                }
            }
        }

        Ok(UseItems::Named(named))
    }

    /// Constructs the AST for a literal, such as a number
    /// or string.
    fn literal(&mut self, tree: &Spanned<TokenTree>) -> Result<Spanned<AST>, Syntax> {
        let leaf = if let TokenTree::Lit(lit) = &tree.item {
            AST::Base(Base::Lit(lit.clone()))
        } else {
            return Err(Syntax::error(
                &format!("Expected a literal, found {}", &tree.item),
                &tree.span,
            ));
        };

        Ok(Spanned::new(leaf, tree.span.clone()))
    }

    /// Interns a symbol in the parser,
    /// so that future symbols with the same name can be
    /// replaced consistently.
    fn intern_symbol(&mut self, name: &str) -> SharedSymbol {
        if let Some(symbol) = self.symbols.get(name) {
            *symbol
        } else {
            let symbol = SharedSymbol(self.symbols.len());
            self.symbols.insert(name.to_string(), symbol);
            symbol
        }
    }

    /// Parses a capitalized nominal `Label` (or bound `effect` name).
    fn label(&mut self, tree: &Spanned<TokenTree>) -> Result<Spanned<AST>, Syntax> {
        let (symbol, name) = if let TokenTree::Label(label) = &tree.item {
            (self.intern_symbol(label), label.clone())
        } else {
            return Err(Syntax::error(
                &format!("Expected a label, found {}", &tree.item),
                &tree.span,
            ));
        };
        Ok(Spanned::new(
            AST::Base(Base::Label(symbol, name)),
            tree.span.clone(),
        ))
    }

    /// Constructs an AST for a symbol,
    /// interning symbols with same names in the parser.
    /// So, for instance, in the following snippet:
    /// ```ignore
    /// x = 0
    /// x -> x + 1
    /// ```
    /// All `x`s would be interned to the same number,
    /// even though they represent semantically different
    /// things. Semantic names are resoled in a later
    /// pass.
    fn symbol(&mut self, tree: &Spanned<TokenTree>) -> Result<Spanned<AST>, Syntax> {
        let symbol = if let TokenTree::Iden(iden) = &tree.item {
            if iden == "_" {
                return Ok(Spanned::new(
                    AST::Base(Base::Wildcard),
                    tree.span.clone(),
                ));
            }
            if let Some(keyword) = ResIden::try_new(iden) {
                // TODO: if there is a keyword left in the tree
                // during desugaring, that is an error
                return Ok(Spanned::new(
                    AST::Sugar(Sugar::Keyword(keyword)),
                    tree.span.clone(),
                ));
            }

            self.intern_symbol(iden)
        } else {
            return Err(Syntax::error(
                &format!("Expected an identifier, found {}", &tree.item),
                &tree.span,
            ));
        };

        Ok(Spanned::new(
            AST::Base(Base::Symbol(symbol)),
            tree.span.clone(),
        ))
    }

    /// Parses a function call.
    /// Function calls are a bit magical,
    /// because they're just a series of expressions.
    /// There's a bit of magic involved -
    /// we interpret anything that isn't an operator as a
    /// function call operator. Then pull a fast one and
    /// not parse it like an operator at all.
    fn call(
        &mut self,
        left: Spanned<AST>,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let argument = self.expr(trees, trees_idx, Prec::Call.left())?;
        let combined = Span::combine(&left.span, &argument.span);

        let mut form = match left.item {
            AST::Sugar(Sugar::Form(f)) => f,
            _ => vec![left],
        };
        form.push(argument);
        return Ok(Spanned::new(AST::Sugar(Sugar::Form(form)), combined));
    }

    /// TODO: just specify precedence directly?
    /// Parses a binary operation.
    /// Takes the left side of the operation,
    /// whether or not the operation is left-associative,
    /// the operator precedence,
    /// and a function that creates the AST node.
    fn binop<T>(
        &mut self,
        left: Spanned<T>,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
        is_left: bool,
        op: ResOp,
        make_ast: impl Fn(Spanned<T>, Spanned<AST>) -> AST,
    ) -> Result<Spanned<AST>, Syntax> {
        let prec = Parser::op_prec(op);
        let prec = if is_left { prec.left() } else { prec };
        *trees_idx += 1; // move on from operator
        let right = self.expr(trees, trees_idx, prec)?;

        let combined = Span::combine(&left.span, &right.span);
        Ok(Spanned::new(make_ast(left, right), combined))
    }

    /// Parses a lambda definition, associates right.
    fn lambda(
        &mut self,
        left: Spanned<AST>,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let pattern = self.ast_to_pattern(left)?;
        self.binop(pattern, trees, trees_idx, false, ResOp::Lambda, |l, r| {
            AST::Lambda(Lambda::new(l, r))
        })
    }

    /// Parses an immutable lexical binding (`pattern = expr`), associates right.
    fn assign(
        &mut self,
        left: Spanned<AST>,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let pattern = self.ast_to_pattern(left)?;
        self.binop(pattern, trees, trees_idx, false, ResOp::Assign, |l, r| {
            AST::Base(Base::assign(l, r))
        })
    }

    /// Parses an explicit mutation (`pattern := expr`), associates right.
    fn mut_assign(
        &mut self,
        left: Spanned<AST>,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let pattern = self.ast_to_pattern(left)?;
        self.binop(pattern, trees, trees_idx, false, ResOp::MutAssign, |l, r| {
            AST::Base(Base::mut_assign(l, r))
        })
    }

    /// Parses an explicit mutable declaration (`mut <pattern> = <expr>`).
    fn parse_mut(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1; // consume `mut`

        if *trees_idx >= trees.len() {
            return Err(Syntax::error(
                "Expected a binding pattern after `mut` (e.g. `mut count = 0`)",
                &kw_span,
            ));
        }

        let lhs = self.expr(trees, trees_idx, Prec::Assign.left())?;
        let pattern = self.ast_to_pattern(lhs)?;
        if !pattern_binds_symbol(&pattern.item) {
            return Err(Syntax::error(
                "`mut` declaration must bind at least one variable",
                &pattern.span,
            ));
        }

        if *trees_idx >= trees.len()
            || !matches!(&trees[*trees_idx].item, TokenTree::Op(op) if op == "=")
        {
            let err_span = trees
                .get(*trees_idx)
                .map(|t| t.span.clone())
                .unwrap_or_else(|| pattern.span.clone());
            return Err(Syntax::error(
                "Expected `=` after `mut` binding pattern (e.g. `mut count = 0`)",
                &err_span,
            ));
        }
        *trees_idx += 1; // consume `=`

        let rhs = self.expr(trees, trees_idx, Prec::Assign)?;
        let span = Span::combine(&kw_span, &rhs.span);
        Ok(Spanned::new(
            AST::Base(Base::declare_mut(pattern, rhs)),
            span,
        ))
    }
}

fn pattern_binds_symbol<S>(pattern: &Pattern<S>) -> bool {
    match pattern {
        Pattern::Symbol(_) => true,
        Pattern::Label(_, inner) => pattern_binds_symbol(&inner.item),
        Pattern::Tuple(elems) | Pattern::Chain(elems) => {
            elems.iter().any(|e| pattern_binds_symbol(&e.item))
        }
        Pattern::List { head, rest } => {
            head.iter().any(|e| pattern_binds_symbol(&e.item))
                || rest.as_ref().is_some_and(|r| pattern_binds_symbol(&r.item))
        }
        Pattern::Record(fields) => fields.iter().any(|(_, p)| pattern_binds_symbol(&p.item)),
        Pattern::Typed(inner, _) => pattern_binds_symbol(&inner.item),
        Pattern::Wildcard | Pattern::Lit(_) => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        common::source::Source,
        compiler::{lex::Lexer, read::Reader},
    };

    fn test_source(source: &str) {
        let tokens = Lexer::lex(Source::source(source)).unwrap();
        let token_tree = Reader::read(tokens).unwrap();
        let result = Parser::parse(token_tree);
        dbg!(&result);
        if let Err(e) = result {
            eprintln!("{}", e);
            panic!();
        }
        // let (_ast, _symbols) = result.unwrap();
    }

    #[test]
    fn literal() {
        test_source("2")
    }

    #[test]
    fn symbol() {
        test_source("x")
    }

    #[test]
    fn assign() {
        test_source("x = 2\ny = 4")
    }

    #[test]
    fn field() {
        test_source("x = hello.world")
    }

    #[test]
    fn is() {
        // TODO: enforce labels to begin with a capital letter?
        test_source("y: asdf")
    }

    #[test]
    fn lambda() {
        test_source("x = a -> f a")
    }

    #[test]
    fn body() {
        test_source("x {}")
    }

    #[test]
    fn define_effect() {
        test_source("effect Write\n")
    }

    #[test]
    fn test_trailing_comma() {
        test_source("((),)")
    }

    // TODO: once effects are in place
    // #[test]
    // fn negation() {
    //     test_source("- 1")
    // }
}
