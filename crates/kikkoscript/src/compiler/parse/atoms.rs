use crate::{
    common::{Span, Spanned},
    compat::*,
    compiler::syntax::Syntax,
    construct::{
        symbol::SharedSymbol,
        token::{ResIden, ResOp, TokenTree},
        tree::{Base, Lambda, Pattern, Sugar, AST},
    },
};

use super::{Cursor, Parser, Prec};

impl Parser {
    /// Constructs the AST for a literal, such as a number
    /// or string.
    pub(super) fn literal(&mut self, tree: &Spanned<TokenTree>) -> Result<Spanned<AST>, Syntax> {
        let leaf = if let TokenTree::Lit(lit) = &tree.item {
            AST::Base(Base::Lit(lit.clone()))
        } else {
            return Err(Syntax::error(
                &format!("Expected a literal, found {}", tree.item),
                &tree.span,
            ));
        };

        Ok(Spanned::new(leaf, tree.span.clone()))
    }

    /// Interns a symbol in the parser,
    /// so that future symbols with the same name can be
    /// replaced consistently.
    /// Interns a user-supplied source identifier, rejecting compiler-reserved
    /// internal prefixes (`__kikko_*`, `__repl_env`).
    pub(super) fn intern_user_symbol(
        &mut self,
        name: &str,
        span: &Span,
    ) -> Result<SharedSymbol, Syntax> {
        if crate::compiler::interface::is_reserved_compiler_ident(name) {
            return Err(Syntax::error(
                &format!(
                    "Identifier `{}` uses a compiler-reserved internal prefix",
                    name
                ),
                span,
            ));
        }
        Ok(self.intern_symbol(name))
    }

    pub(super) fn intern_symbol(&mut self, name: &str) -> SharedSymbol {
        if let Some(symbol) = self.symbols.get(name) {
            *symbol
        } else {
            let symbol = SharedSymbol(self.symbols.len());
            self.symbols.insert(name.to_string(), symbol);
            self.symbol_names.push(name.to_string());
            symbol
        }
    }

    /// Parses a capitalized nominal `Label` (or bound `effect` name).
    pub(super) fn label(&mut self, tree: &Spanned<TokenTree>) -> Result<Spanned<AST>, Syntax> {
        let (symbol, name) = if let TokenTree::Label(label) = &tree.item {
            (self.intern_symbol(label), label.clone())
        } else {
            return Err(Syntax::error(
                &format!("Expected a label, found {}", tree.item),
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
    pub(super) fn symbol(&mut self, tree: &Spanned<TokenTree>) -> Result<Spanned<AST>, Syntax> {
        let symbol = if let TokenTree::Iden(iden) = &tree.item {
            if iden == "_" {
                return Ok(Spanned::new(
                    AST::Base(Base::Wildcard),
                    tree.span.clone(),
                ));
            }
            if let Some(keyword) = ResIden::try_new(iden) {
                // Any bare keyword that survives to desugaring is rejected there.
                return Ok(Spanned::new(
                    AST::Sugar(Sugar::Keyword(keyword)),
                    tree.span.clone(),
                ));
            }

            self.intern_user_symbol(iden, &tree.span)?
        } else {
            return Err(Syntax::error(
                &format!("Expected an identifier, found {}", tree.item),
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
    pub(super) fn call(
        &mut self,
        left: Spanned<AST>,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let argument = self.expr(cur, Prec::Call.left().unwrap_or(Prec::End))?;
        let combined = Span::combine(&left.span, &argument.span);

        let mut form = if matches!(left.item, AST::Sugar(Sugar::Form(_))) {
            match left.item.into_parts() {
                crate::construct::tree::AstParts::Sugar(Sugar::Form(f)) => f,
                _ => unreachable!(),
            }
        } else {
            vec![left]
        };
        if !self.in_type_expr && self.depth + form.len() >= super::MAX_PARSE_DEPTH {
            return Err(Syntax::error(
                &format!(
                    "Maximum expression nesting depth ({}) exceeded",
                    super::MAX_PARSE_DEPTH
                ),
                &argument.span,
            ));
        }
        form.push(argument);
        Ok(Spanned::new(AST::Sugar(Sugar::Form(form)), combined))
    }

    /// Parses a binary operation.
    /// Takes the left side of the operation,
    /// whether or not the operation is left-associative,
    /// the operator precedence,
    /// and a function that creates the AST node.
    pub(super) fn binop<T>(
        &mut self,
        left: Spanned<T>,
        cur: &mut Cursor<'_>,
        is_left: bool,
        op: ResOp,
        make_ast: impl Fn(Spanned<T>, Spanned<AST>) -> AST,
    ) -> Result<Spanned<AST>, Syntax> {
        let prec = Parser::op_prec(op);
        let prec = if is_left {
            prec.left().unwrap_or(Prec::End)
        } else {
            prec
        };
        cur.idx += 1; // move on from operator
        let right = self.expr(cur, prec)?;

        let combined = Span::combine(&left.span, &right.span);
        Ok(Spanned::new(make_ast(left, right), combined))
    }

    /// Splits a lambda parameter AST (or multi-clause function LHS) into one
    /// or more curried parameter patterns, preserving constructor-application
    /// patterns (`Some x`, `Some Ok x`) while separating subsequent parameters.
    pub(super) fn extract_fn_clause_params(
        &self,
        left: Spanned<AST>,
    ) -> Result<Vec<Spanned<Pattern<SharedSymbol>>>, Syntax> {
        if matches!(left.item, AST::Sugar(Sugar::Form(_))) {
            let form = match left.item.into_parts() {
                crate::construct::tree::AstParts::Sugar(Sugar::Form(f)) => f,
                _ => unreachable!(),
            };
            let mut pats = Vec::with_capacity(form.len());
            let mut iter = form.into_iter();
            while let Some(item) = iter.next() {
                if matches!(item.item, AST::Base(Base::Label(_, _))) {
                    // Preserve single constructor-application patterns (`Some x`, `Some Ok x`)
                    // while still allowing subsequent curried parameters (`(Some x) y -> ...`).
                    let mut chain = vec![item];
                    for next in iter.by_ref() {
                        let is_lbl = matches!(next.item, AST::Base(Base::Label(_, _)));
                        chain.push(next);
                        if !is_lbl {
                            break;
                        }
                    }
                    if chain.len() == 1 {
                        pats.push(self.ast_to_pattern(chain.pop().unwrap())?);
                    } else {
                        let sp = Spanned::build(&chain).unwrap();
                        pats.push(self.ast_to_pattern(Spanned::new(
                            AST::Sugar(Sugar::Form(chain)),
                            sp,
                        ))?);
                    }
                } else {
                    pats.push(self.ast_to_pattern(item)?);
                }
            }
            Ok(pats)
        } else {
            Ok(vec![self.ast_to_pattern(left)?])
        }
    }

    pub(super) fn reject_or_in_irrefutable_pattern(
        pat: &Spanned<Pattern<SharedSymbol>>,
        context: &str,
    ) -> Result<(), Syntax> {
        if pat.item.contains_or() {
            return Err(Syntax::error(
                &format!(
                    "Or-patterns `|` are not allowed in {} (use `match`, `when-match`, `handle`/`restart` payloads, or function clauses)",
                    context
                ),
                &pat.span,
            ));
        }
        Ok(())
    }

    pub(super) fn extract_lambda_params(
        &self,
        left: Spanned<AST>,
    ) -> Result<Vec<Spanned<Pattern<SharedSymbol>>>, Syntax> {
        let pats = self.extract_fn_clause_params(left)?;
        for pat in &pats {
            Self::reject_or_in_irrefutable_pattern(pat, "lambda parameters")?;
        }
        Ok(pats)
    }

    /// Parses a lambda definition (`p0 p1 ... -> body`, desugaring multi-parameter
    /// curried lambdas right-to-left into nested unary lambdas `p0 -> p1 -> ... -> body`)
    /// or a type-level function arrow (`Int -> Int -> Int`, `Map String Int -> Int`),
    /// associating right.
    #[inline(never)]
    pub(super) fn lambda(
        &mut self,
        left: Spanned<AST>,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        if self.in_type_expr {
            // Iteratively collect right-associative `A -> B -> C` type arrows
            // so deep function type chains use O(1) native stack frames.
            let rhs_prec = Prec::Lambda.left().unwrap_or(Prec::End);
            let mut args = vec![left];
            loop {
                if self.depth + args.len() >= super::MAX_PARSE_DEPTH {
                    return Err(Syntax::error(
                        &format!(
                            "Maximum expression nesting depth ({}) exceeded",
                            super::MAX_PARSE_DEPTH
                        ),
                        &cur.trees[cur.idx].span,
                    ));
                }
                cur.idx += 1; // move past `->`
                args.push(self.expr(cur, rhs_prec)?);
                if cur.idx >= cur.trees.len()
                    || !matches!(&cur.trees[cur.idx].item, TokenTree::Op(op, _) if op == "->")
                {
                    break;
                }
            }
            let mut acc = args.pop().unwrap();
            while let Some(lhs) = args.pop() {
                let combined = Span::combine(&lhs.span, &acc.span);
                acc = Spanned::new(
                    AST::Sugar(Sugar::Arrow(Box::new(lhs), Box::new(acc))),
                    combined,
                );
            }
            return Ok(acc);
        }
        let params = self.extract_lambda_params(left)?;
        self.parse_value_lambda_chain(params, cur, true)
    }

    /// Iteratively collects right-associative value lambdas (`x -> y -> ... -> body`,
    /// curried `a b -> c -> body`, and prefix thunks `-> -> ... -> body`) in O(1)
    /// native stack frames while enforcing `MAX_PARSE_DEPTH`.
    #[inline(never)]
    pub(super) fn parse_value_lambda_chain(
        &mut self,
        mut all_params: Vec<Spanned<Pattern<SharedSymbol>>>,
        cur: &mut Cursor<'_>,
        allow_mut_assign: bool,
    ) -> Result<Spanned<AST>, Syntax> {
        let mut saw_named_arrow = allow_mut_assign;
        let lhs_prec = Prec::Lambda.left().unwrap_or(Prec::End);
        let body = self.with_lexical_schema_scope(|p| {
            for pat in &all_params {
                p.shadow_pattern_symbols(&pat.item);
            }
            loop {
                let arrow_span = cur
                    .trees
                    .get(cur.idx)
                    .map(|t| t.span.clone())
                    .unwrap_or_else(|| cur.last_span());
                if p.depth + all_params.len() >= super::MAX_PARSE_DEPTH {
                    return Err(Syntax::error(
                        &format!(
                            "Maximum expression nesting depth ({}) exceeded",
                            super::MAX_PARSE_DEPTH
                        ),
                        &arrow_span,
                    ));
                }
                cur.idx += 1; // move past `->`
                if cur.idx < cur.trees.len()
                    && matches!(&cur.trees[cur.idx].item, TokenTree::Op(op, _) if op == "->")
                {
                    all_params.push(Spanned::new(
                        Pattern::Lit(crate::common::Lit::Unit),
                        cur.trees[cur.idx].span.clone(),
                    ));
                    continue;
                }
                let prev_depth = p.depth;
                p.depth = p.depth.saturating_add(all_params.len());
                let next_res = p.expr(cur, lhs_prec);
                p.depth = prev_depth;
                let next_lhs = next_res?;
                if cur.idx < cur.trees.len()
                    && matches!(&cur.trees[cur.idx].item, TokenTree::Op(op, _) if op == "->")
                {
                    let more = p.extract_lambda_params(next_lhs)?;
                    for pat in &more {
                        p.shadow_pattern_symbols(&pat.item);
                    }
                    all_params.extend(more);
                    saw_named_arrow = true;
                    continue;
                }
                let prev_depth = p.depth;
                p.depth = p.depth.saturating_add(all_params.len());
                let body_res = p.finish_lambda_body(next_lhs, cur, saw_named_arrow);
                p.depth = prev_depth;
                break body_res;
            }
        })?;
        let mut out = body;
        for pat in all_params.into_iter().rev() {
            let combined = Span::combine(&pat.span, &out.span);
            out = Spanned::new(AST::Lambda(Lambda::new(pat, out)), combined);
        }
        Ok(out)
    }

    /// Parses an immutable lexical binding (`pattern = expr`), associates right
    /// iteratively in O(1) native stack frames while enforcing `MAX_PARSE_DEPTH`.
    #[inline(never)]
    pub(super) fn assign(
        &mut self,
        left: Spanned<AST>,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let first_pat = self.ast_to_pattern(left)?;
        Self::reject_or_in_irrefutable_pattern(&first_pat, "`=` bindings")?;
        Self::check_pattern_no_top_level_fn_intersection(&first_pat)?;
        let mut pats = vec![first_pat];
        let rhs_prec = Prec::Assign.left().unwrap_or(Prec::End);
        let rhs = loop {
            if self.depth + pats.len() >= super::MAX_PARSE_DEPTH {
                return Err(Syntax::error(
                    &format!(
                        "Maximum expression nesting depth ({}) exceeded",
                        super::MAX_PARSE_DEPTH
                    ),
                    &cur.trees[cur.idx].span,
                ));
            }
            cur.idx += 1; // consume `=`
            let prev_depth = self.depth;
            self.depth = self.depth.saturating_add(pats.len());
            let next_res = self.expr(cur, rhs_prec);
            self.depth = prev_depth;
            let next_lhs = next_res?;
            if cur.idx < cur.trees.len()
                && matches!(&cur.trees[cur.idx].item, TokenTree::Op(op, _) if op == "=")
            {
                if let TokenTree::Op(_, spacing) = &cur.trees[cur.idx].item {
                    if !spacing.is_symmetric() {
                        return Err(Self::asymmetric_binop_error(
                            "=",
                            *spacing,
                            &cur.trees[cur.idx].span,
                        ));
                    }
                }
                let next_pat = self.ast_to_pattern(next_lhs)?;
                Self::reject_or_in_irrefutable_pattern(&next_pat, "`=` bindings")?;
                Self::check_pattern_no_top_level_fn_intersection(&next_pat)?;
                pats.push(next_pat);
                continue;
            }
            break next_lhs;
        };
        self.record_assign_schema(&pats, &rhs)?;
        let mut acc = rhs;
        for pat in pats.into_iter().rev() {
            let combined = Span::combine(&pat.span, &acc.span);
            acc = Spanned::new(AST::Base(Base::assign(pat, acc)), combined);
        }
        Ok(acc)
    }

    /// Parses an explicit mutation (`pattern := expr`), associates right.
    pub(super) fn mut_assign(
        &mut self,
        left: Spanned<AST>,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let pattern = self.ast_to_pattern(left)?;
        Self::reject_or_in_irrefutable_pattern(&pattern, "`:=` mutations")?;
        Self::check_pattern_no_top_level_fn_intersection(&pattern)?;
        self.binop(pattern, cur, false, ResOp::MutAssign, |l, r| {
            AST::Base(Base::mut_assign(l, r))
        })
    }

    /// Parses an explicit mutable declaration (`mut <pattern> = <expr>`).
    pub(super) fn parse_mut(
        &mut self,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1; // consume `mut`

        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                "Expected a binding pattern after `mut` (e.g. `mut count = 0`)",
                &kw_span,
            ));
        }

        let lhs = self.expr(cur, Prec::Assign.left().unwrap_or(Prec::End))?;
        let pattern = self.ast_to_pattern(lhs)?;
        Self::reject_or_in_irrefutable_pattern(&pattern, "`mut` declarations")?;
        Self::check_pattern_no_top_level_fn_intersection(&pattern)?;
        if !pattern_binds_symbol(&pattern.item) {
            return Err(Syntax::error(
                "`mut` declaration must bind at least one variable",
                &pattern.span,
            ));
        }

        if cur.idx >= cur.trees.len()
            || !matches!(&cur.trees[cur.idx].item, TokenTree::Op(op, _) if op == "=")
        {
            let err_span = cur.trees
                .get(cur.idx)
                .map(|t| t.span.clone())
                .unwrap_or_else(|| pattern.span.clone());
            return Err(Syntax::error(
                "Expected `=` after `mut` binding pattern (e.g. `mut count = 0`)",
                &err_span,
            ));
        }
        cur.idx += 1; // consume `=`

        let rhs = self.expr(cur, Prec::Assign)?;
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
        Pattern::Tuple(elems) => {
            elems.iter().any(|e| pattern_binds_symbol(&e.item))
        }
        Pattern::List { head, rest } => {
            head.iter().any(|e| pattern_binds_symbol(&e.item))
                || rest.as_ref().is_some_and(|r| pattern_binds_symbol(&r.item))
        }
        Pattern::Record { fields, .. } => {
            fields.iter().any(|(_, p)| pattern_binds_symbol(&p.item))
        }
        Pattern::Typed(inner, _) => pattern_binds_symbol(&inner.item),
        Pattern::As(_, _) => true,
        Pattern::Or(alts) => alts.iter().any(|a| pattern_binds_symbol(&a.item)),
        Pattern::Wildcard | Pattern::Lit(_) => false,
    }
}
