use crate::{
    common::{Span, Spanned},
    compat::*,
    compiler::syntax::Syntax,
    construct::{
        symbol::SharedSymbol,
        tree::{Base, BinOp, HandleArm, Lambda, MatchArm, Pattern, RestartArm, Sugar, TypeExpr, AST, CST},
    },
};

const MAX_DESUGAR_DEPTH: usize = 256;

pub struct Desugarer {
    depth: usize,
    pipe_counter: usize,
}

type SharedBase<T> = Base<Spanned<T>, SharedSymbol>;

impl Desugarer {
    pub fn desugar(ast: Spanned<AST>) -> Result<Spanned<CST>, Syntax> {
        let mut d = Desugarer {
            depth: 0,
            pipe_counter: 0,
        };
        d.walk(ast)
    }

    fn fresh_pipe_sym(&mut self) -> SharedSymbol {
        let sym = SharedSymbol(usize::MAX - self.pipe_counter);
        self.pipe_counter += 1;
        sym
    }

    fn walk(&mut self, ast: Spanned<AST>) -> Result<Spanned<CST>, Syntax> {
        if self.depth >= MAX_DESUGAR_DEPTH {
            return Err(Syntax::error(
                &format!(
                    "Maximum syntax nesting depth ({}) exceeded during desugaring",
                    MAX_DESUGAR_DEPTH
                ),
                &ast.span,
            ));
        }
        self.depth += 1;
        let Spanned { item, span } = ast;
        let res = match item {
            AST::Base(b) => self.walk_base(b, &span).map(CST::Base),
            AST::Lambda(l) => self.walk_lambda(l).map(CST::Lambda),
            AST::Sugar(s) => self.walk_sugar(s, &span),
        };
        self.depth -= 1;
        Ok(Spanned::new(res?, span))
    }

    /// Lowers a list literal into `Base::List`, desugaring any `..spread`
    /// segments into left-associated list concatenation (`+`) so `[x, ..xs]`
    /// is symmetric between pattern matching and list construction.
    fn walk_list(
        &mut self,
        items: Vec<Spanned<AST>>,
        list_span: &Span,
    ) -> Result<SharedBase<CST>, Syntax> {
        let has_spread = items
            .iter()
            .any(|item| matches!(item.item, AST::Sugar(Sugar::Spread(_))));

        if !has_spread {
            let mut walked = Vec::with_capacity(items.len());
            for item in items {
                walked.push(self.walk(item)?);
            }
            return Ok(Base::List(walked));
        }

        let mut chunks: Vec<Spanned<CST>> = Vec::new();
        let mut current: Vec<Spanned<CST>> = Vec::new();

        for item in items {
            let item_span = item.span;
            match item.item {
                AST::Sugar(Sugar::Spread(inner)) => {
                    if !current.is_empty() {
                        let chunk_span =
                            Spanned::build(&current).unwrap_or_else(|| list_span.clone());
                        chunks.push(Spanned::new(
                            CST::Base(Base::List(core::mem::take(&mut current))),
                            chunk_span,
                        ));
                    }
                    chunks.push(self.walk(*inner)?);
                }
                other => {
                    current.push(self.walk(Spanned::new(other, item_span))?);
                }
            }
        }

        if !current.is_empty() {
            let chunk_span = Spanned::build(&current).unwrap_or_else(|| list_span.clone());
            chunks.push(Spanned::new(CST::Base(Base::List(current)), chunk_span));
        }

        // Start from `[] + chunk` if there is only a single spread `[..xs]`
        // so the runtime still validates that `xs` is a list.
        if chunks.len() == 1 {
            let only = chunks.pop().unwrap();
            let empty = Spanned::new(CST::Base(Base::List(vec![])), list_span.clone());
            return Ok(Base::binop(BinOp::Add, empty, only));
        }

        let mut iter = chunks.into_iter();
        let mut acc = iter.next().unwrap();
        for next in iter {
            let combined = Span::combine(&acc.span, &next.span);
            acc = Spanned::new(CST::Base(Base::binop(BinOp::Add, acc, next)), combined);
        }

        match acc.item {
            CST::Base(base) => Ok(base),
            _ => unreachable!("list spread concatenation always yields a Base node"),
        }
    }

    fn walk_base(&mut self, b: SharedBase<AST>, span: &Span) -> Result<SharedBase<CST>, Syntax> {
        Ok(match b {
            Base::Wildcard => Base::Wildcard,
            Base::Symbol(s) => Base::Symbol(s),
            Base::Label(s, name) => Base::Label(s, name),
            Base::Lit(l) => Base::Lit(l),
            Base::Tuple(t) => Base::Tuple(
                t.into_iter()
                    .map(|x| self.walk(x))
                    .collect::<Result<Vec<_>, _>>()?,
            ),
            Base::List(items) => self.walk_list(items, span)?,
            Base::Record(fields) => Base::Record(
                fields
                    .into_iter()
                    .map(|(k, v)| Ok((k, self.walk(v)?)))
                    .collect::<Result<Vec<_>, Syntax>>()?,
            ),
            Base::RecordUpdate(base, fields) => Base::RecordUpdate(
                Box::new(self.walk(*base)?),
                fields
                    .into_iter()
                    .map(|(k, v)| Ok((k, self.walk(v)?)))
                    .collect::<Result<Vec<_>, Syntax>>()?,
            ),
            Base::Field(rec, name) => Base::field(self.walk(*rec)?, name),
            Base::Module(m) => Base::module(self.walk(*m)?),
            Base::Use(spec) => Base::Use(spec),
            Base::Block(b) => Base::Block(
                b.into_iter()
                    .map(|x| self.walk(x))
                    .collect::<Result<Vec<_>, _>>()?,
            ),
            Base::Call(f, a) => Base::call(self.walk(*f)?, self.walk(*a)?),
            Base::Assign(p, e) => Base::assign(p, self.walk(*e)?),
            Base::DeclareMut(p, e) => Base::declare_mut(p, self.walk(*e)?),
            Base::MutAssign(p, e) => Base::mut_assign(p, self.walk(*e)?),
            Base::BinOp(op, l, r) => Base::binop(op, self.walk(*l)?, self.walk(*r)?),
            Base::UnaryOp(op, e) => Base::unary_op(op, self.walk(*e)?),
            Base::If(c, t, e) => Base::if_expr(
                self.walk(*c)?,
                self.walk(*t)?,
                self.walk(*e)?,
            ),
            Base::Match(scrutinee, arms) => Base::match_expr(
                self.walk(*scrutinee)?,
                arms.into_iter()
                    .map(|arm| {
                        let guard = match arm.guard {
                            Some(g) => Some(self.walk(g)?),
                            None => None,
                        };
                        Ok(MatchArm {
                            pattern: arm.pattern,
                            guard,
                            body: self.walk(arm.body)?,
                        })
                    })
                    .collect::<Result<Vec<_>, Syntax>>()?,
            ),
            Base::Effect(s, name) => Base::Effect(s, name),
            Base::Builtin(b) => Base::Builtin(b),
            Base::TypeDecl(td) => {
                let td = *td;
                let body = match td.body {
                    crate::construct::tree::TypeDeclBody::Adt(vs) => {
                        crate::construct::tree::TypeDeclBody::Adt(vs)
                    }
                    crate::construct::tree::TypeDeclBody::Alias(te) => {
                        crate::construct::tree::TypeDeclBody::Alias(te)
                    }
                    crate::construct::tree::TypeDeclBody::Contract {
                        base,
                        predicate,
                        check_sym,
                        check_field_name,
                    } => crate::construct::tree::TypeDeclBody::Contract {
                        base,
                        predicate: Box::new(self.walk(*predicate)?),
                        check_sym,
                        check_field_name,
                    },
                };
                Base::TypeDecl(Box::new(crate::construct::tree::TypeDecl {
                    name: td.name,
                    params: td.params,
                    is_opaque: td.is_opaque,
                    body,
                }))
            }
            Base::Trait(decl) => Base::Trait(decl),
            Base::Impl(impl_decl) => Base::Impl(Box::new(crate::construct::tree::ImplDecl {
                constraints: impl_decl.constraints,
                trait_name: impl_decl.trait_name,
                trait_span: impl_decl.trait_span,
                target: impl_decl.target,
                dict_sym: impl_decl.dict_sym,
                dict_field_name: impl_decl.dict_field_name,
                methods: impl_decl
                    .methods
                    .into_iter()
                    .map(|(m, sp, e)| Ok((m, sp, self.walk(e)?)))
                    .collect::<Result<Vec<_>, Syntax>>()?,
            })),
            Base::TypeAscribe(e, ty) => Base::TypeAscribe(Box::new(self.walk(*e)?), ty),
            Base::Raise(e) => Base::Raise(Box::new(self.walk(*e)?)),
            Base::Warn(e) => Base::Warn(Box::new(self.walk(*e)?)),
            Base::Defer(e) => Base::Defer(Box::new(self.walk(*e)?)),
            Base::Restart { body, arms } => Base::Restart {
                body: Box::new(self.walk(*body)?),
                arms: arms
                    .into_iter()
                    .map(|arm| {
                        Ok(RestartArm {
                            name: arm.name,
                            pattern: arm.pattern,
                            body: self.walk(arm.body)?,
                        })
                    })
                    .collect::<Result<Vec<_>, Syntax>>()?,
            },
            Base::Handle { body, arms, caps } => Base::Handle {
                body: Box::new(self.walk(*body)?),
                arms: arms
                    .into_iter()
                    .map(|arm| {
                        Ok(HandleArm {
                            effect: self.walk(arm.effect)?,
                            pattern: arm.pattern,
                            body: self.walk(arm.body)?,
                        })
                    })
                    .collect::<Result<Vec<_>, Syntax>>()?,
                caps,
            },
        })
    }

    fn walk_lambda(&mut self, l: Lambda<Spanned<AST>>) -> Result<Lambda<Spanned<CST>>, Syntax> {
        let Lambda { arg, body } = l;
        let body = self.walk(*body)?;
        Ok(Lambda::new(arg, body))
    }

    fn walk_sugar(&mut self, s: Sugar<Spanned<AST>>, span: &Span) -> Result<CST, Syntax> {
        match s {
            Sugar::Group(g) => Ok(self.walk(*g)?.item),
            Sugar::Form(f) => {
                assert!(f.len() >= 2);
                let mut form_items = f.into_iter();
                let mut fun = self.walk(form_items.next().unwrap())?;

                for arg in form_items {
                    let arg = self.walk(arg)?;
                    let combined = Span::combine(&fun.span, &arg.span);
                    let call = SharedBase::call(fun, arg);
                    fun = Spanned::new(CST::Base(call), combined);
                }

                Ok(fun.item)
            }
            Sugar::Is(expr, ty_ast) => {
                let desugared = self.walk(*expr)?;
                let ty = TypeExpr::try_from_ast(*ty_ast)
                    .map_err(|(msg, sp)| Syntax::error(&msg, &sp))?;
                Ok(CST::Base(Base::TypeAscribe(Box::new(desugared), ty)))
            }
            Sugar::OpenRecord(_) => Err(Syntax::error(
                "Open record row `..` is only valid in type annotations (e.g. `{ x: Int, .. }`)",
                span,
            )),
            Sugar::Arrow(lhs, _) => Err(Syntax::error(
                "Invalid lambda parameter pattern before `->` (function arrows like `(Int -> Int) -> Int` or `Map String Int -> Int` are only valid in type annotations)",
                &lhs.span,
            )),
            Sugar::TypeUnion(lhs, _) => Err(Syntax::error(
                "Union type operator `|` is only valid inside type annotations (e.g. `Int | String`)",
                &lhs.span,
            )),
            Sugar::TypeIntersection(lhs, _) => Err(Syntax::error(
                "Intersection type operator `&` is only valid inside type annotations (e.g. `String & not \"a\"`)",
                &lhs.span,
            )),
            Sugar::TypeNot(inner) => Err(Syntax::error(
                "Type negation `not T` is only valid inside type annotations",
                &inner.span,
            )),
            Sugar::TypeReduce(is_inter) => Err(Syntax::error(
                if is_inter {
                    "Type reduction `[&]` is only valid inside type annotations"
                } else {
                    "Type reduction `[|]` is only valid inside type annotations"
                },
                span,
            )),
            Sugar::TypeConstrained(lhs, _) => Err(Syntax::error(
                "Trait constraint arrow `=>` is only valid inside type annotations or `impl` headers (e.g. `Describe a => a -> String`)",
                &lhs.span,
            )),
            Sugar::EffectRow(_) => Err(Syntax::error(
                "Effect row syntax (`/ {}`, `/ <Ask>`, `/ <Ask | e>`) is only valid inside type annotations",
                span,
            )),
            Sugar::Comp(arg, fun) => {
                let lhs = self.walk(*arg)?;
                let rhs = self.walk(*fun)?;
                let mut hole_spans: Vec<Span> = Vec::new();
                collect_pipe_holes(&rhs, &mut hole_spans);
                match hole_spans.len() {
                    0 => Ok(CST::Base(Base::call(rhs, lhs))),
                    1 => {
                        // Pure literal LHS can be substituted directly without a
                        // temporary binding so Castagna singleton literal types
                        // (`"a" |> eq-tag (_, "a")`) remain exact. Every other
                        // expression is bound first in a lexical block to preserve
                        // strict left-to-right effect order with zero closure cost.
                        if matches!(lhs.item, CST::Base(Base::Lit(_))) {
                            Ok(subst_pipe_hole(rhs, &lhs).item)
                        } else {
                            let tmp_sym = self.fresh_pipe_sym();
                            let lhs_span = lhs.span.clone();
                            let tmp_ref = Spanned::new(
                                CST::Base(Base::Symbol(tmp_sym)),
                                hole_spans[0].clone(),
                            );
                            let substituted = subst_pipe_hole(rhs, &tmp_ref);
                            let bind_stmt = Spanned::new(
                                CST::Base(Base::assign(
                                    Spanned::new(Pattern::Symbol(tmp_sym), lhs_span.clone()),
                                    lhs,
                                )),
                                lhs_span,
                            );
                            Ok(CST::Base(Base::Block(vec![bind_stmt, substituted])))
                        }
                    }
                    _ => Err(Syntax::error(
                        "Pipe target contains more than one `_` placeholder; use an explicit lambda (e.g. `x |> (v -> f (v, v))`) to reference the piped value multiple times",
                        &hole_spans[1],
                    )),
                }
            }
            Sugar::Field(_, _) => Err(Syntax::error(
                "Unexpected unlowered field access expression",
                span,
            )),
            Sugar::Spread(_) => Err(Syntax::error(
                "Spread `..` is only valid inside list literals and list patterns",
                span,
            )),
            Sugar::Keyword(kw) => Err(Syntax::error(
                &format!("Unexpected keyword `{:?}` in expression position", kw),
                span,
            )),
        }
    }
}

/// Collects direct expression-position `_` placeholder holes inside the RHS of
/// a `|>` pipeline step without crossing nested lambda, module, handler,
/// defer, or match-arm scope boundaries.
fn collect_pipe_holes(node: &Spanned<CST>, out: &mut Vec<Span>) {
    match &node.item {
        CST::Base(Base::Wildcard) => out.push(node.span.clone()),
        CST::Base(Base::Call(f, a)) => {
            collect_pipe_holes(f, out);
            collect_pipe_holes(a, out);
        }
        CST::Base(Base::Tuple(xs)) | CST::Base(Base::List(xs)) => {
            for x in xs {
                collect_pipe_holes(x, out);
            }
        }
        CST::Base(Base::Record(fields)) => {
            for (_, v) in fields {
                collect_pipe_holes(v, out);
            }
        }
        CST::Base(Base::RecordUpdate(base, fields)) => {
            collect_pipe_holes(base, out);
            for (_, v) in fields {
                collect_pipe_holes(v, out);
            }
        }
        CST::Base(Base::Field(rec, _))
        | CST::Base(Base::UnaryOp(_, rec))
        | CST::Base(Base::TypeAscribe(rec, _))
        | CST::Base(Base::Raise(rec))
        | CST::Base(Base::Warn(rec)) => collect_pipe_holes(rec, out),
        CST::Base(Base::BinOp(_, l, r)) => {
            collect_pipe_holes(l, out);
            collect_pipe_holes(r, out);
        }
        CST::Base(Base::If(c, t, e)) => {
            collect_pipe_holes(c, out);
            collect_pipe_holes(t, out);
            collect_pipe_holes(e, out);
        }
        CST::Base(Base::Match(scrut, _)) => {
            collect_pipe_holes(scrut, out);
        }
        CST::Base(Base::Block(stmts)) if stmts.len() == 1 => {
            collect_pipe_holes(&stmts[0], out);
        }
        _ => {}
    }
}

/// Substitutes the single verified `_` placeholder hole in `node` with
/// `replacement` (matching the exact traversal boundary of `collect_pipe_holes`).
fn subst_pipe_hole(node: Spanned<CST>, replacement: &Spanned<CST>) -> Spanned<CST> {
    let span = node.span;
    let item = match node.item {
        CST::Base(Base::Wildcard) => return replacement.clone(),
        CST::Base(Base::Call(f, a)) => CST::Base(Base::call(
            subst_pipe_hole(*f, replacement),
            subst_pipe_hole(*a, replacement),
        )),
        CST::Base(Base::Tuple(xs)) => CST::Base(Base::Tuple(
            xs.into_iter()
                .map(|x| subst_pipe_hole(x, replacement))
                .collect(),
        )),
        CST::Base(Base::List(xs)) => CST::Base(Base::List(
            xs.into_iter()
                .map(|x| subst_pipe_hole(x, replacement))
                .collect(),
        )),
        CST::Base(Base::Record(fields)) => CST::Base(Base::Record(
            fields
                .into_iter()
                .map(|(k, v)| (k, subst_pipe_hole(v, replacement)))
                .collect(),
        )),
        CST::Base(Base::RecordUpdate(base, fields)) => CST::Base(Base::RecordUpdate(
            Box::new(subst_pipe_hole(*base, replacement)),
            fields
                .into_iter()
                .map(|(k, v)| (k, subst_pipe_hole(v, replacement)))
                .collect(),
        )),
        CST::Base(Base::Field(rec, name)) => {
            CST::Base(Base::field(subst_pipe_hole(*rec, replacement), name))
        }
        CST::Base(Base::UnaryOp(op, e)) => {
            CST::Base(Base::unary_op(op, subst_pipe_hole(*e, replacement)))
        }
        CST::Base(Base::TypeAscribe(e, ty)) => {
            CST::Base(Base::TypeAscribe(Box::new(subst_pipe_hole(*e, replacement)), ty))
        }
        CST::Base(Base::Raise(e)) => {
            CST::Base(Base::Raise(Box::new(subst_pipe_hole(*e, replacement))))
        }
        CST::Base(Base::Warn(e)) => {
            CST::Base(Base::Warn(Box::new(subst_pipe_hole(*e, replacement))))
        }
        CST::Base(Base::BinOp(op, l, r)) => CST::Base(Base::binop(
            op,
            subst_pipe_hole(*l, replacement),
            subst_pipe_hole(*r, replacement),
        )),
        CST::Base(Base::If(c, t, e)) => CST::Base(Base::if_expr(
            subst_pipe_hole(*c, replacement),
            subst_pipe_hole(*t, replacement),
            subst_pipe_hole(*e, replacement),
        )),
        CST::Base(Base::Match(scrut, arms)) => {
            CST::Base(Base::match_expr(subst_pipe_hole(*scrut, replacement), arms))
        }
        CST::Base(Base::Block(mut stmts)) if stmts.len() == 1 => {
            let only = subst_pipe_hole(stmts.pop().unwrap(), replacement);
            CST::Base(Base::Block(vec![only]))
        }
        other => other,
    };
    Spanned::new(item, span)
}
