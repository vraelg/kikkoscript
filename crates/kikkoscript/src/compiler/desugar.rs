use crate::{
    common::{Span, Spanned},
    compat::*,
    compiler::syntax::Syntax,
    construct::{
        symbol::SharedSymbol,
        tree::{
            Base, BinOp, HandleArm, HandleArmKind, Lambda, MatchArm, RestartArm, Sugar, TypeExpr,
            AST, CST,
        },
    },
};

const MAX_DESUGAR_DEPTH: usize = 256;

#[derive(Debug)]
pub struct Desugarer {
    depth: usize,
}

type SharedBase<T> = Base<Spanned<T>, SharedSymbol>;

impl Desugarer {
    pub fn desugar(ast: Spanned<AST>) -> Result<Spanned<CST>, Syntax> {
        let mut d = Desugarer { depth: 0 };
        d.walk(ast)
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
                AST::Sugar(Sugar::Spread(Some(inner))) => {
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
                AST::Sugar(Sugar::Spread(None)) => {
                    return Err(Syntax::error(
                        "Bare `..` is only valid in list patterns (e.g. `[a, ..]`); provide a list expression after `..` in list literals (e.g. `[..xs]`)",
                        &item_span,
                    ));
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

        // Start from `[] ++ chunk` if there is only a single spread `[..xs]`
        // so the runtime still validates that `xs` is a list.
        if chunks.len() == 1 {
            let only = chunks.pop().unwrap();
            let empty = Spanned::new(CST::Base(Base::List(vec![])), list_span.clone());
            return Ok(Base::binop(BinOp::SeqConcat, empty, only));
        }

        let mut iter = chunks.into_iter();
        let mut acc = iter.next().unwrap();
        for next in iter {
            let combined = Span::combine(&acc.span, &next.span);
            acc = Spanned::new(CST::Base(Base::binop(BinOp::SeqConcat, acc, next)), combined);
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
            Base::NominalRecord(name, fields) => Base::NominalRecord(
                name,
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
            Base::NominalRecordUpdate(name, base, fields) => Base::NominalRecordUpdate(
                name,
                Box::new(self.walk(*base)?),
                fields
                    .into_iter()
                    .map(|(k, v)| Ok((k, self.walk(v)?)))
                    .collect::<Result<Vec<_>, Syntax>>()?,
            ),
            Base::Field(rec, name) => Base::field(self.walk(*rec)?, name),
            Base::Module(m, private_by_default) => {
                Base::Module(Box::new(self.walk(*m)?), private_by_default)
            }
            Base::Use(spec) => Base::Use(spec),
            Base::Pub(entries) => Base::Pub(entries),
            Base::TypeUse(tu) => {
                let (module_expr, imports) = *tu;
                Base::TypeUse(Box::new((self.walk(module_expr)?, imports)))
            }
            Base::Block(b) => Base::Block(
                b.into_iter()
                    .map(|x| self.walk(x))
                    .collect::<Result<Vec<_>, _>>()?,
            ),
            Base::Call(f, a) => Base::call(self.walk(*f)?, self.walk(*a)?),
            Base::Assign(p, e) => Base::assign(*p, self.walk(*e)?),
            Base::DeclareMut(p, e) => Base::declare_mut(*p, self.walk(*e)?),
            Base::MutAssign(p, e) => Base::mut_assign(*p, self.walk(*e)?),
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
            Base::EffectAlias(name, row) => Base::EffectAlias(name, row),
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
                    crate::construct::tree::TypeDeclBody::Record { fields, contract } => {
                        let contract = match contract {
                            Some(c) => Some(Box::new(crate::construct::tree::RecordContract {
                                predicate: Box::new(self.walk(*c.predicate)?),
                                check_sym: c.check_sym,
                                check_field_name: c.check_field_name,
                            })),
                            None => None,
                        };
                        crate::construct::tree::TypeDeclBody::Record { fields, contract }
                    }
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
                effect: impl_decl.effect,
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
            Base::Handle {
                body,
                arms,
                cap_binding,
            } => Base::Handle {
                body: Box::new(self.walk(*body)?),
                arms: arms
                    .into_iter()
                    .map(|arm| {
                        let kind = match arm.kind {
                            HandleArmKind::Effect(e) => HandleArmKind::Effect(self.walk(e)?),
                            HandleArmKind::Raise => HandleArmKind::Raise,
                            HandleArmKind::Warn => HandleArmKind::Warn,
                        };
                        let guard = match arm.guard {
                            Some(g) => Some(self.walk(g)?),
                            None => None,
                        };
                        Ok(HandleArm {
                            kind,
                            pattern: arm.pattern,
                            guard,
                            body: self.walk(arm.body)?,
                        })
                    })
                    .collect::<Result<Vec<_>, Syntax>>()?,
                cap_binding,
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
                Ok(CST::Base(Base::TypeAscribe(
                    Box::new(desugared),
                    Box::new(ty),
                )))
            }
            Sugar::OpenRecord(_) | Sugar::NominalOpenRecord(_, _) => Err(Syntax::error(
                "Open record row `..` is only valid in type annotations or patterns (e.g. `Name { host, .. }` or `{ host :: String, .. }`)",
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
            Sugar::TypeReduce(op) => Err(Syntax::error(
                match op {
                    crate::construct::tree::TypeReduceOp::Intersection => {
                        "Type reduction `[&]` is only valid inside type annotations"
                    }
                    crate::construct::tree::TypeReduceOp::Union => {
                        "Type reduction `[|]` is only valid inside type annotations"
                    }
                },
                span,
            )),
            Sugar::TypeConstrained(lhs, _) => Err(Syntax::error(
                "Constraint arrow `=>` is only valid inside type annotations or `impl` headers (e.g. `Describe a => a -> String` or `r has { val :: a } => r -> r`)",
                &lhs.span,
            )),
            Sugar::TypeHasFields(lhs, _) => Err(Syntax::error(
                "Record field constraint `r has { ... }` is only valid inside type annotations before `=>`",
                &lhs.span,
            )),
            Sugar::EffectRow(_) => Err(Syntax::error(
                "Effect row syntax (`can ()`, `can Ask`, `can (Ask, ..e)`) is only valid inside type annotations",
                span,
            )),
            Sugar::Comp(arg, fun) => {
                Ok(CST::Base(Base::call(self.walk(*fun)?, self.walk(*arg)?)))
            }
            Sugar::Spread(_) => Err(Syntax::error(
                "Spread `..` is only valid inside list, set, or map literals and list patterns",
                span,
            )),
            Sugar::As(_, _) => Err(Syntax::error(
                "Pattern alias `as` is only valid in destructuring patterns (e.g. `Db-Cfg { host, .. } as cfg`)",
                span,
            )),
            Sugar::Keyword(kw) => Err(Syntax::error(
                &format!("Unexpected keyword `{:?}` in expression position", kw),
                span,
            )),
        }
    }
}
