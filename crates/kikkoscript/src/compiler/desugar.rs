use crate::{
    common::{Span, Spanned},
    compat::*,
    compiler::syntax::Syntax,
    construct::{
        symbol::SharedSymbol,
        tree::{Base, BinOp, HandleArm, Lambda, MatchArm, RestartArm, Sugar, TypeExpr, AST, CST},
    },
};

pub struct Desugarer;

type SharedBase<T> = Base<Spanned<T>, SharedSymbol>;

impl Desugarer {
    pub fn desugar(ast: Spanned<AST>) -> Result<Spanned<CST>, Syntax> {
        Desugarer::walk(ast)
    }

    fn walk(ast: Spanned<AST>) -> Result<Spanned<CST>, Syntax> {
        let Spanned { item, span } = ast;
        let item = match item {
            AST::Base(b) => CST::Base(Desugarer::walk_base(b, &span)?),
            AST::Lambda(l) => CST::Lambda(Desugarer::walk_lambda(l)?),
            AST::Sugar(s) => Desugarer::walk_sugar(s, &span)?,
        };
        Ok(Spanned::new(item, span))
    }

    /// Lowers a list literal into `Base::List`, desugaring any `..spread`
    /// segments into left-associated list concatenation (`+`) so `[x, ..xs]`
    /// is symmetric between pattern matching and list construction.
    fn walk_list(items: Vec<Spanned<AST>>, list_span: &Span) -> Result<SharedBase<CST>, Syntax> {
        let has_spread = items
            .iter()
            .any(|item| matches!(item.item, AST::Sugar(Sugar::Spread(_))));

        if !has_spread {
            let mut walked = Vec::with_capacity(items.len());
            for item in items {
                walked.push(Desugarer::walk(item)?);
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
                    chunks.push(Desugarer::walk(*inner)?);
                }
                other => {
                    current.push(Desugarer::walk(Spanned::new(other, item_span))?);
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

    fn walk_base(b: SharedBase<AST>, span: &Span) -> Result<SharedBase<CST>, Syntax> {
        Ok(match b {
            Base::Wildcard => Base::Wildcard,
            Base::Symbol(s) => Base::Symbol(s),
            Base::Label(s, name) => Base::Label(s, name),
            Base::Lit(l) => Base::Lit(l),
            Base::Tuple(t) => Base::Tuple(
                t.into_iter()
                    .map(Desugarer::walk)
                    .collect::<Result<Vec<_>, _>>()?,
            ),
            Base::List(items) => Desugarer::walk_list(items, span)?,
            Base::Record(fields) => Base::Record(
                fields
                    .into_iter()
                    .map(|(k, v)| Ok((k, Desugarer::walk(v)?)))
                    .collect::<Result<Vec<_>, Syntax>>()?,
            ),
            Base::RecordUpdate(base, fields) => Base::RecordUpdate(
                Box::new(Desugarer::walk(*base)?),
                fields
                    .into_iter()
                    .map(|(k, v)| Ok((k, Desugarer::walk(v)?)))
                    .collect::<Result<Vec<_>, Syntax>>()?,
            ),
            Base::Field(rec, name) => Base::field(Desugarer::walk(*rec)?, name),
            Base::Module(m) => Base::module(Desugarer::walk(*m)?),
            Base::Use(spec) => Base::Use(spec),
            Base::Block(b) => Base::Block(
                b.into_iter()
                    .map(Desugarer::walk)
                    .collect::<Result<Vec<_>, _>>()?,
            ),
            Base::Call(f, a) => Base::call(Desugarer::walk(*f)?, Desugarer::walk(*a)?),
            Base::Assign(p, e) => Base::assign(p, Desugarer::walk(*e)?),
            Base::DeclareMut(p, e) => Base::declare_mut(p, Desugarer::walk(*e)?),
            Base::MutAssign(p, e) => Base::mut_assign(p, Desugarer::walk(*e)?),
            Base::BinOp(op, l, r) => Base::binop(op, Desugarer::walk(*l)?, Desugarer::walk(*r)?),
            Base::UnaryOp(op, e) => Base::unary_op(op, Desugarer::walk(*e)?),
            Base::If(c, t, e) => Base::if_expr(
                Desugarer::walk(*c)?,
                Desugarer::walk(*t)?,
                Desugarer::walk(*e)?,
            ),
            Base::Match(scrutinee, arms) => Base::match_expr(
                Desugarer::walk(*scrutinee)?,
                arms.into_iter()
                    .map(|arm| {
                        let guard = match arm.guard {
                            Some(g) => Some(Desugarer::walk(g)?),
                            None => None,
                        };
                        Ok(MatchArm {
                            pattern: arm.pattern,
                            guard,
                            body: Desugarer::walk(arm.body)?,
                        })
                    })
                    .collect::<Result<Vec<_>, Syntax>>()?,
            ),
            Base::Effect(s, name) => Base::Effect(s, name),
            Base::Builtin(b) => Base::Builtin(b),
            Base::TypeDecl(td) => Base::TypeDecl(td),
            Base::Protocol(decl) => Base::Protocol(decl),
            Base::Extend {
                target,
                target_span,
                protocol,
                methods,
            } => Base::Extend {
                target,
                target_span,
                protocol: Box::new(Desugarer::walk(*protocol)?),
                methods: methods
                    .into_iter()
                    .map(|(m, e)| Ok((m, Desugarer::walk(e)?)))
                    .collect::<Result<Vec<_>, Syntax>>()?,
            },
            Base::TypeAscribe(e, ty) => Base::TypeAscribe(Box::new(Desugarer::walk(*e)?), ty),
            Base::Raise(e) => Base::Raise(Box::new(Desugarer::walk(*e)?)),
            Base::Warn(e) => Base::Warn(Box::new(Desugarer::walk(*e)?)),
            Base::Defer(e) => Base::Defer(Box::new(Desugarer::walk(*e)?)),
            Base::Restart { body, arms } => Base::Restart {
                body: Box::new(Desugarer::walk(*body)?),
                arms: arms
                    .into_iter()
                    .map(|arm| {
                        Ok(RestartArm {
                            name: arm.name,
                            pattern: arm.pattern,
                            body: Desugarer::walk(arm.body)?,
                        })
                    })
                    .collect::<Result<Vec<_>, Syntax>>()?,
            },
            Base::Handle { body, arms, caps } => Base::Handle {
                body: Box::new(Desugarer::walk(*body)?),
                arms: arms
                    .into_iter()
                    .map(|arm| {
                        Ok(HandleArm {
                            effect: Desugarer::walk(arm.effect)?,
                            pattern: arm.pattern,
                            body: Desugarer::walk(arm.body)?,
                        })
                    })
                    .collect::<Result<Vec<_>, Syntax>>()?,
                caps,
            },
        })
    }

    fn walk_lambda(l: Lambda<Spanned<AST>>) -> Result<Lambda<Spanned<CST>>, Syntax> {
        let Lambda { arg, body } = l;
        let body = Desugarer::walk(*body)?;
        Ok(Lambda::new(arg, body))
    }

    fn walk_sugar(s: Sugar<Spanned<AST>>, span: &Span) -> Result<CST, Syntax> {
        match s {
            Sugar::Group(g) => Ok(Desugarer::walk(*g)?.item),
            Sugar::Form(f) => {
                assert!(f.len() >= 2);
                let mut form_items = f.into_iter();
                let mut fun = Desugarer::walk(form_items.next().unwrap())?;

                for arg in form_items {
                    let arg = Desugarer::walk(arg)?;
                    let combined = Span::combine(&fun.span, &arg.span);
                    let call = SharedBase::call(fun, arg);
                    fun = Spanned::new(CST::Base(call), combined);
                }

                Ok(fun.item)
            }
            Sugar::Is(expr, ty_ast) => {
                let desugared = Desugarer::walk(*expr)?;
                let ty = TypeExpr::try_from_ast(*ty_ast)
                    .map_err(|(msg, sp)| Syntax::error(&msg, &sp))?;
                Ok(CST::Base(Base::TypeAscribe(Box::new(desugared), ty)))
            }
            Sugar::OpenRecord(_) => Err(Syntax::error(
                "Open record row `..` is only valid in type annotations (e.g. `{ x: Int, .. }`)",
                span,
            )),
            Sugar::Comp(arg, fun) => Ok(CST::Base(Base::call(
                Desugarer::walk(*fun)?,
                Desugarer::walk(*arg)?,
            ))),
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
