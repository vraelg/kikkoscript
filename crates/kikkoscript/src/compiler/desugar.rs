use crate::{
    common::{Span, Spanned},
    construct::{
        symbol::SharedSymbol,
        tree::{Base, BinOp, HandleArm, Lambda, MatchArm, Sugar, AST, CST},
    },
};

pub struct Desugarer;

type SharedBase<T> = Base<Spanned<T>, SharedSymbol>;

impl Desugarer {
    // TODO: just rename walk to desugar?
    // TODO: is this pass infallible?
    // Maybe make Result once more things are added...
    pub fn desugar(ast: Spanned<AST>) -> Spanned<CST> {
        Desugarer::walk(ast)
    }

    fn walk(ast: Spanned<AST>) -> Spanned<CST> {
        // TODO: use this destructuring pattern throughout codebase!
        let Spanned { item, span } = ast;
        let item = match item {
            AST::Base(b) => CST::Base(Desugarer::walk_base(b, &span)),
            AST::Lambda(l) => CST::Lambda(Desugarer::walk_lambda(l)),
            AST::Sugar(s) => Desugarer::walk_sugar(s),
        };
        return Spanned::new(item, span);
    }

    /// Lowers a list literal into `Base::List`, desugaring any `..spread`
    /// segments into left-associated list concatenation (`+`) so `[x, ..xs]`
    /// is symmetric between pattern matching and list construction.
    fn walk_list(items: Vec<Spanned<AST>>, list_span: &Span) -> SharedBase<CST> {
        let has_spread = items
            .iter()
            .any(|item| matches!(item.item, AST::Sugar(Sugar::Spread(_))));

        if !has_spread {
            return Base::List(items.into_iter().map(Desugarer::walk).collect());
        }

        let mut chunks: Vec<Spanned<CST>> = Vec::new();
        let mut current: Vec<Spanned<CST>> = Vec::new();

        for item in items {
            let item_span = item.span;
            match item.item {
                AST::Sugar(Sugar::Spread(inner)) => {
                    if !current.is_empty() {
                        let chunk_span = Spanned::build(&current).unwrap_or_else(|| list_span.clone());
                        chunks.push(Spanned::new(
                            CST::Base(Base::List(std::mem::take(&mut current))),
                            chunk_span,
                        ));
                    }
                    chunks.push(Desugarer::walk(*inner));
                }
                other => {
                    current.push(Desugarer::walk(Spanned::new(other, item_span)));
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
            return Base::binop(BinOp::Add, empty, only);
        }

        let mut iter = chunks.into_iter();
        let mut acc = iter.next().unwrap();
        for next in iter {
            let combined = Span::combine(&acc.span, &next.span);
            acc = Spanned::new(CST::Base(Base::binop(BinOp::Add, acc, next)), combined);
        }

        match acc.item {
            CST::Base(base) => base,
            _ => unreachable!("list spread concatenation always yields a Base node"),
        }
    }

    fn walk_base(b: SharedBase<AST>, span: &Span) -> SharedBase<CST> {
        match b {
            Base::Wildcard => Base::Wildcard,
            Base::Symbol(s) => Base::Symbol(s),
            Base::Label(s, name) => Base::Label(s, name),
            Base::Lit(l) => Base::Lit(l),
            Base::Tuple(t) => Base::Tuple(t.into_iter().map(Desugarer::walk).collect()),
            Base::List(items) => Desugarer::walk_list(items, span),
            Base::Record(fields) => Base::Record(
                fields
                    .into_iter()
                    .map(|(k, v)| (k, Desugarer::walk(v)))
                    .collect(),
            ),
            Base::Field(rec, name) => Base::field(Desugarer::walk(*rec), name),
            Base::Module(m) => Base::module(Desugarer::walk(*m)),
            Base::Use(spec) => Base::Use(spec),
            Base::Block(b) => Base::Block(b.into_iter().map(Desugarer::walk).collect()),
            Base::Call(f, a) => Base::call(Desugarer::walk(*f), Desugarer::walk(*a)),
            Base::Assign(p, e) => Base::assign(p, Desugarer::walk(*e)),
            Base::BinOp(op, l, r) => Base::binop(op, Desugarer::walk(*l), Desugarer::walk(*r)),
            Base::UnaryOp(op, e) => Base::unary_op(op, Desugarer::walk(*e)),
            Base::If(c, t, e) => Base::if_expr(
                Desugarer::walk(*c),
                Desugarer::walk(*t),
                Desugarer::walk(*e),
            ),
            Base::Match(scrutinee, arms) => Base::match_expr(
                Desugarer::walk(*scrutinee),
                arms.into_iter()
                    .map(|arm| MatchArm {
                        pattern: arm.pattern,
                        body: Desugarer::walk(arm.body),
                    })
                    .collect(),
            ),
            Base::Effect(s, name) => Base::Effect(s, name),
            Base::Handle { body, arms, resume } => Base::Handle {
                body: Box::new(Desugarer::walk(*body)),
                arms: arms
                    .into_iter()
                    .map(|arm| HandleArm {
                        effect: Desugarer::walk(arm.effect),
                        pattern: arm.pattern,
                        body: Desugarer::walk(arm.body),
                    })
                    .collect(),
                resume,
            },
        }
    }

    fn walk_lambda(l: Lambda<Spanned<AST>>) -> Lambda<Spanned<CST>> {
        let Lambda { arg, body } = l;
        let body = Desugarer::walk(*body);
        return Lambda::new(arg, body);
    }

    fn walk_sugar(s: Sugar<Spanned<AST>>) -> CST {
        match s {
            Sugar::Group(g) => Desugarer::walk(*g).item,
            // TODO: just do this during parsing haha
            // turn a form into a call:
            Sugar::Form(f) => {
                // we know the form can not be empty...
                // and must have at least two items...
                assert!(f.len() >= 2);
                let mut form_items = f.into_iter();
                let mut fun = Desugarer::walk(form_items.next().unwrap());

                for arg in form_items {
                    let arg = Desugarer::walk(arg);
                    let span = Span::combine(&fun.span, &arg.span);
                    let call = SharedBase::call(fun, arg);
                    fun = Spanned::new(CST::Base(call), span);
                }

                fun.item
            }
            // TODO: don't ignore type annotations!
            Sugar::Is(_e, _) => {
                unimplemented!(
                    "type annotations will be implemented when the type checker is implemented"
                )
            }
            Sugar::Comp(arg, fun) => {
                CST::Base(Base::call(Desugarer::walk(*fun), Desugarer::walk(*arg)))
            }
            Sugar::Field(_, _) => {
                unimplemented!("field access is lowered directly by the parser")
            }
            Sugar::Spread(_) => {
                unimplemented!("spread `..` is only supported inside list patterns")
            }
            Sugar::Keyword(_) => todo!(),
        }
    }
}
