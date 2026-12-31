use crate::{
    common::{Span, Spanned},
    compat::*,
    compiler::syntax::Syntax,
    construct::{
        symbol::SharedSymbol,
        tree::{
            AstParts, Base, BinOp, HandleArm, HandleArmKind, Lambda, MatchArm, Pattern,
            RecordContract, RestartArm, Sugar, TypeDecl, TypeDeclBody, TypeExpr, AST, CST,
        },
    },
};

const MAX_DESUGAR_DEPTH: usize = 256;

#[derive(Debug)]
pub struct Desugarer;

type SharedBase<T> = Base<Spanned<T>, SharedSymbol>;

enum SeqKind {
    Tuple,
    ListPlain,
    Block,
    Form,
}

enum FieldsKind {
    Record,
    NominalRecord(String),
    NominalRecordDefaults(String),
    RecordUpdate(Box<Spanned<CST>>),
    NominalRecordUpdate(String, Box<Spanned<CST>>),
    RecordDeclDefaults {
        name: String,
        params: Vec<SharedSymbol>,
        is_opaque: bool,
        fields: Vec<(String, Spanned<TypeExpr>)>,
        contract: Option<Box<RecordContract<Spanned<AST>, SharedSymbol>>>,
    },
}

enum UnaryKind {
    Field(String),
    Module(crate::construct::tree::ModuleVisibility),
    TypeUse(Vec<(String, String)>),
    Assign(Box<Spanned<Pattern<SharedSymbol>>>),
    DeclareMut(Box<Spanned<Pattern<SharedSymbol>>>),
    MutAssign(Box<Spanned<Pattern<SharedSymbol>>>),
    UnaryOp(crate::construct::tree::UnaryOp),
    TypeAscribe(Box<Spanned<TypeExpr>>),
    Raise,
    Warn,
    Defer,
    Lambda(Spanned<Pattern<SharedSymbol>>),
    Group,
    ContractPred {
        name: String,
        params: Vec<SharedSymbol>,
        base: Spanned<TypeExpr>,
        check_sym: SharedSymbol,
        check_field_name: String,
    },
    RecordContractPred {
        name: String,
        params: Vec<SharedSymbol>,
        is_opaque: bool,
        fields: Vec<(String, Spanned<TypeExpr>)>,
        defaults: Vec<(String, Spanned<CST>)>,
        check_sym: SharedSymbol,
        check_field_name: String,
    },
}

enum BinaryKind {
    Call,
    BinOp(BinOp),
    Comp,
}

enum ListSpreadItem {
    Elem(Spanned<AST>),
    Spread(Spanned<AST>),
}

enum MatchStage {
    Scrutinee,
    Guard(usize),
    Body(usize),
}

enum HandleStage {
    Body,
    Effect(usize),
    Guard(usize),
    ArmBody(usize),
}

enum Frame {
    Unary {
        span: Span,
        kind: UnaryKind,
    },
    BinaryFirst {
        span: Span,
        kind: BinaryKind,
        second: Spanned<AST>,
    },
    BinarySecond {
        span: Span,
        kind: BinaryKind,
        first: Spanned<CST>,
    },
    IfCond {
        span: Span,
        then_b: Spanned<AST>,
        else_b: Spanned<AST>,
    },
    IfThen {
        span: Span,
        cond: Spanned<CST>,
        else_b: Spanned<AST>,
    },
    IfElse {
        span: Span,
        cond: Spanned<CST>,
        then_b: Spanned<CST>,
    },
    Seq {
        span: Span,
        kind: SeqKind,
        rem_rev: Vec<Spanned<AST>>,
        done: Vec<Spanned<CST>>,
    },
    ListSpread {
        span: Span,
        rem_rev: Vec<ListSpreadItem>,
        cur_is_spread: bool,
        chunks: Vec<Spanned<CST>>,
        current: Vec<Spanned<CST>>,
    },
    RecordUpdateBase {
        span: Span,
        nominal: Option<String>,
        fields_rev: Vec<(String, Spanned<AST>)>,
    },
    Fields {
        span: Span,
        kind: FieldsKind,
        cur_key: String,
        rem_rev: Vec<(String, Spanned<AST>)>,
        done: Vec<(String, Spanned<CST>)>,
    },
    Match {
        span: Span,
        stage: MatchStage,
        scrutinee: Option<Spanned<CST>>,
        arms: Vec<MatchArm<Spanned<AST>, SharedSymbol>>,
        cur_guard: Option<Spanned<CST>>,
        done_arms: Vec<MatchArm<Spanned<CST>, SharedSymbol>>,
    },
    Impl {
        span: Span,
        decl: Box<crate::construct::tree::ImplDecl<Spanned<AST>, SharedSymbol>>,
        cur_meta: Option<(String, Span)>,
        rem_rev: Vec<(String, Span, Spanned<AST>)>,
        done: Vec<(String, Span, Spanned<CST>)>,
    },
    Restart {
        span: Span,
        body: Option<Spanned<CST>>,
        arms: Vec<RestartArm<Spanned<AST>, SharedSymbol>>,
        arm_idx: usize,
        done_arms: Vec<RestartArm<Spanned<CST>, SharedSymbol>>,
    },
    Handle {
        span: Span,
        stage: HandleStage,
        body: Option<Spanned<CST>>,
        arms: Vec<HandleArm<Spanned<AST>, SharedSymbol>>,
        cap_binding: Option<Box<Spanned<SharedSymbol>>>,
        cur_kind: Option<HandleArmKind<Spanned<CST>>>,
        cur_guard: Option<Spanned<CST>>,
        done_arms: Vec<HandleArm<Spanned<CST>, SharedSymbol>>,
    },
}

impl Desugarer {
    /// Iteratively desugars surface `AST` into core `CST` using an explicit
    /// heap worklist so deeply nested expressions use O(1) native stack frames
    /// even on 2 MiB debug stacks.
    pub fn desugar(ast: Spanned<AST>) -> Result<Spanned<CST>, Syntax> {
        let mut stack: Vec<Frame> = Vec::new();
        let mut cur: Option<Spanned<AST>> = Some(ast);
        let mut ready: Option<Spanned<CST>> = None;

        loop {
            if let Some(node) = cur.take() {
                if stack.len() >= MAX_DESUGAR_DEPTH {
                    return Err(Syntax::error(
                        &format!(
                            "Maximum syntax nesting depth ({}) exceeded during desugaring",
                            MAX_DESUGAR_DEPTH
                        ),
                        &node.span,
                    ));
                }
                let Spanned { item, span } = node;
                match item.into_parts() {
                    AstParts::Base(b) => match b {
                        Base::Wildcard => ready = Some(Spanned::new(CST::Base(Base::Wildcard), span)),
                        Base::Symbol(s) => ready = Some(Spanned::new(CST::Base(Base::Symbol(s)), span)),
                        Base::Label(s, name) => {
                            ready = Some(Spanned::new(CST::Base(Base::Label(s, name)), span));
                        }
                        Base::Lit(l) => ready = Some(Spanned::new(CST::Base(Base::Lit(l)), span)),
                        Base::Use(spec) => ready = Some(Spanned::new(CST::Base(Base::Use(spec)), span)),
                        Base::Pub(entries) => {
                            ready = Some(Spanned::new(CST::Base(Base::Pub(entries)), span));
                        }
                        Base::Effect(s, name) => {
                            ready = Some(Spanned::new(CST::Base(Base::Effect(s, name)), span));
                        }
                        Base::EffectAlias(name, row) => {
                            ready = Some(Spanned::new(CST::Base(Base::EffectAlias(name, row)), span));
                        }
                        Base::Builtin(bi) => {
                            ready = Some(Spanned::new(CST::Base(Base::Builtin(bi)), span));
                        }
                        Base::Trait(decl) => {
                            ready = Some(Spanned::new(CST::Base(Base::Trait(decl)), span));
                        }
                        Base::Tuple(mut xs) => {
                            if xs.is_empty() {
                                ready = Some(Spanned::new(CST::Base(Base::Tuple(Vec::new())), span));
                            } else {
                                let cap = xs.len();
                                xs.reverse();
                                let first = xs.pop().unwrap();
                                stack.push(Frame::Seq {
                                    span,
                                    kind: SeqKind::Tuple,
                                    rem_rev: xs,
                                    done: Vec::with_capacity(cap),
                                });
                                cur = Some(first);
                            }
                        }
                        Base::Block(mut xs) => {
                            if xs.is_empty() {
                                ready = Some(Spanned::new(CST::Base(Base::Block(Vec::new())), span));
                            } else {
                                let cap = xs.len();
                                xs.reverse();
                                let first = xs.pop().unwrap();
                                stack.push(Frame::Seq {
                                    span,
                                    kind: SeqKind::Block,
                                    rem_rev: xs,
                                    done: Vec::with_capacity(cap),
                                });
                                cur = Some(first);
                            }
                        }
                        Base::List(mut items) => {
                            let has_spread = items
                                .iter()
                                .any(|it| matches!(it.item, AST::Sugar(Sugar::Spread(_))));
                            if !has_spread {
                                if items.is_empty() {
                                    ready =
                                        Some(Spanned::new(CST::Base(Base::List(Vec::new())), span));
                                } else {
                                    let cap = items.len();
                                    items.reverse();
                                    let first = items.pop().unwrap();
                                    stack.push(Frame::Seq {
                                        span,
                                        kind: SeqKind::ListPlain,
                                        rem_rev: items,
                                        done: Vec::with_capacity(cap),
                                    });
                                    cur = Some(first);
                                }
                            } else {
                                let mut tagged: Vec<ListSpreadItem> =
                                    Vec::with_capacity(items.len());
                                for item in items {
                                    if matches!(item.item, AST::Sugar(Sugar::Spread(_))) {
                                        let item_span = item.span;
                                        match item.item.into_parts() {
                                            AstParts::Sugar(Sugar::Spread(Some(inner))) => {
                                                tagged.push(ListSpreadItem::Spread(*inner));
                                            }
                                            AstParts::Sugar(Sugar::Spread(None)) => {
                                                return Err(Syntax::error(
                                                    "Bare `..` is only valid in list patterns (e.g. `[a, ..]`); provide a list expression after `..` in list literals (e.g. `[..xs]`)",
                                                    &item_span,
                                                ));
                                            }
                                            _ => unreachable!(),
                                        }
                                    } else {
                                        tagged.push(ListSpreadItem::Elem(item));
                                    }
                                }
                                tagged.reverse();
                                let (first_ast, is_spread) = match tagged.pop().unwrap() {
                                    ListSpreadItem::Elem(e) => (e, false),
                                    ListSpreadItem::Spread(e) => (e, true),
                                };
                                stack.push(Frame::ListSpread {
                                    span,
                                    rem_rev: tagged,
                                    cur_is_spread: is_spread,
                                    chunks: Vec::new(),
                                    current: Vec::new(),
                                });
                                cur = Some(first_ast);
                            }
                        }
                        Base::Record(mut fields) => {
                            if fields.is_empty() {
                                ready =
                                    Some(Spanned::new(CST::Base(Base::Record(Vec::new())), span));
                            } else {
                                let cap = fields.len();
                                fields.reverse();
                                let (k, v) = fields.pop().unwrap();
                                stack.push(Frame::Fields {
                                    span,
                                    kind: FieldsKind::Record,
                                    cur_key: k,
                                    rem_rev: fields,
                                    done: Vec::with_capacity(cap),
                                });
                                cur = Some(v);
                            }
                        }
                        Base::NominalRecord(name, mut fields) => {
                            if fields.is_empty() {
                                ready = Some(Spanned::new(
                                    CST::Base(Base::NominalRecord(name, Vec::new())),
                                    span,
                                ));
                            } else {
                                let cap = fields.len();
                                fields.reverse();
                                let (k, v) = fields.pop().unwrap();
                                stack.push(Frame::Fields {
                                    span,
                                    kind: FieldsKind::NominalRecord(name),
                                    cur_key: k,
                                    rem_rev: fields,
                                    done: Vec::with_capacity(cap),
                                });
                                cur = Some(v);
                            }
                        }
                        Base::NominalRecordDefaults(name, mut fields) => {
                            if fields.is_empty() {
                                ready = Some(Spanned::new(
                                    CST::Base(Base::NominalRecordDefaults(name, Vec::new())),
                                    span,
                                ));
                            } else {
                                let cap = fields.len();
                                fields.reverse();
                                let (k, v) = fields.pop().unwrap();
                                stack.push(Frame::Fields {
                                    span,
                                    kind: FieldsKind::NominalRecordDefaults(name),
                                    cur_key: k,
                                    rem_rev: fields,
                                    done: Vec::with_capacity(cap),
                                });
                                cur = Some(v);
                            }
                        }
                        Base::RecordUpdate(base, mut fields) => {
                            fields.reverse();
                            stack.push(Frame::RecordUpdateBase {
                                span,
                                nominal: None,
                                fields_rev: fields,
                            });
                            cur = Some(*base);
                        }
                        Base::NominalRecordUpdate(name, base, mut fields) => {
                            fields.reverse();
                            stack.push(Frame::RecordUpdateBase {
                                span,
                                nominal: Some(name),
                                fields_rev: fields,
                            });
                            cur = Some(*base);
                        }
                        Base::Field(rec, name) => {
                            stack.push(Frame::Unary {
                                span,
                                kind: UnaryKind::Field(name),
                            });
                            cur = Some(*rec);
                        }
                        Base::Module(m, private_by_default) => {
                            stack.push(Frame::Unary {
                                span,
                                kind: UnaryKind::Module(private_by_default),
                            });
                            cur = Some(*m);
                        }
                        Base::TypeUse(tu) => {
                            let (module_expr, imports) = *tu;
                            stack.push(Frame::Unary {
                                span,
                                kind: UnaryKind::TypeUse(imports),
                            });
                            cur = Some(module_expr);
                        }
                        Base::Call(f, a) => {
                            stack.push(Frame::BinaryFirst {
                                span,
                                kind: BinaryKind::Call,
                                second: *a,
                            });
                            cur = Some(*f);
                        }
                        Base::Assign(p, e) => {
                            stack.push(Frame::Unary {
                                span,
                                kind: UnaryKind::Assign(p),
                            });
                            cur = Some(*e);
                        }
                        Base::DeclareMut(p, e) => {
                            stack.push(Frame::Unary {
                                span,
                                kind: UnaryKind::DeclareMut(p),
                            });
                            cur = Some(*e);
                        }
                        Base::MutAssign(p, e) => {
                            stack.push(Frame::Unary {
                                span,
                                kind: UnaryKind::MutAssign(p),
                            });
                            cur = Some(*e);
                        }
                        Base::BinOp(op, l, r) => {
                            stack.push(Frame::BinaryFirst {
                                span,
                                kind: BinaryKind::BinOp(op),
                                second: *r,
                            });
                            cur = Some(*l);
                        }
                        Base::UnaryOp(op, e) => {
                            stack.push(Frame::Unary {
                                span,
                                kind: UnaryKind::UnaryOp(op),
                            });
                            cur = Some(*e);
                        }
                        Base::If(c, t, e) => {
                            stack.push(Frame::IfCond {
                                span,
                                then_b: *t,
                                else_b: *e,
                            });
                            cur = Some(*c);
                        }
                        Base::Match(scrutinee, arms) => {
                            let cap = arms.len();
                            stack.push(Frame::Match {
                                span,
                                stage: MatchStage::Scrutinee,
                                scrutinee: None,
                                arms,
                                cur_guard: None,
                                done_arms: Vec::with_capacity(cap),
                            });
                            cur = Some(*scrutinee);
                        }
                        Base::TypeDecl(td) => {
                            let td = *td;
                            match td.body {
                                TypeDeclBody::Adt(vs) => {
                                    ready = Some(Spanned::new(
                                        CST::Base(Base::TypeDecl(Box::new(TypeDecl {
                                            name: td.name,
                                            params: td.params,
                                            is_opaque: td.is_opaque,
                                            body: TypeDeclBody::Adt(vs),
                                        }))),
                                        span,
                                    ));
                                }
                                TypeDeclBody::Alias(te) => {
                                    ready = Some(Spanned::new(
                                        CST::Base(Base::TypeDecl(Box::new(TypeDecl {
                                            name: td.name,
                                            params: td.params,
                                            is_opaque: false,
                                            body: TypeDeclBody::Alias(te),
                                        }))),
                                        span,
                                    ));
                                }
                                TypeDeclBody::Contract {
                                    base,
                                    predicate,
                                    check_sym,
                                    check_field_name,
                                } => {
                                    stack.push(Frame::Unary {
                                        span,
                                        kind: UnaryKind::ContractPred {
                                            name: td.name,
                                            params: td.params,
                                            base,
                                            check_sym,
                                            check_field_name,
                                        },
                                    });
                                    cur = Some(*predicate);
                                }
                                TypeDeclBody::Record {
                                    fields,
                                    mut defaults,
                                    contract,
                                } => {
                                    if !defaults.is_empty() {
                                        let cap = defaults.len();
                                        defaults.reverse();
                                        let (k, v) = defaults.pop().unwrap();
                                        stack.push(Frame::Fields {
                                            span,
                                            kind: FieldsKind::RecordDeclDefaults {
                                                name: td.name,
                                                params: td.params,
                                                is_opaque: td.is_opaque,
                                                fields,
                                                contract,
                                            },
                                            cur_key: k,
                                            rem_rev: defaults,
                                            done: Vec::with_capacity(cap),
                                        });
                                        cur = Some(v);
                                    } else {
                                        match contract {
                                            Some(c) => {
                                                stack.push(Frame::Unary {
                                                    span,
                                                    kind: UnaryKind::RecordContractPred {
                                                        name: td.name,
                                                        params: td.params,
                                                        is_opaque: td.is_opaque,
                                                        fields,
                                                        defaults: Vec::new(),
                                                        check_sym: c.check_sym,
                                                        check_field_name: c.check_field_name,
                                                    },
                                                });
                                                cur = Some(*c.predicate);
                                            }
                                            None => {
                                                ready = Some(Spanned::new(
                                                    CST::Base(Base::TypeDecl(Box::new(TypeDecl {
                                                        name: td.name,
                                                        params: td.params,
                                                        is_opaque: td.is_opaque,
                                                        body: TypeDeclBody::Record {
                                                            fields,
                                                            defaults: Vec::new(),
                                                            contract: None,
                                                        },
                                                    }))),
                                                    span,
                                                ));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        Base::Impl(mut impl_decl) => {
                            let mut methods = core::mem::take(&mut impl_decl.methods);
                            if methods.is_empty() {
                                ready = Some(Spanned::new(
                                    CST::Base(Base::Impl(Box::new(
                                        crate::construct::tree::ImplDecl {
                                            constraints: impl_decl.constraints,
                                            trait_name: impl_decl.trait_name,
                                            trait_span: impl_decl.trait_span,
                                            target: impl_decl.target,
                                            target_is_multi: impl_decl.target_is_multi,
                                            effect: impl_decl.effect,
                                            dict_sym: impl_decl.dict_sym,
                                            dict_field_name: impl_decl.dict_field_name,
                                            methods: Vec::new(),
                                        },
                                    ))),
                                    span,
                                ));
                            } else {
                                let cap = methods.len();
                                methods.reverse();
                                let (m, sp, e) = methods.pop().unwrap();
                                stack.push(Frame::Impl {
                                    span,
                                    decl: impl_decl,
                                    cur_meta: Some((m, sp)),
                                    rem_rev: methods,
                                    done: Vec::with_capacity(cap),
                                });
                                cur = Some(e);
                            }
                        }
                        Base::TypeAscribe(e, ty) => {
                            stack.push(Frame::Unary {
                                span,
                                kind: UnaryKind::TypeAscribe(ty),
                            });
                            cur = Some(*e);
                        }
                        Base::Raise(e) => {
                            stack.push(Frame::Unary {
                                span,
                                kind: UnaryKind::Raise,
                            });
                            cur = Some(*e);
                        }
                        Base::Warn(e) => {
                            stack.push(Frame::Unary {
                                span,
                                kind: UnaryKind::Warn,
                            });
                            cur = Some(*e);
                        }
                        Base::Defer(e) => {
                            stack.push(Frame::Unary {
                                span,
                                kind: UnaryKind::Defer,
                            });
                            cur = Some(*e);
                        }
                        Base::Restart { body, arms } => {
                            let cap = arms.len();
                            stack.push(Frame::Restart {
                                span,
                                body: None,
                                arms,
                                arm_idx: 0,
                                done_arms: Vec::with_capacity(cap),
                            });
                            cur = Some(*body);
                        }
                        Base::Handle {
                            body,
                            arms,
                            cap_binding,
                        } => {
                            let cap = arms.len();
                            stack.push(Frame::Handle {
                                span,
                                stage: HandleStage::Body,
                                body: None,
                                arms,
                                cap_binding,
                                cur_kind: None,
                                cur_guard: None,
                                done_arms: Vec::with_capacity(cap),
                            });
                            cur = Some(*body);
                        }
                    },
                    AstParts::Lambda(Lambda { arg, body }) => {
                        stack.push(Frame::Unary {
                            span,
                            kind: UnaryKind::Lambda(arg),
                        });
                        cur = Some(*body);
                    }
                    AstParts::Sugar(s) => match s {
                        Sugar::Group(g) => {
                            stack.push(Frame::Unary {
                                span,
                                kind: UnaryKind::Group,
                            });
                            cur = Some(*g);
                        }
                        Sugar::Form(mut f) => {
                            assert!(f.len() >= 2);
                            // Enforce call-spine depth BEFORE folding `f` into left-nested
                            // `Base::Call` nodes so huge argument lists cannot blow
                            // downstream recursion budgets.
                            if stack.len() + f.len() > MAX_DESUGAR_DEPTH {
                                return Err(Syntax::error(
                                    &format!(
                                        "Maximum syntax nesting depth ({}) exceeded during desugaring",
                                        MAX_DESUGAR_DEPTH
                                    ),
                                    &span,
                                ));
                            }
                            let cap = f.len();
                            f.reverse();
                            let first = f.pop().unwrap();
                            stack.push(Frame::Seq {
                                span,
                                kind: SeqKind::Form,
                                rem_rev: f,
                                done: Vec::with_capacity(cap),
                            });
                            cur = Some(first);
                        }
                        Sugar::Is(expr, ty_ast) => {
                            let ty = TypeExpr::try_from_ast(*ty_ast)
                                .map_err(|(msg, sp)| Syntax::error(&msg, &sp))?;
                            stack.push(Frame::Unary {
                                span,
                                kind: UnaryKind::TypeAscribe(Box::new(ty)),
                            });
                            cur = Some(*expr);
                        }
                        Sugar::Comp(arg, fun) => {
                            stack.push(Frame::BinaryFirst {
                                span,
                                kind: BinaryKind::Comp,
                                second: *arg,
                            });
                            cur = Some(*fun);
                        }
                        Sugar::NominalOpenRecord(name, mut fields) => {
                            if fields.is_empty() {
                                ready = Some(Spanned::new(
                                    CST::Base(Base::NominalRecordDefaults(name, Vec::new())),
                                    span,
                                ));
                            } else {
                                let cap = fields.len();
                                fields.reverse();
                                let (k, v) = fields.pop().unwrap();
                                stack.push(Frame::Fields {
                                    span,
                                    kind: FieldsKind::NominalRecordDefaults(name),
                                    cur_key: k,
                                    rem_rev: fields,
                                    done: Vec::with_capacity(cap),
                                });
                                cur = Some(v);
                            }
                        }
                        Sugar::OpenRecord(_) => {
                            return Err(Syntax::error(
                                "Open record row `..` is only valid in type annotations or patterns (e.g. `{ host :: String, .. }`)",
                                &span,
                            ));
                        }
                        Sugar::Arrow(lhs, _) => {
                            return Err(Syntax::error(
                                "Invalid lambda parameter pattern before `->` (function arrows like `(Int -> Int) -> Int` or `Map[String, Int] -> Int` are only valid in type annotations)",
                                &lhs.span,
                            ));
                        }
                        Sugar::TypeUnion(ms) => {
                            return Err(Syntax::error(
                                "Union type operator `|` is only valid inside type annotations (e.g. `Int | String`)",
                                ms.first().map(|m| &m.span).unwrap_or(&span),
                            ));
                        }
                        Sugar::PatternOr(ms) => {
                            return Err(Syntax::error(
                                "Or-pattern operator `|` is only valid in refutable patterns (`match`, `handle`/`restart` payloads, `when-match`, and function clauses)",
                                ms.first().map(|m| &m.span).unwrap_or(&span),
                            ));
                        }
                        Sugar::TypeIntersection(ms) => {
                            return Err(Syntax::error(
                                "Intersection type operator `&` is only valid inside type annotations (e.g. `String & not \"a\"`)",
                                ms.first().map(|m| &m.span).unwrap_or(&span),
                            ));
                        }
                        Sugar::TypeNot(inner) => {
                            return Err(Syntax::error(
                                "Type negation `not T` is only valid inside type annotations",
                                &inner.span,
                            ));
                        }
                        Sugar::TypeApp(name, _) => {
                            return Err(Syntax::error(
                                &format!(
                                    "Type application `{}[...]` is only valid inside type annotations",
                                    name
                                ),
                                &span,
                            ));
                        }
                        Sugar::TypeConstrained(lhs, _) => {
                            return Err(Syntax::error(
                                "Constraint arrow `=>` is only valid inside type annotations or `impl` headers (e.g. `Describe[a] => a -> String` or `r has { val :: a } => r -> r`)",
                                &lhs.span,
                            ));
                        }
                        Sugar::TypeHasFields(lhs, _) => {
                            return Err(Syntax::error(
                                "Record field constraint `r has { ... }` is only valid inside type annotations before `=>`",
                                &lhs.span,
                            ));
                        }
                        Sugar::EffectRow(_) => {
                            return Err(Syntax::error(
                                "Effect row syntax (`can ()`, `can Ask`, `can (Ask, ..e)`) is only valid inside type annotations",
                                &span,
                            ));
                        }
                        Sugar::Spread(_) => {
                            return Err(Syntax::error(
                                "Spread `..` is only valid inside list, set, or map literals and list patterns",
                                &span,
                            ));
                        }
                        Sugar::As(_, _) => {
                            return Err(Syntax::error(
                                "Pattern alias `as` is only valid in destructuring patterns (e.g. `Db-Cfg { host, .. } as cfg`)",
                                &span,
                            ));
                        }
                        Sugar::Keyword(kw) => {
                            return Err(Syntax::error(
                                &format!("Unexpected keyword `{:?}` in expression position", kw),
                                &span,
                            ));
                        }
                    },
                }
                continue;
            }

            let val = ready.take().expect("desugarer stack expects a ready CST node");
            let Some(frame) = stack.pop() else {
                return Ok(val);
            };

            match frame {
                Frame::Unary { span, kind } => {
                    let cst = match kind {
                        UnaryKind::Field(name) => CST::Base(Base::field(val, name)),
                        UnaryKind::Module(priv_def) => CST::Base(Base::Module(Box::new(val), priv_def)),
                        UnaryKind::TypeUse(imports) => {
                            CST::Base(Base::TypeUse(Box::new((val, imports))))
                        }
                        UnaryKind::Assign(p) => CST::Base(Base::assign(*p, val)),
                        UnaryKind::DeclareMut(p) => CST::Base(Base::declare_mut(*p, val)),
                        UnaryKind::MutAssign(p) => CST::Base(Base::mut_assign(*p, val)),
                        UnaryKind::UnaryOp(op) => CST::Base(Base::unary_op(op, val)),
                        UnaryKind::TypeAscribe(ty) => {
                            CST::Base(Base::TypeAscribe(Box::new(val), ty))
                        }
                        UnaryKind::Raise => CST::Base(Base::Raise(Box::new(val))),
                        UnaryKind::Warn => CST::Base(Base::Warn(Box::new(val))),
                        UnaryKind::Defer => CST::Base(Base::Defer(Box::new(val))),
                        UnaryKind::Lambda(arg) => CST::Lambda(Lambda::new(arg, val)),
                        UnaryKind::Group => val.item,
                        UnaryKind::ContractPred {
                            name,
                            params,
                            base,
                            check_sym,
                            check_field_name,
                        } => CST::Base(Base::TypeDecl(Box::new(TypeDecl {
                            name,
                            params,
                            is_opaque: false,
                            body: TypeDeclBody::Contract {
                                base,
                                predicate: Box::new(val),
                                check_sym,
                                check_field_name,
                            },
                        }))),
                        UnaryKind::RecordContractPred {
                            name,
                            params,
                            is_opaque,
                            fields,
                            defaults,
                            check_sym,
                            check_field_name,
                        } => CST::Base(Base::TypeDecl(Box::new(TypeDecl {
                            name,
                            params,
                            is_opaque,
                            body: TypeDeclBody::Record {
                                fields,
                                defaults,
                                contract: Some(Box::new(RecordContract {
                                    predicate: Box::new(val),
                                    check_sym,
                                    check_field_name,
                                })),
                            },
                        }))),
                    };
                    ready = Some(Spanned::new(cst, span));
                }
                Frame::BinaryFirst { span, kind, second } => {
                    stack.push(Frame::BinarySecond {
                        span,
                        kind,
                        first: val,
                    });
                    cur = Some(second);
                }
                Frame::BinarySecond { span, kind, first } => {
                    let cst = match kind {
                        BinaryKind::Call | BinaryKind::Comp => {
                            CST::Base(Base::call(first, val))
                        }
                        BinaryKind::BinOp(op) => CST::Base(Base::binop(op, first, val)),
                    };
                    ready = Some(Spanned::new(cst, span));
                }
                Frame::IfCond {
                    span,
                    then_b,
                    else_b,
                } => {
                    stack.push(Frame::IfThen {
                        span,
                        cond: val,
                        else_b,
                    });
                    cur = Some(then_b);
                }
                Frame::IfThen {
                    span,
                    cond,
                    else_b,
                } => {
                    stack.push(Frame::IfElse {
                        span,
                        cond,
                        then_b: val,
                    });
                    cur = Some(else_b);
                }
                Frame::IfElse { span, cond, then_b } => {
                    ready = Some(Spanned::new(
                        CST::Base(Base::if_expr(cond, then_b, val)),
                        span,
                    ));
                }
                Frame::Seq {
                    span,
                    kind,
                    mut rem_rev,
                    mut done,
                } => {
                    done.push(val);
                    if let Some(next) = rem_rev.pop() {
                        stack.push(Frame::Seq {
                            span,
                            kind,
                            rem_rev,
                            done,
                        });
                        cur = Some(next);
                    } else {
                        let cst = match kind {
                            SeqKind::Tuple => CST::Base(Base::Tuple(done)),
                            SeqKind::ListPlain => CST::Base(Base::List(done)),
                            SeqKind::Block => CST::Base(Base::Block(done)),
                            SeqKind::Form => {
                                let mut iter = done.into_iter();
                                let mut fun = iter.next().unwrap();
                                for arg in iter {
                                    let combined = Span::combine(&fun.span, &arg.span);
                                    let call = SharedBase::call(fun, arg);
                                    fun = Spanned::new(CST::Base(call), combined);
                                }
                                fun.item
                            }
                        };
                        ready = Some(Spanned::new(cst, span));
                    }
                }
                Frame::ListSpread {
                    span,
                    mut rem_rev,
                    cur_is_spread,
                    mut chunks,
                    mut current,
                } => {
                    if cur_is_spread {
                        if !current.is_empty() {
                            let chunk_span =
                                Spanned::build(&current).unwrap_or_else(|| span.clone());
                            chunks.push(Spanned::new(
                                CST::Base(Base::List(core::mem::take(&mut current))),
                                chunk_span,
                            ));
                        }
                        chunks.push(val);
                    } else {
                        current.push(val);
                    }
                    if let Some(next_item) = rem_rev.pop() {
                        let (next_ast, next_is_spread) = match next_item {
                            ListSpreadItem::Elem(e) => (e, false),
                            ListSpreadItem::Spread(e) => (e, true),
                        };
                        stack.push(Frame::ListSpread {
                            span,
                            rem_rev,
                            cur_is_spread: next_is_spread,
                            chunks,
                            current,
                        });
                        cur = Some(next_ast);
                    } else {
                        if !current.is_empty() {
                            let chunk_span =
                                Spanned::build(&current).unwrap_or_else(|| span.clone());
                            chunks.push(Spanned::new(CST::Base(Base::List(current)), chunk_span));
                        }
                        if stack.len() + 1 + chunks.len() >= MAX_DESUGAR_DEPTH {
                            return Err(Syntax::error(
                                &format!(
                                    "Maximum syntax nesting depth ({}) exceeded during list spread desugaring",
                                    MAX_DESUGAR_DEPTH
                                ),
                                &span,
                            ));
                        }
                        let base = if chunks.len() == 1 {
                            let only = chunks.pop().unwrap();
                            let empty = Spanned::new(CST::Base(Base::List(vec![])), span.clone());
                            Base::binop(BinOp::SeqConcat, empty, only)
                        } else {
                            let mut iter = chunks.into_iter();
                            let mut acc = iter.next().unwrap();
                            for next in iter {
                                let combined = Span::combine(&acc.span, &next.span);
                                acc = Spanned::new(
                                    CST::Base(Base::binop(BinOp::SeqConcat, acc, next)),
                                    combined,
                                );
                            }
                            match acc.item.into_parts() {
                                crate::construct::tree::CstParts::Base(b) => b,
                                _ => unreachable!("list spread concatenation always yields a Base node"),
                            }
                        };
                        ready = Some(Spanned::new(CST::Base(base), span));
                    }
                }
                Frame::RecordUpdateBase {
                    span,
                    nominal,
                    mut fields_rev,
                } => {
                    if fields_rev.is_empty() {
                        let cst = match nominal {
                            Some(name) => {
                                CST::Base(Base::NominalRecordUpdate(name, Box::new(val), Vec::new()))
                            }
                            None => CST::Base(Base::RecordUpdate(Box::new(val), Vec::new())),
                        };
                        ready = Some(Spanned::new(cst, span));
                    } else {
                        let cap = fields_rev.len();
                        let (k, v) = fields_rev.pop().unwrap();
                        let kind = match nominal {
                            Some(name) => FieldsKind::NominalRecordUpdate(name, Box::new(val)),
                            None => FieldsKind::RecordUpdate(Box::new(val)),
                        };
                        stack.push(Frame::Fields {
                            span,
                            kind,
                            cur_key: k,
                            rem_rev: fields_rev,
                            done: Vec::with_capacity(cap),
                        });
                        cur = Some(v);
                    }
                }
                Frame::Fields {
                    span,
                    kind,
                    cur_key,
                    mut rem_rev,
                    mut done,
                } => {
                    done.push((cur_key, val));
                    if let Some((next_k, next_v)) = rem_rev.pop() {
                        stack.push(Frame::Fields {
                            span,
                            kind,
                            cur_key: next_k,
                            rem_rev,
                            done,
                        });
                        cur = Some(next_v);
                    } else {
                        match kind {
                            FieldsKind::Record => {
                                ready = Some(Spanned::new(CST::Base(Base::Record(done)), span));
                            }
                            FieldsKind::NominalRecord(name) => {
                                ready = Some(Spanned::new(
                                    CST::Base(Base::NominalRecord(name, done)),
                                    span,
                                ));
                            }
                            FieldsKind::NominalRecordDefaults(name) => {
                                ready = Some(Spanned::new(
                                    CST::Base(Base::NominalRecordDefaults(name, done)),
                                    span,
                                ));
                            }
                            FieldsKind::RecordUpdate(base) => {
                                ready = Some(Spanned::new(
                                    CST::Base(Base::RecordUpdate(base, done)),
                                    span,
                                ));
                            }
                            FieldsKind::NominalRecordUpdate(name, base) => {
                                ready = Some(Spanned::new(
                                    CST::Base(Base::NominalRecordUpdate(name, base, done)),
                                    span,
                                ));
                            }
                            FieldsKind::RecordDeclDefaults {
                                name,
                                params,
                                is_opaque,
                                fields,
                                contract,
                            } => match contract {
                                Some(c) => {
                                    stack.push(Frame::Unary {
                                        span,
                                        kind: UnaryKind::RecordContractPred {
                                            name,
                                            params,
                                            is_opaque,
                                            fields,
                                            defaults: done,
                                            check_sym: c.check_sym,
                                            check_field_name: c.check_field_name,
                                        },
                                    });
                                    cur = Some(*c.predicate);
                                }
                                None => {
                                    ready = Some(Spanned::new(
                                        CST::Base(Base::TypeDecl(Box::new(TypeDecl {
                                            name,
                                            params,
                                            is_opaque,
                                            body: TypeDeclBody::Record {
                                                fields,
                                                defaults: done,
                                                contract: None,
                                            },
                                        }))),
                                        span,
                                    ));
                                }
                            },
                        }
                    }
                }
                Frame::Match {
                    span,
                    stage,
                    mut scrutinee,
                    mut arms,
                    mut cur_guard,
                    mut done_arms,
                } => {
                    let next_arm_idx = match stage {
                        MatchStage::Scrutinee => {
                            scrutinee = Some(val);
                            0
                        }
                        MatchStage::Guard(idx) => {
                            cur_guard = Some(val);
                            let body = core::mem::replace(
                                &mut arms[idx].body,
                                Spanned::new(AST::Base(Base::Wildcard), span.clone()),
                            );
                            stack.push(Frame::Match {
                                span,
                                stage: MatchStage::Body(idx),
                                scrutinee,
                                arms,
                                cur_guard,
                                done_arms,
                            });
                            cur = Some(body);
                            continue;
                        }
                        MatchStage::Body(idx) => {
                            let pat = core::mem::replace(
                                &mut arms[idx].pattern,
                                Spanned::new(Pattern::Wildcard, span.clone()),
                            );
                            done_arms.push(MatchArm {
                                pattern: pat,
                                guard: cur_guard.take(),
                                body: val,
                            });
                            idx + 1
                        }
                    };
                    if next_arm_idx < arms.len() {
                        let (next_stage, next_expr) =
                            if let Some(g) = arms[next_arm_idx].guard.take() {
                                (MatchStage::Guard(next_arm_idx), g)
                            } else {
                                let body = core::mem::replace(
                                    &mut arms[next_arm_idx].body,
                                    Spanned::new(AST::Base(Base::Wildcard), span.clone()),
                                );
                                (MatchStage::Body(next_arm_idx), body)
                            };
                        stack.push(Frame::Match {
                            span,
                            stage: next_stage,
                            scrutinee,
                            arms,
                            cur_guard,
                            done_arms,
                        });
                        cur = Some(next_expr);
                    } else {
                        ready = Some(Spanned::new(
                            CST::Base(Base::match_expr(scrutinee.unwrap(), done_arms)),
                            span,
                        ));
                    }
                }
                Frame::Impl {
                    span,
                    decl,
                    cur_meta,
                    mut rem_rev,
                    mut done,
                } => {
                    let (m, sp) = cur_meta.unwrap();
                    done.push((m, sp, val));
                    if let Some((next_m, next_sp, next_e)) = rem_rev.pop() {
                        stack.push(Frame::Impl {
                            span,
                            decl,
                            cur_meta: Some((next_m, next_sp)),
                            rem_rev,
                            done,
                        });
                        cur = Some(next_e);
                    } else {
                        ready = Some(Spanned::new(
                            CST::Base(Base::Impl(Box::new(crate::construct::tree::ImplDecl {
                                constraints: decl.constraints,
                                trait_name: decl.trait_name,
                                trait_span: decl.trait_span,
                                target: decl.target,
                                target_is_multi: decl.target_is_multi,
                                effect: decl.effect,
                                dict_sym: decl.dict_sym,
                                dict_field_name: decl.dict_field_name,
                                methods: done,
                            }))),
                            span,
                        ));
                    }
                }
                Frame::Restart {
                    span,
                    mut body,
                    mut arms,
                    mut arm_idx,
                    mut done_arms,
                } => {
                    if body.is_none() {
                        body = Some(val);
                    } else {
                        let name = core::mem::take(&mut arms[arm_idx].name);
                        let pattern = core::mem::replace(
                            &mut arms[arm_idx].pattern,
                            Spanned::new(Pattern::Wildcard, span.clone()),
                        );
                        done_arms.push(RestartArm {
                            name,
                            pattern,
                            body: val,
                        });
                        arm_idx += 1;
                    }
                    if arm_idx < arms.len() {
                        let next_body = core::mem::replace(
                            &mut arms[arm_idx].body,
                            Spanned::new(AST::Base(Base::Wildcard), span.clone()),
                        );
                        stack.push(Frame::Restart {
                            span,
                            body,
                            arms,
                            arm_idx,
                            done_arms,
                        });
                        cur = Some(next_body);
                    } else {
                        ready = Some(Spanned::new(
                            CST::Base(Base::Restart {
                                body: Box::new(body.unwrap()),
                                arms: done_arms,
                            }),
                            span,
                        ));
                    }
                }
                Frame::Handle {
                    span,
                    stage,
                    mut body,
                    mut arms,
                    cap_binding,
                    mut cur_kind,
                    mut cur_guard,
                    mut done_arms,
                } => {
                    let mut enter_guard_or_body: Option<usize> = None;
                    let mut next_arm_idx: Option<usize> = None;
                    match stage {
                        HandleStage::Body => {
                            body = Some(val);
                            next_arm_idx = Some(0);
                        }
                        HandleStage::Effect(idx) => {
                            cur_kind = Some(HandleArmKind::Effect(val));
                            enter_guard_or_body = Some(idx);
                        }
                        HandleStage::Guard(idx) => {
                            cur_guard = Some(val);
                            let ab = core::mem::replace(
                                &mut arms[idx].body,
                                Spanned::new(AST::Base(Base::Wildcard), span.clone()),
                            );
                            stack.push(Frame::Handle {
                                span,
                                stage: HandleStage::ArmBody(idx),
                                body,
                                arms,
                                cap_binding,
                                cur_kind,
                                cur_guard,
                                done_arms,
                            });
                            cur = Some(ab);
                            continue;
                        }
                        HandleStage::ArmBody(idx) => {
                            let pat = core::mem::replace(
                                &mut arms[idx].pattern,
                                Spanned::new(Pattern::Wildcard, span.clone()),
                            );
                            done_arms.push(HandleArm {
                                kind: cur_kind.take().unwrap(),
                                pattern: pat,
                                guard: cur_guard.take(),
                                body: val,
                            });
                            next_arm_idx = Some(idx + 1);
                        }
                    }
                    if let Some(idx) = next_arm_idx {
                        if idx < arms.len() {
                            let arm_kind = core::mem::replace(
                                &mut arms[idx].kind,
                                HandleArmKind::Raise,
                            );
                            match arm_kind {
                                HandleArmKind::Effect(eff_ast) => {
                                    stack.push(Frame::Handle {
                                        span,
                                        stage: HandleStage::Effect(idx),
                                        body,
                                        arms,
                                        cap_binding,
                                        cur_kind,
                                        cur_guard,
                                        done_arms,
                                    });
                                    cur = Some(eff_ast);
                                    continue;
                                }
                                HandleArmKind::Raise => {
                                    cur_kind = Some(HandleArmKind::Raise);
                                    enter_guard_or_body = Some(idx);
                                }
                                HandleArmKind::Warn => {
                                    cur_kind = Some(HandleArmKind::Warn);
                                    enter_guard_or_body = Some(idx);
                                }
                            }
                        } else {
                            ready = Some(Spanned::new(
                                CST::Base(Base::Handle {
                                    body: Box::new(body.unwrap()),
                                    arms: done_arms,
                                    cap_binding,
                                }),
                                span,
                            ));
                            continue;
                        }
                    }
                    if let Some(idx) = enter_guard_or_body {
                        let (next_stage, next_expr) = if let Some(g) = arms[idx].guard.take() {
                            (HandleStage::Guard(idx), g)
                        } else {
                            let ab = core::mem::replace(
                                &mut arms[idx].body,
                                Spanned::new(AST::Base(Base::Wildcard), span.clone()),
                            );
                            (HandleStage::ArmBody(idx), ab)
                        };
                        stack.push(Frame::Handle {
                            span,
                            stage: next_stage,
                            body,
                            arms,
                            cap_binding,
                            cur_kind,
                            cur_guard,
                            done_arms,
                        });
                        cur = Some(next_expr);
                    }
                }
            }
        }
    }
}
