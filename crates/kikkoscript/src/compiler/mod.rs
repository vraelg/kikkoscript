//! Multi-pass KikkoScript compiler pipeline.
//!
//! Coordinates lexing, token-tree reading, hygienic macro expansion, Pratt
//! parsing, desugaring, lexical hoisting, Hybrid-B static type/effect
//! checking, trait and contract elaboration, uncurrying, vaporization,
//! peephole optimization, and verified bytecode generation.

pub(crate) mod lex;
pub(crate) use lex::Lexer;

pub(crate) mod read;
pub(crate) use read::Reader;

pub(crate) mod expand;
pub(crate) use expand::{Expander, MacroModule};

pub(crate) mod parse;
pub(crate) use parse::Parser;

pub(crate) mod desugar;
pub(crate) use desugar::Desugarer;

pub(crate) mod hoist;
pub(crate) use hoist::{HoistMeta, Hoister};

pub(crate) mod exhaust;
pub(crate) mod interface;
pub(crate) mod separate;
pub(crate) mod unify;
pub(crate) use unify::Unifier;

pub(crate) mod elaborate;

pub(crate) mod peephole;
pub(crate) mod uncurry;

pub(crate) mod vaporize;

pub(crate) mod compile;
pub(crate) use compile::Compiler;

pub(crate) mod syntax;
pub(crate) use syntax::Syntax;

use crate::{
    common::{lambda::Lambda, InferredType, Lit, Module, Source, Span, Spanned},
    compat::*,
    construct::{
        scope::Scope,
        symbol::SharedSymbol,
        token::{TokenTree, Tokens},
        tree::{Base, Pattern, AST, CST, SST},
    },
};

pub(crate) fn lex(source: Arc<Source>) -> Result<Spanned<Tokens>, Syntax> {
    Lexer::lex(source)
}

pub(crate) fn read(source: Arc<Source>) -> Result<Spanned<TokenTree>, Syntax> {
    let tokens = lex(source)?;
    Reader::read(tokens)
}

pub(crate) fn expand(source: Arc<Source>) -> Result<Spanned<TokenTree>, Syntax> {
    let token_tree = read(source)?;
    Expander::expand(token_tree)
}

pub(crate) fn parse(
    source: Arc<Source>,
) -> Result<(Spanned<AST>, HashMap<String, SharedSymbol>), Syntax> {
    let token_tree = expand(source)?;
    Parser::parse(token_tree)
}

pub(crate) fn compile_sst(sst: Spanned<SST>, scope: Scope) -> Result<Arc<Lambda>, Syntax> {
    Compiler::compile(sst, scope)
}

fn pat_contains_decimal<S>(pat: &Pattern<S>) -> bool {
    match pat {
        Pattern::Lit(Lit::Decimal(_)) => true,
        Pattern::Wildcard | Pattern::Symbol(_) | Pattern::Lit(_) => false,
        Pattern::Label(_, inner) | Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
            pat_contains_decimal(&inner.item)
        }
        Pattern::Tuple(xs) => xs.iter().any(|x| pat_contains_decimal(&x.item)),
        Pattern::List { head, rest } => {
            head.iter().any(|x| pat_contains_decimal(&x.item))
                || rest.as_ref().is_some_and(|r| pat_contains_decimal(&r.item))
        }
        Pattern::Record { fields, .. } => {
            fields.iter().any(|(_, p)| pat_contains_decimal(&p.item))
        }
        Pattern::Or(alts) => alts.iter().any(|a| pat_contains_decimal(&a.item)),
    }
}

fn sst_contains_decimal(sst: &SST) -> bool {
    match sst {
        SST::Base(base) => match base {
            Base::Lit(Lit::Decimal(_)) => true,
            Base::Lit(_) | Base::Wildcard | Base::Symbol(_) | Base::Builtin(_) | Base::Effect(_, _) | Base::EffectAlias(_, _) | Base::Trait(_) => false,
            Base::TypeDecl(td) => match &td.body {
                crate::construct::tree::TypeDeclBody::Contract { predicate, .. } => {
                    sst_contains_decimal(&predicate.item)
                }
                crate::construct::tree::TypeDeclBody::Record {
                    contract: Some(c), ..
                } => sst_contains_decimal(&c.predicate.item),
                _ => false,
            },
            Base::Label(_, _) | Base::Use(_) | Base::Pub(_) | Base::TypeUse(_) => false,
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => xs.iter().any(|x| sst_contains_decimal(&x.item)),
            Base::Record(fs) | Base::NominalRecord(_, fs) => fs.iter().any(|(_, v)| sst_contains_decimal(&v.item)),
            Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => sst_contains_decimal(&b.item) || fs.iter().any(|(_, v)| sst_contains_decimal(&v.item)),
            Base::Field(r, _) | Base::UnaryOp(_, r) | Base::Module(r, _) | Base::Raise(r) | Base::Warn(r) | Base::Defer(r) | Base::TypeAscribe(r, _) => sst_contains_decimal(&r.item),
            Base::Assign(p, rhs) | Base::DeclareMut(p, rhs) | Base::MutAssign(p, rhs) => pat_contains_decimal(&p.item) || sst_contains_decimal(&rhs.item),
            Base::BinOp(_, l, r) | Base::Call(l, r) => sst_contains_decimal(&l.item) || sst_contains_decimal(&r.item),
            Base::If(c, t, e) => sst_contains_decimal(&c.item) || sst_contains_decimal(&t.item) || sst_contains_decimal(&e.item),
            Base::Match(s, arms) => sst_contains_decimal(&s.item) || arms.iter().any(|a| pat_contains_decimal(&a.pattern.item) || a.guard.as_ref().is_some_and(|g| sst_contains_decimal(&g.item)) || sst_contains_decimal(&a.body.item)),
            Base::Handle { body, arms, .. } => sst_contains_decimal(&body.item) || arms.iter().any(|a| {
                matches!(&a.kind, crate::construct::tree::HandleArmKind::Effect(e) if sst_contains_decimal(&e.item))
                    || a.guard.as_ref().is_some_and(|g| sst_contains_decimal(&g.item))
                    || sst_contains_decimal(&a.body.item)
            }),
            Base::Restart { body, arms } => sst_contains_decimal(&body.item) || arms.iter().any(|a| sst_contains_decimal(&a.body.item)),
            Base::Impl(decl) => decl.methods.iter().any(|(_, _, v)| sst_contains_decimal(&v.item)),
        },
        SST::ScopedLambda(l) => pat_contains_decimal(&l.arg.item) || sst_contains_decimal(&l.body.item),
        SST::ScopedModule(m) => sst_contains_decimal(&m.body.item),
        SST::ScopedHandle(h) => {
            sst_contains_decimal(&h.body.item)
                || h.arms.iter().any(|a| {
                    pat_contains_decimal(&a.pattern.item)
                        || matches!(&a.matcher, crate::construct::tree::HandleArmMatch::Effect(e) if sst_contains_decimal(&e.item))
                        || a.guard.as_ref().is_some_and(|g| sst_contains_decimal(&g.item))
                        || sst_contains_decimal(&a.body.item)
                })
        }
        SST::ScopedRestart(r) => {
            sst_contains_decimal(&r.body.item)
                || r.arms
                    .iter()
                    .any(|a| pat_contains_decimal(&a.pattern.item) || sst_contains_decimal(&a.body.item))
        }
        SST::ScopedDefer(d) => sst_contains_decimal(&d.body.item),
    }
}

pub(crate) fn sst_contains_trait_or_impl(sst: &SST) -> bool {
    match sst {
        SST::Base(base) => match base {
            Base::Trait(_) | Base::Impl(_) => true,
            Base::TypeDecl(td) => {
                td.is_opaque
                    || matches!(
                        td.body,
                        crate::construct::tree::TypeDeclBody::Contract { .. }
                            | crate::construct::tree::TypeDeclBody::Record {
                                contract: Some(_),
                                ..
                            }
                    )
            }
            Base::Lit(_)
            | Base::Wildcard
            | Base::Symbol(_)
            | Base::Builtin(_)
            | Base::Effect(_, _)
            | Base::EffectAlias(_, _)
            | Base::Label(_, _)
            | Base::Use(_)
            | Base::Pub(_)
            | Base::TypeUse(_) => false,
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                xs.iter().any(|x| sst_contains_trait_or_impl(&x.item))
            }
            Base::Record(fs) | Base::NominalRecord(_, fs) => {
                fs.iter().any(|(_, v)| sst_contains_trait_or_impl(&v.item))
            }
            Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                sst_contains_trait_or_impl(&b.item)
                    || fs.iter().any(|(_, v)| sst_contains_trait_or_impl(&v.item))
            }
            Base::Field(r, _)
            | Base::UnaryOp(_, r)
            | Base::Module(r, _)
            | Base::Raise(r)
            | Base::Warn(r)
            | Base::Defer(r)
            | Base::TypeAscribe(r, _)
            | Base::Assign(_, r)
            | Base::DeclareMut(_, r)
            | Base::MutAssign(_, r) => sst_contains_trait_or_impl(&r.item),
            Base::BinOp(_, l, r) | Base::Call(l, r) => {
                sst_contains_trait_or_impl(&l.item) || sst_contains_trait_or_impl(&r.item)
            }
            Base::If(c, t, e) => {
                sst_contains_trait_or_impl(&c.item)
                    || sst_contains_trait_or_impl(&t.item)
                    || sst_contains_trait_or_impl(&e.item)
            }
            Base::Match(s, arms) => {
                sst_contains_trait_or_impl(&s.item)
                    || arms.iter().any(|a| {
                        a.guard
                            .as_ref()
                            .is_some_and(|g| sst_contains_trait_or_impl(&g.item))
                            || sst_contains_trait_or_impl(&a.body.item)
                    })
            }
            Base::Handle { body, arms, .. } => {
                sst_contains_trait_or_impl(&body.item)
                    || arms.iter().any(|a| {
                        matches!(&a.kind, crate::construct::tree::HandleArmKind::Effect(e) if sst_contains_trait_or_impl(&e.item))
                            || a.guard
                                .as_ref()
                                .is_some_and(|g| sst_contains_trait_or_impl(&g.item))
                            || sst_contains_trait_or_impl(&a.body.item)
                    })
            }
            Base::Restart { body, arms } => {
                sst_contains_trait_or_impl(&body.item)
                    || arms.iter().any(|a| sst_contains_trait_or_impl(&a.body.item))
            }
        },
        SST::ScopedLambda(l) | SST::ScopedDefer(l) => sst_contains_trait_or_impl(&l.body.item),
        SST::ScopedModule(m) => sst_contains_trait_or_impl(&m.body.item),
        SST::ScopedHandle(h) => {
            sst_contains_trait_or_impl(&h.body.item)
                || h.arms.iter().any(|a| {
                    matches!(&a.matcher, crate::construct::tree::HandleArmMatch::Effect(e) if sst_contains_trait_or_impl(&e.item))
                        || a.guard
                            .as_ref()
                            .is_some_and(|g| sst_contains_trait_or_impl(&g.item))
                        || sst_contains_trait_or_impl(&a.body.item)
                })
        }
        SST::ScopedRestart(r) => {
            sst_contains_trait_or_impl(&r.body.item)
                || r.arms.iter().any(|a| sst_contains_trait_or_impl(&a.body.item))
        }
    }
}

// TODO: convert symbols to type alias somewhere
pub fn compile_cst(
    cst: Spanned<CST>,
    symbols: HashMap<String, SharedSymbol>,
) -> Result<Arc<Lambda>, Syntax> {
    let (sst, scope, meta) = Hoister::hoist_with_meta(cst, symbols)?;
    if sst_contains_trait_or_impl(&sst.item) {
        let (_inferred, float_spans, mut trait_plan, mut next_sym) =
            Unifier::check_with_global_tys_and_resolutions(&sst, &meta, &BTreeMap::new())?;
        let (sst, scope) = elaborate::elaborate_traits(sst, scope, &mut trait_plan, &mut next_sym);
        let field_slots = Arc::new(trait_plan.field_slots);
        Compiler::compile_with_hints(sst, scope, Arc::new(float_spans), field_slots)
    } else if sst_contains_decimal(&sst.item) {
        let float_spans = Unifier::resolve_decimal_float_spans(&sst, &meta);
        Compiler::compile_with_float_spans(sst, scope, Arc::new(float_spans))
    } else {
        compile_sst(sst, scope)
    }
}

pub fn compile_ast(
    ast: Spanned<AST>,
    symbols: HashMap<String, SharedSymbol>,
) -> Result<Arc<Lambda>, Syntax> {
    let cst = Desugarer::desugar(ast)?;
    compile_cst(cst, symbols)
}

/// Compiles a REPL [`Session`](crate::Session) wrapper lambda from its body
/// statements and desired export field names.
///
/// When the wrapper contains static `trait` or `impl` declarations, first runs
/// `Unifier` on the statements without the trailing export record to identify
/// any newly generalized constrained polymorphic bindings (which cannot be
/// instantiated monomorphically in the untyped export record), excludes them
/// from the runtime export record, and returns their names so `Session`
/// persists their declarations across prompts.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compile_session_wrapper(
    mut wrapper_stmts: Vec<Spanned<AST>>,
    export_names: Vec<String>,
    env_sym: SharedSymbol,
    res_sym: SharedSymbol,
    user_span: Span,
    mut symbols: HashMap<String, SharedSymbol>,
    global_tys: &BTreeMap<String, crate::common::Ty>,
    env_schemes: &HashMap<String, crate::common::Scheme>,
    env_module_schemes: &HashMap<String, unify::SessionModuleSchemes>,
    env_std_bundle: Option<&interface::ModuleInterface>,
    float_spans: Option<Arc<HashSet<crate::common::SpanKey>>>,
    force_typecheck: bool,
) -> Result<(Arc<Lambda>, Vec<String>, unify::SessionExtractedSchemes), Syntax> {
    let build_lambda = |mut stmts: Vec<Spanned<AST>>,
                        exports: &[String],
                        syms: &mut HashMap<String, SharedSymbol>| {
        let mut export_fields = Vec::with_capacity(exports.len());
        for name in exports {
            let sym = intern_shared(syms, name);
            export_fields.push((
                name.clone(),
                Spanned::new(AST::Base(Base::Symbol(sym)), user_span.clone()),
            ));
        }
        let out_tuple = Spanned::new(
            AST::Base(Base::Tuple(vec![
                Spanned::new(AST::Base(Base::Symbol(res_sym)), user_span.clone()),
                Spanned::new(AST::Base(Base::Record(export_fields)), user_span.clone()),
            ])),
            user_span.clone(),
        );
        stmts.push(out_tuple);
        let wrapper_body = Spanned::new(AST::Base(Base::Block(stmts)), user_span.clone());
        Spanned::new(
            AST::Lambda(crate::construct::tree::Lambda::new(
                Spanned::new(Pattern::Symbol(env_sym), user_span.clone()),
                wrapper_body,
            )),
            user_span.clone(),
        )
    };

    let has_traits = force_typecheck
        || wrapper_stmts
            .iter()
            .any(|s| ast_contains_trait_or_impl(&s.item));
    if !has_traits {
        let wrapper_lambda = build_lambda(wrapper_stmts, &export_names, &mut symbols);
        let cst = Desugarer::desugar(wrapper_lambda)?;
        let (sst, scope, meta) = Hoister::hoist_with_meta(cst, symbols)?;
        if let Some(spans) = float_spans {
            return Ok((
                Compiler::compile_with_float_spans(sst, scope, spans)?,
                Vec::new(),
                unify::SessionExtractedSchemes::default(),
            ));
        } else if sst_contains_decimal(&sst.item) {
            let resolved = Unifier::resolve_decimal_float_spans(&sst, &meta);
            return Ok((
                Compiler::compile_with_float_spans(sst, scope, Arc::new(resolved))?,
                Vec::new(),
                unify::SessionExtractedSchemes::default(),
            ));
        } else {
            return Ok((
                compile_sst(sst, scope)?,
                Vec::new(),
                unify::SessionExtractedSchemes::default(),
            ));
        }
    }

    // Pass 1: type-check statements without the trailing export record so
    // constrained polymorphic bindings (e.g. `shout: (Describe a => a -> String)`)
    // generalize cleanly instead of being instantiated ambiguously at export,
    // and extract closed function/module schemes (including `escape_sink_*`
    // annotations) to persist across REPL turns (`R20-B-C1`).
    let mut check_stmts = wrapper_stmts.clone();
    check_stmts.push(Spanned::new(
        AST::Base(Base::Symbol(res_sym)),
        user_span.clone(),
    ));
    let check_lambda = Spanned::new(
        AST::Lambda(crate::construct::tree::Lambda::new(
            Spanned::new(Pattern::Symbol(env_sym), user_span.clone()),
            Spanned::new(AST::Base(Base::Block(check_stmts)), user_span.clone()),
        )),
        user_span.clone(),
    );
    let check_cst = Desugarer::desugar(check_lambda)?;
    let (check_sst, _check_scope, check_meta) =
        Hoister::hoist_with_meta(check_cst, symbols.clone())?;
    let (_inferred, _floats, check_plan, _next, extracted_schemes) =
        Unifier::check_session_with_env_schemes(
            &check_sst,
            &check_meta,
            global_tys,
            "__repl_env",
            env_schemes,
            env_module_schemes,
            env_std_bundle,
            Some(&export_names),
        )?;

    let constrained_set: HashSet<String> = check_plan
        .constrained_syms
        .iter()
        .chain(check_plan.fn_dict_params.keys())
        .filter_map(|sym| check_meta.symbol_names.get(sym).cloned())
        .collect();
    let constrained_names: Vec<String> = check_plan
        .fn_dict_params
        .keys()
        .filter_map(|sym| check_meta.symbol_names.get(sym).cloned())
        .collect();

    // Pass 2: build the final wrapper excluding constrained polymorphic functions
    // from the runtime export record (Session persists them via `decl_sources`).
    let filtered_exports: Vec<String> = export_names
        .into_iter()
        .filter(|name| !constrained_set.contains(name))
        .collect();
    let final_lambda = build_lambda(
        core::mem::take(&mut wrapper_stmts),
        &filtered_exports,
        &mut symbols,
    );
    let final_cst = Desugarer::desugar(final_lambda)?;
    let (final_sst, final_scope, final_meta) = Hoister::hoist_with_meta(final_cst, symbols)?;
    let (_inferred, resolved_floats, mut trait_plan, mut next_sym, _) =
        Unifier::check_session_with_env_schemes(
            &final_sst,
            &final_meta,
            global_tys,
            "__repl_env",
            env_schemes,
            env_module_schemes,
            env_std_bundle,
            None,
        )?;
    let mut combined = float_spans.map(|s| (*s).clone()).unwrap_or_default();
    combined.extend(resolved_floats);
    let (final_sst, final_scope) =
        elaborate::elaborate_traits(final_sst, final_scope, &mut trait_plan, &mut next_sym);
    let field_slots = Arc::new(trait_plan.field_slots);
    let lambda = Compiler::compile_with_hints(
        final_sst,
        final_scope,
        Arc::new(combined),
        field_slots,
    )?;
    Ok((lambda, constrained_names, extracted_schemes))
}

/// Iteratively checks whether `ast` contains any `trait`, `impl`, `opaque`, or
/// contract declaration without consuming native call stack frames (`R19-A-C1`).
pub(crate) fn ast_contains_trait_or_impl(ast: &AST) -> bool {
    let mut stack: Vec<&AST> = vec![ast];
    while let Some(cur) = stack.pop() {
        match cur {
            AST::Base(base) => match base {
                Base::Trait(_) | Base::Impl(_) => return true,
                Base::TypeDecl(td) => {
                    if td.is_opaque
                        || matches!(
                            td.body,
                            crate::construct::tree::TypeDeclBody::Contract { .. }
                                | crate::construct::tree::TypeDeclBody::Record {
                                    contract: Some(_),
                                    ..
                                }
                        )
                    {
                        return true;
                    }
                }
                Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                    for x in xs {
                        stack.push(&x.item);
                    }
                }
                Base::Record(fs) | Base::NominalRecord(_, fs) => {
                    for (_, v) in fs {
                        stack.push(&v.item);
                    }
                }
                Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                    stack.push(&b.item);
                    for (_, v) in fs {
                        stack.push(&v.item);
                    }
                }
                Base::Field(e, _)
                | Base::UnaryOp(_, e)
                | Base::Module(e, _)
                | Base::Raise(e)
                | Base::Warn(e)
                | Base::Defer(e)
                | Base::TypeAscribe(e, _)
                | Base::Assign(_, e)
                | Base::DeclareMut(_, e)
                | Base::MutAssign(_, e) => stack.push(&e.item),
                Base::Call(a, b) | Base::BinOp(_, a, b) => {
                    stack.push(&a.item);
                    stack.push(&b.item);
                }
                Base::If(c, t, e) => {
                    stack.push(&c.item);
                    stack.push(&t.item);
                    stack.push(&e.item);
                }
                Base::Match(s, arms) => {
                    stack.push(&s.item);
                    for a in arms {
                        if let Some(g) = &a.guard {
                            stack.push(&g.item);
                        }
                        stack.push(&a.body.item);
                    }
                }
                Base::Handle { body, arms, .. } => {
                    stack.push(&body.item);
                    for a in arms {
                        if let crate::construct::tree::HandleArmKind::Effect(eff) = &a.kind {
                            stack.push(&eff.item);
                        }
                        if let Some(g) = &a.guard {
                            stack.push(&g.item);
                        }
                        stack.push(&a.body.item);
                    }
                }
                Base::Restart { body, arms } => {
                    stack.push(&body.item);
                    for a in arms {
                        stack.push(&a.body.item);
                    }
                }
                Base::Lit(_)
                | Base::Wildcard
                | Base::Symbol(_)
                | Base::Label(_, _)
                | Base::Effect(_, _)
                | Base::EffectAlias(_, _)
                | Base::Builtin(_)
                | Base::Use(_)
                | Base::Pub(_)
                | Base::TypeUse(_) => {}
            },
            AST::Lambda(l) => stack.push(&l.body.item),
            AST::Sugar(s) => match s {
                crate::construct::tree::Sugar::Form(xs)
                | crate::construct::tree::Sugar::TypeUnion(xs)
                | crate::construct::tree::Sugar::PatternOr(xs)
                | crate::construct::tree::Sugar::TypeIntersection(xs)
                | crate::construct::tree::Sugar::TypeApp(_, xs) => {
                    for x in xs {
                        stack.push(&x.item);
                    }
                }
                crate::construct::tree::Sugar::Group(e)
                | crate::construct::tree::Sugar::TypeNot(e) => stack.push(&e.item),
                crate::construct::tree::Sugar::Spread(opt) => {
                    if let Some(e) = opt.as_deref() {
                        stack.push(&e.item);
                    }
                }
                crate::construct::tree::Sugar::OpenRecord(fs)
                | crate::construct::tree::Sugar::NominalOpenRecord(_, fs) => {
                    for (_, v) in fs {
                        stack.push(&v.item);
                    }
                }
                crate::construct::tree::Sugar::Arrow(a, b)
                | crate::construct::tree::Sugar::TypeConstrained(a, b)
                | crate::construct::tree::Sugar::TypeHasFields(a, b)
                | crate::construct::tree::Sugar::Is(a, b)
                | crate::construct::tree::Sugar::As(a, b)
                | crate::construct::tree::Sugar::Comp(a, b) => {
                    stack.push(&a.item);
                    stack.push(&b.item);
                }
                crate::construct::tree::Sugar::Keyword(_)
                | crate::construct::tree::Sugar::EffectRow(_)
                | crate::construct::tree::Sugar::TypeReduce(_) => {}
            },
        }
    }
    false
}

/// Iteratively checks whether `ast` contains any local effect declaration,
/// `raise`, `warn`, `handle`, or `restart` expression so bare `Session::new()`
/// prompts still run full static escape-sink checking (`R20-B-C1`).
pub(crate) fn ast_contains_effect_or_signal(ast: &AST) -> bool {
    let mut stack: Vec<&AST> = vec![ast];
    while let Some(cur) = stack.pop() {
        match cur {
            AST::Base(base) => match base {
                Base::Effect(_, _)
                | Base::EffectAlias(_, _)
                | Base::Raise(_)
                | Base::Warn(_)
                | Base::Handle { .. }
                | Base::Restart { .. } => return true,
                Base::List(xs) | Base::Tuple(xs) | Base::Block(xs) => {
                    for x in xs {
                        stack.push(&x.item);
                    }
                }
                Base::Record(fs) | Base::NominalRecord(_, fs) => {
                    for (_, v) in fs {
                        stack.push(&v.item);
                    }
                }
                Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                    stack.push(&b.item);
                    for (_, v) in fs {
                        stack.push(&v.item);
                    }
                }
                Base::Field(e, _)
                | Base::UnaryOp(_, e)
                | Base::Module(e, _)
                | Base::Defer(e)
                | Base::TypeAscribe(e, _)
                | Base::Assign(_, e)
                | Base::DeclareMut(_, e)
                | Base::MutAssign(_, e) => stack.push(&e.item),
                Base::Call(a, b) | Base::BinOp(_, a, b) => {
                    stack.push(&a.item);
                    stack.push(&b.item);
                }
                Base::If(c, t, e) => {
                    stack.push(&c.item);
                    stack.push(&t.item);
                    stack.push(&e.item);
                }
                Base::Match(s, arms) => {
                    stack.push(&s.item);
                    for a in arms {
                        if let Some(g) = &a.guard {
                            stack.push(&g.item);
                        }
                        stack.push(&a.body.item);
                    }
                }
                Base::Impl(imp) => {
                    for (_, _, e) in &imp.methods {
                        stack.push(&e.item);
                    }
                }
                Base::Trait(_)
                | Base::TypeDecl(_)
                | Base::Lit(_)
                | Base::Wildcard
                | Base::Symbol(_)
                | Base::Label(_, _)
                | Base::Builtin(_)
                | Base::Use(_)
                | Base::Pub(_)
                | Base::TypeUse(_) => {}
            },
            AST::Lambda(l) => stack.push(&l.body.item),
            AST::Sugar(s) => match s {
                crate::construct::tree::Sugar::Form(xs)
                | crate::construct::tree::Sugar::TypeUnion(xs)
                | crate::construct::tree::Sugar::PatternOr(xs)
                | crate::construct::tree::Sugar::TypeIntersection(xs)
                | crate::construct::tree::Sugar::TypeApp(_, xs) => {
                    for x in xs {
                        stack.push(&x.item);
                    }
                }
                crate::construct::tree::Sugar::Group(e)
                | crate::construct::tree::Sugar::TypeNot(e) => stack.push(&e.item),
                crate::construct::tree::Sugar::Spread(opt) => {
                    if let Some(e) = opt.as_deref() {
                        stack.push(&e.item);
                    }
                }
                crate::construct::tree::Sugar::OpenRecord(fs)
                | crate::construct::tree::Sugar::NominalOpenRecord(_, fs) => {
                    for (_, v) in fs {
                        stack.push(&v.item);
                    }
                }
                crate::construct::tree::Sugar::Arrow(a, b)
                | crate::construct::tree::Sugar::TypeConstrained(a, b)
                | crate::construct::tree::Sugar::TypeHasFields(a, b)
                | crate::construct::tree::Sugar::Is(a, b)
                | crate::construct::tree::Sugar::As(a, b)
                | crate::construct::tree::Sugar::Comp(a, b) => {
                    stack.push(&a.item);
                    stack.push(&b.item);
                }
                crate::construct::tree::Sugar::Keyword(_)
                | crate::construct::tree::Sugar::EffectRow(_)
                | crate::construct::tree::Sugar::TypeReduce(_) => {}
            },
        }
    }
    false
}

/// Runs desugaring, hoisting, and KikkoScript's canonical Hybrid B type
/// checker (strict Hindley-Milner + Leijen Scoped Labels + Koka Effect Rows +
/// explicit opt-in `(A | B)` unions + flow-sensitive occurrence typing).
pub fn typecheck_ast(
    ast: Spanned<AST>,
    symbols: HashMap<String, SharedSymbol>,
) -> Result<InferredType, Syntax> {
    let cst = Desugarer::desugar(ast)?;
    let (sst, _scope, meta) = Hoister::hoist_with_meta(cst, symbols)?;
    Unifier::check(&sst, &meta)
}

/// Runs static type & effect inference before compiling an [`AST`] into
/// verified bytecode.
pub fn compile_ast_checked(
    ast: Spanned<AST>,
    symbols: HashMap<String, SharedSymbol>,
) -> Result<(Arc<Lambda>, InferredType), Syntax> {
    compile_ast_checked_with_globals(ast, symbols, &BTreeMap::new())
}

/// Runs static type & effect inference with statically typed host globals
/// before compiling an [`AST`] into verified bytecode.
pub fn compile_ast_checked_with_globals(
    ast: Spanned<AST>,
    symbols: HashMap<String, SharedSymbol>,
    global_tys: &BTreeMap<String, crate::common::Ty>,
) -> Result<(Arc<Lambda>, InferredType), Syntax> {
    compile_ast_checked_with_globals_and_effects(ast, symbols, global_tys, &BTreeMap::new())
}

/// Runs static type & effect inference with statically typed host globals and
/// host effect handler signatures before compiling an [`AST`] into verified
/// bytecode.
pub fn compile_ast_checked_with_globals_and_effects(
    ast: Spanned<AST>,
    symbols: HashMap<String, SharedSymbol>,
    global_tys: &BTreeMap<String, crate::common::Ty>,
    host_effect_sigs: &BTreeMap<String, (crate::common::Ty, crate::common::Ty)>,
) -> Result<(Arc<Lambda>, InferredType), Syntax> {
    let cst = Desugarer::desugar(ast)?;
    let (sst, scope, meta) = Hoister::hoist_with_meta(cst, symbols)?;
    let (inferred, float_spans, mut trait_plan, mut next_sym) =
        Unifier::check_with_globals_effects_and_env_schemes(
            &sst,
            &meta,
            global_tys,
            host_effect_sigs,
            None,
        )?;
    let (sst, scope) = if !trait_plan.is_empty() || sst_contains_trait_or_impl(&sst.item) {
        elaborate::elaborate_traits(sst, scope, &mut trait_plan, &mut next_sym)
    } else {
        (sst, scope)
    };
    let field_slots = Arc::new(trait_plan.field_slots);
    let lambda = Compiler::compile_with_hints(sst, scope, Arc::new(float_spans), field_slots)?;
    Ok((lambda, inferred))
}

/// Infers and verifies the static type and residual effects of `source`.
pub fn typecheck_source(source: Arc<Source>) -> Result<InferredType, Syntax> {
    let (ast, symbols) = parse(source)?;
    typecheck_ast(ast, symbols)
}

/// Type-checks and compiles `source` into bytecode.
pub fn compile_source_checked(source: Arc<Source>) -> Result<(Arc<Lambda>, InferredType), Syntax> {
    let (ast, symbols) = parse(source)?;
    compile_ast_checked(ast, symbols)
}

/// Infers and verifies the static type and residual effects of a multi-file
/// [`Module`] tree.
pub fn typecheck_module_tree(module: &Module) -> Result<InferredType, Syntax> {
    let mut symbols = HashMap::new();
    let (ast, _) = build_module_block(module, &MacroModule::default(), &mut symbols)?;
    typecheck_ast(ast, symbols)
}

/// Type-checks and compiles a multi-file [`Module`] tree into bytecode.
pub fn compile_module_tree_checked(
    module: &Module,
) -> Result<(Arc<Lambda>, InferredType), Syntax> {
    let mut symbols = HashMap::new();
    let (ast, _) = build_module_block(module, &MacroModule::default(), &mut symbols)?;
    compile_ast_checked(ast, symbols)
}

pub fn compile_token_tree(token_tree: Spanned<TokenTree>) -> Result<Arc<Lambda>, Syntax> {
    let (ast, symbols) = Parser::parse(token_tree)?;
    compile_ast(ast, symbols)
}

pub fn compile_tokens(tokens: Spanned<Tokens>) -> Result<Arc<Lambda>, Syntax> {
    let token_tree = Reader::read(tokens)?;
    let expanded = Expander::expand(token_tree)?;
    compile_token_tree(expanded)
}

pub fn compile_source(source: Arc<Source>) -> Result<Arc<Lambda>, Syntax> {
    let tokens = Lexer::lex(source)?;
    compile_tokens(tokens)
}

/// Compiles a multi-file [`Module`] tree (such as a package loaded via
/// [`Module::new_from_dir`]) into a single executable [`Lambda`].
///
/// Each child file (`foo.kk`) or subdirectory (`bar/main.kk`) is parsed with
/// its own [`Source`] so error spans point to the exact origin file, lowered
/// into a lexical `<name> = mod { ... }` binding, and topologically ordered
/// according to top-level `use` dependencies so sibling modules initialize
/// before their consumers.
pub fn compile_module_tree(module: &Module) -> Result<Arc<Lambda>, Syntax> {
    compile_module_tree_with_macros(module, &MacroModule::default())
}

/// Compiles a multi-file [`Module`] tree with an optional initial
/// [`MacroModule`] environment (e.g. from the standard prelude).
pub fn compile_module_tree_with_macros(
    module: &Module,
    initial_macros: &MacroModule,
) -> Result<Arc<Lambda>, Syntax> {
    let mut symbols = HashMap::new();
    let (ast, _) = build_module_block(module, initial_macros, &mut symbols)?;
    compile_ast(ast, symbols)
}

fn intern_shared(symbols: &mut HashMap<String, SharedSymbol>, name: &str) -> SharedSymbol {
    if let Some(sym) = symbols.get(name) {
        *sym
    } else {
        let sym = SharedSymbol(symbols.len());
        symbols.insert(name.to_owned(), sym);
        sym
    }
}

pub(crate) fn hidden_mod_name(name: &str) -> String {
    format!("{}#mod", name)
}

/// Collects top-level `use <root>...` and `@pub use <root>...` references
/// directly from a `TokenTree` so sibling modules can be topologically sorted
/// *before* macro expansion (allowing a module to expand macros imported from
/// a sibling `.kk` file).
fn collect_top_level_uses_from_tree(tree: &Spanned<TokenTree>) -> Vec<(String, Span)> {
    let mut uses = Vec::new();
    if let TokenTree::Block(lines) = &tree.item {
        for line in lines {
            if line.item.len() >= 2
                && matches!(&line.item[0].item, TokenTree::Iden(s) if s == "use")
            {
                if let TokenTree::Iden(root) | TokenTree::Label(root) = &line.item[1].item {
                    uses.push((root.clone(), line.span.clone()));
                }
            } else if line.item.len() >= 4
                && matches!(&line.item[0].item, TokenTree::Op(op, _) if op == "@")
                && matches!(&line.item[1].item, TokenTree::Iden(s) if s == "pub")
                && matches!(&line.item[2].item, TokenTree::Iden(s) if s == "use")
            {
                if let TokenTree::Iden(root) | TokenTree::Label(root) = &line.item[3].item {
                    uses.push((root.clone(), line.span.clone()));
                }
            }
        }
    }
    uses
}

/// Collects top-level `use` / `@pub use` roots from `tree` and transitively
/// from all nested child modules of `module` so `src/`-rooted imports inside
/// nested directories (`src/net/http.kk` importing `src/config.kk`) are
/// topologically ordered before their consumers.
fn collect_module_tree_uses(
    module: &Module,
    tree: &Spanned<TokenTree>,
    out: &mut Vec<(String, Span)>,
) {
    out.extend(collect_top_level_uses_from_tree(tree));
    for child in module.children() {
        if let Ok(toks) = Lexer::lex(Arc::clone(child.source())) {
            if let Ok(child_tree) = Reader::read(toks) {
                collect_module_tree_uses(child, &child_tree, out);
            }
        }
    }
}

pub(crate) fn build_module_block(
    module: &Module,
    inherited_macros: &MacroModule,
    symbols: &mut HashMap<String, SharedSymbol>,
) -> Result<(Spanned<AST>, MacroModule), Syntax> {
    build_module_block_with_options(module, inherited_macros, symbols, true)
}

pub(crate) fn build_module_block_with_options(
    module: &Module,
    inherited_macros: &MacroModule,
    symbols: &mut HashMap<String, SharedSymbol>,
    allow_user_macros: bool,
) -> Result<(Spanned<AST>, MacroModule), Syntax> {
    build_module_block_inner(module, inherited_macros, symbols, false, allow_user_macros)
}

fn build_module_block_inner(
    module: &Module,
    inherited_macros: &MacroModule,
    symbols: &mut HashMap<String, SharedSymbol>,
    as_module: bool,
    allow_user_macros: bool,
) -> Result<(Spanned<AST>, MacroModule), Syntax> {
    let tokens = Lexer::lex(Arc::clone(module.source()))?;
    let root_tree = Reader::read(tokens)?;

    if module.children().is_empty() {
        let (expanded, exported_macros) =
            Expander::expand_with_options(root_tree, inherited_macros, as_module, allow_user_macros)?;
        let parsed = Parser::parse_with_symbols(expanded, symbols)?;
        return Ok((parsed, exported_macros));
    }

    // Pre-read sibling modules' token trees (without expanding yet) so we can
    // topologically order them before macro expansion.
    let mut child_refs: HashMap<String, &Module> = HashMap::new();
    let mut child_trees: HashMap<String, Spanned<TokenTree>> = HashMap::new();
    let mut child_names: Vec<String> = Vec::with_capacity(module.children().len());

    for child in module.children() {
        let name = child.name().ok_or_else(|| {
            Syntax::error_no_note(&format!(
                "Could not derive module name from path `{}`",
                child.source().path_display()
            ))
        })?;
        if child_refs.contains_key(&name) {
            return Err(Syntax::error_no_note(&format!(
                "Duplicate child module name `{}` (both `{}.kk` and `{}/main.kk` exist)",
                name, name, name
            )));
        }
        let child_toks = Lexer::lex(Arc::clone(child.source()))?;
        let child_tree = Reader::read(child_toks)?;
        child_names.push(name.clone());
        child_refs.insert(name.clone(), child);
        child_trees.insert(name, child_tree);
    }

    // Topological sort of sibling modules using Kahn's algorithm with
    // deterministic alphabetical tie-breaking.
    let sibling_set: BTreeSet<String> = child_names.iter().cloned().collect();
    let mut in_degree: HashMap<String, usize> =
        child_names.iter().map(|n| (n.clone(), 0usize)).collect();
    let mut dependents: HashMap<String, Vec<String>> = HashMap::new();
    let mut use_spans: HashMap<String, Span> = HashMap::new();

    for name in &child_names {
        if child_refs[name].is_isolated_scope() {
            continue;
        }
        let tree = &child_trees[name];
        let mut all_uses = Vec::new();
        collect_module_tree_uses(child_refs[name], tree, &mut all_uses);
        let mut seen_deps = BTreeSet::new();
        for (dep, span) in all_uses {
            if dep != *name && sibling_set.contains(&dep) && seen_deps.insert(dep.clone()) {
                if child_refs[&dep].is_root_only() {
                    continue;
                }
                *in_degree.get_mut(name).unwrap() += 1;
                dependents.entry(dep).or_default().push(name.clone());
                use_spans.entry(name.clone()).or_insert(span);
            }
        }
    }

    let mut ready: BTreeSet<String> = in_degree
        .iter()
        .filter(|(_, deg)| **deg == 0)
        .map(|(n, _)| n.clone())
        .collect();
    let mut ordered: Vec<String> = Vec::with_capacity(child_names.len());

    while let Some(next) = ready.iter().next().cloned() {
        ready.remove(&next);
        ordered.push(next.clone());
        if let Some(deps) = dependents.get(&next) {
            for dependent in deps {
                let deg = in_degree.get_mut(dependent).unwrap();
                *deg -= 1;
                if *deg == 0 {
                    ready.insert(dependent.clone());
                }
            }
        }
    }

    if ordered.len() != child_names.len() {
        let mut cyclic_sorted: Vec<String> = in_degree
            .into_iter()
            .filter(|(_, deg)| *deg > 0)
            .map(|(n, _)| n)
            .collect();
        cyclic_sorted.sort();
        let message = format!(
            "Circular top-level `use` import between modules: {}",
            cyclic_sorted.join(", ")
        );
        if let Some(span) = cyclic_sorted
            .first()
            .and_then(|name| use_spans.get(name))
        {
            return Err(Syntax::error(&message, span));
        }
        return Err(Syntax::error_no_note(&message));
    }

    // Expand and parse children in three visibility phases:
    // 1. Isolated runtime dependencies (`isolated_scope && !root_only`)
    // 2. Local package siblings (`!isolated_scope && !root_only`)
    // 3. Root-only `[dev-dependencies]` (`root_only`, strictly AFTER phases 1 & 2
    //    so neither runtime deps nor `src/` modules can ever import dev-deps).
    let mut phased_ordered: Vec<String> = Vec::with_capacity(ordered.len());
    phased_ordered.extend(
        ordered
            .iter()
            .filter(|n| child_refs[*n].is_isolated_scope() && !child_refs[*n].is_root_only())
            .cloned(),
    );
    phased_ordered.extend(
        ordered
            .iter()
            .filter(|n| !child_refs[*n].is_isolated_scope() && !child_refs[*n].is_root_only())
            .cloned(),
    );
    phased_ordered.extend(
        ordered
            .iter()
            .filter(|n| child_refs[*n].is_root_only())
            .cloned(),
    );

    let mut sibling_env = inherited_macros.clone();
    let mut root_only_macros: Vec<(String, MacroModule)> = Vec::new();
    let mut stmts = Vec::new();

    for name in phased_ordered {
        let child = child_refs[&name];
        let child_macro_env = if child.is_isolated_scope() {
            inherited_macros
        } else {
            &sibling_env
        };
        let (child_ast, child_macros) =
            build_module_block_inner(child, child_macro_env, symbols, true, allow_user_macros)?;
        if !child_macros.is_empty() {
            if child.is_root_only() {
                root_only_macros.push((name.clone(), child_macros));
            } else {
                sibling_env
                    .hidden_submodules
                    .insert(name.clone(), child_macros);
            }
        }
        let span = child_ast.span.clone();
        let sym = intern_shared(symbols, &hidden_mod_name(&name));
        let mod_expr = if child.is_isolated_scope() {
            Spanned::new(AST::Base(Base::isolated_file_module(child_ast)), span.clone())
        } else {
            Spanned::new(AST::Base(Base::file_module(child_ast)), span.clone())
        };
        let pat = Spanned::new(Pattern::Symbol(sym), span.clone());
        stmts.push(Spanned::new(AST::Base(Base::assign(pat, mod_expr)), span));
    }
    for (name, macs) in root_only_macros {
        sibling_env.hidden_submodules.insert(name, macs);
    }

    let (expanded_root, root_macros) =
        Expander::expand_with_options(root_tree, &sibling_env, as_module, allow_user_macros)?;
    let parsed = Parser::parse_with_symbols(expanded_root, symbols)?;

    let root_span = parsed.span.clone();
    stmts.extend(AST::into_block_stmts(parsed));

    Ok((
        Spanned::new(AST::Base(Base::Block(stmts)), root_span),
        root_macros,
    ))
}

#[cfg(test)]
mod r2_isolation_tests {
    use super::*;
    use crate::common::Source;
    use alloc::vec;

    #[test]
    fn whole_program_module_tree_isolates_external_and_root_only_siblings() {
        let mk = |name: &str, code: &str| {
            Module::from_parts(Source::named(code, name), Vec::new()).with_name(name)
        };

        // 1. Isolated sibling `dep-b` must NOT see isolated sibling `dep-a`.
        let dep_a = mk("dep-a", "@pub { a }\na = 10\n").with_isolated_scope();
        let bad_dep_b = mk("dep-b", "use dep-a.{ a }\n@pub { b }\nb = a\n").with_isolated_scope();
        let root_ab = Module::from_parts(
            Source::named("use dep-b.{ b }\nb\n", "root.kk"),
            vec![dep_a.clone(), bad_dep_b],
        );
        assert!(
            typecheck_module_tree(&root_ab).is_err(),
            "isolated sibling dep-b must not resolve sibling dep-a"
        );
        assert!(
            compile_module_tree(&root_ab).is_err(),
            "compile_module_tree must reject isolated sibling cross-leak"
        );

        // 2. Phase 3 `root_only` + `isolated_scope` `dev-kit` must NOT see Phase 1 `dep-a` or Phase 2 `lib`.
        let lib_ok = mk("lib", "use dep-a.{ a }\n@pub { x }\nx = a + 1\n");
        let bad_dev_sees_lib = mk("dev-kit", "use lib.{ x }\n@pub { d }\nd = x\n")
            .with_isolated_scope()
            .with_root_only();
        let root_dev_leak = Module::from_parts(
            Source::named("use dev-kit.{ d }\nd\n", "test.kk"),
            vec![dep_a.clone(), lib_ok.clone(), bad_dev_sees_lib],
        );
        assert!(
            typecheck_module_tree(&root_dev_leak).is_err(),
            "isolated dev-kit must not resolve consumer lib"
        );

        let bad_dev_sees_dep = mk("dev-kit", "use dep-a.{ a }\n@pub { d }\nd = a\n")
            .with_isolated_scope()
            .with_root_only();
        let root_dev_dep_leak = Module::from_parts(
            Source::named("use dev-kit.{ d }\nd\n", "test.kk"),
            vec![dep_a.clone(), bad_dev_sees_dep],
        );
        assert!(
            typecheck_module_tree(&root_dev_dep_leak).is_err(),
            "isolated dev-kit must not resolve consumer runtime dep-a"
        );

        // 3. Phase 2 `lib` must NOT forward-capture `dev-kit` even when root `test.kk` imports `dev-kit`.
        let dev_ok = mk("dev-kit", "@pub { d }\nd = 99\n")
            .with_isolated_scope()
            .with_root_only();
        let bad_lib_sees_dev = mk("lib", "use dev-kit.{ d }\n@pub { x }\nx = d\n");
        let root_lib_leak = Module::from_parts(
            Source::named("use dev-kit.{ d }\nuse lib.{ x }\nx + d\n", "test.kk"),
            vec![dep_a.clone(), bad_lib_sees_dev, dev_ok.clone()],
        );
        assert!(
            typecheck_module_tree(&root_lib_leak).is_err(),
            "Phase 2 lib must not forward-capture dev-kit from root scope"
        );

        // 4. Clean tree (including an isolated dep with its own internal child `inner`) succeeds.
        let inner = mk("inner", "@pub { k }\nk = 5\n");
        let dep_b_with_inner = Module::from_parts(
            Source::named("use inner.{ k }\n@pub { b }\nb = k + 2\n", "dep-b.kk"),
            vec![inner],
        )
        .with_name("dep-b")
        .with_isolated_scope();
        let clean_root = Module::from_parts(
            Source::named(
                "use dep-a.{ a }\nuse dep-b.{ b }\nuse lib.{ x }\nuse dev-kit.{ d }\na + b + x + d\n",
                "test.kk",
            ),
            vec![dep_a, dep_b_with_inner, lib_ok, dev_ok],
        );
        assert!(
            typecheck_module_tree(&clean_root).is_ok(),
            "clean isolated tree must typecheck"
        );
        assert!(
            compile_module_tree(&clean_root).is_ok(),
            "clean isolated tree must compile"
        );
    }
}
