//! This module contains the compiler implementation.
//! This module also implements
//!
//! Note that more steps (e.g. ones applying typechecking
//! operations, optimization passes, etc.)
//! may be implemented in the future.

pub mod lex;
pub use lex::Lexer;

pub mod read;
pub use read::Reader;

pub mod expand;
pub use expand::{Expander, MacroModule};

pub mod parse;
pub use parse::Parser;

pub mod desugar;
pub use desugar::Desugarer;

pub mod hoist;
pub use hoist::{HoistMeta, Hoister};

pub mod exhaust;
pub mod unify;
pub use unify::Unifier;

pub mod elaborate;

pub mod vaporize;
pub use vaporize::MovePlan;

pub mod compile;
pub use compile::Compiler;

pub mod syntax;
pub use syntax::Syntax;

use crate::{
    common::{lambda::Lambda, lit::Lit, ty::InferredType, Module, Source, Span, Spanned},
    compat::*,
    construct::{
        scope::Scope,
        symbol::SharedSymbol,
        token::{TokenTree, Tokens},
        tree::{Base, Pattern, AST, CST, SST},
    },
};

#[inline(always)]
pub fn lex(source: Arc<Source>) -> Result<Spanned<Tokens>, Syntax> {
    Lexer::lex(source)
}

#[inline(always)]
pub fn read(source: Arc<Source>) -> Result<Spanned<TokenTree>, Syntax> {
    let tokens = lex(source)?;
    Reader::read(tokens)
}

#[inline(always)]
pub fn expand(source: Arc<Source>) -> Result<Spanned<TokenTree>, Syntax> {
    let token_tree = read(source)?;
    Expander::expand(token_tree)
}

#[inline(always)]
pub fn parse(source: Arc<Source>) -> Result<(Spanned<AST>, HashMap<String, SharedSymbol>), Syntax> {
    let token_tree = expand(source)?;
    Parser::parse(token_tree)
}

#[inline(always)]
pub fn desugar(
    source: Arc<Source>,
) -> Result<(Spanned<CST>, HashMap<String, SharedSymbol>), Syntax> {
    let (ast, symbols) = parse(source)?;
    Ok((Desugarer::desugar(ast)?, symbols))
}

#[inline(always)]
pub fn hoist(source: Arc<Source>) -> Result<(Spanned<SST>, Scope), Syntax> {
    let (cst, symbols) = desugar(source)?;
    Hoister::hoist(cst, symbols)
}

#[inline(always)]
pub fn gen(source: Arc<Source>) -> Result<Arc<Lambda>, Syntax> {
    let (cst, symbols) = desugar(source)?;
    compile_cst(cst, symbols)
}

#[inline(always)]
pub fn compile_sst(sst: Spanned<SST>, scope: Scope) -> Result<Arc<Lambda>, Syntax> {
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
        Pattern::Record { fields, rest, .. } => {
            fields.iter().any(|(_, p)| pat_contains_decimal(&p.item))
                || rest.as_ref().is_some_and(|r| pat_contains_decimal(&r.item))
        }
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
#[inline(always)]
pub fn compile_cst(
    cst: Spanned<CST>,
    symbols: HashMap<String, SharedSymbol>,
) -> Result<Arc<Lambda>, Syntax> {
    let (sst, scope, meta) = Hoister::hoist_with_meta(cst, symbols)?;
    if sst_contains_trait_or_impl(&sst.item) {
        let (_inferred, float_spans, trait_plan, mut next_sym) =
            Unifier::check_with_global_tys_and_resolutions(&sst, &meta, &BTreeMap::new())?;
        let (sst, scope) = elaborate::elaborate_traits(sst, scope, &trait_plan, &mut next_sym);
        Compiler::compile_with_float_spans(sst, scope, Arc::new(float_spans))
    } else if sst_contains_decimal(&sst.item) {
        let float_spans = Unifier::resolve_decimal_float_spans(&sst, &meta);
        Compiler::compile_with_float_spans(sst, scope, Arc::new(float_spans))
    } else {
        compile_sst(sst, scope)
    }
}

#[inline(always)]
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
    global_tys: &BTreeMap<String, crate::common::ty::Ty>,
    env_schemes: &HashMap<String, crate::common::ty::Scheme>,
    float_spans: Option<Arc<HashSet<(usize, usize, usize)>>>,
) -> Result<(Arc<Lambda>, Vec<String>), Syntax> {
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

    let has_traits = wrapper_stmts.iter().any(|s| ast_contains_trait_or_impl(&s.item));
    if !has_traits {
        let wrapper_lambda = build_lambda(wrapper_stmts, &export_names, &mut symbols);
        let cst = Desugarer::desugar(wrapper_lambda)?;
        let (sst, scope, meta) = Hoister::hoist_with_meta(cst, symbols)?;
        if let Some(spans) = float_spans {
            return Ok((Compiler::compile_with_float_spans(sst, scope, spans)?, Vec::new()));
        } else if sst_contains_decimal(&sst.item) {
            let resolved = Unifier::resolve_decimal_float_spans(&sst, &meta);
            return Ok((
                Compiler::compile_with_float_spans(sst, scope, Arc::new(resolved))?,
                Vec::new(),
            ));
        } else {
            return Ok((compile_sst(sst, scope)?, Vec::new()));
        }
    }

    // Pass 1: type-check statements without the trailing export record so
    // constrained polymorphic bindings (e.g. `shout: (Describe a => a -> String)`)
    // generalize cleanly instead of being instantiated ambiguously at export.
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
    let (_inferred, _floats, check_plan, _next) = Unifier::check_with_globals_and_env_schemes(
        &check_sst,
        &check_meta,
        global_tys,
        Some(("__repl_env", env_schemes)),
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
    let (_inferred, resolved_floats, trait_plan, mut next_sym) =
        Unifier::check_with_globals_and_env_schemes(
            &final_sst,
            &final_meta,
            global_tys,
            Some(("__repl_env", env_schemes)),
        )?;
    let mut combined = float_spans.map(|s| (*s).clone()).unwrap_or_default();
    combined.extend(resolved_floats);
    let (final_sst, final_scope) =
        elaborate::elaborate_traits(final_sst, final_scope, &trait_plan, &mut next_sym);
    let lambda = Compiler::compile_with_float_spans(final_sst, final_scope, Arc::new(combined))?;
    Ok((lambda, constrained_names))
}

fn ast_contains_trait_or_impl(ast: &AST) -> bool {
    match ast {
        AST::Base(base) => match base {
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
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                xs.iter().any(|x| ast_contains_trait_or_impl(&x.item))
            }
            Base::Record(fs) | Base::NominalRecord(_, fs) => {
                fs.iter().any(|(_, v)| ast_contains_trait_or_impl(&v.item))
            }
            Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                ast_contains_trait_or_impl(&b.item)
                    || fs.iter().any(|(_, v)| ast_contains_trait_or_impl(&v.item))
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
            | Base::MutAssign(_, e) => ast_contains_trait_or_impl(&e.item),
            Base::Call(a, b) | Base::BinOp(_, a, b) => {
                ast_contains_trait_or_impl(&a.item) || ast_contains_trait_or_impl(&b.item)
            }
            Base::If(c, t, e) => {
                ast_contains_trait_or_impl(&c.item)
                    || ast_contains_trait_or_impl(&t.item)
                    || ast_contains_trait_or_impl(&e.item)
            }
            Base::Match(s, arms) => {
                ast_contains_trait_or_impl(&s.item)
                    || arms.iter().any(|a| {
                        a.guard
                            .as_ref()
                            .is_some_and(|g| ast_contains_trait_or_impl(&g.item))
                            || ast_contains_trait_or_impl(&a.body.item)
                    })
            }
            Base::Handle { body, arms, .. } => {
                ast_contains_trait_or_impl(&body.item)
                    || arms.iter().any(|a| {
                        matches!(&a.kind, crate::construct::tree::HandleArmKind::Effect(eff) if ast_contains_trait_or_impl(&eff.item))
                            || a.guard
                                .as_ref()
                                .is_some_and(|g| ast_contains_trait_or_impl(&g.item))
                            || ast_contains_trait_or_impl(&a.body.item)
                    })
            }
            Base::Restart { body, arms } => {
                ast_contains_trait_or_impl(&body.item)
                    || arms.iter().any(|a| ast_contains_trait_or_impl(&a.body.item))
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
            | Base::TypeUse(_) => false,
        },
        AST::Lambda(l) => ast_contains_trait_or_impl(&l.body.item),
        AST::Sugar(s) => match s {
            crate::construct::tree::Sugar::Form(xs) => {
                xs.iter().any(|x| ast_contains_trait_or_impl(&x.item))
            }
            crate::construct::tree::Sugar::Group(e)
            | crate::construct::tree::Sugar::Spread(e)
            | crate::construct::tree::Sugar::TypeNot(e) => {
                ast_contains_trait_or_impl(&e.item)
            }
            crate::construct::tree::Sugar::OpenRecord(fs, rest) => {
                fs.iter().any(|(_, v)| ast_contains_trait_or_impl(&v.item))
                    || rest
                        .as_ref()
                        .is_some_and(|r| ast_contains_trait_or_impl(&r.item))
            }
            crate::construct::tree::Sugar::NominalOpenRecord(_, fs) => {
                fs.iter().any(|(_, v)| ast_contains_trait_or_impl(&v.item))
            }
            crate::construct::tree::Sugar::Arrow(a, b)
            | crate::construct::tree::Sugar::TypeUnion(a, b)
            | crate::construct::tree::Sugar::TypeIntersection(a, b)
            | crate::construct::tree::Sugar::TypeConstrained(a, b)
            | crate::construct::tree::Sugar::Is(a, b)
            | crate::construct::tree::Sugar::As(a, b)
            | crate::construct::tree::Sugar::Comp(a, b)
            | crate::construct::tree::Sugar::Field(a, b) => {
                ast_contains_trait_or_impl(&a.item) || ast_contains_trait_or_impl(&b.item)
            }
            crate::construct::tree::Sugar::Keyword(_)
            | crate::construct::tree::Sugar::EffectRow(_)
            | crate::construct::tree::Sugar::TypeReduce(_) => false,
        },
    }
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
    global_tys: &BTreeMap<String, crate::common::ty::Ty>,
) -> Result<(Arc<Lambda>, InferredType), Syntax> {
    compile_ast_checked_with_globals_and_effects(ast, symbols, global_tys, &BTreeMap::new())
}

/// Runs static type & effect inference with statically typed host globals and
/// host effect handler signatures before compiling an [`AST`] into verified
/// bytecode.
pub fn compile_ast_checked_with_globals_and_effects(
    ast: Spanned<AST>,
    symbols: HashMap<String, SharedSymbol>,
    global_tys: &BTreeMap<String, crate::common::ty::Ty>,
    host_effect_sigs: &BTreeMap<String, (crate::common::ty::Ty, crate::common::ty::Ty)>,
) -> Result<(Arc<Lambda>, InferredType), Syntax> {
    let cst = Desugarer::desugar(ast)?;
    let (sst, scope, meta) = Hoister::hoist_with_meta(cst, symbols)?;
    let (inferred, float_spans, trait_plan, mut next_sym) =
        Unifier::check_with_globals_effects_and_env_schemes(
            &sst,
            &meta,
            global_tys,
            host_effect_sigs,
            None,
        )?;
    let (sst, scope) = if !trait_plan.is_empty() || sst_contains_trait_or_impl(&sst.item) {
        elaborate::elaborate_traits(sst, scope, &trait_plan, &mut next_sym)
    } else {
        (sst, scope)
    };
    let lambda = Compiler::compile_with_float_spans(sst, scope, Arc::new(float_spans))?;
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

#[inline(always)]
pub fn compile_token_tree(token_tree: Spanned<TokenTree>) -> Result<Arc<Lambda>, Syntax> {
    let (ast, symbols) = Parser::parse(token_tree)?;
    compile_ast(ast, symbols)
}

#[inline(always)]
pub fn compile_tokens(tokens: Spanned<Tokens>) -> Result<Arc<Lambda>, Syntax> {
    let token_tree = Reader::read(tokens)?;
    let expanded = Expander::expand(token_tree)?;
    compile_token_tree(expanded)
}

#[inline(always)]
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
                && matches!(&line.item[0].item, TokenTree::Op(op) if op == "@")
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
        let tree = &child_trees[name];
        let mut all_uses = Vec::new();
        collect_module_tree_uses(child_refs[name], tree, &mut all_uses);
        let mut seen_deps = BTreeSet::new();
        for (dep, span) in all_uses {
            if dep != *name && sibling_set.contains(&dep) && seen_deps.insert(dep.clone()) {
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

    // Expand and parse children in topological order, threading exported macros
    // into hidden sibling slots (reachable ONLY via explicit `use` / `@pub use`,
    // enforcing zero ambient sibling injection).
    let mut sibling_env = inherited_macros.clone();
    let mut stmts = Vec::new();

    for name in ordered {
        let child = child_refs[&name];
        let (child_ast, child_macros) =
            build_module_block_inner(child, &sibling_env, symbols, true, allow_user_macros)?;
        if !child_macros.is_empty() {
            sibling_env
                .hidden_submodules
                .insert(name.clone(), child_macros);
        }
        let span = child_ast.span.clone();
        let sym = intern_shared(symbols, &hidden_mod_name(&name));
        let mod_expr = Spanned::new(AST::Base(Base::file_module(child_ast)), span.clone());
        let pat = Spanned::new(Pattern::Symbol(sym), span.clone());
        stmts.push(Spanned::new(AST::Base(Base::assign(pat, mod_expr)), span));
    }

    let (expanded_root, root_macros) =
        Expander::expand_with_options(root_tree, &sibling_env, as_module, allow_user_macros)?;
    let parsed = Parser::parse_with_symbols(expanded_root, symbols)?;

    let root_span = parsed.span.clone();
    match parsed.item {
        AST::Base(Base::Block(mut own_stmts)) => stmts.append(&mut own_stmts),
        other => stmts.push(Spanned::new(other, parsed.span)),
    }

    Ok((
        Spanned::new(AST::Base(Base::Block(stmts)), root_span),
        root_macros,
    ))
}
