//! Built-in pure-KikkoScript standard prelude (`prelude.kk`).
//!
//! Provides idiomatic kebab-case combinators, tail-recursive immutable list
//! operations, Lisp-grade condition & restart helpers (`head`, `tail`, `at`,
//! `unwrap`, `with-default`, `try-condition`, `strict-warnings`,
//! `collect-warnings`), algebraic `State` helpers (`run-state`), and standard
//! hygienic macros (`when`, `unless`, `and`, `or`).

use crate::{
    common::{
        closure::Closure,
        lambda::Lambda,
        ty::{EffectRow, InferredType},
        Module, Source, Spanned,
    },
    compat::*,
    compiler::{
        build_module_block, compile_ast, compile_ast_checked, typecheck_ast, typecheck_ast_hybrid,
        typecheck_ast_union, typecheck_ast_union_with_config, Desugarer, Expander, Hoister,
        InferredUnionType, Lexer, MacroModule, Parser, Reader, Syntax, Unifier, UnionCheckConfig,
    },
    construct::{
        symbol::SharedSymbol,
        token::{Token, Tokens},
        tree::{Base, Lambda as AstLambda, Pattern, AST},
    },
};

/// Source code of KikkoScript's built-in pure-KikkoScript standard prelude.
pub const PRELUDE_SOURCE: &str = include_str!("prelude.kk");

/// Source code of KikkoScript's built-in structured concurrency module
/// (`std.concurrency`), lazily loaded when a script references `std.concurrency`.
pub const STD_CONCURRENCY_SOURCE: &str = include_str!("std_concurrency.kk");

/// Returns a [`Source`] pointing to `<prelude>` containing [`PRELUDE_SOURCE`].
pub fn prelude_source() -> Arc<Source> {
    Source::named(PRELUDE_SOURCE, "<prelude>")
}

/// Returns a [`Source`] pointing to `<std.concurrency>` containing
/// [`STD_CONCURRENCY_SOURCE`].
pub fn std_concurrency_source() -> Arc<Source> {
    Source::named(STD_CONCURRENCY_SOURCE, "<std.concurrency>")
}

/// Returns `true` if `tokens` references `std.concurrency` (e.g.
/// `use std.concurrency.{..}` or `std.concurrency.scope`).
pub(crate) fn tokens_reference_std_concurrency(tokens: &Spanned<Tokens>) -> bool {
    let toks = &tokens.item;
    for win in toks.windows(3) {
        if matches!(&win[0].item, Token::Iden(a) if a == "std")
            && matches!(&win[1].item, Token::Op(op) if op == ".")
            && matches!(&win[2].item, Token::Iden(b) if b == "concurrency")
        {
            return true;
        }
    }
    false
}

fn module_references_std_concurrency(module: &Module) -> bool {
    if module.source().contents.contains("std.concurrency") {
        return true;
    }
    module
        .children()
        .iter()
        .any(module_references_std_concurrency)
}

/// Parses and caches `prelude.kk` together with `std_concurrency.kk` so
/// scripts referencing `std.concurrency` pay zero repeated parse/expand cost.
pub(crate) fn parse_prelude_with_std_concurrency(
    symbols: &mut HashMap<String, SharedSymbol>,
) -> Result<(Vec<Spanned<AST>>, MacroModule), Syntax> {
    #[cfg(feature = "std")]
    if symbols.is_empty() {
        use std::sync::OnceLock;
        struct CachedPreludeWithStd {
            stmts: Vec<Spanned<AST>>,
            macros: MacroModule,
            symbols: HashMap<String, SharedSymbol>,
        }
        static CACHE: OnceLock<CachedPreludeWithStd> = OnceLock::new();
        let cached = CACHE.get_or_init(|| {
            let mut syms = HashMap::new();
            let (mut stmts, macros) = parse_prelude(&mut syms)
                .expect("built-in prelude.kk must always lex, expand, and parse cleanly");
            let conc_tokens = Lexer::lex(std_concurrency_source())
                .expect("built-in std_concurrency.kk must lex cleanly");
            let conc_tree = Reader::read(conc_tokens)
                .expect("built-in std_concurrency.kk must read cleanly");
            let (conc_expanded, _) = Expander::expand_with_env(conc_tree, &macros)
                .expect("built-in std_concurrency.kk must expand cleanly");
            let conc_parsed = Parser::parse_with_symbols(conc_expanded, &mut syms)
                .expect("built-in std_concurrency.kk must parse cleanly");
            match conc_parsed.item {
                AST::Base(Base::Block(mut s)) => stmts.append(&mut s),
                other => stmts.push(Spanned::new(other, conc_parsed.span)),
            }
            CachedPreludeWithStd {
                stmts,
                macros,
                symbols: syms,
            }
        });
        *symbols = cached.symbols.clone();
        return Ok((cached.stmts.clone(), cached.macros.clone()));
    }

    let (mut stmts, macros) = parse_prelude(symbols)?;
    let conc_tokens = Lexer::lex(std_concurrency_source())?;
    let conc_tree = Reader::read(conc_tokens)?;
    let (conc_expanded, _) = Expander::expand_with_env(conc_tree, &macros)?;
    let conc_parsed = Parser::parse_with_symbols(conc_expanded, symbols)?;
    match conc_parsed.item {
        AST::Base(Base::Block(mut s)) => stmts.append(&mut s),
        other => stmts.push(Spanned::new(other, conc_parsed.span)),
    }
    Ok((stmts, macros))
}

/// Expands and parses [`PRELUDE_SOURCE`] into its AST statements and exported
/// [`MacroModule`], interning symbols into `symbols`.
///
/// Under the default `std` feature, the parsed prelude AST, symbol table, and
/// compiled macro environment are cached once in a [`std::sync::OnceLock`] so
/// repeated compilations, REPL queries, and host evaluations avoid re-lexing
/// and re-expanding `prelude.kk`.
pub(crate) fn parse_prelude(
    symbols: &mut HashMap<String, SharedSymbol>,
) -> Result<(Vec<Spanned<AST>>, MacroModule), Syntax> {
    #[cfg(feature = "std")]
    if symbols.is_empty() {
        use std::sync::OnceLock;
        struct CachedPrelude {
            stmts: Vec<Spanned<AST>>,
            macros: MacroModule,
            symbols: HashMap<String, SharedSymbol>,
        }
        static CACHE: OnceLock<CachedPrelude> = OnceLock::new();
        let cached = CACHE.get_or_init(|| {
            let mut syms = HashMap::new();
            let (stmts, macros) = parse_prelude_uncached(&mut syms)
                .expect("built-in prelude.kk must always lex, expand, and parse cleanly");
            CachedPrelude {
                stmts,
                macros,
                symbols: syms,
            }
        });
        *symbols = cached.symbols.clone();
        return Ok((cached.stmts.clone(), cached.macros.clone()));
    }

    parse_prelude_uncached(symbols)
}

fn parse_prelude_uncached(
    symbols: &mut HashMap<String, SharedSymbol>,
) -> Result<(Vec<Spanned<AST>>, MacroModule), Syntax> {
    let tokens = Lexer::lex(prelude_source())?;
    let tree = Reader::read(tokens)?;
    let (expanded, macros) = Expander::expand_with_env(tree, &MacroModule::default())?;
    let parsed = Parser::parse_with_symbols(expanded, symbols)?;
    let stmts = match parsed.item {
        AST::Base(Base::Block(stmts)) => stmts,
        other => vec![Spanned::new(other, parsed.span)],
    };
    Ok((stmts, macros))
}

/// Builds the combined AST for `source` with optional standard prelude and
/// optional top-level host global bindings (`Host::with_fn`, `Host::with_value`,
/// `Host::with_module`).
pub(crate) fn build_source_ast_with_options(
    source: Arc<Source>,
    use_prelude: bool,
    global_names: &[String],
) -> Result<(Spanned<AST>, HashMap<String, SharedSymbol>), Syntax> {
    let user_tokens = Lexer::lex(source)?;
    let needs_concurrency = use_prelude && tokens_reference_std_concurrency(&user_tokens);

    let mut symbols = HashMap::new();
    let (mut stmts, inherited_macros) = if needs_concurrency {
        parse_prelude_with_std_concurrency(&mut symbols)?
    } else if use_prelude {
        parse_prelude(&mut symbols)?
    } else {
        (Vec::new(), MacroModule::default())
    };

    let user_tree = Reader::read(user_tokens)?;
    let (user_expanded, _) = Expander::expand_with_env(user_tree, &inherited_macros)?;
    let user_ast = Parser::parse_with_symbols(user_expanded, &mut symbols)?;
    let user_span = user_ast.span.clone();

    let combined = if use_prelude {
        match user_ast.item {
            AST::Base(Base::Block(mut user_stmts)) => stmts.append(&mut user_stmts),
            other => stmts.push(Spanned::new(other, user_ast.span)),
        }
        Spanned::new(AST::Base(Base::Block(stmts)), user_span)
    } else {
        user_ast
    };

    Ok((
        wrap_ast_with_globals(combined, global_names, &mut symbols),
        symbols,
    ))
}

/// Builds the combined AST for a multi-file [`Module`] tree with optional
/// standard prelude and top-level host global bindings.
pub(crate) fn build_module_ast_with_options(
    module: &Module,
    use_prelude: bool,
    global_names: &[String],
) -> Result<(Spanned<AST>, HashMap<String, SharedSymbol>), Syntax> {
    let needs_concurrency = use_prelude && module_references_std_concurrency(module);
    let mut symbols = HashMap::new();
    let (mut stmts, inherited_macros) = if needs_concurrency {
        parse_prelude_with_std_concurrency(&mut symbols)?
    } else if use_prelude {
        parse_prelude(&mut symbols)?
    } else {
        (Vec::new(), MacroModule::default())
    };

    let (mod_ast, _) = build_module_block(module, &inherited_macros, &mut symbols)?;
    let mod_span = mod_ast.span.clone();

    let combined = if use_prelude {
        match mod_ast.item {
            AST::Base(Base::Block(mut mod_stmts)) => stmts.append(&mut mod_stmts),
            other => stmts.push(Spanned::new(other, mod_ast.span)),
        }
        Spanned::new(AST::Base(Base::Block(stmts)), mod_span)
    } else {
        mod_ast
    };

    Ok((
        wrap_ast_with_globals(combined, global_names, &mut symbols),
        symbols,
    ))
}

fn wrap_ast_with_globals(
    body: Spanned<AST>,
    global_names: &[String],
    symbols: &mut HashMap<String, SharedSymbol>,
) -> Spanned<AST> {
    if global_names.is_empty() {
        return body;
    }
    let span = body.span.clone();
    let intern = |syms: &mut HashMap<String, SharedSymbol>, name: &str| {
        if let Some(&s) = syms.get(name) {
            s
        } else {
            let s = SharedSymbol(syms.len());
            syms.insert(name.to_owned(), s);
            s
        }
    };
    let pat = if global_names.len() == 1 {
        let sym = intern(symbols, &global_names[0]);
        Spanned::new(Pattern::Symbol(sym), span.clone())
    } else {
        let pats = global_names
            .iter()
            .map(|name| Spanned::new(Pattern::Symbol(intern(symbols, name)), span.clone()))
            .collect();
        Spanned::new(Pattern::Tuple(pats), span.clone())
    };
    Spanned::new(AST::Lambda(AstLambda::new(pat, body)), span)
}

/// Builds the combined AST for `source` prefixed by the standard prelude while
/// preserving exact user [`Span`](crate::common::Span)s.
fn build_source_with_prelude_ast(
    source: Arc<Source>,
) -> Result<(Spanned<AST>, HashMap<String, SharedSymbol>), Syntax> {
    build_source_ast_with_options(source, true, &[])
}

fn build_module_with_prelude_ast(
    module: &Module,
) -> Result<(Spanned<AST>, HashMap<String, SharedSymbol>), Syntax> {
    build_module_ast_with_options(module, true, &[])
}

/// Compiles a single [`Source`] with the standard prelude in scope (both
/// runtime bindings and hygienic macros) while preserving exact user source
/// [`Span`](crate::common::Span)s in diagnostics.
pub fn compile_source_with_prelude(source: Arc<Source>) -> Result<Arc<Lambda>, Syntax> {
    let (combined, symbols) = build_source_with_prelude_ast(source)?;
    compile_ast(combined, symbols)
}

#[cfg(feature = "std")]
struct PreludeTypeBaseline {
    hoister: Hoister,
    unifier: Unifier,
    root_eff: EffectRow,
    symbols: HashMap<String, SharedSymbol>,
    macros: MacroModule,
}

#[cfg(feature = "std")]
#[inline(never)]
fn build_prelude_type_baseline(
    with_std_concurrency: bool,
    hybrid_unions: bool,
) -> Box<PreludeTypeBaseline> {
    let mut symbols = HashMap::new();
    let (stmts, macros) = if with_std_concurrency {
        parse_prelude_with_std_concurrency(&mut symbols)
            .expect("built-in prelude + std.concurrency must parse cleanly")
    } else {
        parse_prelude(&mut symbols).expect("built-in prelude must parse cleanly")
    };
    let span = stmts
        .last()
        .map(|s| s.span.clone())
        .unwrap_or_else(|| crate::common::Span::point(&prelude_source(), 0));
    let prelude_ast = Spanned::new(AST::Base(Base::Block(stmts)), span);
    let prelude_cst = Desugarer::desugar(prelude_ast)
        .expect("built-in prelude must desugar cleanly");
    let (hoister, prelude_sst, meta) = Hoister::hoist_prefix(prelude_cst, symbols.clone())
        .expect("built-in prelude must hoist cleanly");
    let (unifier, root_eff) = Unifier::prelude_baseline(&prelude_sst, &meta, hybrid_unions)
        .expect("built-in prelude must type-check cleanly");
    Box::new(PreludeTypeBaseline {
        hoister,
        unifier,
        root_eff,
        symbols,
        macros,
    })
}

#[cfg(feature = "std")]
fn cached_prelude_type_baseline(
    with_std_concurrency: bool,
    hybrid_unions: bool,
) -> &'static PreludeTypeBaseline {
    use std::sync::OnceLock;
    match (with_std_concurrency, hybrid_unions) {
        (false, false) => {
            static CACHE: OnceLock<Box<PreludeTypeBaseline>> = OnceLock::new();
            CACHE.get_or_init(|| build_prelude_type_baseline(false, false))
        }
        (false, true) => {
            static CACHE: OnceLock<Box<PreludeTypeBaseline>> = OnceLock::new();
            CACHE.get_or_init(|| build_prelude_type_baseline(false, true))
        }
        (true, false) => {
            static CACHE: OnceLock<Box<PreludeTypeBaseline>> = OnceLock::new();
            CACHE.get_or_init(|| build_prelude_type_baseline(true, false))
        }
        (true, true) => {
            static CACHE: OnceLock<Box<PreludeTypeBaseline>> = OnceLock::new();
            CACHE.get_or_init(|| build_prelude_type_baseline(true, true))
        }
    }
}

/// Statically type-checks `source` against the standard prelude, returning both
/// the inferred type and any `Lit::Decimal` span keys resolved to `Ty::Float`.
///
/// Under `feature = "std"`, clones a cached post-prelude [`Hoister`] and
/// [`Unifier`] snapshot so checking hundreds of snippets avoids re-checking
/// `prelude.kk` on every call.
pub(crate) fn typecheck_with_prelude_and_floats(
    source: Arc<Source>,
    hybrid_unions: bool,
) -> Result<(InferredType, HashSet<(usize, usize, usize)>), Syntax> {
    #[cfg(feature = "std")]
    {
        let user_tokens = Lexer::lex(source)?;
        let needs_concurrency = tokens_reference_std_concurrency(&user_tokens);
        let base = cached_prelude_type_baseline(needs_concurrency, hybrid_unions);

        let user_tree = Reader::read(user_tokens)?;
        let (user_expanded, _) = Expander::expand_with_env(user_tree, &base.macros)?;
        let mut symbols = base.symbols.clone();
        let user_ast = Parser::parse_with_symbols(user_expanded, &mut symbols)?;
        let user_cst = Desugarer::desugar(user_ast)?;

        let mut hoister = base.hoister.clone();
        let (user_sst, user_meta) = hoister.hoist_suffix(user_cst, symbols)?;

        let mut unifier = base.unifier.clone();
        return unifier.check_suffix(&user_sst, &user_meta, &base.root_eff);
    }

    #[cfg(not(feature = "std"))]
    {
        let (combined, symbols) = build_source_with_prelude_ast(source)?;
        let cst = Desugarer::desugar(combined)?;
        let (sst, _scope, meta) = Hoister::hoist_with_meta(cst, symbols)?;
        Unifier::check_with_global_tys_and_resolutions(&sst, &meta, &BTreeMap::new(), hybrid_unions)
    }
}

/// Statically type-checks `source` with the standard prelude in scope.
pub fn typecheck_with_prelude(source: Arc<Source>) -> Result<InferredType, Syntax> {
    Ok(typecheck_with_prelude_and_floats(source, false)?.0)
}

/// Statically type-checks `source` with the standard prelude using Dotty-style
/// Hybrid B (strict HM inference + explicit opt-in unions + occurrence typing).
pub fn typecheck_with_prelude_hybrid(source: Arc<Source>) -> Result<InferredType, Syntax> {
    Ok(typecheck_with_prelude_and_floats(source, true)?.0)
}

/// Statically type-checks `source` with the standard prelude using the
/// `Simple-Sub` polar union checker.
pub fn typecheck_with_prelude_union(source: Arc<Source>) -> Result<InferredUnionType, Syntax> {
    let (combined, symbols) = build_source_with_prelude_ast(source)?;
    typecheck_ast_union(combined, symbols)
}

/// Statically type-checks `source` with the standard prelude using `Simple-Sub`
/// with `--strict-exports` enabled.
pub fn typecheck_with_prelude_union_strict(
    source: Arc<Source>,
) -> Result<InferredUnionType, Syntax> {
    let (combined, symbols) = build_source_with_prelude_ast(source)?;
    typecheck_ast_union_with_config(
        combined,
        symbols,
        UnionCheckConfig {
            strict_exports: true,
        },
    )
}

/// Statically type-checks and compiles `source` with the standard prelude.
pub fn compile_with_prelude_checked(
    source: Arc<Source>,
) -> Result<(Closure, InferredType), Syntax> {
    let (combined, symbols) = build_source_with_prelude_ast(source)?;
    let (lambda, inferred) = compile_ast_checked(combined, symbols)?;
    Ok((Closure::wrap(lambda), inferred))
}

/// Compiles a multi-file [`Module`] tree with the standard prelude in scope
/// across the root module and every child `.kk` module.
pub fn compile_module_tree_with_prelude(module: &Module) -> Result<Arc<Lambda>, Syntax> {
    let (combined, symbols) = build_module_with_prelude_ast(module)?;
    compile_ast(combined, symbols)
}

/// Statically type-checks a multi-file [`Module`] tree with the standard
/// prelude in scope.
pub fn typecheck_module_with_prelude(module: &Module) -> Result<InferredType, Syntax> {
    let (combined, symbols) = build_module_with_prelude_ast(module)?;
    typecheck_ast(combined, symbols)
}

/// Statically type-checks a multi-file [`Module`] tree with the standard
/// prelude using Dotty-style Hybrid B.
pub fn typecheck_module_with_prelude_hybrid(module: &Module) -> Result<InferredType, Syntax> {
    let (combined, symbols) = build_module_with_prelude_ast(module)?;
    typecheck_ast_hybrid(combined, symbols)
}

/// Statically type-checks a multi-file [`Module`] tree with the standard
/// prelude using the `Simple-Sub` polar union checker.
pub fn typecheck_module_with_prelude_union(
    module: &Module,
) -> Result<InferredUnionType, Syntax> {
    let (combined, symbols) = build_module_with_prelude_ast(module)?;
    typecheck_ast_union(combined, symbols)
}

/// Statically type-checks a multi-file [`Module`] tree with the standard
/// prelude using `Simple-Sub` with `--strict-exports` enabled.
pub fn typecheck_module_with_prelude_union_strict(
    module: &Module,
) -> Result<InferredUnionType, Syntax> {
    let (combined, symbols) = build_module_with_prelude_ast(module)?;
    typecheck_ast_union_with_config(
        combined,
        symbols,
        UnionCheckConfig {
            strict_exports: true,
        },
    )
}

/// Statically type-checks and compiles a multi-file [`Module`] tree with the
/// standard prelude.
pub fn compile_module_with_prelude_checked(
    module: &Module,
) -> Result<(Closure, InferredType), Syntax> {
    let (combined, symbols) = build_module_with_prelude_ast(module)?;
    let (lambda, inferred) = compile_ast_checked(combined, symbols)?;
    Ok((Closure::wrap(lambda), inferred))
}

/// Compiles a [`Source`] with the standard prelude into an executable [`Closure`].
pub fn compile_with_prelude(source: Arc<Source>) -> Result<Closure, Syntax> {
    Ok(Closure::wrap(compile_source_with_prelude(source)?))
}

/// Compiles a multi-file [`Module`] with the standard prelude into an
/// executable [`Closure`].
pub fn compile_module_with_prelude(module: &Module) -> Result<Closure, Syntax> {
    Ok(Closure::wrap(compile_module_tree_with_prelude(module)?))
}
