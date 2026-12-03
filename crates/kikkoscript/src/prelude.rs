//! Built-in pure-KikkoScript standard prelude (`prelude.kk`).
//!
//! Provides idiomatic kebab-case combinators, tail-recursive immutable list
//! operations, Lisp-grade condition & restart helpers (`head`, `tail`, `at`,
//! `unwrap`, `with-default`, `try-condition`, `strict-warnings`,
//! `collect-warnings`), algebraic `State` helpers (`run-state`), and standard
//! hygienic macros (`when`, `unless`, `and`, `or`).

use std::{collections::HashMap, path::PathBuf, sync::Arc};

use crate::{
    common::{closure::Closure, lambda::Lambda, Module, Source, Spanned},
    compiler::{
        build_module_block, compile_ast, Expander, Lexer, MacroModule, Parser, Reader, Syntax,
    },
    construct::{
        symbol::SharedSymbol,
        tree::{Base, AST},
    },
};

/// Source code of KikkoScript's built-in pure-KikkoScript standard prelude.
pub const PRELUDE_SOURCE: &str = include_str!("prelude.kk");

/// Returns a [`Source`] pointing to `<prelude>` containing [`PRELUDE_SOURCE`].
pub fn prelude_source() -> Arc<Source> {
    Source::new(PRELUDE_SOURCE, &PathBuf::from("<prelude>"))
}

/// Expands and parses [`PRELUDE_SOURCE`] into its AST statements and exported
/// [`MacroModule`], interning symbols into `symbols`.
pub(crate) fn parse_prelude(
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

/// Compiles a single [`Source`] with the standard prelude in scope (both
/// runtime bindings and hygienic macros) while preserving exact user source
/// [`Span`]s in diagnostics.
pub fn compile_source_with_prelude(source: Arc<Source>) -> Result<Arc<Lambda>, Syntax> {
    let mut symbols = HashMap::new();
    let (mut stmts, prelude_macros) = parse_prelude(&mut symbols)?;

    let user_tokens = Lexer::lex(source)?;
    let user_tree = Reader::read(user_tokens)?;
    let (user_expanded, _) = Expander::expand_with_env(user_tree, &prelude_macros)?;
    let user_ast = Parser::parse_with_symbols(user_expanded, &mut symbols)?;
    let user_span = user_ast.span.clone();

    match user_ast.item {
        AST::Base(Base::Block(mut user_stmts)) => stmts.append(&mut user_stmts),
        other => stmts.push(Spanned::new(other, user_ast.span)),
    }

    let combined = Spanned::new(AST::Base(Base::Block(stmts)), user_span);
    compile_ast(combined, symbols)
}

/// Compiles a multi-file [`Module`] tree with the standard prelude in scope
/// across the root module and every child `.kk` module.
pub fn compile_module_tree_with_prelude(module: &Module) -> Result<Arc<Lambda>, Syntax> {
    let mut symbols = HashMap::new();
    let (mut stmts, prelude_macros) = parse_prelude(&mut symbols)?;

    let (mod_ast, _) = build_module_block(module, &prelude_macros, &mut symbols)?;
    let mod_span = mod_ast.span.clone();

    match mod_ast.item {
        AST::Base(Base::Block(mut mod_stmts)) => stmts.append(&mut mod_stmts),
        other => stmts.push(Spanned::new(other, mod_ast.span)),
    }

    let combined = Spanned::new(AST::Base(Base::Block(stmts)), mod_span);
    compile_ast(combined, symbols)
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
