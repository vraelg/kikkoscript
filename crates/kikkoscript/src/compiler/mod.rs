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
pub use expand::Expander;

pub mod parse;
pub use parse::Parser;

pub mod desugar;
pub use desugar::Desugarer;

pub mod hoist;
pub use hoist::Hoister;

// pub mod unify;

pub mod compile;
pub use compile::Compiler;

pub mod syntax;
pub use syntax::Syntax;

use std::{
    collections::{BTreeSet, HashMap},
    sync::Arc,
};

use crate::{
    common::{lambda::Lambda, Module, Source, Span, Spanned},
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
    let (sst, scope) = hoist(source)?;
    Compiler::compile(sst, scope)
}

#[inline(always)]
pub fn compile_sst(sst: Spanned<SST>, scope: Scope) -> Result<Arc<Lambda>, Syntax> {
    Compiler::compile(sst, scope)
}

// TODO: convert symbols to type alias somewhere
#[inline(always)]
pub fn compile_cst(
    cst: Spanned<CST>,
    symbols: HashMap<String, SharedSymbol>,
) -> Result<Arc<Lambda>, Syntax> {
    let (sst, scope) = Hoister::hoist(cst, symbols)?;
    compile_sst(sst, scope)
}

#[inline(always)]
pub fn compile_ast(
    ast: Spanned<AST>,
    symbols: HashMap<String, SharedSymbol>,
) -> Result<Arc<Lambda>, Syntax> {
    let cst = Desugarer::desugar(ast)?;
    compile_cst(cst, symbols)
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
    let mut symbols = HashMap::new();
    let ast = build_module_block(module, &mut symbols)?;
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

/// Collects top-level `use <root>...` references from a module block AST so
/// sibling modules can be topologically ordered before evaluation.
fn collect_top_level_uses(ast: &Spanned<AST>) -> Vec<(String, Span)> {
    let mut uses = Vec::new();
    if let AST::Base(Base::Block(stmts)) = &ast.item {
        for stmt in stmts {
            if let AST::Base(Base::Use(spec)) = &stmt.item {
                uses.push((spec.root_name.clone(), stmt.span.clone()));
            }
        }
    }
    uses
}

fn build_module_block(
    module: &Module,
    symbols: &mut HashMap<String, SharedSymbol>,
) -> Result<Spanned<AST>, Syntax> {
    let tokens = Lexer::lex(Arc::clone(module.source()))?;
    let token_tree = Reader::read(tokens)?;
    let expanded = Expander::expand(token_tree)?;
    let parsed = Parser::parse_with_symbols(expanded, symbols)?;

    if module.children().is_empty() {
        return Ok(parsed);
    }

    let mut child_asts: HashMap<String, Spanned<AST>> = HashMap::new();
    let mut child_names: Vec<String> = Vec::with_capacity(module.children().len());

    for child in module.children() {
        let name = child.name().ok_or_else(|| {
            Syntax::error_no_note(&format!(
                "Could not derive module name from path `{}`",
                child.source().path.display()
            ))
        })?;
        if child_asts.contains_key(&name) {
            return Err(Syntax::error_no_note(&format!(
                "Duplicate child module name `{}` (both `{}.kk` and `{}/main.kk` exist)",
                name, name, name
            )));
        }
        let child_ast = build_module_block(child, symbols)?;
        child_names.push(name.clone());
        child_asts.insert(name, child_ast);
    }

    // Topological sort of sibling modules using Kahn's algorithm with
    // deterministic alphabetical tie-breaking.
    let sibling_set: BTreeSet<String> = child_names.iter().cloned().collect();
    let mut in_degree: HashMap<String, usize> =
        child_names.iter().map(|n| (n.clone(), 0usize)).collect();
    let mut dependents: HashMap<String, Vec<String>> = HashMap::new();
    let mut use_spans: HashMap<String, Span> = HashMap::new();

    for name in &child_names {
        let ast = &child_asts[name];
        let mut seen_deps = BTreeSet::new();
        for (dep, span) in collect_top_level_uses(ast) {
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
        let cyclic: Vec<String> = in_degree
            .into_iter()
            .filter(|(_, deg)| *deg > 0)
            .map(|(n, _)| n)
            .collect();
        let mut cyclic_sorted = cyclic;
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

    let mut stmts = Vec::new();
    for name in ordered {
        let child_ast = child_asts.remove(&name).unwrap();
        let span = child_ast.span.clone();
        let sym = intern_shared(symbols, &name);
        let mod_expr = Spanned::new(AST::Base(Base::module(child_ast)), span.clone());
        let pat = Spanned::new(Pattern::Symbol(sym), span.clone());
        stmts.push(Spanned::new(AST::Base(Base::assign(pat, mod_expr)), span));
    }

    let root_span = parsed.span.clone();
    match parsed.item {
        AST::Base(Base::Block(mut own_stmts)) => stmts.append(&mut own_stmts),
        other => stmts.push(Spanned::new(other, parsed.span)),
    }

    Ok(Spanned::new(AST::Base(Base::Block(stmts)), root_span))
}
