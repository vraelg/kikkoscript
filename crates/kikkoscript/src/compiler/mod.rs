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
pub mod simplesub;
pub use simplesub::{InferredUnionType, UnionCheckConfig, UnionChecker, UnionTy};
pub mod unify;
pub use unify::Unifier;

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
    let (sst, scope) = hoist(source)?;
    Compiler::compile(sst, scope)
}

#[inline(always)]
pub fn compile_sst(sst: Spanned<SST>, scope: Scope) -> Result<Arc<Lambda>, Syntax> {
    Compiler::compile(sst, scope)
}

fn pat_contains_decimal<S>(pat: &Pattern<S>) -> bool {
    match pat {
        Pattern::Lit(Lit::Decimal(_)) => true,
        Pattern::Wildcard | Pattern::Symbol(_) | Pattern::Lit(_) => false,
        Pattern::Label(_, inner) | Pattern::Typed(inner, _) => pat_contains_decimal(&inner.item),
        Pattern::Tuple(xs) => xs.iter().any(|x| pat_contains_decimal(&x.item)),
        Pattern::List { head, rest } => {
            head.iter().any(|x| pat_contains_decimal(&x.item))
                || rest.as_ref().is_some_and(|r| pat_contains_decimal(&r.item))
        }
        Pattern::Record(fs) => fs.iter().any(|(_, p)| pat_contains_decimal(&p.item)),
    }
}

fn sst_contains_decimal(sst: &SST) -> bool {
    match sst {
        SST::Base(base) => match base {
            Base::Lit(Lit::Decimal(_)) => true,
            Base::Lit(_) | Base::Wildcard | Base::Symbol(_) | Base::Builtin(_) | Base::Effect(_, _) | Base::TypeDecl(_) | Base::Protocol(_) => false,
            Base::Label(_, _) | Base::Use(_) => false,
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => xs.iter().any(|x| sst_contains_decimal(&x.item)),
            Base::Record(fs) => fs.iter().any(|(_, v)| sst_contains_decimal(&v.item)),
            Base::RecordUpdate(b, fs) => sst_contains_decimal(&b.item) || fs.iter().any(|(_, v)| sst_contains_decimal(&v.item)),
            Base::Field(r, _) | Base::UnaryOp(_, r) | Base::Module(r) | Base::Raise(r) | Base::Warn(r) | Base::Defer(r) | Base::TypeAscribe(r, _) => sst_contains_decimal(&r.item),
            Base::Assign(p, rhs) | Base::DeclareMut(p, rhs) | Base::MutAssign(p, rhs) => pat_contains_decimal(&p.item) || sst_contains_decimal(&rhs.item),
            Base::BinOp(_, l, r) | Base::Call(l, r) => sst_contains_decimal(&l.item) || sst_contains_decimal(&r.item),
            Base::If(c, t, e) => sst_contains_decimal(&c.item) || sst_contains_decimal(&t.item) || sst_contains_decimal(&e.item),
            Base::Match(s, arms) => sst_contains_decimal(&s.item) || arms.iter().any(|a| pat_contains_decimal(&a.pattern.item) || a.guard.as_ref().is_some_and(|g| sst_contains_decimal(&g.item)) || sst_contains_decimal(&a.body.item)),
            Base::Handle { body, arms, .. } => sst_contains_decimal(&body.item) || arms.iter().any(|a| sst_contains_decimal(&a.effect.item) || sst_contains_decimal(&a.body.item)),
            Base::Restart { body, arms } => sst_contains_decimal(&body.item) || arms.iter().any(|a| sst_contains_decimal(&a.body.item)),
            Base::Extend { methods, .. } => methods.iter().any(|(_, v)| sst_contains_decimal(&v.item)),
        },
        SST::ScopedLambda(l) => pat_contains_decimal(&l.arg.item) || sst_contains_decimal(&l.body.item),
        SST::ScopedModule(m) => sst_contains_decimal(&m.body.item),
        SST::ScopedHandle(h) => sst_contains_decimal(&h.body.item) || h.arms.iter().any(|a| sst_contains_decimal(&a.body.item)),
        SST::ScopedRestart(r) => sst_contains_decimal(&r.body.item) || r.arms.iter().any(|a| sst_contains_decimal(&a.body.item)),
        SST::ScopedDefer(d) => sst_contains_decimal(&d.body.item),
    }
}

// TODO: convert symbols to type alias somewhere
#[inline(always)]
pub fn compile_cst(
    cst: Spanned<CST>,
    symbols: HashMap<String, SharedSymbol>,
) -> Result<Arc<Lambda>, Syntax> {
    let (sst, scope, meta) = Hoister::hoist_with_meta(cst, symbols)?;
    if sst_contains_decimal(&sst.item) {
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

#[inline(always)]
pub(crate) fn compile_ast_with_float_spans(
    ast: Spanned<AST>,
    symbols: HashMap<String, SharedSymbol>,
    float_spans: Arc<HashSet<(usize, usize, usize)>>,
) -> Result<Arc<Lambda>, Syntax> {
    let cst = Desugarer::desugar(ast)?;
    let (sst, scope) = Hoister::hoist(cst, symbols)?;
    Compiler::compile_with_float_spans(sst, scope, float_spans)
}

/// Runs desugaring, hoisting, and static Hindley-Milner + Rémy row + effect-row
/// type inference on an [`AST`], returning its inferred type and residual
/// effects without generating bytecode.
pub fn typecheck_ast(
    ast: Spanned<AST>,
    symbols: HashMap<String, SharedSymbol>,
) -> Result<InferredType, Syntax> {
    let cst = Desugarer::desugar(ast)?;
    let (sst, _scope, meta) = Hoister::hoist_with_meta(cst, symbols)?;
    Unifier::check(&sst, &meta)
}

/// Runs desugaring, hoisting, and Dotty-style Hybrid B checking (strict HM
/// inference by default + explicit opt-in `(A | B)` unions + occurrence typing).
pub fn typecheck_ast_hybrid(
    ast: Spanned<AST>,
    symbols: HashMap<String, SharedSymbol>,
) -> Result<InferredType, Syntax> {
    let cst = Desugarer::desugar(ast)?;
    let (sst, _scope, meta) = Hoister::hoist_with_meta(cst, symbols)?;
    Unifier::check_hybrid(&sst, &meta)
}

/// Runs desugaring, hoisting, and Polar Algebraic Subtyping (`Simple-Sub`)
/// inference with set-theoretic `(A | B)` unions on an [`AST`].
pub fn typecheck_ast_union(
    ast: Spanned<AST>,
    symbols: HashMap<String, SharedSymbol>,
) -> Result<InferredUnionType, Syntax> {
    typecheck_ast_union_with_config(ast, symbols, UnionCheckConfig::default())
}

/// Runs Polar Algebraic Subtyping (`Simple-Sub`) inference with explicit
/// [`UnionCheckConfig`] options (such as `strict_exports`).
pub fn typecheck_ast_union_with_config(
    ast: Spanned<AST>,
    symbols: HashMap<String, SharedSymbol>,
    config: UnionCheckConfig,
) -> Result<InferredUnionType, Syntax> {
    let cst = Desugarer::desugar(ast)?;
    let (sst, _scope, meta) = Hoister::hoist_with_meta(cst, symbols)?;
    UnionChecker::check_with_config(&sst, &meta, &BTreeMap::new(), config)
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
    let cst = Desugarer::desugar(ast)?;
    let (sst, scope, meta) = Hoister::hoist_with_meta(cst, symbols)?;
    let (inferred, float_spans) =
        Unifier::check_with_global_tys_and_resolutions(&sst, &meta, global_tys, false)?;
    let lambda = Compiler::compile_with_float_spans(sst, scope, Arc::new(float_spans))?;
    Ok((lambda, inferred))
}

/// Infers and verifies the static type and residual effects of `source`.
pub fn typecheck_source(source: Arc<Source>) -> Result<InferredType, Syntax> {
    let (ast, symbols) = parse(source)?;
    typecheck_ast(ast, symbols)
}

/// Infers and verifies `source` using Dotty-style Hybrid B (`--types=hybrid`).
pub fn typecheck_source_hybrid(source: Arc<Source>) -> Result<InferredType, Syntax> {
    let (ast, symbols) = parse(source)?;
    typecheck_ast_hybrid(ast, symbols)
}

/// Infers the set-theoretic union type (`Simple-Sub`) of `source`.
pub fn typecheck_source_union(source: Arc<Source>) -> Result<InferredUnionType, Syntax> {
    let (ast, symbols) = parse(source)?;
    typecheck_ast_union(ast, symbols)
}

/// Infers the set-theoretic union type (`Simple-Sub`) of `source` with
/// `--strict-exports` enabled.
pub fn typecheck_source_union_strict(source: Arc<Source>) -> Result<InferredUnionType, Syntax> {
    let (ast, symbols) = parse(source)?;
    typecheck_ast_union_with_config(
        ast,
        symbols,
        UnionCheckConfig {
            strict_exports: true,
        },
    )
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

/// Infers the prototype set-theoretic union type (`Simple-Sub`) of a multi-file
/// [`Module`] tree.
pub fn typecheck_module_tree_union(module: &Module) -> Result<InferredUnionType, Syntax> {
    let mut symbols = HashMap::new();
    let (ast, _) = build_module_block(module, &MacroModule::default(), &mut symbols)?;
    typecheck_ast_union(ast, symbols)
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

/// Collects top-level `use <root>...` references directly from a `TokenTree`
/// so sibling modules can be topologically sorted *before* macro expansion
/// (allowing a module to expand macros imported from a sibling `.kk` file).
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
            }
        }
    }
    uses
}

pub(crate) fn build_module_block(
    module: &Module,
    inherited_macros: &MacroModule,
    symbols: &mut HashMap<String, SharedSymbol>,
) -> Result<(Spanned<AST>, MacroModule), Syntax> {
    let tokens = Lexer::lex(Arc::clone(module.source()))?;
    let root_tree = Reader::read(tokens)?;

    if module.children().is_empty() {
        let (expanded, exported_macros) = Expander::expand_with_env(root_tree, inherited_macros)?;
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
        let mut seen_deps = BTreeSet::new();
        for (dep, span) in collect_top_level_uses_from_tree(tree) {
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
    // forward to dependent siblings and the parent module.
    let mut sibling_env = inherited_macros.clone();
    let mut own_submodules: HashMap<String, MacroModule> = HashMap::new();
    let mut stmts = Vec::new();

    for name in ordered {
        let child = child_refs[&name];
        let (child_ast, child_macros) = build_module_block(child, &sibling_env, symbols)?;
        if !child_macros.is_empty() {
            sibling_env
                .submodules
                .insert(name.clone(), child_macros.clone());
            own_submodules.insert(name.clone(), child_macros);
        }
        let span = child_ast.span.clone();
        let sym = intern_shared(symbols, &name);
        let mod_expr = Spanned::new(AST::Base(Base::module(child_ast)), span.clone());
        let pat = Spanned::new(Pattern::Symbol(sym), span.clone());
        stmts.push(Spanned::new(AST::Base(Base::assign(pat, mod_expr)), span));
    }

    let (expanded_root, mut root_macros) = Expander::expand_with_env(root_tree, &sibling_env)?;
    for (sub_name, sub_macros) in own_submodules {
        root_macros.submodules.entry(sub_name).or_insert(sub_macros);
    }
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
